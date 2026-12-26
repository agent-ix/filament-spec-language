// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read the written step-label identity through both model-input entry points.
use super::*;
use crate::{counter, hyper_world};
use filament_checked::model::hyper::StepRead;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::hyper::{MatchPart, StepLabel};
use fsl_eval::simulation::model::{PackageModelInput, PendingClauseForm};
use fsl_package::{BareClauseRefusal, BareSelectionFailure, SlotSelectionFailure};
use fsl_semantics::source::PackageClauseRefusal;
use serde_json::{json, Value as Json};

// Parameter m has the same type as n but a different position. Child
// inherits setTo, so both written names resolve to Counter's operation.
fn model() -> Vec<u8> {
    let mut model: Json =
        serde_json::from_slice(&counter::document_with_ranged_parameter()).unwrap();
    let ty = &mut model["types"][1];
    let params = ty["operations"][1]["params"].as_array_mut().unwrap();
    for name in ["m", "flag"] {
        let mut param = params[0].clone();
        let id = counter::key(&format!("Counter/setTo/{name}")).node;
        param["name"] = json!(name);
        param["identity"] = json!(id);
        param["origin"]["generated"]["generatorIdentity"] = json!(id);
        param["origin"]["generated"]["inputIdentities"] = json!([id]);
        if name == "flag" {
            param["typeRef"] = json!("ix://filament/native/Boolean");
        }
        params.push(param);
    }
    let mut child = ty.clone();
    let id = counter::key("Child").node;
    child["identity"] = json!(id);
    child["displayName"] = json!(id);
    child["origin"]["generated"]["generatorIdentity"] = json!(id);
    child["origin"]["generated"]["inputIdentities"] = json!([id]);
    child["supertypes"] = json!([ty["identity"]]);
    child["fields"] = json!([]);
    child["operations"] = json!([]);
    model["types"].as_array_mut().unwrap().push(child);
    serde_json::to_vec(&model).unwrap()
}

fn read<T>(
    source: &fsl_package::CheckedPackage,
    documents: &[Vec<u8>],
    mutate: impl FnOnce(&mut Json),
    check: impl FnOnce(&BarePackage<'_>, &PackageModelInput<'_>) -> T,
) -> T {
    let packages = fsl_model_intake::package_input(
        documents.iter().map(Vec::as_slice),
        fixture_bounds(),
        fixture_storage(),
    )
    .unwrap();
    let emission = fsl_package::emit(
        source,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("emits");
    let mut wire: Json = serde_json::from_slice(emission.package().bytes()).unwrap();
    mutate(&mut wire);
    let bytes = serde_json::to_vec(&wire).unwrap();
    let limits = fsl_package::V2ReadLimits::fixture();
    let admitted =
        fsl_package::admit_checked_package(&bytes, &packages, limits).expect("strict graph");
    let identities =
        fsl_package::identity_rows(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("identities");
    let equality =
        fsl_package::equality_witness(&emission, &admitted, fixture_bounds(), fixture_storage())
            .expect("equality");
    let witness_bounds = fsl_replay_base::test_support::fixture_bounds();
    let (_, witness_storage) = limits.execution_resources(witness_bounds.cancel());
    let bare = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            witness_bounds,
            &witness_storage,
        )
        .expect("supply");
    let input = PackageModelInput::of_bounded(
        &bare,
        &packages,
        ModelNormalizationLimits::default(),
        witness_bounds,
        &witness_storage,
    )
    .expect("model");
    check(&bare, &input)
}

fn clause(condition: &str) -> String {
    format!(
        "hyper Pair using t0 over behaviours (c: M::Counter) \
        forall trace a of M forall trace b of M match {{ {condition} }} \
        {{ always holds(c.value @ a = c.value @ b) }}"
    )
}

const SAME: &str = "a.step.Counter::setTo.m = b.step.Counter::setTo.m";
const CROSS: &str = "a.step.Counter::setTo.m = b.step.Counter::setTo.n";

#[trace("FR-940-AC-84", "FR-174-AC-5")]
#[test]
fn swaps_keep_the_written_owner_and_parameter_even_when_declarations_coincide() {
    let docs = [model()];
    for (condition, symmetric) in [
        (SAME, true),
        (CROSS, false),
        ("a.step.Counter::setTo.m = b.step.Counter::setTo.n and b.step.Counter::setTo.m = a.step.Counter::setTo.n",true),
        ("a.step.Child::setTo.m = b.step.Counter::setTo.m",false),
    ] {
        let source = counter::package(&docs[0], &clause(condition));
        let original = &source.checked().hyper_clauses()[0];
        let claim = original.occurrence().unwrap();
        read(&source, &docs, |_| {}, |bare,input| {
            let form = input.hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                .expect("argument form");
            assert_eq!(form.copy_group.generators().len(),usize::from(symmetric),"{condition}");
            assert_eq!(form.copy_group.classes().len(),usize::from(symmetric),"{condition}");
            if symmetric {
                assert_eq!(form.copy_group.classes(),[vec!["a".to_owned(),"b".to_owned()]]);
            }
            for conjunct in &form.match_conjuncts {
                assert_eq!(conjunct.binders.len(),2);
                for read in &conjunct.slots {
                    let StepRead::Argument(arg) = read else { panic!("argument") };
                    assert_eq!(arg.operation().declaring,counter::key("Counter"));
                    assert_eq!(arg.operation().operation.as_str(),"setTo");
                    assert_eq!(arg.index(),usize::from(arg.parameter()=="m"));
                }
                bare.project_hyper_match(claim, &conjunct.condition, fixture_bounds(), fixture_storage()).expect("selected condition");
            }
            // The atom condition also has two slots but is not a match of this claim.
            assert!(matches!(bare.project_hyper_match(claim, &form.atoms[0].1, fixture_bounds(), fixture_storage()),
                Err(BareClauseRefusal::Selection(BareSelectionFailure::Slot(
                    SlotSelectionFailure::MalformedNode(node)))) if &node == claim.node()));
        });
    }
}

#[trace("FR-940-AC-84")]
#[test]
fn each_trace_selects_its_own_vault_declaration() {
    use hyper_world::Vault;
    let docs = hyper_world::clause_documents(Vault::Secure, true);
    let source = hyper_world::package_with_clause(
        Vault::Secure,
        true,
        "hyper Pair using inf over behaviours (v: V::Vault, w: N::Vault) \
         forall trace a of V forall trace b of N \
         match { a.step.Vault::step.i = b.step.Vault::step.i } \
         { always holds(v.l @ a = w.l @ b) }",
    );
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    read(
        &source,
        &docs,
        |_| {},
        |_, input| {
            let form = input
                .hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                .expect("distinct aliases");
            let [StepRead::Argument(left), StepRead::Argument(right)] =
                form.match_conjuncts[0].slots.as_slice()
            else {
                panic!("two argument slots")
            };
            assert_eq!(left.operation().declaring, hyper_world::key("Vault"));
            assert_eq!(right.operation().declaring, hyper_world::other_key("Vault"));
        },
    );
}

fn member<'a>(wire: &'a mut Json, slot: &str, field: &str) -> &'a mut Json {
    let node = wire["semantic_graph"]["nodes"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|node| {
            node["semantic_form"] == "parameter"
                && node["body"]["members"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .any(|m| m["name"] == "name" && m["value"]["value"] == slot)
        })
        .unwrap_or_else(|| panic!("missing {slot}"));
    let part = node["body"]["members"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|m| m["name"] == field)
        .unwrap();
    &mut part["value"]["value"]
}

const FIRST: &str = "arg_sa_sCounter_ssetTo_sm";

#[trace("FR-940-AC-84")]
#[test]
fn contiguous_levels_must_follow_first_distinct_decoded_use() {
    const SECOND: &str = "arg_sb_sCounter_ssetTo_sm";
    let docs = [model()];
    let source = counter::package(&docs[0], &clause(SAME));
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    // Only slot metadata changes below. Keep the actual selected condition
    // from the original graph, so a foreign condition cannot cause refusal.
    let condition = read(
        &source,
        &docs,
        |_| {},
        |bare, input| {
            let form = input
                .hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                .expect("original form");
            let row = &form.match_conjuncts[0];
            let projection = bare
                .project_hyper_match(claim, &row.condition, fixture_bounds(), fixture_storage())
                .unwrap();
            assert_eq!(projection.local_slot(&row.binders[0]), Some(0));
            assert_eq!(projection.local_slot(&row.binders[1]), Some(1));
            row.condition.clone()
        },
    );
    for duplicate in [None, Some(FIRST), Some("arg_s_x61_sCounter_ssetTo_sm")] {
        read(
            &source,
            &docs,
            |wire| {
                assert_eq!(*member(wire, FIRST, "level"), "0");
                assert_eq!(*member(wire, SECOND, "level"), "1");
                if let Some(name) = duplicate {
                    *member(wire, SECOND, "name") = json!(name);
                } else {
                    *member(wire, FIRST, "level") = json!("1");
                    *member(wire, SECOND, "level") = json!("0");
                }
            },
            |bare, input| {
                let malformed = |error| {
                    assert!(
                        matches!(
                            error,
                            BareClauseRefusal::Selection(BareSelectionFailure::Slot(
                                SlotSelectionFailure::MalformedNode(ref node)
                            )) if node == claim.node()
                        ),
                        "mutation {duplicate:?}: {error:?}"
                    );
                };
                for result in [
                    input.hyper_clause(claim, 10_000, fixture_bounds(), fixture_storage()),
                    input
                        .hyper_clause_with_source(
                            claim,
                            10_000,
                            fixture_bounds(),
                            fixture_storage(),
                        )
                        .map(|(clause, _)| clause),
                ] {
                    let Err(PendingClauseForm::Read(error)) = result else {
                        panic!("expected malformed read for {duplicate:?}");
                    };
                    malformed(error);
                }
                malformed(
                    bare.project_hyper_match(
                        claim,
                        &condition,
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .err()
                    .expect("projection must reject the same malformed binders"),
                );
            },
        );
    }
}

#[trace("FR-940-AC-84")]
#[test]
fn repeated_reads_share_one_level_but_inherited_written_owners_stay_distinct() {
    let docs = [model()];
    let source = counter::package(
        &docs[0],
        &clause(
            "a.step.Counter::setTo.m = a.step.Counter::setTo.m and \
                 a.step.Counter::setTo.m = a.step.Child::setTo.m",
        ),
    );
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    read(
        &source,
        &docs,
        |_| {},
        |bare, input| {
            let form = input
                .hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                .unwrap();
            let [repeated, inherited] = form.match_conjuncts.as_slice() else {
                panic!("two conjuncts")
            };
            assert_eq!(repeated.binders.len(), 1);
            assert_eq!(inherited.binders.len(), 2);
            assert_eq!(repeated.binders[0], inherited.binders[0]);
            assert_ne!(inherited.binders[0], inherited.binders[1]);
            assert_eq!(inherited.slots[0], inherited.slots[1]);
            assert_ne!(repeated.normal, inherited.normal);
            for row in [repeated, inherited] {
                let projection = bare
                    .project_hyper_match(claim, &row.condition, fixture_bounds(), fixture_storage())
                    .unwrap();
                for (level, binder) in row.binders.iter().enumerate() {
                    assert_eq!(projection.local_slot(binder), Some(level));
                }
            }
            for rebuilt in [
                input
                    .hyper_clause(claim, 10_000, fixture_bounds(), fixture_storage())
                    .unwrap(),
                input
                    .hyper_clause_with_source(claim, 10_000, fixture_bounds(), fixture_storage())
                    .unwrap()
                    .0,
            ] {
                let steps = rebuilt.package_steps();
                let predicates = steps.mu_universal();
                assert_eq!(predicates.len(), 2);
                assert_eq!(predicates[0].slots().len(), 1);
                assert_eq!(predicates[1].slots().len(), 2);
            }
        },
    );
}

fn transition(n: &str, m: &str) -> ModelTransition {
    ModelTransition::new(
        fsl_semantics::model::key::declaration_identity_text(&counter::key("Counter/setTo"))
            .unwrap(),
        None,
        vec![
            json!({"type":"integer","value":n}).to_string(),
            json!({"type":"integer","value":m}).to_string(),
            json!({"type":"boolean","value":false}).to_string(),
        ],
        filament_canonical::Limits::new(4096),
    )
    .unwrap()
}

#[trace("FR-940-AC-84")]
#[test]
fn equivalent_escape_keeps_the_binder_and_another_valid_parameter_selects_its_own_index() {
    let docs = [model()];
    let source = counter::package(&docs[0], &clause(SAME));
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    let left = transition("0", "1");
    let right = transition("0", "1");
    let labels = [StepLabel::Operation(&left), StepLabel::Operation(&right)];
    let mut baseline = None;
    for (name, index) in [
        (FIRST, 1),
        ("arg_s_x61_sCounter_ssetTo_sm", 1),
        ("arg_sa_sCounter_ssetTo_sn", 0),
    ] {
        read(
            &source,
            &docs,
            |wire| *member(wire, FIRST, "name") = json!(name),
            |bare, input| {
                let form = input
                    .hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                    .expect("decoded match");
                let row = &form.match_conjuncts[0];
                let StepRead::Argument(arg) = &row.slots[0] else {
                    panic!("argument")
                };
                assert_eq!(arg.index(), index);
                assert_eq!(arg.trace(), "a");
                let projection = bare
                    .project_hyper_match(claim, &row.condition, fixture_bounds(), fixture_storage())
                    .unwrap();
                assert_eq!(projection.local_slot(&row.binders[0]), Some(0));
                let original = baseline.get_or_insert_with(|| row.normal.clone());
                assert_eq!(row.normal == *original, index == 1, "{name}");
                let rebuilt = input
                    .hyper_clause(claim, 10_000, fixture_bounds(), fixture_storage())
                    .unwrap();
                let root = crate::route::TestRoot::new();
                let mut exec = root.exec();
                let result = bare
                    .evaluate_step_predicate(&rebuilt, MatchPart::Universal, 0, &labels, &mut exec)
                    .expect("evaluation");
                assert_eq!(boolean(&result), index == 1);
            },
        );
    }
}

#[trace("FR-940-AC-84")]
#[test]
fn free_slots_preserve_the_boundary_between_malformed_names_and_typed_shape() {
    let docs = [model()];
    let source = counter::package(&docs[0], &clause(SAME));
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    for (field, replacement, shape) in [
        ("name", "arg_sa_sCounter_ssetTo_s", false),
        ("name", "arg_sa_sCounter_ssetTo_sm_s", false),
        ("name", "arg_s_xFF_sCounter_ssetTo_sm", false),
        ("name", "arg_sz_sCounter_ssetTo_sm", false),
        ("name", "arg_sa_sForeign_ssetTo_sm", false),
        ("level", "2", false),
        ("name", "arg_sa_sCounter_smissing_sm", true),
        ("name", "arg_sa_sCounter_ssetTo_smissing", true),
        ("name", "arg_sa_sCounter_ssetTo_sflag", true),
    ] {
        read(
            &source,
            &docs,
            |wire| *member(wire, FIRST, field) = json!(replacement),
            |_, input| {
                for result in [
                    input.hyper_clause(claim, 10_000, fixture_bounds(), fixture_storage()),
                    input
                        .hyper_clause_with_source(
                            claim,
                            10_000,
                            fixture_bounds(),
                            fixture_storage(),
                        )
                        .map(|(clause, _)| clause),
                ] {
                    let error = result
                        .err()
                        .unwrap_or_else(|| panic!("{field}={replacement} admitted"));
                    if shape {
                        assert!(
                            matches!(error, PendingClauseForm::Build(PackageClauseRefusal::Shape)),
                            "{replacement}: {error:?}"
                        );
                    } else {
                        assert!(
                            matches!(&error,PendingClauseForm::Read(BareClauseRefusal::Selection(
                        BareSelectionFailure::Slot(SlotSelectionFailure::MalformedNode(node))
                    )) if node == claim.node()),
                            "{replacement}: {error:?}"
                        );
                    }
                }
            },
        );
    }
    let operation = counter::package(&docs[0], &clause("a.step.op = b.step.op"));
    let claim = operation.checked().hyper_clauses()[0].occurrence().unwrap();
    read(
        &operation,
        &docs,
        |wire| *member(wire, "op_sa", "name") = json!(FIRST),
        |_, input| {
            assert!(
                matches!(input.hyper_clause(claim,10_000, fixture_bounds(), fixture_storage()),
            Err(PendingClauseForm::Read(BareClauseRefusal::Selection(BareSelectionFailure::Slot(
                SlotSelectionFailure::MalformedNode(node))))) if &node == claim.node())
            );
        },
    );
}

#[trace("FR-940-AC-84")]
#[test]
fn repeated_reads_and_local_near_misses_keep_their_original_binders() {
    let docs = [model()];
    let source = counter::package(&docs[0],
        "hyper Pair using t0 over behaviours (c: M::Counter) \
         forall trace a of M exists trace b of M \
         match { a.step.Counter::setTo.n = b.step.Counter::setTo.n \
             and a.step.Counter::setTo.m = a.step.Counter::setTo.m \
             and b.step.Counter::setTo.m = b.step.Counter::setTo.m \
             and a.step.Counter::setTo.n = a.step.Counter::setTo.n } \
         { always holds(let arg_sa_sCounter_ssetTo_s = c.value @ a in arg_sa_sCounter_ssetTo_s = c.value @ b) }");
    let claim = source.checked().hyper_clauses()[0].occurrence().unwrap();
    read(
        &source,
        &docs,
        |_| {},
        |bare, input| {
            let form = input
                .hyper_clause_form(claim, fixture_bounds(), fixture_storage())
                .expect("valid local");
            let rows = &form.match_conjuncts;
            assert_eq!(
                rows.iter().map(|row| row.binders.len()).collect::<Vec<_>>(),
                [2, 1, 1, 1]
            );
            assert_eq!(rows[0].binders[0], rows[3].binders[0]);
            let rebuilt = input
                .hyper_clause_with_source(claim, 10_000, fixture_bounds(), fixture_storage())
                .unwrap()
                .0;
            let steps = rebuilt.package_steps();
            for (partition, ranks) in [
                (steps.mu_universal(), [1, 3]),
                (steps.mu_existential(), [0, 2]),
            ] {
                assert_eq!(partition.len(), 2);
                for (predicate, at) in partition.iter().zip(ranks) {
                    assert_eq!(predicate.condition().0, &rows[at].condition);
                    bare.project_hyper_match(
                        claim,
                        &rows[at].condition,
                        fixture_bounds(),
                        fixture_storage(),
                    )
                    .expect("selected match");
                }
            }
            bare.project_hyper_holds(claim, form.atoms[0].0, fixture_bounds(), fixture_storage())
                .expect("let binder");
        },
    );
}
