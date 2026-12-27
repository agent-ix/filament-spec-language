// SPDX-License-Identifier: AGPL-3.0-or-later
//! The authored grouped witness reaches the real byte reader unchanged.

use super::*;
use fsl_semantics::check::StateModelAssembly;

const FIXTURE: &str = "fixtures/positive-guard-families.json";

fn read_raw(envelope: &Value) -> Read {
    let evidence = fixture_evidence(Some(FIXTURE), envelope, envelope, &[]);
    read_v2(
        &serde_json::to_vec(envelope).unwrap(),
        identity(envelope["name"].as_str().unwrap()),
        V2ReadLimits::fixture(),
        &evidence,
    )
}

fn dense_failure(
    admitted: &filament_contract_model::CheckedPackageV2,
    state: &fsl_semantics::model::state::StateModel,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> crate::BareTimedModelFailure {
    let mut preparation = crate::input_preparation::InputPreparation::new(
        bounds,
        storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "timed-model-input",
        },
    );
    let graph = admitted.resolved_graph();
    let keys = crate::wire_id::WireGraph::try_with_operand_rows_native(
        graph.nodes.iter().map(|node| &node.node_id),
        &graph.operand_rows,
        &mut preparation,
    )
    .unwrap();
    let roots = crate::TimedModelNodes::from_admitted_funded(admitted, &mut preparation).unwrap();
    let operations = state
        .operation_table(
            &std::collections::BTreeMap::new(),
            bounds,
            storage,
        )
        .unwrap();
    crate::BarePackage::new(admitted)
        .direct_dense_tables(state, &operations, &roots, &keys, &mut preparation)
        .unwrap_err()
}

fn assert_projection(part: &crate::CheckedGuardPart, wire: &Value) {
    let mut pending = vec![(part, wire)];
    while let Some((part, wire)) = pending.pop() {
        let members = wire["members"].as_array().unwrap();
        let bound = |name: &str| {
            members
                .iter()
                .find(|member| member["name"] == name)
                .map(|member| &member["value"])
        };
        assert_eq!(
            serde_json::to_value(&part.predicate).unwrap(),
            bound("predicate").unwrap()["target"]
        );
        let expected_binders: Vec<_> = bound("binders")
            .into_iter()
            .flat_map(|value| value["members"].as_array().unwrap())
            .map(|value| value["target"].clone())
            .collect();
        assert_eq!(
            serde_json::to_value(&part.binders).unwrap(),
            json!(expected_binders)
        );
        assert_eq!(
            part.quantifier.map(|q| match q {
                crate::CheckedGuardQuantifier::Each => "each",
                crate::CheckedGuardQuantifier::Some => "some",
            }),
            bound("quantifier").and_then(|v| v["value"].as_str())
        );
        let expected_constraints: Vec<_> = members
            .iter()
            .filter(|member| member["term"] == "reference")
            .map(|member| member["target"].clone())
            .collect();
        assert_eq!(
            serde_json::to_value(&part.constraints).unwrap(),
            json!(expected_constraints)
        );
        let expected_families: Vec<_> = bound("families")
            .into_iter()
            .flat_map(|value| value["members"].as_array().unwrap())
            .collect();
        assert_eq!(part.families.len(), expected_families.len());
        for (family, expected) in part.families.iter().zip(expected_families) {
            let binding = |name: &str| {
                &expected["members"]
                    .as_array()
                    .unwrap()
                    .iter()
                    .find(|member| member["name"] == name)
                    .unwrap()["value"]
            };
            assert_eq!(
                serde_json::to_value(&family.domain).unwrap(),
                binding("domain")["target"]
            );
            let binders: Vec<_> = binding("binders")["members"]
                .as_array()
                .unwrap()
                .iter()
                .map(|value| value["target"].clone())
                .collect();
            assert_eq!(
                serde_json::to_value(&family.binders).unwrap(),
                json!(binders)
            );
            assert_eq!(
                match family.quantifier {
                    crate::CheckedGuardQuantifier::Each => "each",
                    crate::CheckedGuardQuantifier::Some => "some",
                },
                binding("quantifier")["value"].as_str().unwrap()
            );
            let parts = binding("parts")["members"].as_array().unwrap();
            assert_eq!(family.parts.len(), parts.len());
            pending.extend(family.parts.iter().zip(parts));
        }
    }
}

#[test]
#[trace(
    "FSpec-FR-322-AC-568",
    "FSpec-FR-322-AC-569",
    "FSpec-FR-322-AC-570",
    "FSpec-FR-772-AC-3"
)]
fn guard_families_reader_preserves_authored_scopes_and_refusals() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let base = with_clause_zero_population_groups(read_fixture(
        &directory.join("positive-guard-families.json"),
    ));
    let bytes = include_bytes!("../../../../tests/fixtures/guard-families-witness.canonical.json");
    assert_eq!(serde_json::from_slice::<Value>(bytes).unwrap(), base);
    let evidence = fixture_evidence(Some(FIXTURE), &base, &base, &[]);
    let outcome = read_v2(
        bytes,
        identity(base["name"].as_str().unwrap()),
        V2ReadLimits::fixture(),
        &evidence,
    );
    assert!(matches!(outcome, Read::Verified { .. }), "{outcome:?}");
    let vectors = read_fixture(
        &directory
            .parent()
            .unwrap()
            .join("guard-family-vectors.json"),
    );
    let mut outcomes = (0, 0);
    for case in vectors["reader_cases"].as_array().unwrap() {
        let mut wire = base.clone();
        apply_json_patch(&mut wire, &case["patch"]);
        let outcome = read_raw(&wire);
        if case["expected"] == "admitted" {
            let Read::Verified {
                admitted,
                timed_models,
                ..
            } = outcome
            else {
                panic!("{}: {outcome:?}", case["id"]);
            };
            let guard = timed_models
                .iter()
                .flat_map(|model| &model.guards)
                .find(|guard| !guard.parts[0].families.is_empty())
                .unwrap();
            let family = &guard.parts[0].families[0];
            let node = admitted
                .resolved_graph()
                .nodes
                .iter()
                .find(|node| node.node_id == guard.metadata.node_id)
                .unwrap();
            let body = serde_json::to_value(&node.body).unwrap();
            assert_projection(&guard.parts[0], &body["members"][1]["value"]["members"][0]);
            assert_eq!(family.domain, admitted.resolved_graph().nodes[91].node_id);
            assert_eq!(
                family.binders,
                vec![admitted.resolved_graph().nodes[66].node_id.clone()]
            );
            use crate::CheckedGuardQuantifier::{Each, Some as SomeSlot};
            let expected: &[crate::CheckedGuardQuantifier] = match case["id"].as_str().unwrap() {
                "GF-R01" | "GF-R03" => &[Each],
                "GF-R02" => &[SomeSlot],
                "GF-R04" | "GF-R17" => &[Each, Each],
                "GF-R05" => &[Each, SomeSlot],
                "GF-R18" => &[Each, Each, Each, Each],
                "GF-R19" => &[Each, SomeSlot, Each, Each],
                "GF-R20" => &[Each, Each, Each, SomeSlot],
                "GF-R21" => &[Each, SomeSlot, Each, SomeSlot],
                _ => panic!("unnamed authored quantifiers: {}", case["id"]),
            };
            let mut scopes: Vec<_> = guard.parts[0].families.iter().rev().collect();
            let mut quantifiers = Vec::new();
            while let Some(scope) = scopes.pop() {
                quantifiers.push(scope.quantifier);
                for part in scope.parts.iter().rev() {
                    scopes.extend(part.families.iter().rev());
                }
            }
            assert_eq!(quantifiers, expected, "{} outer/inner scopes", case["id"]);
            let predicate = serde_json::to_value(&admitted.resolved_graph().nodes[4].body).unwrap();
            assert_eq!(predicate["term"], "reference");
            assert_eq!(
                predicate["target"],
                serde_json::to_value(&admitted.resolved_graph().nodes[3].node_id).unwrap()
            );
            let literal = serde_json::to_value(&admitted.resolved_graph().nodes[3].body).unwrap();
            assert_eq!(literal["value_kind"], "boolean");
            assert_eq!(literal["value"], true);
            let mut pending = vec![&guard.parts[0]];
            let mut family_count = 0;
            let mut constraints = 0;
            while let Some(part) = pending.pop() {
                assert_eq!(part.predicate, admitted.resolved_graph().nodes[4].node_id);
                constraints += part.constraints.len();
                family_count += part.families.len();
                for family in &part.families {
                    assert!(!family.parts.is_empty());
                    pending.extend(&family.parts);
                }
            }
            let nested = matches!(
                case["subject"].as_str(),
                Some("nested-each" | "nested-some" | "valid-prefix")
            );
            assert!(family_count >= if nested { 2 } else { 1 });
            if case["subject"]
                .as_str()
                .unwrap()
                .starts_with("two-families")
            {
                assert_eq!(guard.parts[0].families.len(), 2);
            }
            if case["subject"] == "each" {
                assert_eq!(family.parts.len(), 2);
                assert_eq!(constraints, 2);
                assert_eq!(
                    family.parts[0].constraints,
                    vec![admitted.resolved_graph().nodes[92].node_id.clone()]
                );
                assert_eq!(
                    family.parts[1].constraints,
                    vec![admitted.resolved_graph().nodes[93].node_id.clone()]
                );
            }
            outcomes.0 += 1;
        } else {
            let Read::Refused(V2ReadRefusal::Envelope { refusal, .. }) = &outcome else {
                panic!("{}: expected strict refusal, got {outcome:?}", case["id"]);
            };
            assert_eq!(serde_json::to_value(refusal.code).unwrap(), case["code"]);
            assert_eq!(serde_json::to_value(refusal.cause).unwrap(), case["cause"]);
            assert_eq!(locus_pointer(refusal).as_deref(), case["locus"].as_str());
            outcomes.1 += 1;
        }
    }
    assert_eq!(outcomes, (10, 11));
}

fn with_clause_zero_population_groups(mut base: Value) -> Value {
    let carrier = serde_json::from_str(include_str!(
        "../../../../tests/fixtures/guard-families-base-bound-carrier-patch.json"
    ))
    .unwrap();
    apply_json_patch(&mut base, &carrier);
    base
}

#[test]
#[trace("FR-940-AC-80", "FR-940-AC-67")]
fn guard_families_direct_dense_consumer_names_the_guard_and_construct() {
    let (_fspec, directory, _) = fspec_v2_fixtures();
    let base = with_clause_zero_population_groups(read_fixture(
        &directory.join("positive-guard-families.json"),
    ));
    let vectors = read_fixture(
        &directory
            .parent()
            .unwrap()
            .join("guard-family-vectors.json"),
    );
    let state = fsl_semantics::model::state::StateModel::from_views(
        Vec::new(),
        filament_semantic_value::declaration::TypeEnvironment::default(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    );
    let (bounds, storage) = V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let mut checked = 0;
    for case in vectors["reader_cases"].as_array().unwrap() {
        if case["expected"] != "admitted" {
            continue;
        }
        let mut wire = base.clone();
        apply_json_patch(&mut wire, &case["patch"]);
        let outcome = read_raw(&wire);
        let Read::Verified { admitted, .. } = outcome else {
            panic!("{}: {outcome:?}", case["id"])
        };
        let failure = dense_failure(&admitted, &state, &bounds, &storage);
        let crate::BareTimedModelFailure::GuardFamilies(ref guard) = failure else {
            panic!(
                "{}: expected guard-family refusal, got {failure:?}",
                case["id"]
            );
        };
        assert_eq!(guard, &admitted.resolved_graph().nodes[94].node_id);
        assert!(failure.to_string().contains("timed guard families"));
        checked += 1;
    }
    assert_eq!(checked, 10);
    let legacy = with_clause_zero_population_groups(read_fixture(
        &directory.join("positive-timed-model-nodes.json"),
    ));
    let evidence = fixture_evidence(
        Some("fixtures/positive-timed-model-nodes.json"),
        &legacy,
        &legacy,
        &[],
    );
    let outcome = read_v2(
        &serde_json::to_vec(&legacy).unwrap(),
        identity(legacy["name"].as_str().unwrap()),
        V2ReadLimits::fixture(),
        &evidence,
    );
    let Read::Verified { admitted, .. } = outcome else {
        panic!("legacy fixture admits: {outcome:?}")
    };
    let missing = crate::BareSelectionFailure::Identity(crate::IdentityWitnessRefusal::Missing);
    assert_eq!(
        crate::BarePackage::new(&admitted).state_clause_declarations(&bounds, &storage),
        Err(missing.clone()),
        "the legacy bare package intentionally supplies no identity witness"
    );
    let crate::BareTimedModelFailure::Selection(selection) =
        dense_failure(&admitted, &state, &bounds, &storage)
    else {
        panic!("without families, dense projection must preserve the state-clause witness refusal");
    };
    assert_eq!(*selection, missing);
}

#[test]
#[trace("FR-356-AC-14")]
fn guard_families_deep_clone_compare_debug_and_drop_use_heap_walks() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let node = filament_contract_model::CheckedNodeId {
                package: "p".into(),
                path: Vec::new(),
                ordinal: 0,
            };
            let make = |families| crate::CheckedGuardPart {
                predicate: node.clone(),
                binders: Vec::new(),
                quantifier: None,
                families,
                constraints: Vec::new(),
            };
            let mut part = make(Vec::new());
            for _ in 0..100_000 {
                part = make(vec![crate::CheckedGuardFamily {
                    domain: node.clone(),
                    binders: vec![node.clone()],
                    quantifier: crate::CheckedGuardQuantifier::Each,
                    parts: vec![part],
                }]);
            }
            let cloned = part.clone();
            assert_eq!(part, cloned);
            struct Count(usize);
            impl std::fmt::Write for Count {
                fn write_str(&mut self, value: &str) -> std::fmt::Result {
                    self.0 += value.len();
                    Ok(())
                }
            }
            let mut count = Count(0);
            std::fmt::write(&mut count, format_args!("{part:?}")).unwrap();
            assert!(count.0 > 100_000);
            drop(part);
            drop(cloned);
        })
        .unwrap()
        .join()
        .unwrap();
}

/// A foreign package may hold both `P` and `A::P`; its bare state-clause
/// inventory must preserve the ambiguous root claim for refusal instead of
/// silently dropping it.
#[test]
#[trace("FR-940-AC-87")]
fn foreign_ambiguous_bare_state_clause_name_is_not_omitted() {
    let (setup_bounds, setup_storage) =
        V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let packages = fsl_model_intake::package_input(
        [include_bytes!(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../examples/config-version/model.semantic-ir.json"
        ))
        .as_slice()],
        &setup_bounds,
        &setup_storage,
    )
    .expect("the fixture model input is valid");
    let limits = V2ReadLimits::bounded(1 << 24);
    let mut envelope: Value = serde_json::from_slice(include_bytes!(
        "../../source_model_availability/timed/fixtures/package.json"
    ))
    .expect("the fixture package is JSON");
    for (existing, qualified) in [("Valid", vec!["P"]), ("TaskClaim", vec!["A", "P"])] {
        let row = envelope["claim_names"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["name"] == existing)
            .unwrap_or_else(|| panic!("fixture has claim {existing}"));
        row["name"] = json!("P");
        row["qualified_name"] = json!(qualified);
    }
    let admitted = crate::package_admission::admit_checked_package(
        &serde_json::to_vec(&envelope).expect("the fixture package serializes"),
        &packages,
        limits,
    )
    .expect("the fixture package with colliding claim names is admitted");
    let (bounds, storage) = V2ReadLimits::fixture().execution_resources(&filament_exact::Cancel::new());
    let identities = crate::ReadIdentityRows::read(
        include_bytes!("../../source_model_availability/timed/fixtures/identities.json"),
        &admitted,
        &bounds,
        &storage,
    )
    .expect("the source-object identity fixture joins");
    let equality = crate::ReadEqualityRows::read(
        include_bytes!("../../source_model_availability/timed/fixtures/equality.json"),
        &admitted,
        &bounds,
        &storage,
    )
    .expect("the equality witness fixture joins");
    let bare = crate::BarePackage::new(&admitted)
        .with_supply(
            crate::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &bounds,
            &storage,
        )
        .expect("the fixture identity and equality supply joins");
    let mut preparation = crate::input_preparation::InputPreparation::new(
        &bounds,
        &storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "test-state-clause-inventory",
        },
    );
    let package_graph = admitted.resolved_graph();
    let graph = crate::wire_id::WireGraph::try_with_operand_rows_native(
        package_graph.nodes.iter().map(|node| &node.node_id),
        &package_graph.operand_rows,
        &mut preparation,
    )
    .expect("the fixture package has a valid native graph");
    let state = fsl_semantics::model::state::StateModel::from_views(
        Vec::new(),
        filament_semantic_value::declaration::TypeEnvironment::default(),
        fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
    );
    let result = bare.state_clause_declarations_in_model(&state, &graph, &mut preparation);
    assert!(
        matches!(
            result,
            Err(crate::bare_term::ImportedClauseFailure::Selection(
                crate::BareSelectionFailure::AmbiguousClaimName { ref name }
            )) if name == "P"
        ),
        "the prepared reader must refuse the ambiguous bare P name: {result:?}"
    );

    let cancelled = filament_exact::Cancel::new();
    cancelled.cancel(filament_exact::CancelCause::Requested);
    let (cancelled_bounds, cancelled_storage) =
        V2ReadLimits::fixture().execution_resources(&cancelled);
    let mut cancelled_preparation = crate::input_preparation::InputPreparation::new(
        &cancelled_bounds,
        &cancelled_storage,
        filament_contract_model::NativeJoinLocus {
            source: filament_contract_model::NativeJoinLocusSource::Package,
            form: "test-state-clause-inventory-cancelled",
        },
    );
    assert!(matches!(
        bare.state_clause_declarations_in_model(&state, &graph, &mut cancelled_preparation,),
        Err(crate::bare_term::ImportedClauseFailure::Preparation(
            crate::input_preparation::InputPreparationFailure::Stop(
                filament_exact::Stop::Cancelled {
                    cause: filament_exact::CancelCause::Requested
                }
            )
        ))
    ));
}
