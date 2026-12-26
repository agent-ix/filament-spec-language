// SPDX-License-Identifier: AGPL-3.0-or-later
//! The two intakes of one compiled unit feed the same model engine.

use crate::counter::{self, CounterStarts, CONTRACT};
use crate::route::TestRoot;
use crate::shared_world::ModelDocuments;
use fsl_eval::simulation::model::{ModelCheckInput, ModelSystem, PackageModelInput};
use fsl_eval::simulation::TransitionSystem;
use fsl_package::{
    AnalysisView, BarePackage, BareSupply, CheckedPackage, EmitLimits, V2ReadLimits,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_origin, fixture_storage};
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use ix_trace_rs::trace;
use serde_json::json;

fn occurrence(
    package: &BarePackage<'_>,
    name: &str,
) -> filament_semantic_value::provenance::OccurrenceKey {
    let selected = package.claim_name(name).expect("the original claim");
    filament_semantic_value::provenance::OccurrenceKey::new(
        package
            .node_key(&selected.declaration, fixture_bounds(), fixture_storage())
            .expect("the claim identity fits fixture bounds")
            .expect("the original claim identity"),
        fixture_origin(
            selected.occurrence.role.as_wire(),
            selected.occurrence.ordinal,
        ),
    )
}

fn output_admission() -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    })
}

fn with_package(
    source: &CheckedPackage,
    documents: &ModelDocuments,
    run: impl FnOnce(&BarePackage<'_>),
) {
    let emission = fsl_package::emit(
        source,
        &fsl_package::EmitRequest::new(EmitLimits::fixture()),
    )
    .expect("the one compiled source emits");
    let admitted = fsl_package::admit_checked_package(
        emission.package().bytes(),
        &documents.packages,
        V2ReadLimits::fixture(),
    )
    .expect("the strict reader admits its bytes");
    let identities = fsl_package::identity_rows(
        &emission,
        &admitted,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("original identity rows");
    let equality = fsl_package::equality_witness(
        &emission,
        &admitted,
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("original equality witness");
    let package = BarePackage::new(&admitted)
        .with_supply(
            BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("the original supply admits");
    run(&package);
}

#[trace("FR-940-AC-6")]
#[test]
fn both_builders_reach_the_same_operation_identity_and_location() {
    let document = counter::document(false);
    let (source, _) = counter::package_with_clauses(&document, CONTRACT, &[]);
    let mut documents = ModelDocuments::new(document);
    let start = documents.start("start", &[("c", 0)]);
    let subject = counter::subject(&source, &documents, vec![start], &["c"]);
    with_package(&source, &documents, |package| {
        let owned = PackageModelInput::of_bounded(
            package,
            &documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("the package builder reads the same unit");
        let source_input = ModelCheckInput::source(&source);
        let package_input = owned.input();
        assert_eq!(source_input.operations, package_input.operations);
        assert_eq!(source_input.state_clauses, package_input.state_clauses);
        let location = source_input
            .evaluator
            .state_clause_location("Inc", fixture_bounds(), fixture_storage())
            .expect("source location fits fixture bounds");
        assert!(
            location.is_some(),
            "the source operation has a real location"
        );
        assert_eq!(
            location,
            package_input
                .evaluator
                .state_clause_location("Inc", fixture_bounds(), fixture_storage())
                .expect("package location fits fixture bounds")
        );
        let mut request = subject.simulation.clone();
        request.input = package_input;
        let systems = [
            ModelSystem::new(subject.simulation.clone(), &mut TestRoot::new().exec())
                .expect("source model"),
            ModelSystem::new(request, &mut TestRoot::new().exec()).expect("package model"),
        ];
        let steps = systems.map(|system| {
            let initial = system
                .try_initial(&mut TestRoot::new().exec())
                .expect("initial domain");
            assert_eq!(initial.len(), 1);
            let expansion = system
                .successors(&initial[0], &mut TestRoot::new().exec())
                .expect("same engine expands");
            assert_eq!(expansion.successors.len(), 1, "inc moves 0 to 1");
            expansion
                .successors
                .into_iter()
                .map(|(operation, state)| {
                    let key = system
                        .state_key(&state, Default::default(), &TestRoot::new().exec())
                        .expect("canonical successor identity")
                        .0;
                    (operation, key)
                })
                .collect::<Vec<_>>()
        });
        assert_eq!(steps[0], steps[1]);
    });
}

#[trace("FR-940-AC-6", "FR-173-AC-6")]
#[test]
fn selected_alias_scopes_both_routes_to_one_model_and_rejects_unknown_identity() {
    use crate::hyper_world::{Vault, World};
    use fsl_analyze::model_check::alias_provisions;

    let world = World::with_second_vaults(
        Vault::Secure,
        &[("first", (1, 0))],
        &[("second", (1, 0))],
        "hyper Equal using inf over behaviours (v: V::Vault, w: N::Vault) \
         forall trace a of V forall trace b of N { \
         always holds(v.h @ a = w.h @ b) }",
    );
    let subject = world.subject();
    with_package(&world.package, &world.documents, |package| {
        let owned = PackageModelInput::of_bounded(
            package,
            &world.documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("both selected model tables read");
        let occurrence = occurrence(package, "Equal");
        let clause = owned
            .hyper_clause(&occurrence, 100_000, fixture_bounds(), fixture_storage())
            .expect("existing hyper view");
        let mut request = subject.simulation.clone();
        request.input = owned.input();
        let source_provisions = alias_provisions(&subject.simulation, &world.extra.clause);
        let package_provisions = alias_provisions(&request, &clause);
        assert_eq!(source_provisions, package_provisions);
        assert_eq!(world.extra.clause.identity().aliases().len(), 2);
        for (index, alias) in world.extra.clause.identity().aliases().iter().enumerate() {
            let identity = match alias.as_str() {
                "V" => "test/vault",
                "N" => "test/vault-other",
                other => panic!("unexpected model alias {other}"),
            };
            let mut source_request = subject.simulation.clone();
            source_request.snapshots = source_provisions[index]
                .as_ref()
                .expect("the alias has its own snapshot provision");
            let mut package_request = request.clone();
            package_request.snapshots = package_provisions[index]
                .as_ref()
                .expect("the package alias has its own snapshot provision");
            let source = ModelSystem::for_hyper_alias(
                source_request,
                &world.extra.clause,
                alias.as_str(),
                &mut TestRoot::new().exec(),
            )
            .expect("source canonical identity scopes");
            let package = ModelSystem::for_hyper_alias(
                package_request,
                &clause,
                alias.as_str(),
                &mut TestRoot::new().exec(),
            )
            .expect("package canonical identity scopes");
            assert_eq!(source.populations().len(), 1);
            assert_eq!(source.populations()[0].key, package.populations()[0].key);
            assert_eq!(source.populations()[0].key.package, identity);
            assert_eq!(source.input().operations, package.input().operations);
        }
        for request in [subject.simulation.clone(), request] {
            let failure =
                match ModelSystem::for_alias(request, "test/absent", &mut TestRoot::new().exec()) {
                    Ok(_) => panic!("an unselected identity must not broaden to all models"),
                    Err(failure) => failure,
                };
            let fsl_semantics::model::observation::AdmissionFailure::Refused(record) = failure
            else {
                panic!("unknown identity must refuse: {failure:?}");
            };
            assert_eq!(record.catalog.cause(), "wrong-role-mapping");
        }
    });
}

#[trace("FR-940-AC-6", "FR-173-AC-6")]
#[test]
fn a_single_existential_in_two_models_uses_its_own_alias_on_both_routes() {
    use crate::hyper_world::{Vault, World};
    use fsl_analyze::model_check::{check_single_existential, SingleExistentialRequest};
    use fsl_eval::hyper::CheckedHyperLetters;
    use fsl_eval::model_subject::ModelSubject;
    use fsl_replay::{ExistentialOutcome, ModelCheckLimits, ResultLabel};

    let world = World::with_second_vaults(
        Vault::Secure,
        &[("first", (1, 0))],
        &[("second", (1, 0))],
        "hyper Possible using inf over behaviours () exists trace b of V { eventually holds(true) }",
    );
    let subject = world.subject();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    with_package(&world.package, &world.documents, |package| {
        let owned = PackageModelInput::of_bounded(
            package,
            &world.documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("two selected models admit");
        let occurrence = occurrence(package, "Possible");
        let package_clause = owned
            .hyper_clause(&occurrence, 100_000, fixture_bounds(), fixture_storage())
            .expect("admitted HP-5 clause");
        let mut witnessed = Vec::new();
        for (clause, input) in [
            (
                &*world.extra.clause,
                ModelCheckInput::source(&world.package),
            ),
            (&package_clause, owned.input()),
        ] {
            let mut simulation = subject.simulation.clone();
            simulation.input = input;
            let alias = clause.identity().aliases().first().expect("the HP-5 alias");
            assert_eq!(alias.as_str(), "V");
            let system =
                ModelSystem::for_hyper_alias(simulation.clone(), clause, alias.as_str(), &mut exec)
                    .expect("the authored alias resolves");
            assert_eq!(system.model(), Some("test/vault"));
            let letters = CheckedHyperLetters::for_evaluator(
                simulation.input.evaluator,
                clause,
                vec![&system],
                &exec,
            )
            .expect("letters from the selected model");
            let limits = ModelCheckLimits {
                witness_samples: 0,
                ..ModelCheckLimits::default()
            };
            let mut output = output_admission();
            let mut run = check_single_existential(
                SingleExistentialRequest {
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    clause,
                    evaluator_clause: clause,
                    subject: ModelSubject {
                        simulation: simulation.clone(),
                        proof_bounds: Vec::new(),
                    },
                    letters: &letters,
                    limits,
                    max_depth: None,
                    seed: Some(0),
                },
                &mut exec,
            )
            .expect("the real HP-5 engine admits both routes");
            assert_eq!(run.instances.len(), 1);
            let instance = run.instances.remove(0);
            let ExistentialOutcome::Witnessed { lassos } = &instance.outcome else {
                panic!("true has a complete witness: {:?}", instance.outcome);
            };
            assert_eq!(lassos.len(), 1);
            let check = fsl_replay::ProductClosureRequest {
                subject: fsl_replay::CheckedProductSubject {
                    subjects: vec![fsl_replay::checked_subject(&simulation, Vec::new())
                        .expect("original checked subject")],
                    claim: clause.occurrence().expect("original occurrence").clone(),
                    position_limit: 100_000,
                },
            };
            let method = fsl_replay::StateGraphMethod {
                limits,
                max_depth: None,
                seed: 0,
                state_constraint: false,
            };
            let settled =
                fsl_replay::settle_existential(&check, instance, &method, &mut output, &mut exec)
                    .expect("the checker derives its own selected model and accepts the witness");
            assert_eq!(settled.record.label(), ResultLabel::Proved);
            let source = settled
                .into_source()
                .expect("the proved witness retains its source");
            let ExistentialOutcome::Witnessed { lassos } = source.outcome else {
                panic!("the proof retains its witnessed outcome");
            };
            witnessed.push(lassos);
        }
        assert_eq!(witnessed[0], witnessed[1]);
    });
}

#[trace("FR-106-AC-3", "FR-173-AC-6")]
#[test]
fn direct_hyper_engine_keeps_known_siblings_but_refuses_foreign_populations() {
    use crate::hyper_world::{Vault, World};
    use fsl_analyze::model_check::{check_hyper, HyperCheckRequest, ModelCheckRefusal};
    use fsl_eval::hyper::{CheckedHyperLetters, CheckedStepMatch};
    use fsl_eval::model_subject::ModelSubject;
    use fsl_replay::{HyperOutcome, ModelCheckLimits};
    use fsl_semantics::model::observation::AdmissionFailure;

    let world = World::with_second_vaults(
        Vault::Secure, &[("first", (1, 0))], &[("second", (1, 0))],
        "hyper Equal using inf over behaviours (v: V::Vault, w: N::Vault) forall trace a of V forall trace b of N { always holds(v.h @ a = w.h @ b) }",
    );
    let subject = world.subject();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    with_package(&world.package, &world.documents, |package| {
        let owned = PackageModelInput::of_bounded(
            package,
            &world.documents.packages,
            ModelNormalizationLimits::default(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("both models admit");
        let package_clause = owned
            .hyper_clause(
                &occurrence(package, "Equal"),
                100_000,
                fixture_bounds(),
                fixture_storage(),
            )
            .expect("admitted universal clause");
        for (clause, input) in [
            (
                &*world.extra.clause,
                ModelCheckInput::source(&world.package),
            ),
            (&package_clause, owned.input()),
        ] {
            let mut simulation = subject.simulation.clone();
            simulation.input = input;
            let systems = clause
                .quantifiers()
                .iter()
                .map(|quantifier| {
                    ModelSystem::for_hyper_alias(
                        simulation.clone(),
                        clause,
                        quantifier.model_alias(),
                        &mut exec,
                    )
                    .expect("original sibling populations admit")
                })
                .collect::<Vec<_>>();
            let letters = CheckedHyperLetters::for_evaluator(
                simulation.input.evaluator,
                clause,
                systems.iter().collect(),
                &exec,
            )
            .expect("original admitted letters");
            let matcher = CheckedStepMatch::for_evaluator(simulation.input.evaluator, clause);
            for foreign in [
                None,
                Some("ix://outside/vaults"),
                Some("ix://test/vault/not-declared"),
            ] {
                let mut snapshots = world.documents.snapshots.clone();
                if let Some(foreign) = foreign {
                    let bytes = snapshots
                        .get_mut(&simulation.initial[0])
                        .expect("the original initial snapshot");
                    let mut document: serde_json::Value =
                        serde_json::from_slice(bytes).expect("snapshot JSON");
                    let mut population = document["populations"][0].clone();
                    population["population"] = json!(foreign);
                    document["populations"]
                        .as_array_mut()
                        .expect("populations")
                        .push(population);
                    *bytes = serde_json::to_vec(&document).expect("snapshot bytes");
                }
                let mut original = simulation.clone();
                original.snapshots = &snapshots;
                let result = check_hyper(
                    HyperCheckRequest {
                        clause,
                        evaluator_clause: clause,
                        subjects: clause
                            .identity()
                            .aliases()
                            .iter()
                            .map(|_| ModelSubject {
                                simulation: original.clone(),
                                proof_bounds: Vec::new(),
                            })
                            .collect(),
                        letters: &letters,
                        matcher: &matcher,
                        limits: ModelCheckLimits::default(),
                        fingerprint: None,
                        spill_memory_ceiling_bytes: None,
                        max_depth: None,
                        reductions: Default::default(),
                        retained: None,
                    },
                    &mut exec,
                );
                if let Some(foreign) = foreign {
                    let Err(ModelCheckRefusal::Admission(failure)) = result else {
                        panic!("direct entry must reject foreign population {foreign}: {result:?}");
                    };
                    let AdmissionFailure::Refused(record) = *failure else {
                        panic!("foreign population has a typed refusal: {failure:?}");
                    };
                    assert_eq!(record.catalog.cause(), "wrong-role-mapping");
                } else {
                    assert!(
                        matches!(result, Ok(HyperOutcome::Holds { .. })),
                        "known siblings remain valid: {result:?}"
                    );
                }
            }
        }
    });
}

mod imported;
use filament_semantic_value::location::OperationClauseKind::{Ensures, Requires};
use imported::Expected::{Advances, Blocked, EmptyResult};

#[trace("FR-940-AC-85")]
#[test]
fn imported_requires_are_not_silently_dropped_by_the_package_route() {
    imported::check(&["false"], &[], Blocked(Requires, 0));
    imported::check(&["true", "false"], &[], Blocked(Requires, 1));
}

#[trace("FR-940-AC-85")]
#[test]
fn imported_ensures_are_not_silently_dropped_by_the_package_route() {
    imported::check(&[], &["false"], Blocked(Ensures, 0));
    imported::check(&[], &["true", "false"], Blocked(Ensures, 1));
}

#[trace("FR-940-AC-85")]
#[test]
fn imported_first_false_member_wins_in_authored_order() {
    // Conditionpre2 and Conditionpost2 precede their lexically earlier siblings.
    imported::check(&["self.value > 0", "false"], &[], Blocked(Requires, 0));
    imported::check(&[], &["self.value = 0", "false"], Blocked(Ensures, 0));
}

#[trace("FR-940-AC-85")]
#[test]
fn imported_conditions_read_the_actual_pre_and_post_values() {
    imported::check(
        &["self.value = 0"],
        &["self.value > pre(self.value)"],
        Advances,
    );
}

#[trace("FR-940-AC-85")]
#[test]
fn imported_ensures_has_no_false_member_for_an_empty_result_domain() {
    imported::check(&[], &["false"], EmptyResult);
}
