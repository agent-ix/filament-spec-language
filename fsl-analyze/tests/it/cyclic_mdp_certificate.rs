// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual checked MDP subjects, caller controls and first-hit scope.
use crate::long_run_support::limits;
use crate::prob_world::{Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::CancelCause;
use filament_semantic_value::checking::CheckMode;
use fsl_analyze::analyze::claim_identity;
use fsl_engine_probabilistic::exact_probabilistic::ItemExec;
use fsl_eval::simulation::model::ModelSystem;
use fsl_replay::{
    read_probability_proof_document, CyclicMdpProbabilityPhase as P,
    ExactProbabilityCertificateCheck, PhaseProbe, ProbabilityDocumentError,
};
use fsl_replay_base::test_support::FixtureCheckedCopy;
use ix_trace_rs::trace;
fn produce(world: &World, name: &str) -> Vec<u8> {
    use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        let root = TestRoot::new();
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                world.request(name, fsl_replay::ModelCheckLimits::default()),
                crate::route::value_limits(),
            )],
            root.bounds().cancel(),
            &root.exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    records[0]
        .terminal()
        .and_then(|t| t.exact_certificate_document())
        .unwrap_or_else(|| panic!("expected proof: {records:#?}"))
        .to_vec()
}

fn model(op: &str, target: &str) -> Model {
    let package = "test/cyclic-mdp";
    let threshold = if op == ">=" {
        "rational(1,3)"
    } else {
        "rational(9,10)"
    };
    let post = "self.phase - outcome = 0";
    let has_zero_mod = target.contains("1 mod 0 = 0");
    let target = target.replace("1 mod 0 = 0", "zero_mod(0)");
    let zero_mod = if has_zero_mod {
        "function zero_mod using vc(n: Int[0, 0]): Boolean pure { 1 mod n = 0 }\n"
    } else {
        ""
    };
    Model {
        package, object:"Item", population:"items", key:"x",
        integers:vec![("Phase",0,3),("Outcome",0,2)],
        fields:vec![("phase",format!("ix://{package}/Phase"))],
        operations:vec![
            Operation {name:"a",parameters:vec![("outcome",format!("ix://{package}/Outcome"))],modifies:vec!["phase"],deletes:false},
            Operation {name:"b",parameters:vec![("outcome",format!("ix://{package}/Outcome"))],modifies:vec!["phase"],deletes:false},
            Operation {name:"after",parameters:vec![],modifies:vec!["phase"],deletes:false}],
        body:format!("pre A using v on M::Item::a {{ self.phase = 0 }}\npost AD using v on M::Item::a {{ {post} }}\npre B using v on M::Item::b {{ self.phase = 0 }}\npost BD using v on M::Item::b {{ {post} }}\npre After using v on M::Item::after {{ self.phase = 1 or self.phase = 3 }}\npost AfterD using v on M::Item::after {{ self.phase - (if pre(self.phase) = 1 then 3 else 1) = 0 }}\n{zero_mod}random Item::a(outcome) ~ {{ 0: 5, 1: 2, 2: 3 }};\nrandom Item::b(outcome) ~ {{ 0: 5, 1: 4, 2: 1 }};\nterminal Stop using v on M when {{ self.phase = 2 }};\nprobabilistic Likely using inf on M over (x: M::Item) under every scheduler on origin {{ probability {op} {threshold} [ eventually holds({target}) ] }}\n"),
        initial:serde_json::json!({"phase":{"integer":"0"}}),
    }
}

fn assert_cancelled<T: std::fmt::Debug>(
    result: Result<T, ProbabilityDocumentError>,
    expected: CancelCause,
) {
    let Err(ProbabilityDocumentError::Cancelled(actual)) = result else {
        panic!("expected cancellation {expected:?}, got {result:?}");
    };
    assert_eq!(actual, expected);
}
pub(super) fn world(op: &str, target: &str) -> World {
    World::new(&model(op, target))
}
fn kernel_world(op: &str, target: &str) -> World {
    World::new_with_mode(&model(op, target), CheckMode::Kernel)
}

fn certificate(
    document: &fsl_replay::ProbabilityProofDocument,
) -> fsl_replay::ExactProbabilityCertificate {
    fsl_replay::ExactProbabilityCertificate {
        values: document
            .document()
            .values
            .iter()
            .map(|entry| fsl_replay::ExactProbabilityValue {
                state: entry.state.clone(),
                value: entry.value.fixture_copy(),
            })
            .collect(),
    }
}

#[trace("TC-1404", "FR-201-AC-39", "FR-201-AC-42", "FR-198-AC-5")]
#[test]
fn first_hit_candidate_does_not_evaluate_query_after_target_and_original_model_still_admits() {
    for op in [">=", "<="] {
        let world = kernel_world(op, "if x.phase = 3 then (1 mod 0 = 0) else x.phase = 1");
        let bytes = produce(&world, "Likely");
        let document =
            read_probability_proof_document(&bytes, limits(), TestRoot::new().bounds().cancel())
                .unwrap();
        assert!(document.is_cyclic_mdp());
        assert_eq!(
            document.document().values.len(),
            3,
            "post-target state is absent"
        );
        let subject = world.checker();
        let item = claim_identity(world.claim("Likely")).unwrap();
        assert!(matches!(
            subject
                .check_document(
                    world.package.checked().probabilistic_model().claims(),
                    &item,
                    &bytes,
                    limits(),
                    TestRoot::new().bounds().cancel()
                )
                .unwrap(),
            ExactProbabilityCertificateCheck::Accepted(_)
        ));
    }
}
#[trace("TC-1404", "FR-201-AC-42")]
#[test]
fn caller_stops_are_observed_in_actual_mdp_passes_and_limits_do_not_accept() {
    let fixture = world(">=", "x.phase = 1");
    let bytes = produce(&fixture, "Likely");
    let subject = fixture.checker();
    let item = claim_identity(fixture.claim("Likely")).unwrap();
    let claims = fixture.package.checked().probabilistic_model().claims();
    for phase in [
        P::OriginalAdmission,
        P::StoppedGraph,
        P::Rows,
        P::ActionSums,
        P::Progress,
    ] {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let root = TestRoot::new();
            let mut probe = PhaseProbe::stopping_at(phase, cause);
            let result = subject.check_cyclic_mdp_observing(
                claims,
                &item,
                &bytes,
                limits(),
                root.bounds().cancel(),
                &mut probe,
            );
            assert!(probe.has_reached(phase), "{phase:?}");
            assert_cancelled(result, cause);
        }
    }
    for tiny in [0, 1, 128] {
        let mut bound = limits();
        bound.storage_bytes = tiny;
        assert!(
            matches!(
                subject.check_document(
                    claims,
                    &item,
                    &bytes,
                    bound,
                    TestRoot::new().bounds().cancel()
                ),
                Err(ProbabilityDocumentError::Stopped(record))
                    if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                        && record.setting == Some("certificate_check.max_working_bytes")
                        && record.bound == Some(tiny)
                        && record.needed.is_some_and(|needed|
                            needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
                                && matches!(
                                    needed.amount,
                                    filament_exact::Needed::Exact(n)
                                        | filament_exact::Needed::AtLeast(n) if n > tiny
                                ))
            ),
            "storage bound {tiny}"
        );
    }
    let empty = world("<=", "false");
    let empty_bytes = produce(&empty, "Likely");
    let empty_subject = empty.checker();
    let empty_item = claim_identity(empty.claim("Likely")).unwrap();
    let empty_doc =
        read_probability_proof_document(&empty_bytes, limits(), TestRoot::new().bounds().cancel())
            .unwrap();
    assert!(empty_doc.document().targets.is_empty());
    assert!(empty_doc
        .document()
        .ranking
        .iter()
        .all(|(_, rank)| *rank == 0));
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let root = TestRoot::new();
        let mut probe = PhaseProbe::stopping_at(P::ZeroSupport, cause);
        let result = empty_subject.check_cyclic_mdp_observing(
            empty.package.checked().probabilistic_model().claims(),
            &empty_item,
            &empty_bytes,
            limits(),
            root.bounds().cancel(),
            &mut probe,
        );
        assert!(probe.has_reached(P::ZeroSupport));
        assert_cancelled(result, cause);
    }
    let result = subject.check_cyclic_mdp_with_identity(
        claims,
        &item,
        &bytes,
        limits(),
        TestRoot::new().bounds().cancel(),
        filament_semantic_value::identity_limits::IdentityLimits { input_bytes: 0 },
    );
    let Err(ProbabilityDocumentError::KeyEncoding(
        fsl_foundation::diagnostic::EncodingRefusal::Limit(error),
    )) = result
    else {
        panic!("actual identity-owner refusal: {result:?}");
    };
    assert_eq!(error.setting(), fsl_foundation::Setting::IdentityInputBytes);
    assert_eq!(error.configured_bound(), 0);
    assert!(error.actual() > 0);
    let mut tight = limits();
    tight.scalar_bits = 1;
    let result = subject.check_document(
        claims,
        &item,
        &bytes,
        tight,
        TestRoot::new().bounds().cancel(),
    );
    assert!(
        matches!(&result,
            Err(ProbabilityDocumentError::Stopped(record))
                if record.cause == fsl_foundation::stop_record::StopCause::ValueLimit
                    && record.setting == Some("exact_prob.max_rational_bits")
        ),
        "the scalar bound stops the checker: {result:?}"
    );
}

#[trace("TC-1404", "FR-201-AC-42")]
#[test]
fn fallback_attempts_observe_the_caller_storage_bound() {
    let fixture = world(">=", "x.phase = 1");
    let bytes = produce(&fixture, "Likely");
    let document =
        read_probability_proof_document(&bytes, limits(), TestRoot::new().bounds().cancel())
            .unwrap();
    let certificate = certificate(&document);
    let system = ModelSystem::new(
        fixture.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let item = claim_identity(fixture.claim("Likely")).unwrap();
    for fallback in [false, true] {
        for storage_bytes in [0, limits().storage_bytes] {
            let mut bound = limits();
            bound.storage_bytes = storage_bytes;
            let root = TestRoot::new();
            let exec = ItemExec::new(root.exec(), bound.state_edge_visits);
            let result = if fallback {
                fsl_analyze::analyze::probability_proof_document(
                    &system,
                    fixture.claim("Likely"),
                    &item,
                    &certificate,
                    bound,
                    &exec,
                )
            } else {
                fsl_analyze::analyze::cyclic_mdp_proof_document(
                    &system,
                    fixture.claim("Likely"),
                    &item,
                    &certificate,
                    bound,
                    &exec,
                )
            };
            if storage_bytes == 0 {
                assert!(
                    matches!(
                        result,
                        Err(ProbabilityDocumentError::Limit {
                            limit: fsl_replay::ProbabilityDocumentLimit::StorageBytes,
                            bound: 0,
                            ..
                        })
                    ),
                    "the construction preserves the caller's byte bound: {result:?}"
                );
            } else {
                result.expect("the actual bounded proof document constructs");
            }
        }
    }
}

#[trace("TC-1404", "FR-201-AC-39", "FR-201-AC-42")]
#[test]
fn undefined_query_after_target_does_not_skip_original_markov_admission() {
    let target = "if x.phase = 3 then (1 mod 0 = 0) else x.phase = 1";
    let valid = kernel_world(">=", target);
    let bytes = produce(&valid, "Likely");
    let document =
        read_probability_proof_document(&bytes, limits(), TestRoot::new().bounds().cancel())
            .unwrap();
    let certificate = certificate(&document);
    let mut invalid = model(">=", target);
    invalid.body = invalid.body.replace(
        "self.phase - (if pre(self.phase) = 1 then 3 else 1) = 0",
        "self.phase = 1 or self.phase = 3",
    );
    let invalid = World::new_with_mode(&invalid, CheckMode::Kernel);
    let system = ModelSystem::new(
        invalid.subject().simulation,
        &mut crate::route::TestRoot::new().exec(),
    )
    .unwrap();
    let item = claim_identity(invalid.claim("Likely")).unwrap();
    let root = TestRoot::new();
    let exec = ItemExec::new(root.exec(), limits().state_edge_visits);
    assert!(
        fsl_analyze::analyze::cyclic_mdp_proof_document(
            &system,
            invalid.claim("Likely"),
            &item,
            &certificate,
            limits(),
            &exec,
        )
        .is_err(),
        "multiple post-state choices after P must still refuse"
    );
}

#[trace("TC-1404", "TC-636", "FR-201-AC-42", "FR-201-AC-24")]
#[test]
fn pre_target_undefined_retains_its_actual_cause_in_new_and_old_adapters() {
    let valid = world(">=", "x.phase = 1");
    let bytes = produce(&valid, "Likely");
    let document =
        read_probability_proof_document(&bytes, limits(), TestRoot::new().bounds().cancel())
            .unwrap();
    let certificate = certificate(&document);
    for dtmc in [false, true] {
        let mut specification = model(">=", "if x.phase = 0 then (1 mod 0 = 0) else x.phase = 1");
        if dtmc {
            specification.body = specification.body.replace(
                "pre B using v on M::Item::b { self.phase = 0 }",
                "pre B using v on M::Item::b { false }",
            );
        }
        let fixture = World::new_with_mode(&specification, CheckMode::Kernel);
        let system = ModelSystem::new(
            fixture.subject().simulation,
            &mut crate::route::TestRoot::new().exec(),
        )
        .unwrap();
        let item = claim_identity(fixture.claim("Likely")).unwrap();
        let root = TestRoot::new();
        let exec = ItemExec::new(root.exec(), limits().state_edge_visits);
        let result = fsl_analyze::analyze::probability_proof_document(
            &system,
            fixture.claim("Likely"),
            &item,
            &certificate,
            limits(),
            &exec,
        );
        assert!(
            matches!(result, Err(ProbabilityDocumentError::UndefinedPredicate(_))),
            "{result:?}"
        );
        let exec = ItemExec::new(root.exec(), limits().state_edge_visits);
        let result = fsl_analyze::analyze::admit_cyclic_eventual_subject(
            &system,
            fixture.claim("Likely"),
            limits(),
            root.bounds().cancel(),
            &exec,
        );
        assert!(
            matches!(result, Err(ProbabilityDocumentError::UndefinedPredicate(_))),
            "legacy: {result:?}"
        );
    }
}
