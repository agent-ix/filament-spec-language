// SPDX-License-Identifier: AGPL-3.0-or-later
//! Actual MDP reward subjects, infinity coverage and cumulative caller controls.
use super::long_run_certificate::produce;
use crate::long_run_support::limits;
use crate::prob_world::{self, Model, Operation, World};
use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_replay::{
    read_probability_proof_document, ExactProbabilityCertificateCheck, ProbabilityDocumentError,
    ProofBasis, TerminalValue,
};
use fsl_replay_base::test_support::{fixture_bounds, prelude::*};
use ix_trace_rs::trace;
pub(crate) fn model(initial: i64, target: &str, bound: &str, trap: bool) -> Model {
    let package = "test/mdp-reward";
    let bpost = if trap {
        "self.phase = 2"
    } else {
        "self.phase - (if done then 1 else 0) = 0"
    };
    Model {
        package, object:"Item", population:"items", key:"x",
        integers:vec![("Phase",0,2)], fields:vec![("phase",format!("ix://{package}/Phase"))],
        operations:vec![Operation{name:"a",parameters:vec![("done",prob_world::BOOLEAN.into())],modifies:vec!["phase"],deletes:false},Operation{name:"b",parameters:vec![("done",prob_world::BOOLEAN.into())],modifies:vec!["phase"],deletes:false},Operation{name:"after",parameters:vec![],modifies:vec!["phase"],deletes:false}],
        body:format!("pre A using v on M::Item::a {{ self.phase = 0 }}\npost AD using v on M::Item::a {{ self.phase = 1 }}\npre B using v on M::Item::b {{ self.phase = 0 }}\npost BD using v on M::Item::b {{ {bpost} }}\npre C using v on M::Item::after {{ self.phase > 0 }}\npost CD using v on M::Item::after {{ self.phase - pre(self.phase) = 0 }}\nrandom Item::a(done) ~ {{ true: 1, false: 1 }};\nrandom Item::b(done) ~ {{ true: 1, false: 1 }};\nreward cost on Item::a = 1;\nreward cost on Item::b = 2;\nreward cost on Item::after = 100;\nprobabilistic Cost using inf on M over (x: M::Item) under every scheduler on origin {{ expected accumulate cost until holds({target}) {bound} }}\n"),
        initial:serde_json::json!({"phase":{"integer":initial.to_string()}}),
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
#[trace("TC-1405", "FR-201-AC-44", "FR-201-AC-45", "FSpec-FR-412-AC-45")]
#[test]
fn native_mixed_infinity_exact_minimum_is_certified() {
    let world = World::new(&model(0, "x.phase = 1", ">= 1", true));
    let records = {
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &Engines::fsl().unwrap(),
            vec![exact_probabilistic_item(
                fsl_foundation::RequestIndex::new(0),
                world.request("Cost", fsl_replay::ModelCheckLimits::default()),
                output_limits.value,
            )],
            &Cancel::new(),
            &TestRoot::new().exec(),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the declared analysis output allowance admits this request")
    };
    let terminal = records[0].terminal().expect("the finite minimum is proved");
    let TerminalValue::Proved {
        basis: ProofBasis::ExactValue { value, .. },
        ..
    } = terminal.value()
    else {
        panic!("expected an exact proof: {records:#?}");
    };
    assert_eq!(value.value(), &fixture_rational(1, 1));
    let bytes = terminal
        .exact_certificate_document()
        .expect("the proof retains its independently checked document");
    let document = read_probability_proof_document(
        bytes,
        fsl_replay::ProbabilityDocumentLimits::for_exact(&fsl_replay::ExactProbLimits::default()),
        fixture_bounds().cancel(),
    )
    .expect("the proof document is readable");
    assert_eq!(document.positive_infinity_values().len(), 1);
    assert!(!document
        .document()
        .values
        .iter()
        .any(|row| { document.positive_infinity_values().contains(&row.state) }));
}
#[trace("TC-1405", "FR-201-AC-45", "FR-201-AC-46")]
#[test]
fn initial_target_stops_query_and_real_reward_phases_preserve_cancellation() {
    let world = World::new(&model(0, "x.phase = 1", "<= 4", false));
    let bytes = produce(&world, "Cost");
    let root = TestRoot::new();
    let cancel = root.bounds().cancel();
    let document = read_probability_proof_document(&bytes, limits(), cancel).unwrap();
    assert!(document.is_cyclic_mdp_reward());
    let subject = world.checker();
    let item = claim_identity(world.claim("Cost")).unwrap();
    let claims = world.package.checked().probabilistic_model().claims();
    assert!(matches!(
        subject.check_document(claims, &item, &bytes, limits(), cancel),
        Ok(ExactProbabilityCertificateCheck::Accepted(_))
    ));
    use fsl_replay::{PhaseProbe, RewardProbabilityPhase as P};
    for phase in [
        P::Original,
        P::Stopped,
        P::Key,
        P::Predicate,
        P::Draw,
        P::Reward,
        P::Unit,
        P::Arithmetic,
        P::Progress,
    ] {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let fixture = FixtureContext::new().with_cancel(cancel);
            let mut probe = PhaseProbe::stopping_at(phase, cause);
            let stopped = subject.check_cyclic_reward_observing(
                claims,
                &item,
                &bytes,
                limits(),
                fixture.bounds().cancel(),
                &mut probe,
            );
            assert!(probe.has_reached(phase), "{phase:?}");
            assert_cancelled(stopped, cause);
        }
    }
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    assert_cancelled(
        subject.check_document(claims, &item, &bytes, limits(), fixture.bounds().cancel()),
        CancelCause::Requested,
    );
    for which in 0..5 {
        let mut bound = limits();
        let result = match which {
            0 => {
                bound.storage_bytes = 1;
                subject.check_document(claims, &item, &bytes, bound, root.bounds().cancel())
            }
            1 => {
                bound.bytes = 1;
                subject.check_document(claims, &item, &bytes, bound, root.bounds().cancel())
            }
            2 => {
                bound.states = 1;
                subject.check_document(claims, &item, &bytes, bound, root.bounds().cancel())
            }
            3 => {
                bound.edges = 1;
                subject.check_document(claims, &item, &bytes, bound, root.bounds().cancel())
            }
            _ => {
                bound.scalar_bits = 1;
                subject.check_document(claims, &item, &bytes, bound, root.bounds().cancel())
            }
        };
        if which == 0 {
            assert!(
                matches!(
                    &result,
                    Err(ProbabilityDocumentError::Stopped(record))
                        if record.cause == fsl_foundation::stop_record::StopCause::StorageLimit
                            && record.setting == Some("certificate_check.max_working_bytes")
                            && record.bound == Some(1)
                            && record.needed.is_some_and(|needed|
                                needed.unit == fsl_foundation::stop_record::StopUnit::Bytes
                                    && matches!(
                                        needed.amount,
                                        filament_exact::Needed::Exact(n)
                                            | filament_exact::Needed::AtLeast(n) if n > 1
                                    ))
                ),
                "quota {which}: {result:?}"
            );
        } else if which == 1 || which == 2 || which == 3 || which == 4 {
            // FR-255-AC-1 requires common records for input, search, and value limits.
            let (cause, setting, unit) = match which {
                1 => (
                    fsl_foundation::stop_record::StopCause::InputLimit,
                    "certificate_check.max_certificate_bytes",
                    fsl_foundation::stop_record::StopUnit::Bytes,
                ),
                2 => (
                    fsl_foundation::stop_record::StopCause::SearchLimit,
                    "exact_prob.max_states",
                    fsl_foundation::stop_record::StopUnit::Count,
                ),
                3 => (
                    fsl_foundation::stop_record::StopCause::SearchLimit,
                    "exact_prob.max_transitions",
                    fsl_foundation::stop_record::StopUnit::Count,
                ),
                _ => (
                    fsl_foundation::stop_record::StopCause::ValueLimit,
                    "exact_prob.max_rational_bits",
                    fsl_foundation::stop_record::StopUnit::Bits,
                ),
            };
            assert!(
                matches!(
                    &result,
                    Err(ProbabilityDocumentError::Stopped(record))
                        if record.cause == cause
                            && record.setting == Some(setting)
                            && record.bound == Some(1)
                            && record.needed.is_some_and(|needed|
                                needed.unit == unit
                                    && matches!(
                                        needed.amount,
                                        filament_exact::Needed::Exact(n)
                                            | filament_exact::Needed::AtLeast(n) if n > 1
                                    ))
                ),
                "quota {which}: {result:?}"
            );
        } else {
            unreachable!("all five quotas have typed stop expectations")
        }
    }
    let initial = World::new(&model(1, "x.phase = 1", "<= 0", false));
    let bytes = produce(&initial, "Cost");
    let document =
        read_probability_proof_document(&bytes, limits(), root.bounds().cancel()).unwrap();
    assert_eq!(document.document().values.len(), 1);
    assert_eq!(document.document().values[0].value, fixture_rational(0, 1));
    assert_eq!(document.document().ranking[0].1, 0);
}
