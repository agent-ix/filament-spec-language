// SPDX-License-Identifier: AGPL-3.0-or-later
//! Terminal records that carry a scalar claim's agreement.

use super::{scalar_agreement, ScalarAgreementView, ScalarClaim, ScalarOutcome};
use filament_contract_model::Std001Code;
use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::Code;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use fsl_foundation::RequestIndex;
use fsl_replay_base::bounds::DEFAULT_INPUT_BYTES;
use fsl_replay_base::model_check::bound::verdict::Decision;
use fsl_replay_base::proof_result::scalar_agreement::ScalarAgreement;
use fsl_replay_base::proof_result::tests::{source, verdict_of};
use fsl_replay_base::proof_result::*;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use fsl_replay_base::result::{DisagreementCause, ReplayResultVerdict};
use fsl_replay_base::witness::{CanonicalAssignment, WitnessValue};
use ix_trace_rs::trace;
use std::collections::BTreeSet;

fn function_claim(assignments: Vec<CanonicalAssignment>) -> ScalarClaim {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    ScalarClaim::Function(Box::new(crate::scalar::ValueIdentity {
        obligation: fsl_package_base::ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_node(1),
            None,
            0,
        ),
        package: crate::request_fixture::raw_package_descriptor("fixture", &[]),
        function: Some(
            fsl_foundation::QualifiedName::unqualified("f", &bounds, exec.storage().budget())
                .unwrap(),
        ),
        source: fsl_replay_base::result::ReplaySource::Input(assignments).into(),
        limits: filament_exact::ValueLimits {
            integer_bits: 1,
            decimal_digits: 1,
            scale_expansion: 1,
            text_input_bytes: 1,
            text_scalars: 1,
            normalized_scalars: 1,
            unit_edges: 1,
            value_occurrences: 1,
        },
        occurrence_key: None,
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        generated: ScalarOutcome::OutOfRange,
    }))
}

fn agreement() -> ScalarAgreement {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    scalar_agreement(
        function_claim(Vec::new()),
        ScalarOutcome::OutOfRange,
        &fsl_foundation::identity_text::WireLimits::new(&bounds, exec.storage().budget()),
    )
    .expect("the agreement read stays within bounds")
    .expect("the generated and exact outcomes agree")
}

#[trace("FR-357-AC-10")]
#[test]
fn a_different_exact_outcome_cannot_supply_an_agreement() {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    assert!(scalar_agreement(
        function_claim(Vec::new()),
        ScalarOutcome::OtherRefusal,
        &fsl_foundation::identity_text::WireLimits::new(&bounds, exec.storage().budget()),
    )
    .expect("the comparison read stays within bounds")
    .unwrap_err()
    .same_as(
        &ScalarOutcome::OtherRefusal,
        &fsl_foundation::identity_text::WireLimits::new(&bounds, exec.storage().budget()),
    )
    .expect("the outcome comparison stays within bounds"));
}

/// FR-357-AC-10: the retained claim and outcome are measured and printed.
#[trace("TC-904", "FR-357-AC-10")]
#[test]
fn tc_904_an_agreement_names_its_claim_and_outcome() {
    let original = agreement();
    assert!(matches!(original.claim(), Some(ScalarClaim::Function(_))));
    assert!(matches!(
        original.outcome(),
        Some(ScalarOutcome::OutOfRange)
    ));
    assert!(original.measured_bytes() > 0);
    let printed = format!("{original:?}");
    assert!(
        printed.starts_with("ScalarAgreement { claim: Function("),
        "{printed}"
    );
    assert!(printed.ends_with("outcome: OutOfRange }"), "{printed}");
}

fn parity_cause() -> DisagreementCause {
    DisagreementCause::Verdicts {
        proved: ReplayResultVerdict::from_category(Category::Violation),
        replayed: ReplayResultVerdict::from_category(Category::Success),
    }
}

/// FR-069-AC-1 (TC-177): every FR-331 wire value maps to its exact
/// O-16 category, `proved`/`tested` stay distinct within `success`, and
/// a vacuous `Proved` (zero SUCCESS checks) and a value-validity
/// `Inconclusive` with `KaniVacuousProof` both map to `inconclusive` but
/// keep distinct terminal values. An `Inconclusive` value maps to
/// `inconclusive` with its own typed cause, and each record is keyed by
/// its `request_index`.
#[trace("TC-177", "FR-069-AC-1")]
#[test]
fn tc_177_every_fr331_value_maps_to_its_exact_category() {
    // Keep this sample map complete against the live FR-331 schema. A
    // newly admitted wire value must get a representative value and an
    // expected O-16 category here before this test can pass.
    let schema: serde_json::Value = serde_json::from_slice(
        filament_specification::published_file("proposals/backend-provider-v1/schema.json")
            .expect("pinned FSpec publishes FR-331 schema"),
    )
    .expect("FR-331 schema is JSON");
    let schema_values: BTreeSet<&str> = schema["$defs"]["ResultValue"]["enum"]
        .as_array()
        .expect("FR-331 ResultValue is an enum")
        .iter()
        .map(|value| {
            value
                .as_str()
                .expect("FR-331 ResultValue entry is a string")
        })
        .collect();
    let measured = |decision| TerminalValue::Measured(Box::new(verdict_of(decision)));
    let cases = [
        (
            "proved",
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 1 },
                certification: Certification::Certified,
            },
            Category::Success,
            None,
        ),
        (
            "proved",
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 0 },
                certification: Certification::Certified,
            },
            Category::Inconclusive,
            Some("kani-vacuous-proof"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::KaniVacuousProof),
            Category::Inconclusive,
            Some("kani-vacuous-proof"),
        ),
        ("tested", TerminalValue::Tested, Category::Success, None),
        ("refuted", TerminalValue::Refuted, Category::Violation, None),
        (
            "declined",
            TerminalValue::Declined {
                cause: ProofRefusalCause::Refused,
                code: DeclineCode::Fsl(Code::MissingDeclaration),
            },
            Category::Refusal,
            None,
        ),
        (
            "declined",
            TerminalValue::Declined {
                cause: ProofRefusalCause::Refused,
                code: DeclineCode::Std001(Std001Code::KANI_BOUND_INVALID),
            },
            Category::Refusal,
            None,
        ),
        (
            "unsupported",
            TerminalValue::Unsupported(UnavailabilityCause::SolverAbsent),
            Category::Unsupported,
            None,
        ),
        (
            "incomplete",
            TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(StopRecord {
                    cause: StopCause::Deadline,
                    setting: Some("deadline"),
                    bound: None,
                    needed: None,
                    location: None,
                    call_stack: Vec::new(),
                    position: None,
                    steps: None,
                }),
            }),
            Category::Incomplete,
            None,
        ),
        (
            "incomplete",
            TerminalValue::Incomplete(IncompleteCause::Stopped {
                stop: Box::new(StopRecord {
                    cause: StopCause::Cancelled,
                    setting: None,
                    bound: None,
                    needed: None,
                    location: None,
                    call_stack: Vec::new(),
                    position: None,
                    steps: None,
                }),
            }),
            Category::Incomplete,
            None,
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ReplayParity(parity_cause())),
            Category::Inconclusive,
            Some("replay-parity"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
            Category::Inconclusive,
            Some("replay-refused"),
        ),
        (
            "inconclusive",
            TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement())),
            Category::Inconclusive,
            Some("scalar-agrees"),
        ),
        (
            "measured",
            measured(Decision::Accepted),
            Category::Success,
            None,
        ),
        (
            "measured",
            measured(Decision::Rejected),
            Category::Violation,
            None,
        ),
        (
            "measured",
            measured(Decision::Undecided(
                crate::statistical::UndecidedCause::IndifferenceRegion,
            )),
            Category::Inconclusive,
            None,
        ),
        (
            "failed",
            TerminalValue::Failed,
            Category::InternalFailure,
            None,
        ),
    ];
    let covered_values: BTreeSet<&str> = cases.iter().map(|(wire, ..)| *wire).collect();
    assert_eq!(
        covered_values, schema_values,
        "TC-177 samples every current FR-331 result value exactly at the wire-value level"
    );
    let expected: Vec<_> = cases
        .iter()
        .map(|(wire, _, category, cause)| (*wire, *category, *cause))
        .collect();
    let items: Vec<TerminalRecord> = cases
        .into_iter()
        .enumerate()
        .map(|(i, (_, value, _, _))| TerminalRecord::from_value(RequestIndex::new(i), value))
        .collect();
    let input = source(items);
    let envelopes =
        read_backend_provider_envelope(&input, fsl_replay_base::bounds::ReplayLimits::default())
            .unwrap();
    for (i, (envelope, (_, expected_category, expected_cause))) in
        envelopes.iter().zip(expected.iter()).enumerate()
    {
        assert_eq!(
            envelope.category(),
            *expected_category,
            "item {i} should map to {expected_category:?}"
        );
        assert!(std::ptr::eq(envelope.record(), &input.items[i]));
        assert_eq!(envelope.record().request_index(), RequestIndex::new(i));
        assert_eq!(
            envelope.inconclusive_cause().map(|cause| cause.as_str()),
            *expected_cause,
            "item {i}"
        );
        if let Some(ReportedInconclusiveCause::Cause(cause)) = envelope.inconclusive_cause() {
            let TerminalValue::Inconclusive(original) = input.items[i].value() else {
                panic!("a reported native cause belongs to the original inconclusive value");
            };
            assert!(std::ptr::eq(*cause, original));
        }
    }
    // `tested` never gets rewritten to `proved`, despite sharing a
    // category with it. Find both samples from the schema-driven cases
    // instead of depending on their position in the array.
    let proved = expected
        .iter()
        .position(|(wire, category, _)| *wire == "proved" && *category == Category::Success)
        .expect("ordinary proved case");
    let tested = expected
        .iter()
        .position(|(wire, ..)| *wire == "tested")
        .expect("tested case");
    assert_eq!(envelopes[proved].category(), Category::Success);
    assert_eq!(envelopes[tested].category(), Category::Success);
    assert!(matches!(
        envelopes[tested].record().value(),
        TerminalValue::Tested
    ));
    assert!(matches!(
        envelopes[proved].record().value(),
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 1 },
            ..
        }
    ));
    // An ordinary and a vacuous `Proved` record take different
    // categories, showing the reader inspects the SUCCESS-check count
    // and not merely the outer `Proved` tag.
    assert_ne!(envelopes[0].category(), envelopes[1].category());
}

/// FR-069-AC-4 (TC-178), FR-357-AC-10: a scalar-agreement cause is
/// measured by its bindings, so an oversized one refuses.
#[trace("TC-178", "FR-069-AC-4", "FR-357-AC-10")]
#[test]
fn tc_178_refuses_an_oversized_scalar_agreement_cause() {
    let bounds = fsl_replay_spine::route::test_bounds();
    let exec = fsl_replay_spine::route::route_exec(&bounds);
    let oversized = scalar_agreement(
        function_claim(
            std::iter::repeat_with(|| CanonicalAssignment {
                parameter: fsl_replay_base::test_support::fixture_node(0),
                value: WitnessValue::Integer(0),
            })
            .take(DEFAULT_INPUT_BYTES / 40 + 1)
            .collect(),
        ),
        ScalarOutcome::OutOfRange,
        &fsl_foundation::identity_text::WireLimits::new(&bounds, exec.storage().budget()),
    )
    .expect("the agreement read stays within bounds")
    .expect("the generated and exact outcomes agree");
    let source = source(vec![TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(oversized)),
    )]);
    assert!(matches!(
        read_backend_provider_envelope(&source, fsl_replay_base::bounds::ReplayLimits::default()),
        Err(ProofResultRefusal::BoundExceeded(_))
    ));
}

/// FR-069-AC-3 (TC-179), native retention: returning the original provider
/// source preserves its backend identity and complete per-item dispositions
/// across repeated reads. `to_source` borrows that source; this control does
/// not exercise byte serialization or establish a wire round trip.
#[trace("TC-179", "FR-069-AC-3")]
#[test]
fn tc_179_source_transport_preserves_backend_and_dispositions() {
    let items = vec![
        TerminalRecord::from_value(
            RequestIndex::new(0),
            TerminalValue::Proved {
                basis: ProofBasis::Checks { success_checks: 3 },
                certification: Certification::Certified,
            },
        ),
        TerminalRecord::from_value(RequestIndex::new(1), TerminalValue::Refuted),
        TerminalRecord::from_value(
            RequestIndex::new(2),
            TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency)),
        ),
        TerminalRecord::from_value(
            RequestIndex::new(3),
            TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(agreement())),
        ),
    ];
    let original = source(items);
    let first =
        read_backend_provider_envelope(&original, fsl_replay_base::bounds::ReplayLimits::default())
            .unwrap();
    let retained = ProofResultEnvelope::to_source(&first).unwrap();
    assert!(std::ptr::eq(retained, &original));
    let second =
        read_backend_provider_envelope(retained, fsl_replay_base::bounds::ReplayLimits::default())
            .unwrap();
    assert_eq!(first.len(), second.len());
    for (left, right) in first.iter().zip(&second) {
        assert!(std::ptr::eq(left.record(), right.record()));
        assert_eq!(left.category(), right.category());
        assert_eq!(left.backend(), right.backend());
    }
    assert!(matches!(
        first[0].record().value(),
        TerminalValue::Proved {
            basis: ProofBasis::Checks { success_checks: 3 },
            certification: Certification::Certified,
        }
    ));
    assert!(matches!(first[1].record().value(), TerminalValue::Refuted));
    assert!(matches!(
        first[2].record().value(),
        TerminalValue::Inconclusive(InconclusiveCause::ReplayRefused(Code::StaleDependency))
    ));
    assert!(matches!(
        first[3].record().value(),
        TerminalValue::Inconclusive(InconclusiveCause::ScalarAgrees(_))
    ));
    for envelope in &first {
        assert_eq!(envelope.backend().as_str(), "kani-backend-1");
    }
}
