// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::NativeProtocolPrefixRefusal;
use fsl_foundation::budget::{
    DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream,
};
use ix_trace_rs::trace;

pub fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: u64::MAX,
        scalar_limits: filament_exact::ScalarLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
            work_units: u64::MAX,
            result_units: u64::MAX,
            projection_bytes: u64::MAX,
        },
        max_candidates: u64::MAX,
    }
}

pub fn with_stop<A>(stop: DiagnosticStop) -> TerminalStorage<A> {
    let grant = grant();
    let owner = grant.budget(&filament_exact::Cancel::new());
    let reservation = crate::DiagnosticStreamReservation::new(&owner).unwrap();
    let cause = DiagnosticCause::from_native(stop, None, &grant).unwrap();
    let stream = reservation.finish(DiagnosticWarningStream::Incomplete {
        warnings: vec![],
        cause,
        usage: owner.usage(),
    });
    TerminalStorage::<A>::from_value(
        RequestIndex::new(0),
        TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 1 },
            certification: Certification::Uncertified,
        },
    )
    .with_load_buffering_diagnostics(stream)
}

fn zero_grant_inline_stream() -> crate::RecordedDiagnosticStream {
    let mut grant = grant();
    grant.retained_bytes = 0;
    let owner = grant.budget(&filament_exact::Cancel::new());
    let cause = DiagnosticCause::from_native(
        DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(
            CancelCause::Deadline,
        )),
        None,
        &grant,
    )
    .expect("fixed cancellation has no source payload");
    crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
        warnings: Vec::new(),
        cause,
        usage: owner.usage(),
    })
    .expect("zero-grant fixed cause stays inline")
}

fn recording_reference_budget(storage: u64) -> fsl_eval::simulation::model::ReferenceBudget {
    use std::sync::{Arc, Mutex};

    (
        Arc::new(Mutex::new(filament_contract_model::NativeJoinBudget::new(
            u64::MAX,
            storage,
        ))),
        filament_semantic_value::identity_limits::IdentityLimits::default(),
    )
}

#[trace("FR-621-AC-36", "FR-895-AC-58")]
#[test]
fn zero_grant_inline_recording_observation_refuses_without_diagnostic_reservation() {
    let cancel = filament_exact::Cancel::new();
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "recording_result_observation",
    };
    let original = recording_reference_budget(u64::MAX);
    let prepared = RecordingObservationStorage::prepare(&original, &cancel, None, locus)
        .expect("the original read owner funds terminal observation metadata");
    let mut terminal = TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        },
    )
    .with_load_buffering_diagnostics(zero_grant_inline_stream());
    let original_stream = terminal
        .load_buffering_diagnostics()
        .expect("the zero-grant diagnostic is retained inline")
        .native() as *const _;

    assert!(matches!(
        terminal.clone_recording_observation(prepared),
        Err(NativeProtocolPrefixRefusal::Fault(_))
    ));
    let retained_stream = terminal
        .load_buffering_diagnostics()
        .expect("a refused observation leaves the original diagnostic")
        .native() as *const _;
    assert!(std::ptr::eq(original_stream, retained_stream));
}

#[trace("FR-621-AC-36", "FR-621-AC-42", "FR-895-AC-58")]
#[test]
fn diagnostic_budget_reservation_funds_one_shared_recording_observation() {
    let cancel = filament_exact::Cancel::new();
    let locus = filament_contract_model::NativeJoinLocus {
        source: filament_contract_model::NativeJoinLocusSource::Package,
        form: "recording_result_observation",
    };
    let reference_budget = recording_reference_budget(u64::MAX);
    let prepared = RecordingObservationStorage::prepare(&reference_budget, &cancel, None, locus)
        .expect("the original read owner funds terminal observation metadata");

    let grant = grant();
    let diagnostics = grant.budget(&cancel);
    let reservation =
        crate::DiagnosticStreamReservation::new_for_recording_observation(&diagnostics)
            .expect("the diagnostic owner funds the shared envelope and observation handle");
    let stream = reservation.finish(DiagnosticWarningStream::Complete {
        warnings: Vec::new(),
        usage: diagnostics.usage(),
    });
    let mut terminal = TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Proved {
            basis: ProofBasis::Exhaustive,
            certification: Certification::Certified,
        },
    )
    .with_load_buffering_diagnostics(stream);
    let original_stream = terminal
        .load_buffering_diagnostics()
        .expect("the marked diagnostic remains in the original terminal")
        .native() as *const _;

    let observation = terminal
        .clone_recording_observation(prepared)
        .expect("the pre-funded observation shares the original diagnostic");
    let observed_stream = observation
        .load_buffering_diagnostics()
        .expect("the observation retains the diagnostic")
        .native() as *const _;
    assert!(std::ptr::eq(original_stream, observed_stream));
    let second_prepared =
        RecordingObservationStorage::prepare(&reference_budget, &cancel, None, locus)
            .expect("the original read owner can prepare a second metadata holder");
    assert!(matches!(
        terminal.clone_recording_observation(second_prepared),
        Err(NativeProtocolPrefixRefusal::Fault(_))
    ));
}

pub fn source<A>(record: TerminalStorage<A>) -> BackendProviderSource<A> {
    BackendProviderSource {
        backend_identity: "en-1".into(),
        items: vec![record],
    }
}

#[trace("FR-069-AC-4", "FSpec-FR-331-AC-80")]
#[test]
fn empty_incomplete_original_cause_payload_cannot_bypass_input_bound() {
    let make = |value: String| {
        source(with_stop::<std::convert::Infallible>(DiagnosticStop::Refused(Box::new(
            fsl_foundation::diagnostic::RefusalRecord::new(
                CatalogCode::new("invalid_runtime_input", "invalid-value"),
                std::collections::BTreeMap::from([("path", value)]),
                None,
            ),
        ))))
    };
    let baseline = make(String::new());
    let oversized = make("x".repeat(8192));
    let base = measured_encoded_bytes(&baseline, ReplayLimits::default()).unwrap();
    let actual = measured_encoded_bytes(&oversized, ReplayLimits::default()).unwrap();
    assert_eq!(
        actual,
        base + 8192,
        "the original payload is measured before record cloning"
    );
    let limits = ReplayLimits::default().with_input_bytes(u64::try_from(base).unwrap());
    assert_eq!(
        read_backend_provider_envelope(&oversized, limits).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: limits.input_bytes,
            actual
        })
    );
}

#[trace("FR-069-AC-4", "FSpec-FR-331-AC-80")]
#[test]
fn deep_original_kernel_keys_use_admitted_borrowed_measurement_at_exact_input_bound() {
    let mut key = NodeKey::new(
        "model",
        vec![filament_exact::PathSegment::Text("leaf".into())],
        0,
    )
    .unwrap();
    for _ in 0..512 {
        key = NodeKey::new("model", vec![filament_exact::PathSegment::Node(key)], 0).unwrap();
    }
    let input = source(with_stop::<std::convert::Infallible>(DiagnosticStop::KernelRefused(
        filament_exact::Refusal::ForeignReference {
            required: filament_exact::UniverseId::new(key.clone()),
            supplied: filament_exact::UniverseId::new(key),
        },
    )));
    let exact = measured_encoded_bytes(&input, ReplayLimits::default()).unwrap();
    let limits = ReplayLimits::default().with_input_bytes(u64::try_from(exact).unwrap());
    let grant = grant();
    let facts = [crate::DiagnosticItemContext {
        request_index: RequestIndex::new(0),
        applicable: true,
        disposition_settled: false,
    }];
    let context = crate::DiagnosticReadContext {
        grant: Some(&grant),
        items: &facts,
    };
    assert!(read_backend_provider_envelope_with_diagnostics(&input, limits, &context).is_ok());
    let too_small = limits.with_input_bytes(limits.input_bytes - 1);
    assert_eq!(
        read_backend_provider_envelope_with_diagnostics(&input, too_small, &context).unwrap_err(),
        ProofResultRefusal::BoundExceeded(BoundExceeded {
            bound: too_small.input_bytes,
            actual: exact
        })
    );
}

#[trace("FSpec-FR-331-AC-81", "FR-226-AC-13")]
#[test]
fn contextual_reader_uses_actual_settlement_order_and_never_sums_usage_snapshots() {
    let make = |index, work| {
        TerminalRecord::from_value(RequestIndex::new(index), TerminalValue::Tested)
            .with_load_buffering_diagnostics(
                crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Complete {
                    warnings: vec![],
                    usage: DiagnosticUsage {
                        work_units: work,
                        retained_bytes: 0,
                    },
                })
                .unwrap(),
            )
    };
    let input = BackendProviderSource {
        backend_identity: "en-1".into(),
        items: vec![make(9, 7), make(2, 10)],
    };
    let mut grant = grant();
    grant.scalar_limits.work_units = 10;
    let facts = [
        crate::DiagnosticItemContext {
            request_index: RequestIndex::new(9),
            applicable: true,
            disposition_settled: false,
        },
        crate::DiagnosticItemContext {
            request_index: RequestIndex::new(2),
            applicable: true,
            disposition_settled: false,
        },
    ];
    let context = crate::DiagnosticReadContext {
        grant: Some(&grant),
        items: &facts,
    };
    assert_eq!(
        read_backend_provider_envelope(&input, ReplayLimits::default()).unwrap_err(),
        ProofResultRefusal::Diagnostics(crate::DiagnosticReadError::ContextRequired)
    );
    assert!(
        read_backend_provider_envelope_with_diagnostics(&input, ReplayLimits::default(), &context)
            .is_ok(),
        "7 then 10 is cumulative usage within grant10, not total17"
    );
    let reversed = [facts[1], facts[0]];
    assert_eq!(
        read_backend_provider_envelope_with_diagnostics(
            &input,
            ReplayLimits::default(),
            &crate::DiagnosticReadContext {
                grant: Some(&grant),
                items: &reversed
            }
        )
        .unwrap_err(),
        ProofResultRefusal::Diagnostics(crate::DiagnosticReadError::UsageDecreased(
            RequestIndex::new(9)
        ))
    );
}
