// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
#[cfg(test)]
use crate::NativeProtocolPrefixRefusal;
#[cfg(test)]
use fsl_foundation::budget::DiagnosticUsage;
use fsl_foundation::budget::{
    DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
};
use ix_trace_rs::{implements, trace};

#[trace("FR-226-AC-6", "FR-226-AC-16")]
#[test]
fn infallible_diagnostic_maps_move_nonclone_fields_after_the_original_denial() {
    use fsl_foundation::budget::BudgetStop;
    use std::cell::Cell;
    use std::rc::Rc;

    struct Authority;
    struct OriginalDiagnostic {
        stream: crate::RecordedDiagnosticStream,
        bytes: Box<[u8]>,
        drops: Rc<Cell<usize>>,
    }
    impl Drop for OriginalDiagnostic {
        fn drop(&mut self) {
            self.drops.set(self.drops.get() + 1);
        }
    }

    let cancel = filament_exact::Cancel::new();
    let mut grant = grant();
    grant.retained_bytes = 0;
    let owner = grant.budget(&cancel);
    let drops = Rc::new(Cell::new(0));
    let diagnostic_drops = drops.clone();
    let bytes = vec![7_u8, 11, 13].into_boxed_slice();
    let original_bytes = bytes.as_ptr();
    let mut original = TerminalStorage::<Authority>::incomplete(
        RequestIndex::new(17),
        BackendId::new("native-map"),
        IncompleteCause::CertificateUnchecked,
    );
    original.backend = Some(BackendId::new("native-map"));
    original.warnings = vec![RecordedWarning::CrossCheckAbsent {
        tool: "z3".to_owned(),
    }]
    .into();
    original.diagnostic = Some(CatalogCode::new(
        "stage_limit_exceeded",
        "work-budget-exceeded",
    ));
    original.exact_certificate_document = Some(vec![1_u8, 2, 3].into_boxed_slice());
    original.exact_counterpart_document = Some(vec![5_u8, 8].into_boxed_slice());
    original.disposition_detail = Some(serde_json::Map::from_iter([(
        "reason".to_owned(),
        serde_json::json!("original-selection"),
    )]));
    original.disposed = true;
    original.diagnostic_detail = Some(serde_json::Map::from_iter([(
        "pointer".to_owned(),
        serde_json::json!("/original/member"),
    )]));
    let certificate = original
        .exact_certificate_document
        .as_ref()
        .unwrap()
        .as_ptr();
    let counterpart = original
        .exact_counterpart_document
        .as_ref()
        .unwrap()
        .as_ptr();
    let detail_text = original.diagnostic_detail.as_ref().unwrap()["pointer"]
        .as_str()
        .unwrap()
        .as_ptr();
    let super::warning_retention::TerminalWarnings::Owned(warnings) = &original.warnings else {
        panic!("the fixture retains its owned warning vector");
    };
    let warning_buffer = warnings.as_ptr();
    cancel.cancel(CancelCause::Deadline);
    let denied = owner
        .retain(1)
        .expect_err("the actual owner keeps its deadline stop");
    assert_eq!(denied, BudgetStop::Cancelled(CancelCause::Deadline));
    let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(denied.clone()), None, &grant)
        .expect("the original fixed stop needs no source projection");
    let stream =
        crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
            warnings: Vec::new(),
            cause,
            usage: owner.usage(),
        })
        .expect("the original deadline is a fixed inline diagnostic");
    let diagnostic = OriginalDiagnostic {
        stream,
        bytes,
        drops: diagnostic_drops,
    };
    let before = owner.usage();
    let none_calls = Cell::new(0);
    let some_calls = Cell::new(0);
    let mut mapped = None;
    let _ = allocation_counter::measure(|| {});
    let measured = allocation_counter::measure(|| {
        let original: TerminalStorage<Authority, OriginalDiagnostic> = original
            .map_load_buffering_diagnostics(|previous| {
                none_calls.set(none_calls.get() + 1);
                assert!(
                    previous.is_none(),
                    "the callback observes the original None"
                );
                Some(diagnostic)
            });
        mapped = Some(original.map_load_buffering_diagnostics(|previous| {
            some_calls.set(some_calls.get() + 1);
            Some((previous.expect("the same non-Clone diagnostic"), 23_u8))
        }));
    });
    assert_eq!(
        measured.count_total, 0,
        "both direct maps move preexisting owners"
    );
    assert_eq!(none_calls.get(), 1);
    assert_eq!(some_calls.get(), 1);
    assert_eq!(owner.usage(), before);
    assert_eq!(owner.retain(1).unwrap_err(), denied);
    assert_eq!(drops.get(), 0, "mapping did not replace or drop the source");
    let mapped = mapped.expect("the type-changing map returns its holder");
    assert_eq!(mapped.request_index, RequestIndex::new(17));
    assert_eq!(mapped.backend.as_ref().unwrap().as_str(), "native-map");
    assert!(matches!(
        mapped.value,
        TerminalValue::Incomplete(IncompleteCause::CertificateUnchecked)
    ));
    assert_eq!(
        mapped.diagnostic,
        Some(CatalogCode::new(
            "stage_limit_exceeded",
            "work-budget-exceeded"
        ))
    );
    assert_eq!(
        mapped.exact_certificate_document.as_ref().unwrap().as_ptr(),
        certificate
    );
    assert_eq!(
        mapped.exact_counterpart_document.as_ref().unwrap().as_ptr(),
        counterpart
    );
    assert_eq!(
        mapped.disposition_detail.as_ref().unwrap()["reason"],
        "original-selection"
    );
    assert!(mapped.disposed);
    assert_eq!(
        mapped.diagnostic_detail.as_ref().unwrap()["pointer"]
            .as_str()
            .unwrap()
            .as_ptr(),
        detail_text
    );
    assert!(mapped.cross_check.is_none());
    let super::warning_retention::TerminalWarnings::Owned(warnings) = &mapped.warnings else {
        panic!("the original warning storage is not replaced");
    };
    assert_eq!(warnings.as_ptr(), warning_buffer);
    assert!(matches!(&warnings[..], [RecordedWarning::CrossCheckAbsent { tool }] if tool == "z3"));
    assert!(mapped.verdict_cancellation.is_none());
    assert!(mapped.replay.is_none());
    assert!(mapped.protocol_analysis_key.is_none());
    assert!(mapped.protocol_analysis_root.is_none());
    assert!(mapped.recording_diagnostic.is_none());
    assert!(mapped.recording_document_diagnostics.is_none());
    assert!(mapped.exact_certificate.is_none());
    assert!(mapped.backend_transition.is_none());
    assert!(mapped.backend_verdict.is_none());
    assert!(mapped.backend_basis.is_none());
    let (diagnostic, marker) = mapped.load_buffering_diagnostics().unwrap();
    assert_eq!(*marker, 23);
    assert_eq!(diagnostic.bytes.as_ptr(), original_bytes);
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage,
    } = diagnostic.stream.native()
    else {
        panic!("the original native incomplete must survive the holder maps");
    };
    assert!(warnings.is_empty());
    assert_eq!(*usage, before);
    assert!(matches!(
        cause.native_stop(),
        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
            CancelCause::Deadline
        )))
    ));
    drop(mapped);
    assert_eq!(
        drops.get(),
        1,
        "the final holder owns the single original diagnostic"
    );
}

/// Return the fixture's finite diagnostic materialization grant.
pub fn grant() -> DiagnosticGrant {
    DiagnosticGrant {
        retained_bytes: u64::MAX,
        scalar_limits: filament_exact::ValueLimits {
            integer_bits: u64::MAX,
            decimal_digits: u64::MAX,
            scale_expansion: u64::MAX,
            text_input_bytes: u64::MAX,
            text_scalars: u64::MAX,
            normalized_scalars: u64::MAX,
            unit_edges: u64::MAX,
            value_occurrences: u64::MAX,
        },
        max_candidates: u64::MAX,
    }
}

#[implements("FR-289-AC-3")]
/// A terminal record stopped by `stop`, under the fixture grant.
pub fn with_stop(stop: DiagnosticStop) -> TerminalRecord {
    let grant = grant();
    let owner = grant.budget(&filament_exact::Cancel::new());
    let reservation = crate::DiagnosticStreamReservation::new(&owner).unwrap();
    let cause = DiagnosticCause::from_native(stop, None, &grant).unwrap();
    let stream = reservation.finish(DiagnosticWarningStream::Incomplete {
        warnings: vec![],
        cause,
        usage: owner.usage(),
    });
    TerminalRecord::from_value(
        RequestIndex::new(0),
        TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 1 },
            certification: Certification::Uncertified,
        },
    )
    .with_load_buffering_diagnostics(stream)
}

#[cfg(test)]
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

#[cfg(test)]
fn recording_reference_budget(
    storage: u64,
    cancel: &filament_exact::Cancel,
) -> fsl_eval::simulation::model::ReferenceBudget {
    use std::sync::Arc;

    use filament_exact::{Bounds, StorageBudget, StorageClass};
    use fsl_eval::simulation::model::ReferenceExecution;

    let limits = *crate::test_support::fixture_bounds().limits();
    let bounds = Bounds::new(limits, cancel.clone());
    let storage = StorageBudget::new(StorageClass::Builder, storage);
    (
        Arc::new(ReferenceExecution::new(&bounds, &storage)),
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
    let original = recording_reference_budget(u64::MAX, &cancel);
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
    let reference_budget = recording_reference_budget(u64::MAX, &cancel);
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

/// Retain this terminal record in the fixture's backend source.
pub fn source<A>(record: TerminalStorage<A>) -> BackendProviderSource<A> {
    BackendProviderSource {
        backend_identity: "en-1".into(),
        items: vec![record],
    }
}

/// Use the native owners' catalog pairs and fields at both stream boundaries.
/// Equal counts on all three denials must not determine the cause.
#[trace("FSpec-FR-272-AC-10", "FSpec-FR-331-AC-80", "FR-255-AC-68")]
#[test]
fn native_stage_limit_pairs_preserve_output_input_and_logical_storage() {
    use filament_semantic_value::admission::AdmissionRecord;
    use filament_semantic_value::catalog::CatalogCoded;
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure, OutputAdmissionLimits};
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::Setting;
    use serde_json::json;

    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 5,
    });
    owner.admit_projected_nodes(4).unwrap();
    let output = owner.admit_projected_nodes(2).unwrap_err();
    assert!(matches!(
        output,
        OutputAdmissionFailure::ProjectedNodes {
            limit: 5,
            consumed: 4,
            requested: 2
        }
    ));
    assert_eq!(owner.projected_nodes(), 4);
    let (code, cause) = crate::shared_wire::diagnostic::output_admission_catalog(&output);
    assert_eq!(code.as_str(), "stage_limit_exceeded");
    assert_eq!(cause, "node-count-exceeded");
    assert_eq!(code.category().exit_code(), 22);
    assert_eq!(
        output.to_string(),
        "output.projected_nodes limit 5 reached (6). Raise it with --limit output.projected_nodes=<n>."
    );
    let input = LimitExceeded::new(Setting::IdentityInputBytes, 5, 6);
    let storage = LimitExceeded::new(Setting::I2NativeJoinStorage, 5, 6);
    for (pair, fields, kind, setting) in [
        (
            output.catalog_code(),
            output.catalog_fields(),
            "node-count-exceeded",
            "output.projected_nodes",
        ),
        (
            input.catalog_code(),
            input.catalog_fields(),
            "input-bytes-exceeded",
            "identity.input_bytes",
        ),
        (
            storage.catalog_code(),
            storage.catalog_fields(),
            "logical-storage-exceeded",
            "i2.native_join_storage",
        ),
    ] {
        assert_eq!(pair.code(), "stage_limit_exceeded");
        assert_eq!(pair.cause(), kind);
        let fields = fields.unwrap();
        let mut expected = json!({"kind":kind,"setting":setting,"bound":"5","actual":"6"});
        assert_eq!(serde_json::to_value(&fields).unwrap(), expected);
        let record = with_stop(DiagnosticStop::AdmissionIncomplete(Box::new(
            AdmissionRecord {
                catalog: pair,
                fields,
                path: vec![],
                kernel: None,
            },
        )));
        let stream = record.load_buffering_diagnostics().unwrap();
        let mut wire = serde_json::to_value(stream).expect("the native writer accepts the pair");
        // The stream records the admission path alongside the four native fields.
        expected["path"] = json!([]);
        assert_eq!(
            wire["cause"]["diagnostic"],
            json!({
                "code":"stage_limit_exceeded", "cause":kind, "detail": expected,
            })
        );
        let read: crate::RecordedDiagnosticStream =
            serde_json::from_value(wire.clone()).expect("the native reader accepts the pair");
        assert_eq!(serde_json::to_value(read).unwrap(), wire);
        // Keep valid cause spelling so rejection depends on the catalog.
        wire["cause"]["diagnostic"]["cause"] = json!("unknown-bytes-exceeded");
        let error = serde_json::from_value::<crate::RecordedDiagnosticStream>(wire).unwrap_err();
        assert!(error.to_string().contains("is not registered"), "{error}");
    }
    let unknown = with_stop(DiagnosticStop::Stopped(
        fsl_foundation::diagnostic::CatalogCode::new(
            "stage_limit_exceeded",
            "unknown-bytes-exceeded",
        ),
    ));
    let error = serde_json::to_value(unknown.load_buffering_diagnostics().unwrap()).unwrap_err();
    assert!(error.to_string().contains("is not registered"), "{error}");
}

#[trace("FR-069-AC-4", "FSpec-FR-331-AC-80")]
#[test]
fn empty_incomplete_original_cause_payload_cannot_bypass_input_bound() {
    let make = |value: String| {
        source(with_stop(DiagnosticStop::Refused(Box::new(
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
    let mut key = crate::test_support::fixture_key(
        "model",
        vec![filament_exact::PathSegment::Text("leaf".into())],
        0,
    );
    for _ in 0..512 {
        key = crate::test_support::fixture_key("model", vec![filament_exact::PathSegment::Node(key)], 0);
    }
    let input = source(with_stop(DiagnosticStop::KernelRefused(
        filament_exact::Refusal::ForeignReference {
            required: universe(key.clone()),
            supplied: universe(key),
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
    let make = |index, retained| {
        TerminalRecord::from_value(RequestIndex::new(index), TerminalValue::Tested)
            .with_load_buffering_diagnostics(
                crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Complete {
                    warnings: vec![],
                    usage: DiagnosticUsage {
                        retained_bytes: retained,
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
    grant.retained_bytes = 10;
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

#[cfg(test)]
fn universe(key: filament_exact::NodeKey) -> filament_exact::UniverseId {
    filament_exact::UniverseId::construct(
        key,
        crate::test_support::fixture_bounds(),
        crate::test_support::fixture_storage(),
    )
    .expect("the fixture universe admits")
}
