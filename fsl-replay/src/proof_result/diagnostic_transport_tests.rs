// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::NativeProtocolPrefixRefusal;
use fsl_foundation::budget::{
    DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticUsage, DiagnosticWarningStream,
    VerdictCancellation,
};
use ix_trace_rs::trace;

fn grant() -> DiagnosticGrant {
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

fn with_stop(stop: DiagnosticStop) -> TerminalRecord {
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
        Arc::new(Mutex::new(fsl_package::NativeJoinBudget::new(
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

fn source(record: TerminalRecord) -> BackendProviderSource {
    BackendProviderSource {
        backend_identity: "en-1".into(),
        items: vec![record],
    }
}

#[trace("FR-226-AC-6", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
#[test]
fn funded_outcome_moves_original_diagnostics_only_after_admission() {
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};

    let mut terminal = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ));
    let original = terminal.load_buffering_diagnostics().unwrap().native() as *const _;
    let mut denied = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 64,
        output_bytes: 0,
    });
    assert!(matches!(
        crate::OutcomeItem::from_terminal_using(&mut terminal, &mut denied),
        Err(crate::CauseCodecError::OutputAdmission(_))
    ));
    assert!(std::ptr::eq(
        terminal.load_buffering_diagnostics().unwrap().native(),
        original
    ));

    let mut funded = OutputAdmission::new(OutputAdmissionLimits {
        work_units: 64,
        output_bytes: 65_536,
    });
    let borrowed_wire =
        crate::OutcomeItem::wire_from_analyze_using(&terminal, None, None, &mut funded)
            .expect("funded borrowed analyze output");
    assert!(std::ptr::eq(
        terminal.load_buffering_diagnostics().unwrap().native(),
        original
    ));
    let item = crate::OutcomeItem::from_analyze_using(&mut terminal, None, None, &mut funded)
        .expect("funded diagnostic handoff");
    assert!(terminal.load_buffering_diagnostics().is_none());
    let item = item
        .try_map_load_buffering_diagnostics(|stream| {
            assert!(std::ptr::eq(stream.as_ref().unwrap().native(), original));
            Ok::<
                _,
                Box<(
                    Option<crate::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                )>,
            >(stream)
        })
        .expect("infallible inspection retains the original stream");
    let wire = serde_json::to_value(item).unwrap();
    assert_eq!(wire, borrowed_wire);
    assert_eq!(wire["load_buffering_diagnostics"]["status"], "incomplete");
    assert_eq!(
        wire["load_buffering_diagnostics"]["cause"]["source"],
        "deadline"
    );
}

/// The actual native frame error record moves into the leaf cause with
/// no formatted payload/map or shared envelope after a stopped grant.
#[trace(
    "FR-226-AC-13",
    "FR-226-AC-16",
    "FSpec-FR-331-AC-80",
    "FSpec-FR-331-AC-82"
)]
#[test]
fn native_frame_storage_stops_move_through_zero_grant_terminal_transport() {
    use fsl_foundation::diagnostic::DiagnosticFrameError;
    for (error, cause, requested) in [
        (
            DiagnosticFrameError::Allocation {
                requested: usize::MAX,
            },
            "allocation-failed",
            Some(usize::MAX),
        ),
        (
            DiagnosticFrameError::SizeOverflow,
            "reservation-size-overflow",
            None,
        ),
    ] {
        let mut grant = grant();
        grant.retained_bytes = 0;
        let request = filament_exact::Cancel::new();
        let _polls = request.count_charges();
        let owner = grant.budget(&request);
        let before = owner.usage();
        let stop = DiagnosticStop::from(error);
        let cause_record = DiagnosticCause::from_native(stop, None, &grant).unwrap();
        assert!(cause_record.is_fixed_storage());
        match (cause_record.native_stop(), requested) {
            (Some(DiagnosticStop::Allocation { requested: actual }), Some(expected)) => {
                assert_eq!(*actual, expected);
            }
            (Some(DiagnosticStop::SizeOverflow), None) => {}
            _ => panic!("the native frame storage failure retains its exact typed payload"),
        }
        let stream =
            crate::RecordedDiagnosticStream::from_inline(DiagnosticWarningStream::Incomplete {
                warnings: Vec::new().into(),
                cause: cause_record,
                usage: before,
            })
            .expect("fixed native data needs no Arc envelope or emergency grant");
        let value = TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 1 },
            certification: Certification::Uncertified,
        };
        let mut terminal = TerminalRecord::from_value(RequestIndex::new(0), value)
            .with_load_buffering_diagnostics(stream);
        assert!(matches!(
            terminal.value(),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Uncertified,
            }
        ));
        let original_item = crate::OutcomeItem::from_terminal(&mut terminal);
        assert!(terminal.load_buffering_diagnostics().is_none());
        let item = serde_json::to_value(&original_item).unwrap();
        let diagnostic = &item["load_buffering_diagnostics"];
        assert_eq!(diagnostic["status"], "incomplete");
        assert_eq!(diagnostic["warnings"], serde_json::json!([]));
        assert_eq!(diagnostic["cause"]["type"], "native-stopped");
        assert_eq!(diagnostic["cause"]["outcome"], "stopped");
        assert_eq!(
            diagnostic["cause"]["diagnostic"]["code"],
            "resource_exhausted"
        );
        assert_eq!(diagnostic["cause"]["diagnostic"]["cause"], cause);
        if let Some(requested) = requested {
            assert_eq!(
                diagnostic["cause"]["diagnostic"]["detail"]["requested"],
                requested.to_string()
            );
            let mut malformed = diagnostic.clone();
            malformed["cause"]["diagnostic"]["detail"]
                .as_object_mut()
                .unwrap()
                .remove("requested");
            // Remove the now-empty detail so the failure verifies the
            // required original payload, rather than empty-map syntax.
            malformed["cause"]["diagnostic"]
                .as_object_mut()
                .unwrap()
                .remove("detail");
            assert!(serde_json::from_value::<crate::RecordedDiagnosticStream>(malformed).is_err());
        }
        assert!(diagnostic["cause"].get("setting").is_none());
        assert!(diagnostic["cause"].get("limit").is_none());
        let mut original_stream = None;
        original_item
            .try_map_load_buffering_diagnostics::<
                crate::RecordedDiagnosticStream,
                core::convert::Infallible,
            >(|stream| {
                original_stream = stream;
                Ok(None)
            })
            .expect("move the original native stream back without reparsing");
        let stream = original_stream.expect("the original outcome still owns its stream");
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause: restored,
            usage,
        } = stream.native()
        else {
            panic!("the same native incomplete stream survives the move");
        };
        assert!(warnings.is_empty());
        assert_eq!(*usage, before);
        assert!(restored.is_fixed_storage());
        match (restored.native_stop(), requested) {
            (Some(DiagnosticStop::Allocation { requested: actual }), Some(expected)) => {
                assert_eq!(*actual, expected);
            }
            (Some(DiagnosticStop::SizeOverflow), None) => {}
            _ => panic!("the exact original frame failure survives output and readback"),
        }
        terminal = terminal.with_load_buffering_diagnostics(stream);
        let source = source(terminal);
        let facts = [crate::DiagnosticItemContext {
            request_index: RequestIndex::new(0),
            applicable: true,
            disposition_settled: false,
        }];
        let context = crate::DiagnosticReadContext {
            grant: Some(&grant),
            items: &facts,
        };
        let read = read_backend_provider_envelope_with_diagnostics(
            &source,
            ReplayLimits::default(),
            &context,
        )
        .expect("the original zero-grant native stream must strict-read");
        assert_eq!(read.len(), 1);
        assert!(std::ptr::eq(read[0].record(), &source.items[0]));
        assert_eq!(owner.usage(), before);
        assert_eq!(
            request.charges(),
            0,
            "transport does not poll the verdict token"
        );
    }
}

#[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
#[test]
fn owning_verdict_cancellation_moves_diagnostics_and_clears_prior_proof_evidence() {
    use filament_semantic_value::model_transition::ModelTransition;
    use fsl_foundation::diagnostic::LoadBufferingWarning;

    for has_backend in [false, true] {
        // Supplied evidence tests this owning handoff, not producer authority.
        let limits = filament_canonical::Limits::new(1024);
        let load = ModelTransition::new(r#""Cell::load""#.into(), None, vec![], limits).unwrap();
        let store = ModelTransition::new(r#""Cell::store""#.into(), None, vec![], limits).unwrap();
        let pair_bytes =
            u64::try_from(std::mem::size_of::<LoadBufferingWarning<ModelTransition>>())
                .unwrap()
                .checked_add(
                    u64::try_from(load.operation().len() + store.operation().len()).unwrap(),
                )
                .unwrap();
        let mut grant = grant();
        grant.retained_bytes = crate::DiagnosticStreamReservation::retained_bytes()
            .checked_add(pair_bytes)
            .unwrap();
        let request = filament_exact::Cancel::new();
        let _request_count = request.count_charges();
        let owner = grant.budget(&request);
        let diagnostic_cancel = owner.cancellation_token();
        let _diagnostic_count = diagnostic_cancel.count_charges();
        let reservation = crate::DiagnosticStreamReservation::new(&owner).unwrap();
        owner.retain(pair_bytes).unwrap();
        let warnings = vec![LoadBufferingWarning::LoadBufferingShape { load, store }];
        let diagnostic_cause = DiagnosticCause::from_native(
            DiagnosticStop::Budget(fsl_foundation::budget::BudgetStop::Cancelled(
                CancelCause::Deadline,
            )),
            None,
            &grant,
        )
        .unwrap();
        let stream = reservation.finish(DiagnosticWarningStream::Incomplete {
            warnings,
            cause: diagnostic_cause,
            usage: owner.usage(),
        });
        let index = RequestIndex::new(7);
        let mut original = TerminalRecord::from_value(
            index,
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Uncertified,
            },
        );
        original.backend = has_backend.then(|| BackendId::new("cvc5"));
        let mut original = original
            .with_cross_check(CrossCheckRun::Ran(CrossCheck {
                tool: "z3".into(),
                verdict: CrossCheckVerdict::Proved,
            }))
            .unwrap()
            .with_load_buffering_diagnostics(stream);
        assert!(
            original.cross_check().is_some(),
            "the prior proof actually carries cross-check evidence"
        );
        request.cancel(CancelCause::Requested);
        assert!(request.poll());
        let snapshot = VerdictCancellation::capture(&request);
        assert_eq!(snapshot.cause(), Some(CancelCause::Requested));
        original = original.with_verdict_cancellation(snapshot);
        let backend_pointer = original.backend().map(|backend| backend.as_str().as_ptr());
        let (pair_pointer, load_pointer) =
            match original.load_buffering_diagnostics().unwrap().native() {
                DiagnosticWarningStream::Incomplete { warnings, .. } => {
                    assert_eq!(warnings.len(), 1);
                    let LoadBufferingWarning::LoadBufferingShape { load, .. } = &warnings[0];
                    (warnings.as_ptr(), load.operation().as_ptr())
                }
                DiagnosticWarningStream::Complete { .. } => {
                    panic!("the control retains a stopped prefix")
                }
            };
        let usage = owner.usage();
        assert_eq!(
            usage.retained_bytes, grant.retained_bytes,
            "handoff has no diagnostic retention left to spend"
        );
        let request_polls = request.charges();
        let diagnostic_polls = diagnostic_cancel.charges();
        let diagnostic_signal = diagnostic_cancel.tripped();

        let cancelled = original.into_cancelled(CancelCause::Requested);

        assert_eq!(cancelled.request_index(), index);
        assert_eq!(
            cancelled.backend().map(BackendId::as_str),
            has_backend.then_some("cvc5")
        );
        assert_eq!(
            cancelled.backend().map(|backend| backend.as_str().as_ptr()),
            backend_pointer
        );
        assert!(matches!(
            cancelled.value().incomplete_cause(),
            Some(IncompleteCause::Cancelled {
                source: CancelCause::Requested
            })
        ));
        assert!(
            cancelled.cross_check().is_none(),
            "old proof evidence is cleared as on a fresh cancellation"
        );
        assert!(cancelled.replay_result().is_none());
        assert!(cancelled.exact_certificate().is_none());
        assert!(cancelled.exact_certificate_document().is_none());
        assert_eq!(cancelled.verdict_cancellation(), Some(snapshot));
        match cancelled.load_buffering_diagnostics().unwrap().native() {
            DiagnosticWarningStream::Incomplete {
                warnings,
                cause,
                usage: retained_usage,
            } => {
                assert_eq!(
                    warnings.as_ptr(),
                    pair_pointer,
                    "the admitted pair vector is moved, never cloned"
                );
                let LoadBufferingWarning::LoadBufferingShape { load, .. } = &warnings[0];
                assert_eq!(
                    load.operation().as_ptr(),
                    load_pointer,
                    "endpoint storage also remains original"
                );
                assert!(matches!(
                    cause.native_stop(),
                    Some(DiagnosticStop::Budget(
                        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline)
                    ))
                ));
                assert_eq!(*retained_usage, usage);
            }
            DiagnosticWarningStream::Complete { .. } => {
                panic!("cancellation must not rewrite diagnostic completion")
            }
        }
        assert_eq!(owner.usage(), usage);
        assert_eq!(request.charges(), request_polls);
        assert_eq!(diagnostic_cancel.charges(), diagnostic_polls);
        assert_eq!(diagnostic_cancel.tripped(), diagnostic_signal);
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-82")]
#[test]
fn cross_check_reconstruction_keeps_stream_and_genuine_verdict_phase_authority() {
    let cancel = filament_exact::Cancel::new();
    let snapshot = VerdictCancellation::capture(&cancel);
    let record = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ))
    .with_verdict_cancellation(snapshot);
    let before = serde_json::to_value(record.load_buffering_diagnostics()).unwrap();
    cancel.cancel(CancelCause::Requested);
    let mut settled = record
        .with_cross_check(CrossCheckRun::Ran(CrossCheck {
            tool: "z3".into(),
            verdict: CrossCheckVerdict::Refuted,
        }))
        .unwrap();
    assert!(matches!(
        settled.value(),
        TerminalValue::Inconclusive(InconclusiveCause::CrossCheckDisagreement { .. })
    ));
    assert_eq!(settled.verdict_cancellation(), Some(snapshot));
    assert_eq!(settled.verdict_cancellation().unwrap().cause(), None);
    assert_eq!(
        serde_json::to_value(settled.load_buffering_diagnostics()).unwrap(),
        before
    );
    let item = serde_json::to_value(crate::OutcomeItem::from_terminal(&mut settled)).unwrap();
    assert_eq!(item["load_buffering_diagnostics"]["status"], "incomplete");
    assert_eq!(
        item["load_buffering_diagnostics"]["warnings"],
        serde_json::json!([])
    );
    assert_eq!(
        item["load_buffering_diagnostics"]["cause"]["source"],
        "deadline"
    );
    assert!(item.get("verdict_cancellation").is_none());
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
    let mut key = NodeKey::new(
        "model",
        vec![filament_exact::PathSegment::Text("leaf".into())],
        0,
    )
    .unwrap();
    for _ in 0..512 {
        key = NodeKey::new("model", vec![filament_exact::PathSegment::Node(key)], 0).unwrap();
    }
    let input = source(with_stop(DiagnosticStop::KernelRefused(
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

#[trace("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-81", "FR-226-AC-13")]
#[test]
fn outcome_contextual_reader_keeps_empty_incomplete_and_checks_the_actual_grant() {
    let mut record = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ));
    let document = crate::OutcomeDocument::settled(
        crate::Operation::Prove,
        None,
        vec![crate::OutcomeItem::from_terminal(&mut record)],
    );
    let document = document.with_empty_lifecycle_members();
    let bytes = fsl_foundation::canonical_json::encode(&serde_json::json!({
        "format": crate::OUTCOME_FORMAT,
        "operation": "prove",
        "last_stage": null,
        "category": document.category().as_str(),
        "items": serde_json::to_value(document.items()).unwrap(),
        "diagnostics": [],
        "artifacts": [],
        "result": null,
        "registry": [],
        "aggregate": {"status": "incomplete", "gaps": []}
    }))
    .unwrap();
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
    let limits = ReplayLimits::default().with_input_bytes(u64::try_from(bytes.len()).unwrap());
    assert!(matches!(
        crate::read_outcome_document(&bytes),
        Err(crate::OutcomeReadError::Diagnostics(
            crate::DiagnosticReadError::ContextRequired
        ))
    ));
    let read = crate::read_outcome_document_with_diagnostics(&bytes, limits, &context).unwrap();
    assert_eq!(
        read.items()[0]["load_buffering_diagnostics"]["status"],
        "incomplete"
    );
    assert_eq!(
        read.items()[0]["load_buffering_diagnostics"]["warnings"],
        serde_json::json!([])
    );
    let mut insufficient = grant;
    insufficient.retained_bytes = 0;
    assert!(matches!(
        crate::read_outcome_document_with_diagnostics(
            &bytes,
            limits,
            &crate::DiagnosticReadContext {
                grant: Some(&insufficient),
                items: &facts
            }
        ),
        Err(crate::OutcomeReadError::Diagnostics(
            crate::DiagnosticReadError::UsageExceeded(_)
        ))
    ));
}
