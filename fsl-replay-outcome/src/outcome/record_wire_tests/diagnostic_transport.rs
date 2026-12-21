// SPDX-License-Identifier: AGPL-3.0-or-later
//! Diagnostic streams carried from a terminal record into the outcome document.

use filament_exact::CancelCause;
use fsl_foundation::budget::VerdictCancellation;
use fsl_foundation::budget::{DiagnosticCause, DiagnosticStop, DiagnosticWarningStream};
use fsl_foundation::RequestIndex;
use fsl_replay_base::bounds::ReplayLimits;
use fsl_replay_base::proof_result::diagnostic_transport_tests::{grant, source, with_stop};
use fsl_replay_base::proof_result::*;
use fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream;
use fsl_replay_settle::settle::cross_check::TerminalRecordCrossCheck;
use fsl_replay_settle::TerminalRecord;
use ix_trace_rs::trace;

#[trace("FR-226-AC-6", "FR-226-AC-16", "FSpec-FR-331-AC-87")]
#[test]
fn funded_outcome_moves_original_diagnostics_only_after_admission() {
    use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
    use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
    use fsl_foundation::identity_text::WireLimits;
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

    let mut terminal = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ));
    let original = terminal.load_buffering_diagnostics().unwrap().native() as *const _;
    let mut denied = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 64,
    });
    let denied_storage = StorageBudget::new(StorageClass::Retained, 0);
    let denied_limits = WireLimits::new(fixture_bounds(), &denied_storage);
    assert!(matches!(
        crate::outcome::OutcomeItem::from_terminal_using(
            &mut terminal,
            &mut denied,
            &denied_limits
        ),
        Err(fsl_replay_base::result::CauseCodecError::Stopped(
            Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 0, .. })
        ))
    ));
    assert!(std::ptr::eq(
        terminal.load_buffering_diagnostics().unwrap().native(),
        original
    ));

    let mut funded = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: 64,
    });
    let funded_limits = WireLimits::new(fixture_bounds(), fixture_storage());
    let borrowed_wire = crate::outcome::OutcomeItem::wire_from_analyze_using(
        &terminal,
        None,
        None,
        &mut funded,
        &funded_limits,
    )
    .expect("funded borrowed analyze output");
    assert!(std::ptr::eq(
        terminal.load_buffering_diagnostics().unwrap().native(),
        original
    ));
    let item = crate::outcome::OutcomeItem::from_analyze_using(
        &mut terminal,
        None,
        None,
        &mut funded,
        &funded_limits,
    )
    .expect("funded diagnostic handoff");
    assert!(terminal.load_buffering_diagnostics().is_none());
    let item = item
        .try_map_load_buffering_diagnostics(|stream| {
            assert!(std::ptr::eq(stream.as_ref().unwrap().native(), original));
            Ok::<
                _,
                Box<(
                    Option<fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream>,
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
            fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream::from_inline(
                DiagnosticWarningStream::Incomplete {
                    warnings: Vec::new(),
                    cause: cause_record,
                    usage: before,
                },
            )
            .expect("fixed native data needs no Arc envelope or emergency grant");
        let value = TerminalValue::Proved {
            basis: ProofBasis::BoundedComplete { depth: 1 },
            certification: Certification::Uncertified,
        };
        let mut terminal = TerminalRecord::from_nonrefuting_value(
            RequestIndex::new(0),
            fsl_foundation::BackendId::new("diagnostic-fixture"),
            value,
        )
        .expect("the original failed observation is nonrefuting")
        .with_load_buffering_diagnostics(stream);
        assert!(matches!(
            terminal.value(),
            TerminalValue::Proved {
                basis: ProofBasis::BoundedComplete { depth: 1 },
                certification: Certification::Uncertified,
            }
        ));
        let original_item = crate::outcome::OutcomeItem::from_terminal(&mut terminal);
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
            assert!(serde_json::from_value::<
                fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream,
            >(malformed)
            .is_err());
        }
        assert!(diagnostic["cause"].get("setting").is_none());
        assert!(diagnostic["cause"].get("limit").is_none());
        let mut original_stream = None;
        original_item
            .try_map_load_buffering_diagnostics::<
                fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream,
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
        let facts = [fsl_foundation::budget::DiagnosticItemContext {
            request_index: RequestIndex::new(0),
            applicable: true,
            disposition_settled: false,
        }];
        let context = fsl_foundation::budget::DiagnosticReadContext {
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
            request.cause(),
            None,
            "transport leaves the verdict token untouched"
        );
    }
}

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-82")]
#[test]
fn cross_check_reconstruction_keeps_stream_and_genuine_verdict_phase_authority() {
    let cancel = filament_exact::Cancel::new();
    let snapshot = VerdictCancellation::capture(&cancel);
    let observed = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ));
    let mut stream = None;
    let _ = observed
        .try_map_load_buffering_diagnostics(|original| {
            stream = original;
            Ok::<_, (Option<RecordedDiagnosticStream>, core::convert::Infallible)>(None::<()>)
        })
        .unwrap();
    let record = TerminalRecord::proved_by_provider(
        RequestIndex::new(0),
        fsl_foundation::BackendId::new("en-1"),
        Certification::Uncertified,
    )
    .with_load_buffering_diagnostics(stream.unwrap())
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
    let item =
        serde_json::to_value(crate::outcome::OutcomeItem::from_terminal(&mut settled)).unwrap();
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

#[trace("FSpec-FR-331-AC-79", "FSpec-FR-331-AC-81", "FR-226-AC-13")]
#[test]
fn outcome_contextual_reader_keeps_empty_incomplete_and_checks_the_actual_grant() {
    let mut record = with_stop(DiagnosticStop::Budget(
        fsl_foundation::budget::BudgetStop::Cancelled(CancelCause::Deadline),
    ));
    let document = crate::outcome::OutcomeDocument::settled(
        fsl_replay_base::outcome::label::Operation::Prove,
        None,
        vec![crate::outcome::OutcomeItem::from_terminal(&mut record)],
    );
    let document = document.with_empty_lifecycle_members();
    let bytes = fsl_foundation::canonical_json::encode(&serde_json::json!({
        "format": fsl_replay_base::outcome::label::OUTCOME_FORMAT,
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
    let facts = [fsl_foundation::budget::DiagnosticItemContext {
        request_index: RequestIndex::new(0),
        applicable: true,
        disposition_settled: false,
    }];
    let context = fsl_foundation::budget::DiagnosticReadContext {
        grant: Some(&grant),
        items: &facts,
    };
    let limits = ReplayLimits::default().with_input_bytes(u64::try_from(bytes.len()).unwrap());
    assert!(matches!(
        crate::outcome::read_outcome_document(&bytes),
        Err(crate::outcome::OutcomeReadError::Diagnostics(
            fsl_replay_base::shared_wire::diagnostic::DiagnosticReadError::ContextRequired
        ))
    ));
    let read =
        crate::outcome::read_outcome_document_with_diagnostics(&bytes, limits, &context).unwrap();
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
        crate::outcome::read_outcome_document_with_diagnostics(
            &bytes,
            limits,
            &fsl_foundation::budget::DiagnosticReadContext {
                grant: Some(&insufficient),
                items: &facts
            }
        ),
        Err(crate::outcome::OutcomeReadError::Diagnostics(
            fsl_replay_base::shared_wire::diagnostic::DiagnosticReadError::UsageExceeded(_)
        ))
    ));
}
