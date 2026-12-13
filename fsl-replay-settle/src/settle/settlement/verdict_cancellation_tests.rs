// SPDX-License-Identifier: AGPL-3.0-or-later
//! Diagnostic custody when an owning verdict is cancelled or cross-checked.

use crate::settle::cross_check::TerminalRecordCrossCheck;
use fsl_replay_base::proof_result::diagnostic_transport_tests::grant;
use fsl_replay_base::proof_result::*;
use crate::TerminalRecord;
use fsl_replay_base::result::terminal_data::IncompleteCause;
use filament_exact::CancelCause;
use fsl_foundation::{BackendId, RequestIndex};
use fsl_foundation::budget::{
    DiagnosticCause, DiagnosticStop, DiagnosticWarningStream, VerdictCancellation,
};
use ix_trace_rs::trace;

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
        grant.retained_bytes = fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::retained_bytes()
            .checked_add(pair_bytes)
            .unwrap();
        let request = filament_exact::Cancel::new();
        let _request_count = request.count_charges();
        let owner = grant.budget(&request);
        let diagnostic_cancel = owner.cancellation_token();
        let _diagnostic_count = diagnostic_cancel.count_charges();
        let reservation = fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::new(&owner).unwrap();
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
        original.set_fixture_backend(has_backend.then(|| BackendId::new("cvc5")));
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
