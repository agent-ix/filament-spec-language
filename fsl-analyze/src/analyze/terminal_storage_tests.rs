// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original terminal storage moves; no engine or H-production oracle.

use super::*;
use filament_exact::CancelCause;
use fsl_foundation::budget::{BudgetStop, DiagnosticStop, DiagnosticWarningStream};
use fsl_foundation::diagnostic::DiagnosticEvaluation;
use fsl_semantics::model::object_environment::ReferenceOrigins;
use ix_trace_rs::trace;

type OriginalStream = DiagnosticWarningStream<
    filament_semantic_value::model_transition::ModelTransition,
    DiagnosticEvaluation<ReferenceOrigins>,
>;

#[trace("FR-226-AC-6", "FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn original_native_terminal_moves_inline_without_losing_analysis_or_projection_failure() {
    let index = RequestIndex::new(7);
    // Explicit supplied main-record input for this storage-owner control. This
    // is not an engine result, an H completion or a reproduced trace claim.
    let terminal = TerminalRecord::incomplete(
        index,
        BackendId::new("en-1"),
        IncompleteCause::CertificateUnchecked,
    );
    let expected_terminal = terminal.clone();
    let expected_outcome = OutcomeItem::from_terminal(&terminal);
    let outcome = expected_outcome.clone();
    let record = AnalyzeRecord::of(index, Settlement::Terminal(Box::new(terminal)));
    let request = Cancel::new();
    let owner = DiagnosticBudget::new(
        0,
        ScalarLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
            work_units: 0,
            result_units: 0,
        },
        &request,
    );
    let cause = owner.retain(1).expect_err("actual retained-byte denial");
    let original: OriginalStream = DiagnosticWarningStream::Incomplete {
        warnings: Vec::new(),
        cause: DiagnosticEvaluation::Stopped {
            cause: DiagnosticStop::Budget(cause),
            location: None,
            locus: None,
        },
        usage: owner.usage(),
    };
    owner.cancel(CancelCause::Deadline);
    let native = match record.try_map_terminal(|terminal| {
        // Moving from the original Box frees it. No native replacement Box is
        // created, and no main-record/point/native-cause clone runs after stop.
        let terminal = match (*terminal).try_map_load_buffering_diagnostics(|previous| {
            assert!(previous.is_none());
            Ok::<
                _,
                (
                    Option<fsl_replay::RecordedDiagnosticStream>,
                    core::convert::Infallible,
                ),
            >(Some(original))
        }) {
            Ok(terminal) => terminal,
            Err((_, never)) => match never {},
        };
        Ok::<_, (Box<TerminalRecord>, core::convert::Infallible)>(terminal)
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
    };
    let native = match native.try_map_terminal::<TerminalRecord, _>(|terminal| {
        let later = owner.retain(1).expect_err("actual later projection denial");
        Err((terminal, later))
    }) {
        Err((original, BudgetStop::Cancelled(CancelCause::Deadline))) => original,
        _ => panic!("retain the original analysis record and separate projection refusal"),
    };
    assert_eq!(native.request_index, index);
    assert_eq!(native.replayed_steps, None);
    assert!(!native.diagnostic_route);
    let terminal = native
        .terminal_holder()
        .expect("the original terminal holder");
    assert!(matches!(
        terminal.load_buffering_diagnostics(),
        Some(DiagnosticWarningStream::Incomplete {
            cause: DiagnosticEvaluation::Stopped {
                cause: DiagnosticStop::Budget(BudgetStop::Limit(_)),
                location: None,
                locus: None,
            },
            ..
        })
    ));
    let mut item = None;
    let record = match native.try_map_terminal(|terminal| {
        let (terminal, moved, previous) =
            terminal.move_load_buffering_diagnostics_to_outcome(outcome);
        assert!(previous.is_none());
        item = Some(moved);
        Ok::<_, (TerminalRecord<OriginalStream>, core::convert::Infallible)>(terminal)
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
    };
    assert_eq!(record.terminal_holder(), Some(&expected_terminal));
    assert_eq!(record.replayed_steps, None);
    let item = item.expect("the same original outcome now owns the native stop");
    let item = match item.try_map_load_buffering_diagnostics(|native| {
        assert!(matches!(
            native,
            Some(DiagnosticWarningStream::Incomplete {
                cause: DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Limit(_)),
                    ..
                },
                ..
            })
        ));
        Ok::<_, (Option<OriginalStream>, core::convert::Infallible)>(
            None::<fsl_replay::RecordedDiagnosticStream>,
        )
    }) {
        Ok(item) => item,
        Err((_, never)) => match never {},
    };
    assert_eq!(item, expected_outcome);
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
}

#[trace("FR-226-AC-6", "FSpec-FR-331-AC-81")]
#[test]
fn original_disposition_moves_without_running_a_terminal_converter() {
    let _default_terminal: fn(&AnalyzeRecord) -> Option<&TerminalRecord> = AnalyzeRecord::terminal;
    fn original_debug<T: core::fmt::Debug>() {}
    original_debug::<AnalyzeRecord>();
    original_debug::<Settlement>();
    original_debug::<AnalyzeRecord<TerminalRecord<OriginalStream>>>();
    let index = RequestIndex::new(11);
    let disposition = Disposed {
        kind: DispositionKind::Unsupported,
        backend: None,
        diagnostic: None,
    };
    let expected = disposition.clone();
    let record = AnalyzeRecord::of(index, Settlement::Disposed(disposition));
    let moved = record
        .try_map_terminal::<TerminalRecord<OriginalStream>, ()>(|_| {
            panic!("a disposition has no terminal to convert")
        })
        .expect("the original disposition is unchanged");
    assert!(moved.terminal_holder().is_none());
    let Settlement::Disposed(actual) = moved.settlement else {
        panic!("preserve the original disposition arm");
    };
    assert_eq!(actual, expected);
    assert_eq!(moved.request_index, index);
}
