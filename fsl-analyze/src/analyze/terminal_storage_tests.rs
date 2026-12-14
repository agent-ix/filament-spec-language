// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original terminal storage moves; no engine or H-production oracle.

use super::*;
use filament_exact::CancelCause;
use fsl_foundation::budget::DiagnosticBudget;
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
    let mut terminal = TerminalRecord::incomplete(
        index,
        BackendId::new("en-1"),
        IncompleteCause::CertificateUnchecked,
    );
    let output_limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: output_limits.subject.meter.work_units,
            output_bytes: output_limits.subject.emit.output_bytes,
        },
    );
    let expected_wire = OutcomeItem::wire_from_terminal_using(&terminal, &mut output_owner)
        .expect("the declared output owner admits the original wire schema");
    let outcome = OutcomeItem::from_terminal_using(&mut terminal, &mut output_owner)
        .expect("prepare the original outcome before diagnostic production");
    let expected_label = outcome.result();
    let expected_category = outcome.category();
    let expected_index = outcome.request_index();
    let expected_certification = outcome.certification();
    let expected_clause = outcome.clause().map(str::to_owned);
    let output_usage = (output_owner.work_units(), output_owner.output_bytes());
    let record = AnalyzeRecord::of(index, AnalysisSettlement::Terminal(Box::new(terminal)));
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
            projection_bytes: 0,
        },
        &request,
    );
    let cause = owner.retain(1).expect_err("actual retained-byte denial");
    let BudgetStop::Limit(original_limit) = &cause else {
        panic!("an actual retained-byte limit");
    };
    let limit_fields = (
        original_limit.setting(),
        original_limit.kind(),
        original_limit.configured_bound(),
        original_limit.actual(),
    );
    assert!(original_limit.locus().is_none());
    let original_usage = owner.usage();
    let assert_original_stream = |stream: &OriginalStream| {
        let DiagnosticWarningStream::Incomplete {
            warnings,
            cause:
                DiagnosticEvaluation::Stopped {
                    cause: DiagnosticStop::Budget(BudgetStop::Limit(limit)),
                    location: None,
                    locus: None,
                },
            usage,
        } = stream
        else {
            panic!("the same original typed incomplete stream");
        };
        assert!(warnings.is_empty());
        assert_eq!(*usage, original_usage);
        assert_eq!(
            (
                limit.setting(),
                limit.kind(),
                limit.configured_bound(),
                limit.actual()
            ),
            limit_fields
        );
        assert!(limit.locus().is_none());
    };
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
    assert_original_stream(
        terminal
            .load_buffering_diagnostics()
            .expect("the original inline source"),
    );
    let mut item = None;
    let record = match native.try_map_terminal(|terminal| {
        let (terminal, moved, previous) =
            fsl_replay::move_load_buffering_diagnostics_to_outcome(terminal, outcome);
        assert!(previous.is_none());
        item = Some(moved);
        Ok::<_, (TerminalRecord<OriginalStream>, core::convert::Infallible)>(terminal)
    }) {
        Ok(record) => record,
        Err((_, never)) => match never {},
    };
    let terminal = record
        .terminal_holder()
        .expect("the original native terminal");
    assert_eq!(terminal.request_index(), index);
    assert_eq!(terminal.backend(), Some(&BackendId::new("en-1")));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::CertificateUnchecked)
    ));
    assert!(terminal.cross_check().is_none());
    assert_eq!(terminal.warnings().count(), 0);
    assert_eq!(terminal.warning_copy_bytes(), 0);
    assert!(terminal.cross_check_warning().is_none());
    assert_eq!(terminal.producer(None), Some(&BackendId::new("en-1")));
    assert!(terminal.load_buffering_diagnostics().is_none());
    assert!(terminal.verdict_cancellation().is_none());
    assert!(terminal.replay_result().is_none());
    assert!(terminal.protocol_analysis_key().is_none());
    assert!(terminal.protocol_analysis_root().is_none());
    assert!(terminal.diagnostic().is_none());
    assert!(terminal.exact_certificate().is_none());
    assert!(terminal.exact_certificate_document().is_none());
    assert!(terminal.exact_counterpart_document().is_none());
    assert!(terminal.disposition_detail().is_none());
    assert!(!terminal.settled_by_disposition());
    assert!(terminal.diagnostic_detail().is_none());
    assert!(terminal.backend_transition().is_none());
    assert!(terminal.backend_verdict().is_none());
    assert!(terminal.backend_basis().is_none());
    assert_eq!(record.replayed_steps, None);
    let item = item.expect("the same original outcome now owns the native stop");
    let item = match item.try_map_load_buffering_diagnostics(|native| {
        assert_original_stream(
            native
                .as_ref()
                .expect("the same source moved into the outcome"),
        );
        Ok::<_, Box<(Option<OriginalStream>, core::convert::Infallible)>>(
            None::<fsl_replay::RecordedDiagnosticStream>,
        )
    }) {
        Ok(item) => item,
        Err(error) => match error.1 {},
    };
    assert_eq!(item.result(), expected_label);
    assert_eq!(item.category(), expected_category);
    assert_eq!(item.request_index(), expected_index);
    assert_eq!(item.certification(), expected_certification);
    assert_eq!(item.clause(), expected_clause.as_deref());
    assert_eq!(
        (output_owner.work_units(), output_owner.output_bytes()),
        output_usage
    );
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
    // Supplemental DTO schema parity follows the native field/diagnostic
    // assertions above; it does not stand in for native source equality.
    assert_eq!(
        serde_json::to_value(item).expect("the admitted wire schema"),
        expected_wire
    );
    assert_eq!(owner.usage().retained_bytes, 0);
    assert_eq!(owner.usage().work_units, 0);
}

#[trace("FR-226-AC-6", "FSpec-FR-331-AC-81")]
#[test]
fn original_disposition_moves_without_running_a_terminal_converter() {
    let _default_terminal: fn(&AnalyzeRecord) -> Option<&TerminalRecord> = AnalyzeRecord::terminal;
    fn original_debug<T: core::fmt::Debug>() {}
    original_debug::<AnalyzeRecord>();
    original_debug::<AnalysisSettlement>();
    original_debug::<AnalyzeRecord<TerminalRecord<OriginalStream>>>();
    let index = RequestIndex::new(11);
    let disposition = Disposed {
        kind: DispositionKind::Unsupported,
        backend: None,
        diagnostic: None,
    };
    let expected = disposition.clone();
    let record = AnalyzeRecord::of(index, AnalysisSettlement::Disposed(disposition));
    let moved = record
        .try_map_terminal::<TerminalRecord<OriginalStream>, ()>(|_| {
            panic!("a disposition has no terminal to convert")
        })
        .expect("the original disposition is unchanged");
    assert!(moved.terminal_holder().is_none());
    let AnalysisSettlement::Disposed(actual) = moved.settlement else {
        panic!("preserve the original disposition arm");
    };
    assert_eq!(actual, expected);
    assert_eq!(moved.request_index, index);
}
