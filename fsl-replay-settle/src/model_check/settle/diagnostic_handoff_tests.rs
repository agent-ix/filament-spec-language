// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::{Cancel, CancelCause, ValueLimits};
use fsl_foundation::budget::{
    BudgetStop, DiagnosticCause, DiagnosticGrant, DiagnosticStop, DiagnosticWarningStream,
    VerdictCancellation,
};
use ix_trace_rs::trace;

#[trace("FR-226-AC-13", "FSpec-FR-331-AC-79", "FSpec-FR-331-AC-82")]
#[test]
fn native_model_terminal_handoff_keeps_stream_storage_and_verdict_phase() {
    let outcome = ModelCheckOutcome::<ModelTransition>::BoundReached {
        depth: 0,
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("a bound-reached verdict has no certificate to check"),
        |_, _, _| panic!("a bound-reached verdict has no counterexample to replay"),
    )
    .expect("bound-reached outcome settles");
    let caller = Cancel::new();
    let snapshot = VerdictCancellation::capture(&caller);
    store_model_record_cancellation(&mut record, Some(snapshot));
    let limits = filament_canonical::Limits::new(1024);
    let load = ModelTransition::new(r#""Cell::load""#.to_owned(), None, vec![], limits)
        .expect("canonical native transition");
    let store = ModelTransition::new(r#""Cell::store""#.to_owned(), None, vec![], limits)
        .expect("canonical native transition");
    record.warnings = vec![RecordWarning::LoadBufferingShape {
        load: load.clone(),
        store: store.clone(),
    }]
    .into();
    let pair_bytes = u64::try_from(
        std::mem::size_of::<RecordWarning>() + load.retained_bytes() + store.retained_bytes(),
    )
    .expect("finite fixture payload");
    let retained_bytes =
        fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::retained_bytes()
            + pair_bytes;
    let grant = DiagnosticGrant {
        retained_bytes,
        scalar_limits: ValueLimits {
            integer_bits: 0,
            decimal_digits: 0,
            scale_expansion: 0,
            text_input_bytes: 0,
            text_scalars: 0,
            normalized_scalars: 0,
            unit_edges: 0,
            value_occurrences: 0,
        },
        max_candidates: 0,
    };
    let owner = grant.budget(&caller);
    let reservation =
        fsl_replay_base::shared_wire::diagnostic::DiagnosticStreamReservation::new(&owner)
            .expect("admit the shared envelope before diagnostic work");
    owner
        .retain(pair_bytes)
        .expect("admit pair storage before retaining it");
    let warnings = vec![RecordWarning::LoadBufferingShape { load, store }];
    let pair_storage = warnings.as_ptr();
    owner.cancel(CancelCause::Deadline);
    let stop = owner
        .retain(1)
        .expect_err("the diagnostic owner preserves its original cancellation");
    assert!(matches!(stop, BudgetStop::Cancelled(CancelCause::Deadline)));
    let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(stop), None, &grant)
        .expect("preserve the actual native denial by move");
    record.load_buffering_diagnostics =
        Some(reservation.finish(DiagnosticWarningStream::Incomplete {
            warnings,
            cause,
            usage: owner.usage(),
        }));
    let usage_before = owner.usage();
    let terminal = model_terminal(record, RequestIndex::new(7), BackendId::new("en-1"))
        .expect("actual native record projects to its terminal record");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Inconclusive(InconclusiveCause::BoundReached { depth: 0 })
    ));
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert_eq!(
        terminal
            .verdict_cancellation()
            .expect("phase authority")
            .cause(),
        None
    );
    assert_eq!(
        terminal.warnings().count(),
        1,
        "stream pairs are not duplicated into legacy warnings"
    );
    assert!(matches!(
        terminal.warnings().next(),
        Some(fsl_replay_base::proof_result::RecordedWarningView::LoadBufferingShape { .. })
    ));
    let stream = terminal
        .load_buffering_diagnostics()
        .expect("original stream");
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage,
    } = stream.native()
    else {
        panic!("an incomplete prefix cannot become complete");
    };
    assert_eq!(
        warnings.as_ptr(),
        pair_storage,
        "terminal projection does not clone the pair vector"
    );
    assert!(matches!(
        cause.native_stop(),
        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
            CancelCause::Deadline
        )))
    ));
    assert_eq!(*usage, usage_before);
    assert_eq!(
        owner.usage(),
        usage_before,
        "projection consumes no new diagnostic allowance"
    );
    assert_eq!(usage.retained_bytes, retained_bytes);
    assert_eq!(caller.cause(), None);
}

#[trace("FR-226-AC-13", "FR-276-AC-4", "FSpec-FR-331-AC-82")]
#[test]
fn native_model_terminal_handoff_moves_zero_grant_stream_on_genuine_cancellation() {
    let caller = Cancel::new();
    let limits = ValueLimits {
        integer_bits: 0,
        decimal_digits: 0,
        scale_expansion: 0,
        text_input_bytes: 0,
        text_scalars: 0,
        normalized_scalars: 0,
        unit_edges: 0,
        value_occurrences: 0,
    };
    let grant = DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: limits,
        max_candidates: 0,
    };
    let owner = grant.budget(&caller);
    caller.cancel(CancelCause::Requested);
    let source = caller.cause().expect("actual verdict cancellation");
    let snapshot = VerdictCancellation::capture(&caller);
    let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
        cause: IncompleteCause::Cancelled { source },
        limit: None,
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("cancelled work has no proof"),
        |_, _, _| panic!("cancelled work has no counterexample"),
    )
    .expect("cancelled outcome settles");
    store_model_record_cancellation(&mut record, Some(snapshot));
    let diagnostic_stop = owner
        .retain(1)
        .expect_err("diagnostics observe the actual request cancellation without polling it");
    let cause = DiagnosticCause::from_native(DiagnosticStop::Budget(diagnostic_stop), None, &grant)
        .expect("move the original fixed native cause");
    let usage = owner.usage();
    record.load_buffering_diagnostics = Some(
        fsl_replay_base::shared_wire::diagnostic::RecordedDiagnosticStream::from_inline(
            DiagnosticWarningStream::Incomplete {
                warnings: vec![],
                cause,
                usage,
            },
        )
        .expect("zero-grant cancellation needs no shared allocation"),
    );
    let terminal =
        cancelled_model_terminal(record, RequestIndex::new(4), BackendId::new("en-1"), source);
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    ));
    let stream = terminal
        .load_buffering_diagnostics()
        .expect("cancellation cannot drop the stream");
    let DiagnosticWarningStream::Incomplete {
        warnings,
        cause,
        usage: actual,
    } = stream.native()
    else {
        panic!("a denied diagnostic charge cannot become complete");
    };
    assert!(warnings.is_empty());
    assert!(matches!(
        cause.native_stop(),
        Some(DiagnosticStop::Budget(BudgetStop::Cancelled(
            CancelCause::Requested
        )))
    ));
    assert_eq!(*actual, usage);
    assert_eq!(owner.usage(), usage);
    assert_eq!(usage.retained_bytes, 0);
}

#[trace("FR-226-AC-13", "FR-276-AC-4")]
#[test]
fn native_model_terminal_handoff_keeps_genuine_verdict_cancellation() {
    let caller = Cancel::new();
    caller.cancel(CancelCause::Requested);
    let source = caller.cause().expect("original verdict-phase denial");
    let outcome = ModelCheckOutcome::<ModelTransition>::Stopped {
        cause: IncompleteCause::Cancelled { source },
        limit: None,
        stats: RunStats::default(),
    };
    let mut request_owner = unlimited_test_output_owner();
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let mut eval = fsl_eval::context::EvalContext::route_root(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    let mut record = settle(
        outcome,
        &ModelCheckLimits::default(),
        &mut request_owner,
        &mut eval,
        |_, _, _| panic!("cancelled work produced no proof"),
        |_, _, _| panic!("cancelled work produced no counterexample"),
    )
    .expect("cancelled outcome settles");
    let snapshot = VerdictCancellation::capture(&caller);
    store_model_record_cancellation(&mut record, Some(snapshot));
    let terminal = model_terminal(record, RequestIndex::new(2), BackendId::new("en-1"))
        .expect("cancelled native settlement projects unchanged");
    assert!(matches!(
        terminal.value(),
        TerminalValue::Incomplete(IncompleteCause::Cancelled {
            source: CancelCause::Requested
        })
    ));
    assert_eq!(terminal.verdict_cancellation(), Some(snapshot));
    assert_eq!(
        terminal
            .verdict_cancellation()
            .expect("actual snapshot")
            .cause(),
        Some(CancelCause::Requested)
    );
    assert!(
        terminal.load_buffering_diagnostics().is_none(),
        "the model-only settlement has no protocol diagnostic producer"
    );
}
