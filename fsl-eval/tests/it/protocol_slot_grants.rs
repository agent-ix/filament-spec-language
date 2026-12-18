// SPDX-License-Identifier: AGPL-3.0-or-later
//! Contract tests of the v2 grants used by checked protocol-slot cursors.

use filament_exact::accounting_v2::{
    AdmissionResult, Counter, EventDescriptor, EventKind, EventLocus, PolicySelection,
    SelectedAccount,
};
use filament_exact::{Cancel, CancelCause, LimitKind, ScalarLimits};
use fsl_eval::execution::{grant_application, grant_dispatch, grant_visit, CheckedSpanCursor};
use fsl_semantics::check::SCALAR_LIMITS_UNLIMITED as UNLIMITED;
use ix_trace_rs::trace;

fn site(ordinal: u64) -> EventLocus {
    EventLocus::RoutePosition { route: 3, ordinal }
}

fn event(kind: EventKind, stream_ordinal: u64, position: u64) -> EventDescriptor {
    EventDescriptor {
        kind,
        stream_ordinal,
        phase_block: None,
        locus: site(position),
    }
}

fn account(limits: ScalarLimits, first: EventDescriptor) -> SelectedAccount {
    SelectedAccount::select(PolicySelection::V2, limits, first)
}

#[test]
#[trace("NFR-130-AC-4")]
fn resolved_request_bounds_flow_into_session_limits_without_a_fallback() {
    for resolved in [0, 1, 1_048_576, u64::MAX] {
        let limits = fsl_eval::execution::resolved_session_limits(resolved);
        assert_eq!(limits.live_occurrences, resolved);
        assert_eq!(limits.held, 0);
    }
}

#[test]
#[trace("NFR-009-AC-5")]
fn successive_slot_borrows_keep_the_paid_prefix_for_the_next_span() {
    let limits = ScalarLimits {
        work_units: 1,
        ..UNLIMITED
    };
    let mut shared = account(limits, event(EventKind::Span, 0, 10));
    let mut first = CheckedSpanCursor::for_body(site(10));
    first
        .enter_with_grant(&mut shared.cursor(), &site(11), || {
            event(EventKind::Span, 1, 20)
        })
        .expect("the first slot fits");

    let mut second = CheckedSpanCursor::for_body(site(20));
    let mut cursor = shared.cursor();
    let stop = second
        .enter_with_grant(&mut cursor, &site(21), || event(EventKind::Span, 2, 22))
        .expect_err("the first slot already used the shared allowance");
    let AdmissionResult::Denied(stop) = stop else {
        panic!("the next slot must deny on work, got {stop:?}");
    };
    assert_eq!(stop.event, event(EventKind::Span, 1, 20));
    assert_eq!(stop.denied.counter, Counter::Work);
    assert_eq!(
        (stop.denied.limit, stop.denied.consumed, stop.denied.next),
        (1, 1, 1)
    );
    assert_eq!(stop.paid, cursor.snapshot());

    let mut fresh = account(limits, event(EventKind::Span, 0, 20));
    let mut cursor = fresh.cursor();
    assert_eq!(cursor.snapshot().consumed(LimitKind::WorkUnits), Some(0));
    second
        .enter_with_grant(&mut cursor, &site(21), || event(EventKind::Span, 1, 22))
        .expect("the next slot fits as a fresh execution");
}

#[test]
#[trace("FR-276-AC-8")]
fn a_cancelled_child_continuation_retains_its_fixed_pending_position() {
    let handle = Cancel::new();
    let mut selected =
        account(UNLIMITED, event(EventKind::FunctionCall, 0, 10)).with_cancel(handle.clone());
    let fixed = event(EventKind::CollectionVisit, 1, 20);
    grant_application(&mut selected.cursor(), site(10), fixed.clone())
        .expect("the first call is paid");

    let mut resumed = selected.cursor();
    let paid = resumed.snapshot();
    handle.cancel(CancelCause::Deadline);
    let observed = resumed
        .observe_cancellation()
        .expect("cancellation at resume");
    assert_eq!(observed.pending, fixed);
    assert_eq!(observed.paid, paid);
    assert_eq!(observed.cause, CancelCause::Deadline);
    assert_eq!(
        grant_visit(&mut resumed, site(21), event(EventKind::Span, 2, 30)),
        Err(AdmissionResult::Cancelled(observed))
    );
    assert_eq!(resumed.snapshot().consumed(LimitKind::WorkUnits), Some(1));
}

#[test]
#[trace("FR-262-AC-16")]
fn straight_line_entries_stop_at_the_first_unpaid_span() {
    let root = event(EventKind::Span, 0, 0);
    let second = event(EventKind::Span, 1, 65);
    let continuation = event(EventKind::FunctionCall, 2, 66);
    for allowance in [1, 2, 3] {
        let mut selected = account(
            ScalarLimits {
                work_units: allowance,
                ..UNLIMITED
            },
            root.clone(),
        );
        let mut cursor = selected.cursor();
        let mut spans = CheckedSpanCursor::for_body(root.locus.clone());
        spans
            .enter_with_grant(&mut cursor, &site(1), || second.clone())
            .expect("the first span fits");
        for entry in 2..=64 {
            spans
                .enter_with_grant(&mut cursor, &site(entry), || {
                    panic!("entry {entry} must stay in the paid span")
                })
                .expect("the paid span covers the entry");
        }
        assert_eq!(cursor.snapshot().consumed(LimitKind::WorkUnits), Some(1));

        let result = spans.enter_with_grant(&mut cursor, &site(65), || continuation.clone());
        if allowance == 1 {
            let Err(AdmissionResult::Denied(stop)) = result else {
                panic!("the second span must deny on work, got {result:?}");
            };
            assert_eq!(stop.event, second);
            assert_eq!(stop.denied.counter, Counter::Work);
            assert_eq!(stop.paid, cursor.snapshot());
            assert_eq!(cursor.snapshot().consumed(LimitKind::WorkUnits), Some(1));
        } else {
            result.expect("the second span fits");
            assert_eq!(cursor.snapshot().consumed(LimitKind::WorkUnits), Some(2));
        }
    }
}

#[test]
#[trace("FR-262-AC-17")]
fn dispatch_checks_candidate_size_then_pays_once_before_the_selected_call() {
    let first = event(EventKind::Dispatch, 0, 10);
    let next = event(EventKind::FunctionCall, 1, 20);
    let mut short_size = account(
        ScalarLimits {
            work_units: 0,
            value_occurrences: 1,
            ..UNLIMITED
        },
        first.clone(),
    );
    let stop = grant_dispatch(&mut short_size.cursor(), site(10), next.clone(), 2)
        .expect_err("neither limit admits the dispatch");
    let AdmissionResult::Denied(stop) = stop else {
        panic!("the dispatch must deny on size, got {stop:?}");
    };
    assert_eq!(stop.event, first);
    assert_eq!(
        stop.denied.counter,
        Counter::Size(LimitKind::ValueOccurrences)
    );
    assert_eq!(stop.paid.consumed(LimitKind::WorkUnits), Some(0));

    let mut short_work = account(
        ScalarLimits {
            work_units: 1,
            ..UNLIMITED
        },
        first,
    );
    let mut cursor = short_work.cursor();
    grant_dispatch(&mut cursor, site(10), next.clone(), 2).expect("one W funds dispatch");
    let stop = grant_application(&mut cursor, site(20), event(EventKind::Span, 2, 30))
        .expect_err("the selected body needs its own application grant");
    let AdmissionResult::Denied(stop) = stop else {
        panic!("the call must deny on work, got {stop:?}");
    };
    assert_eq!(stop.event, next);
    assert_eq!(stop.denied.counter, Counter::Work);
    assert_eq!(stop.paid.consumed(LimitKind::WorkUnits), Some(1));
}
