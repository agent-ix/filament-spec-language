// SPDX-License-Identifier: AGPL-3.0-or-later
//! A bound, the deadline or a cancellation stops a request read; it is never a
//! refusal of the document and never a value.

use super::*;
use crate::route::{route_bounds, route_exec, test_limits};
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

fn stopped(result: Result<Rational, ClauseReadError>) -> Box<StopRecord> {
    match result {
        Err(ClauseReadError::Stopped(record)) => record,
        other => panic!("expected a stop, got {other:?}"),
    }
}

/// A rational within the limits reads, and one more digit than the limit
/// allows stops with the value limit and the size that did not fit.
#[trace("FR-286-AC-5")]
#[test]
fn a_rational_one_digit_over_the_limit_stops_and_one_at_it_reads() {
    let limits = ValueLimits {
        decimal_digits: 3,
        ..test_limits()
    };
    let bounds = route_bounds(limits, &Cancel::new());
    let exec = route_exec(&bounds);
    assert!(exact_rational("123/7", "stamp", &exec).is_ok());
    let record = stopped(exact_rational("1234/7", "stamp", &exec));
    assert_eq!(record.cause, StopCause::ValueLimit);
    assert_eq!(record.setting, Some("value.decimal_digits"));
    assert_eq!(record.bound, Some(3));
}

/// A deadline or a cancellation observed while reading is a stop with its own
/// cause, not a malformed rational.
#[trace("FR-286-AC-5")]
#[test]
fn a_cancelled_read_is_stopped_with_its_observed_cause() {
    for (cause, expected) in [
        (CancelCause::Deadline, StopCause::Deadline),
        (CancelCause::Requested, StopCause::Cancelled),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let bounds = route_bounds(test_limits(), &cancel);
        let exec = route_exec(&bounds);
        let record = stopped(exact_rational("1/3", "stamp", &exec));
        assert_eq!(record.cause, expected);
        assert_eq!(
            record.setting,
            (cause == CancelCause::Deadline).then_some("evaluation.deadline_ms")
        );
        assert_eq!(record.bound, None);
    }
}

/// An unrecordable physical stop remains a kernel stop, not an invalid member.
#[trace("FR-286-AC-5")]
#[test]
fn an_unrecordable_physical_stop_is_preserved() {
    let bounds = route_bounds(test_limits(), &Cancel::new());
    let exec = route_exec(&bounds);
    let error = super::read_stop(
        &exec,
        "stamp",
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: 17,
        }),
    );
    assert!(
        matches!(
            &error,
            ClauseReadError::KernelStop(filament_exact::Stop::Physical(
                filament_exact::PhysicalStop::Allocation {
                    requested_bytes: 17
                }
            ))
        ),
        "the original physical Stop must remain visible: {error:?}"
    );
}

/// A spelling that is not canonical is the document's refusal, which a stop
/// never replaces.
#[trace("FR-286-AC-5")]
#[test]
fn a_noncanonical_rational_is_a_refusal_not_a_stop() {
    let bounds = route_bounds(test_limits(), &Cancel::new());
    let exec = route_exec(&bounds);
    assert!(matches!(
        exact_rational("01/3", "stamp", &exec),
        Err(ClauseReadError::Invalid(_))
    ));
}
