// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker preserves route cancellation and typed kernel stops.

use filament_exact::{Cancel, CancelCause, LimitKind, Needed, PhysicalStop, Stop};
use fsl_foundation::stop_record::StopCause;
use fsl_replay_spine::route::{route_bounds, route_ctx, test_limits};

fn route_exec(bounds: &filament_exact::Bounds) -> fsl_eval::context::EvalContext<'_> {
    route_ctx(bounds, filament_eval::StorageLimits::default())
}
use ix_trace_rs::trace;

use super::admit_visit;
use crate::plan_certificate::RuleStop;

#[test]
#[trace("FR-286-AC-5", "FR-620-AC-6")]
fn a_cancel_or_deadline_stops_a_visit_with_its_observed_cause() {
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        let bounds = route_bounds(test_limits(), &cancel);
        let exec = route_exec(&bounds);
        admit_visit(&exec).expect("not yet cancelled");
        cancel.cancel(cause);
        match RuleStop::from(admit_visit(&exec).expect_err("cancelled")) {
            RuleStop::Cancelled(observed) => assert_eq!(observed, cause),
            other => panic!("cancellation is reported directly, not as {other:?}"),
        }
    }
}

#[test]
#[trace("FR-286-AC-5")]
fn a_kernel_stop_keeps_its_own_kind() {
    let bounds = route_bounds(test_limits(), &Cancel::new());
    let exec = route_exec(&bounds);

    let over = RuleStop::from_stop(
        &exec,
        Stop::ValueLimit {
            limit: LimitKind::ValueOccurrences,
            bound: 8,
            needed: Needed::Exact(9),
        },
    );
    let RuleStop::Stopped(record) = over else {
        panic!("a value limit is a bound stop");
    };
    assert_eq!(record.cause, StopCause::ValueLimit);
    assert_eq!(record.bound, Some(8));

    let cancelled = RuleStop::from_stop(
        &exec,
        Stop::Cancelled {
            cause: CancelCause::Deadline,
        },
    );
    assert!(matches!(
        cancelled,
        RuleStop::Cancelled(CancelCause::Deadline)
    ));

    let allocation = RuleStop::from_stop(
        &exec,
        Stop::Physical(PhysicalStop::Allocation { requested_bytes: 64 }),
    );
    assert!(matches!(allocation, RuleStop::NativeConstruction(_)));
}
