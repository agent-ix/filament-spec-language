// SPDX-License-Identifier: AGPL-3.0-or-later
/// A membership query stopped by storage settles as a typed storage stop,
/// preserving whether allocation or capacity was the cause.
#[test]
fn storage_failure_settles_resource_exhausted_with_its_cause() {
    use filament_exact::{Needed, PhysicalStop, Stop};
    use fsl_foundation::stop_record::{StopCause, StopUnit};
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let ctx = fsl_eval::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    for (stop, needed) in [
        (
            Stop::Physical(PhysicalStop::Allocation { requested_bytes: 6 }),
            Needed::Exact(6),
        ),
        (
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
            Needed::Unrepresentable,
        ),
    ] {
        let refusal = call_failure_to_replay_refusal(
            CallFailure::Storage { parameter: 3, stop },
            &ctx,
        );
        assert_eq!(refusal.code(), Code::ResourceExhausted);
        let ReplayRefusal::Stopped(record) = refusal else {
            panic!("a storage failure must remain a typed stop");
        };
        assert_eq!(record.cause, StopCause::StorageLimit);
        assert_eq!(record.needed.map(|needed| needed.amount), Some(needed));
        assert_eq!(record.needed.map(|needed| needed.unit), Some(StopUnit::Bytes));
    }
}
