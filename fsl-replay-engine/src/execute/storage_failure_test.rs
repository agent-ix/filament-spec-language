// SPDX-License-Identifier: AGPL-3.0-or-later
/// A membership query stopped by storage settles `resource_exhausted` with the
/// allocator-denial or size-overflow cause, carrying the original physical stop:
/// never a configured limit, and never an `Input` wrong-value-kind refusal.
#[test]
fn storage_failure_settles_resource_exhausted_with_its_cause() {
    use filament_exact::{Needed, PhysicalStop, Stop};
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let ctx = fsl_eval::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits::default(),
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    );
    for (stop, cause) in [
        (
            Stop::Physical(PhysicalStop::Allocation { requested_bytes: 6 }),
            "allocation-failed",
        ),
        (
            Stop::Physical(PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }),
            "reservation-size-overflow",
        ),
    ] {
        let refusal = call_failure_to_replay_refusal(
            CallFailure::Storage {
                parameter: 3,
                stop: stop.clone(),
            },
            &ctx,
        );
        assert_eq!(refusal.code(), Code::ResourceExhausted);
        assert_eq!(refusal.cause(), Some(cause));
        let ReplayRefusal::ValueMaterialization(carried) = refusal else {
            panic!("a storage failure must remain a typed stop");
        };
        assert_eq!(carried, stop);
    }
}
