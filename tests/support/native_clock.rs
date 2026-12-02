// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated Clock declarations and original allocator controls.

#[path = "ring_queue.rs"]
mod ring_queue;

pub use ring_queue::{key, node, CLOCKS};

/// Build actual checked Clock places over the shared imported model fixture.
pub fn checked() -> ring_queue::Checked {
    ring_queue::check_clock_refinement(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         invariant Stored using m on C::Call at current { ref(self.x) = ref(self.x) }
         function huge(): Integer pure { 340282366920938463463374607431768211457 }
         invariant Number using m on C::Call at current { huge() > 0 }",
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "the authenticated Clock fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, &refusal.at))
                .collect::<Vec<_>>()
        )
    })
}

/// The original native input document identity.
pub fn identity() -> fsl_semantics::model::observation::DocumentRef {
    fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "ordinary-native-clock".to_owned(),
    }
}

/// A complete original model snapshot; physical Clock fields carry no data.
pub fn snapshots() -> fsl_semantics::model::observation::DocumentProvision {
    use serde_json::json;
    std::collections::BTreeMap::from([(
        identity(),
        serde_json::to_vec(&json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":"ordinary-native-clock"},
            "observation":"current","model":{"identity":CLOCKS},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{
                "population":node(CLOCKS,"calls"),"complete":true,
                "objects":[{"key":"c1","type":node(CLOCKS,"Call"),"fields":{
                    "n":{"integer":"1"},"d":{"integer":"0"}
                }}]
            }]
        }))
        .expect("the native snapshot encodes"),
    )])
}

/// Permit the real reservation, then fail its original allocator request.
/// No reservation denial or synthetic construction failure is injected.
pub struct FailNativeAllocation;

impl filament_exact::Reservation for FailNativeAllocation {
    fn reserve(&mut self, bytes: usize) -> Result<(), filament_exact::ReservationDenied> {
        filament_exact::Reservation::reserve(
            &mut fsl_foundation::native_allocation::NoQuotaReservation,
            bytes,
        )?;
        fsv_failing_allocator::arm(0);
        Ok(())
    }
}
