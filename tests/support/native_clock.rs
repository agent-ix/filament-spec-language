// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authenticated Clock declarations and original allocator controls.
#![allow(
    dead_code,
    reason = "the shared fixture exposes builders used by separate integration test binaries"
)]

#[path = "ring_queue.rs"]
pub(super) mod ring_queue;

#[allow(
    unused_imports,
    reason = "the fsl-eval integration fixture uses the shared declaration-key helper"
)]
pub(crate) use ring_queue::{key, node, CLOCKS};

/// Build actual checked Clock places over the shared imported model fixture.
pub(crate) fn checked() -> ring_queue::Checked {
    checked_clock_declarations(
        "invariant Stored using m on C::Call at current { ref(self.x) = ref(self.x) }",
    )
}

/// The original Clock body after a genuine function-call precharge.
pub(crate) fn checked_precharged() -> ring_queue::Checked {
    checked_clock_declarations(
        "function ready(): Boolean pure { true }
         invariant Stored using m on C::Call at current { ready() and ref(self.x) = ref(self.x) }",
    )
}

fn checked_clock_declarations(declarations: &str) -> ring_queue::Checked {
    let text = format!(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         {declarations}"
    );
    ring_queue::check_clock_refinement(&text).unwrap_or_else(|refusals| {
        panic!(
            "the authenticated Clock fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, &refusal.at))
                .collect::<Vec<_>>()
        )
    })
}

/// A valid source Integer literal, which the selected native owner stores inline.
pub(crate) fn checked_with_inline_integer() -> ring_queue::Checked {
    ring_queue::check_clock_refinement(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         function inline_integer(): Integer pure { 1 }
         invariant Literal using m on C::Call at current { inline_integer() > 0 }",
    )
    .unwrap_or_else(|refusals| {
        panic!(
            "the inline Integer fixture checks: {:?}",
            refusals
                .iter()
                .map(|refusal| (&refusal.refusal, &refusal.at))
                .collect::<Vec<_>>()
        )
    })
}

/// Build a required heap-integer fixture for observation-backed copies.
pub(crate) fn checked_with_heap_integer() -> ring_queue::Checked {
    ring_queue::check_clock_refinement_with_heap_integer(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         invariant Stored using m on C::Call at current { ref(self.x) = ref(self.x) }
         function ready(): Boolean pure { true }
         invariant Number using m on C::Call at current { ready() and self.heap > 0 }",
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

/// Build the optional heap-integer cases in a separate checked graph.
pub(crate) fn checked_optional() -> ring_queue::Checked {
    ring_queue::check_clock_refinement_with_optional_heap_integer(
        "dimension Time;
         unit s : Time = rational(1, 1);
         unit ms : Time = rational(1, 1000) * s;
         time C dense unit ms;
         function ready(): Boolean pure { true }
         invariant OptionalNumber using m on C::Call at current {
             present(self.optionalHeap) implies
                 (ready() and value(self.optionalHeap) > 0)
         }
         invariant OptionalAbsent using m on C::Call at current {
             ready() and not present(self.optionalHeap)
         }",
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
pub(crate) fn identity() -> fsl_semantics::model::observation::DocumentRef {
    fsl_semantics::model::observation::DocumentRef {
        authority: "test".to_owned(),
        identity: "ordinary-native-clock".to_owned(),
    }
}

/// A complete original snapshot with only the clock fields.
pub(crate) fn snapshots() -> fsl_semantics::model::observation::DocumentProvision {
    snapshot(false, false, None)
}

/// The required heap Integer observation used by the copy-failure control.
pub(crate) fn snapshots_with_required_heap() -> fsl_semantics::model::observation::DocumentProvision
{
    snapshot(true, false, None)
}

/// The required heap Integer together with a present optional heap Integer.
pub(crate) fn snapshots_with_optional_integer(
) -> fsl_semantics::model::observation::DocumentProvision {
    snapshots_with_optional_heap(Some(serde_json::json!({
        "present":{"integer":"340282366920938463463374607431768211457"}
    })))
}

/// The original model snapshot with a caller-selected optional Integer slot.
pub(crate) fn snapshots_with_optional_heap(
    optional_heap: Option<serde_json::Value>,
) -> fsl_semantics::model::observation::DocumentProvision {
    snapshot(true, true, optional_heap)
}

fn snapshot(
    include_heap: bool,
    include_optional_heap: bool,
    optional_heap: Option<serde_json::Value>,
) -> fsl_semantics::model::observation::DocumentProvision {
    use serde_json::json;
    let mut fields = json!({"n":{"integer":"1"},"d":{"integer":"0"}});
    if include_heap {
        fields["heap"] = json!({"integer":"340282366920938463463374607431768211457"});
    }
    if include_optional_heap {
        fields["optionalHeap"] = optional_heap.unwrap_or_else(|| json!({"absent": {}}));
    }
    std::collections::BTreeMap::from([(
        identity(),
        serde_json::to_vec(&json!({
            "format":"filament.state.snapshot/v1",
            "identity":{"authority":"test","identity":"ordinary-native-clock"},
            "observation":"current","model":{"identity":CLOCKS},
            "anchor":{"kind":"initialization","name":"start"},
            "populations":[{
                "population":node(CLOCKS,"calls"),"complete":true,
                "objects":[{"key":"c1","type":node(CLOCKS,"Call"),"fields":fields}]
            }]
        }))
        .expect("the native snapshot encodes"),
    )])
}

/// Permit the real reservation, then fail its original allocator request.
/// No reservation denial or synthetic construction failure is injected.
pub(crate) struct FailNativeAllocation;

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

/// The authenticated Clock fixture's model with `declarations` after its
/// time declarations, checked.
pub(crate) fn checked_with(declarations: &str) -> ring_queue::Checked {
    checked_clock_declarations(declarations)
}
