// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local timed-loop admission under the worker's original request scope.

use super::*;
use filament_exact::{
    Cancel, CancelCause, Charge, ChargePoint, LimitKind, Meter, ReservationDenied, WorkScope,
};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelKeyBudget, ModelKeyError};

struct Budget {
    meter: Meter,
    storage: usize,
    bound: usize,
}
impl Budget {
    fn new(scope: &WorkScope) -> Self {
        Self {
            meter: scope.meter(),
            storage: 0,
            bound: usize::MAX,
        }
    }
}
impl filament_exact::Reservation for Budget {
    fn reserve(&mut self, bytes: usize) -> Result<(), ReservationDenied> {
        self.storage = self
            .storage
            .checked_add(bytes)
            .filter(|bytes| *bytes <= self.bound)
            .ok_or(ReservationDenied)?;
        Ok(())
    }
}
impl filament_exact::IntegerDecimalBudget for Budget {
    fn work(&mut self, units: u64) -> Result<(), ReservationDenied> {
        self.meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(units)))
            .map_err(|_| ReservationDenied)
    }
}
impl ModelKeyBudget for Budget {
    fn integer(&mut self, value: &Integer) -> Result<(), ReservationDenied> {
        self.meter
            .charge(
                Charge::new(ChargePoint::GraphResultRetain)
                    .size(LimitKind::IntegerBits, value.magnitude_bits()),
            )
            .map_err(|_| ReservationDenied)
    }
}

/// The plan adapter pays native clock-count scratch on its original session,
/// including every live/absent optional slot, without renewing spent work.
#[trace("FR-1012-AC-19", "FR-204-AC-45")]
#[test]
fn paid_plan_tail_counts_optional_clocks_on_the_original_session() {
    use fsl_eval::automaton::{policy_plan_tail_diverges, policy_timed_initial, PolicyStateError};
    let world = option_sequence_world(&[], "");
    let held = ModelSystem::new(model_request(&world, &["c"], 1_000_000, METER))
        .expect("the original model request admits");
    held.share_evaluation_meter(METER);
    let timed = TimedSystem::new(&held, "M").expect("the original native timed subject");
    let initial = policy_timed_initial(&timed)
        .expect("original admission")
        .expect("original initial domain");
    assert_eq!(initial.len(), 7);
    let before = held.evaluation_meter().consumed(LimitKind::ResultUnits);
    for state in &initial {
        let bits = option_bits(state);
        assert_eq!(
            timed.live_clocks(state.discrete()),
            3 + bits.iter().filter(|present| **present).count() as u64,
            "Call.x and Timer.x/y remain live alongside present optional slots",
        );
        assert!(policy_plan_tail_diverges(&timed, state)
            .expect("same original admission")
            .expect("native bounds and quiescence decide"));
    }
    assert!(held.evaluation_meter().consumed(LimitKind::ResultUnits) > before);
    {
        let mut meter = held.evaluation_meter();
        let remaining = METER.work_units - meter.consumed(LimitKind::WorkUnits);
        meter
            .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
            .expect("consume the original remaining work");
    }
    let stopped = policy_plan_tail_diverges(&timed, &initial[0]);
    assert!(
        matches!(&stopped, Err(PolicyStateError::Accounting(original))
            if original.limit_kind == LimitKind::WorkUnits && original.limit == METER.work_units),
        "{stopped:?}",
    );
    assert_eq!(
        held.evaluation_meter().consumed(LimitKind::WorkUnits),
        METER.work_units,
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_local_loops_preserve_all_seven_optional_sequence_presence_cases() {
    let world = option_sequence_world(
        &[],
        "time invariant All when { forall(e in self.q : present(e)) } { self.x <= 5 ms }\n\
         urgent Due when { exists(e in self.q : present(e)) };\n",
    );
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .expect("the worker uses the one original scope");
    let timed = TimedSystem::new(&held, "M").expect("checked timed subject");
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs");
    assert_eq!(
        initial.len(),
        7,
        "empty, two one-bit and four two-bit cases"
    );
    let mut budget = Budget::new(&scope);
    let before = scope.consumed_work();
    for state in &initial {
        let bits = option_bits(state);
        let presence = timed
            .place_presences_with_budget(
                state.discrete().state(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            )
            .expect("ordinary presence buffers are paid");
        let q = presence
            .slots
            .iter()
            .find(|((_, name), _)| name == "q")
            .map(|(_, bits)| bits)
            .expect("q's real presence vector");
        assert_eq!(q, &bits);
        for place in timed.places() {
            let live = timed
                .live_with_budget(
                    place,
                    state.discrete(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .expect("the same owner admits local liveness work");
            assert_eq!(
                live,
                timed.live(place, state.discrete()),
                "same existing live-place relation"
            );
            if timed.model().clock(place.clock()).expect("a clock").name() == "q" {
                let [slot] = place.slots() else {
                    panic!("q has exactly one slot dimension");
                };
                assert_eq!(
                    live,
                    bits.get(*slot).copied().unwrap_or(false),
                    "q bit or absent slot"
                );
            }
        }
        let bounds = timed
            .invariants_with_budget(
                state.discrete(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            )
            .expect("original admission")
            .expect("defined predicate");
        assert_eq!(
            bounds.iter().any(|bound| bound.bound() == &exact(5, 1)),
            bits.iter().all(|bit| *bit),
            "universal presence, {bits:?}"
        );
        let urgent = timed
            .is_urgent_with_budget(
                state.discrete(),
                IdentityLimits::default(),
                &mut budget,
                &cancel,
            )
            .expect("original admission")
            .expect("defined urgency");
        assert_eq!(
            urgent,
            bits.iter().any(|bit| *bit),
            "existential presence, {bits:?}"
        );
        assert_eq!(
            urgent,
            timed.is_urgent(state.discrete()).expect("legacy urgency")
        );
        assert_eq!(
            bounds,
            timed.invariants(state.discrete()).expect("legacy bounds")
        );
        assert_eq!(
            timed
                .is_quiescent_with_budget(
                    state.discrete(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .expect("one original admission")
                .expect("defined quiescence"),
            timed
                .is_quiescent(state.discrete())
                .expect("legacy quiescence")
        );
    }
    assert!(
        budget.storage > 0,
        "real local map/vector/reference payloads were reserved"
    );
    assert!(
        scope.consumed_work() > before,
        "local and scalar work share the original scope"
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_local_loops_honor_spent_storage_work_and_cancellation_prefixes() {
    for mode in 0..3 {
        let world = option_sequence_world(
            &[],
            "time invariant All when { forall(e in self.q : present(e)) } { self.x <= 5 ms }\n\
             urgent Due when { exists(e in self.q : present(e)) };\n",
        );
        let scope = WorkScope::new(METER);
        let cancel = Cancel::new();
        let held = ModelSystem::new_probability_worker(
            model_request(&world, &["c"], 1_000_000, METER),
            scope.clone(),
            &cancel,
        )
        .expect("setup under the original scope");
        let timed = TimedSystem::new(&held, "M").expect("checked timed subject");
        let state = timed
            .initial()
            .expect("the fixture initial domain constructs")
            .pop()
            .expect("a nonempty real q");
        let mut budget = Budget::new(&scope);
        budget.storage = 17;
        if mode == 0 {
            budget.bound = 17;
        }
        if mode == 1 {
            let remaining = METER.work_units - scope.consumed_work();
            scope
                .meter()
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::from(remaining)))
                .expect("consume the actual remaining original entitlement");
            assert_eq!(scope.consumed_work(), METER.work_units);
        }
        if mode == 2 {
            cancel.cancel(CancelCause::Deadline);
        }
        let expected = if mode == 2 {
            ModelKeyError::Cancelled(CancelCause::Deadline)
        } else {
            ModelKeyError::Denied
        };
        assert_eq!(
            timed
                .place_presences_with_budget(
                    state.discrete().state(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .unwrap_err(),
            expected
        );
        assert_eq!(
            timed
                .invariants_with_budget(
                    state.discrete(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .unwrap_err(),
            expected
        );
        assert_eq!(
            timed
                .is_urgent_with_budget(
                    state.discrete(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .unwrap_err(),
            expected
        );
        assert_eq!(
            timed
                .is_urgent_with_steps_and_budget(
                    state.discrete(),
                    &[],
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .unwrap_err(),
            expected
        );
        assert_eq!(
            timed
                .is_quiescent_with_budget(
                    state.discrete(),
                    IdentityLimits::default(),
                    &mut budget,
                    &cancel,
                )
                .unwrap_err(),
            expected
        );
        if mode != 0 {
            assert_eq!(
                timed
                    .live_with_budget(
                        &timed.places()[0],
                        state.discrete(),
                        IdentityLimits::default(),
                        &mut budget,
                        &cancel,
                    )
                    .unwrap_err(),
                expected
            );
        }
        assert_eq!(
            budget.storage, 17,
            "denial precedes the first new local buffer"
        );
        if mode == 1 {
            assert_eq!(scope.consumed_work(), METER.work_units);
        }
    }
}

#[trace("FR-204-AC-45", "FR-231-AC-2")]
#[test]
fn paid_urgency_reuses_complete_steps_and_preserves_rpc_waiting_urgency() {
    let world = world(&rpc_unit(4, "urgent Eager when { self.phase = 1 };"));
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M").expect("checked timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial()
            .expect("the fixture initial domain constructs")
            .remove(0),
    );
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send)
        .expect("send at zero");
    let waiting = behaviour.last().state();
    let mut budget = Budget::new(&scope);
    let steps = timed
        .guarded_expansion_with_budget(
            waiting.discrete(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("original expansion admission")
        .expect("complete guarded expansion");
    assert!(steps.undefined.is_none() && steps.refused.is_none());
    assert!(timed
        .is_urgent_with_steps_and_budget(
            waiting.discrete(),
            &steps.steps,
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("same original admission")
        .expect("defined urgency"));
    assert!(timed
        .delay(waiting, &exact(1, 1000))
        .expect("legacy delay classifier")
        .is_none());
}

fn undefined_urgency_world(bounded: bool) -> World {
    let bound = if bounded {
        "time invariant Initial when { self.phase = 0 } { self.x <= 1 ms }"
    } else {
        ""
    };
    let extra = format!(
        "function quotient using v(divisor: Integer): Integer pure {{ 2 div divisor }}\n\
         {bound}\n\
         urgent Undefined when {{ quotient(self.phase) > 0 }};"
    );
    try_world_of_mode(
        rpc_document(true),
        "profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &rpc_unit(4, &extra),
        json!([{
            "key": "c", "type": ident("Call"), "fields": initial_fields(json!({})),
        }]),
        CheckMode::Kernel,
    )
    .unwrap_or_else(|refusals| {
        panic!("the undefined predicate checks in Kernel mode: {refusals:?}")
    })
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_urgency_retains_the_original_undefined_predicate_stop() {
    let world = undefined_urgency_world(false);
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M").expect("the predicate is checked, not evaluated");
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    let original = timed
        .is_urgent(initial.discrete())
        .expect_err("phase zero is an undefined integer divisor");
    assert!(matches!(&original, TimedStop::Undecided(reading) if reading.cause.is_some()));
    let mut budget = Budget::new(&scope);
    let paid = timed
        .is_urgent_with_budget(
            initial.discrete(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("sufficient original admission")
        .expect_err("a semantic undefined read remains a timed predicate stop");
    let (TimedStop::Undecided(paid), TimedStop::Undecided(original)) = (paid, original) else {
        panic!("both paths must retain the original undefined predicate stop");
    };
    assert_eq!(
        paid, original,
        "site, object, cause and location survive admission adapters"
    );
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_quiescence_keeps_the_invariant_short_circuit_before_undefined_urgency() {
    let world = undefined_urgency_world(true);
    let scope = WorkScope::new(METER);
    let cancel = Cancel::new();
    let held = ModelSystem::new_probability_worker(
        model_request(&world, &["c"], 1_000_000, METER),
        scope.clone(),
        &cancel,
    )
    .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M").expect("checked timed subject");
    let state = timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    assert!(
        matches!(
            timed.is_urgent(state.discrete()),
            Err(TimedStop::Undecided(_))
        ),
        "reading urgency by itself really is undefined"
    );
    let mut budget = Budget::new(&scope);
    assert!(!timed
        .is_quiescent_with_budget(
            state.discrete(),
            IdentityLimits::default(),
            &mut budget,
            &cancel,
        )
        .expect("original admission")
        .expect("the applying bound settles non-quiescence first"));
    assert!(!timed
        .is_quiescent(state.discrete())
        .expect("same legacy short circuit"));
}
