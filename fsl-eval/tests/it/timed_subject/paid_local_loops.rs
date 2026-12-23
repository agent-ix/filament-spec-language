// SPDX-License-Identifier: AGPL-3.0-or-later
//! Local timed-loop admission under the worker's original request scope.

use super::*;
use filament_exact::{CancelCause, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::ModelKeyError;
use fsl_semantics::model::object_environment::{ClockSlotKey, ClockSlotObservation};

#[trace("FR-204-AC-45")]
#[test]
fn paid_local_loops_preserve_all_seven_optional_sequence_presence_cases() {
    let world = option_sequence_world(
        &[],
        "time invariant All when { forall(e in self.q : present(e)) } { self.x <= 5 ms }\n\
         urgent Due when { exists(e in self.q : present(e)) };\n",
    );
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .expect("the worker uses the one original scope");
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("checked timed subject");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture initial domain constructs");
    assert_eq!(
        initial.len(),
        7,
        "empty, two one-bit and four two-bit cases"
    );
    for state in &initial {
        let bits = option_bits(state);
        let presence = timed
            .place_presences_with_budget(state.discrete().state(), IdentityLimits::default(), &ctx)
            .expect("ordinary presence buffers are paid");
        let q = presence
            .slots
            .iter()
            .find_map(|(key, observation)| match (key, observation) {
                (ClockSlotKey::Member(_, name), ClockSlotObservation::OptionalBits(bits))
                    if name == "q" =>
                {
                    Some(bits)
                }
                _ => None,
            })
            .expect("q's real presence vector");
        assert_eq!(q, &bits);
        for place in timed.places() {
            let live = timed
                .live_with_budget(place, state.discrete(), IdentityLimits::default(), &ctx)
                .expect("the same owner admits local liveness work");
            assert_eq!(
                live,
                timed
                    .live(place, state.discrete(), &crate::ctx())
                    .expect("admitted"),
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
            .invariants_with_budget(state.discrete(), IdentityLimits::default(), &mut ctx)
            .expect("original admission")
            .expect("defined predicate");
        assert_eq!(
            bounds.iter().any(|bound| bound.bound() == &exact(5, 1)),
            bits.iter().all(|bit| *bit),
            "universal presence, {bits:?}"
        );
        let urgent = timed
            .is_urgent_with_budget(state.discrete(), IdentityLimits::default(), &mut ctx)
            .expect("original admission")
            .expect("defined urgency");
        assert_eq!(
            urgent,
            bits.iter().any(|bit| *bit),
            "existential presence, {bits:?}"
        );
        assert_eq!(
            urgent,
            timed
                .is_urgent(state.discrete(), &mut crate::ctx())
                .expect("legacy urgency")
        );
        assert_eq!(
            crate::parts_view(std::slice::from_ref(&bounds)),
            crate::parts_view(std::slice::from_ref(
                &timed
                    .invariants(state.discrete(), &mut crate::ctx())
                    .expect("legacy bounds")
            ))
        );
        assert_eq!(
            timed
                .is_quiescent_with_budget(state.discrete(), IdentityLimits::default(), &mut ctx,)
                .expect("one original admission")
                .expect("defined quiescence"),
            timed
                .is_quiescent(state.discrete(), &mut crate::ctx())
                .expect("legacy quiescence")
        );
    }
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_local_loops_honor_a_starved_builder_and_a_cancellation() {
    for cancelled in [false, true] {
        let world = option_sequence_world(
            &[],
            "time invariant All when { forall(e in self.q : present(e)) } { self.x <= 5 ms }\n\
             urgent Due when { exists(e in self.q : present(e)) };\n",
        );
        let mut ctx = crate::ctx();
        let held =
            ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
                .expect("setup under the original scope");
        let timed = TimedSystem::new(&held, "M", &ctx).expect("checked timed subject");
        let state = timed
            .initial(&ctx)
            .expect("the fixture initial domain constructs")
            .pop()
            .expect("a nonempty real q");
        let bounds = if cancelled {
            crate::support::route::cancelled(CancelCause::Deadline)
        } else {
            crate::support::route::bounds()
        };
        let mut query = if cancelled {
            crate::support::route::root(&bounds)
        } else {
            paid_initial::starved(&bounds)
        };
        let refused = |error: ModelKeyError| {
            if cancelled {
                matches!(error, ModelKeyError::Stopped(record)
                    if record.cause == fsl_foundation::stop_record::StopCause::Deadline)
            } else {
                paid_initial::workspace_refused(&error)
            }
        };
        assert!(refused(
            timed
                .place_presences_with_budget(
                    state.discrete().state(),
                    IdentityLimits::default(),
                    &query,
                )
                .unwrap_err()
        ));
        assert!(nested_refused(
            timed.invariants_with_budget(state.discrete(), IdentityLimits::default(), &mut query),
            cancelled,
        ));
        assert!(nested_refused(
            timed.is_urgent_with_budget(state.discrete(), IdentityLimits::default(), &mut query),
            cancelled,
        ));
        assert!(nested_refused(
            timed.is_urgent_with_steps_and_budget(
                state.discrete(),
                &[],
                IdentityLimits::default(),
                &mut query,
            ),
            cancelled,
        ));
        assert!(nested_refused(
            timed.is_quiescent_with_budget(state.discrete(), IdentityLimits::default(), &mut query),
            cancelled,
        ));
        if cancelled {
            assert!(refused(
                timed
                    .live_with_budget(
                        &timed.places()[0],
                        state.discrete(),
                        IdentityLimits::default(),
                        &query,
                    )
                    .unwrap_err()
            ));
        }
    }
}

#[trace("FR-204-AC-45", "FR-231-AC-2")]
#[test]
fn paid_urgency_reuses_complete_steps_and_preserves_rpc_waiting_urgency() {
    let world = world(&rpc_unit(4, "urgent Eager when { self.phase = 1 };"));
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("checked timed subject");
    let mut behaviour = TimedBehaviour::new(
        timed
            .initial(&crate::ctx())
            .expect("the fixture initial domain constructs")
            .remove(0),
        &crate::ctx(),
    )
    .expect("admitted");
    let send = transition(&timed, &behaviour, "send");
    behaviour
        .advance(&timed, &exact(0, 1), &send, &mut crate::ctx())
        .expect("send at zero");
    let waiting = behaviour.last().state();
    let steps = timed
        .guarded_expansion_with_budget(waiting.discrete(), IdentityLimits::default(), &mut ctx)
        .expect("original expansion admission")
        .expect("complete guarded expansion");
    assert!(steps.undefined.is_none() && steps.refused.is_none());
    assert!(timed
        .is_urgent_with_steps_and_budget(
            waiting.discrete(),
            &steps.steps,
            IdentityLimits::default(),
            &mut ctx,
        )
        .expect("same original admission")
        .expect("defined urgency"));
    assert!(timed
        .delay(waiting, &exact(1, 1000), &mut crate::ctx())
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
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M", &crate::ctx())
        .expect("the predicate is checked, not evaluated");
    let initial = timed
        .initial(&crate::ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let original = timed
        .is_urgent(initial.discrete(), &mut crate::ctx())
        .expect_err("phase zero is an undefined integer divisor");
    assert!(matches!(&original, TimedStop::Undecided(reading) if reading.cause.is_some()));
    let paid = timed
        .is_urgent_with_budget(initial.discrete(), IdentityLimits::default(), &mut ctx)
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
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .expect("original scoped worker");
    let timed = TimedSystem::new(&held, "M", &crate::ctx()).expect("checked timed subject");
    let state = timed
        .initial(&crate::ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    assert!(
        matches!(
            timed.is_urgent(state.discrete(), &mut crate::ctx()),
            Err(TimedStop::Undecided(_))
        ),
        "reading urgency by itself really is undefined"
    );
    assert!(!timed
        .is_quiescent_with_budget(state.discrete(), IdentityLimits::default(), &mut ctx,)
        .expect("original admission")
        .expect("the applying bound settles non-quiescence first"));
    assert!(!timed
        .is_quiescent(state.discrete(), &mut crate::ctx())
        .expect("same legacy short circuit"));
}

/// Whether a paid query refused with the builder's workspace or, with
/// `cancelled`, the deadline; the refusal surfaces either as the identity
/// error or as the query's own stop.
fn nested_refused<T>(
    result: Result<Result<T, fsl_eval::simulation::model::TimedStop>, ModelKeyError>,
    cancelled: bool,
) -> bool {
    use fsl_eval::simulation::model::TimedStop;
    match result {
        Err(ModelKeyError::Stopped(stop)) => {
            paid_initial::kernel_refused(Some(&stop), cancelled)
        }
        Ok(Err(TimedStop::PredicateStopped(stop))) => {
            let record = fsl_eval::simulation::ExpansionFailure::from_stop(stop);
            paid_initial::kernel_refused(record.stop_record(), cancelled)
        }
        Ok(Err(TimedStop::Expansion(stop))) => {
            paid_initial::kernel_refused(stop.stop_record(), cancelled)
        }
        _ => false,
    }
}
