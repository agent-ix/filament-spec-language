// SPDX-License-Identifier: AGPL-3.0-or-later
//! Publicly admitted source domains: bounded time versus actual divergence.

use super::*;

fn source_claim(divergent: bool) -> String {
    every_claim(
        "Source",
        "true",
        "",
        if divergent {
            ">= rational(1, 2)"
        } else {
            "<= rational(1, 2)"
        },
    )
}

fn assert_source_value(world: &World, divergent: bool) {
    let expected = ratio(i64::from(divergent), 1);
    let proof = general_proof(world, "Source", &expected);
    if !divergent {
        assert_eq!(proof["components"], json!([]));
    }
    rejects_changed_bound(world, "Source", &proof);
}

fn timer(n: &str) -> Value {
    json!({"record":{"type":timed_world::ident("Timer"),"fields":{"n":{"integer":n}}}})
}

fn collection_source(carry: bool, divergent: bool, strict: bool) -> World {
    let cmp = if strict { "<" } else { "<=" };
    let pulse_writes: &[&str] = match (carry, divergent) {
        (true, false) => &[],
        (true, true) => &["ts"],
        (false, _) => &["x"],
    };
    let mut package: Value = serde_json::from_slice(&timed_world::timers_document(
        if carry { 2 } else { 1 },
        &[("setup", &["phase", "ts"]), ("pulse", pulse_writes)],
    ))
    .expect("timer package");
    if !carry {
        package["types"][1]["fields"]
            .as_array_mut()
            .expect("Call fields")
            .push(timed_world::wire_field("x", "ix://filament/native/Clock"));
    }
    let setup = if carry {
        "self.ts = filter(e in pre(self.ts): e.n = 1)"
    } else {
        "self.ts = sequence[M::Timer { x: 0 ms, n: 1 }]"
    };
    let pulse = match (carry, divergent) {
        (true, true) => "forall(e in self.ts: e.x = 0 ms)",
        (false, true) => "self.x = 0 ms",
        (_, false) => "true",
    };
    let setup_time = if carry {
        "forall(e in self.ts: e.x = rational(1, 2) ms)"
    } else {
        "self.x > 0 ms"
    };
    let pulse_time = if carry {
        "forall(e in self.ts: e.x = rational(1, 2) ms)"
    } else {
        "self.x > 0 ms"
    };
    let bound = if carry {
        &format!("forall(e in self.ts: e.x {cmp} 1 ms)")
    } else {
        &format!("self.x {cmp} 1 ms")
    };
    let body = format!(
        "{}\
        pre Setup using v on M::Call::setup {{ self.phase = 0 and {setup_time} }}\n\
        post SetUp using v on M::Call::setup {{ self.phase = 1 and {setup} }}\n\
        post SetUpData using v on M::Call::setup {{ self.phase = 1 and size(self.ts) = 1 and \
        forall(e in self.ts: e.n = 1) }}\n\
        pre Pulse using v on M::Call::pulse {{ self.phase = 1 and {pulse_time} }}\n\
        post Pulsed using v on M::Call::pulse {{ {pulse} }}\n\
        post PulseData using v on M::Call::pulse {{ size(self.ts) = 1 and \
        forall(e in self.ts: e.n = 1) }}\n\
        time invariant Bound when {{ true }} {{ {bound} }}\n\
        {}",
        timed_world::DENSE,
        source_claim(divergent),
    );
    let initial_timers = if carry {
        vec![timer("0"), timer("1")]
    } else {
        Vec::new()
    };
    timed_world::world_holding(
        &serde_json::to_vec(&package).expect("timer JSON"),
        PROFILES,
        &body,
        &json!({"ts":{"sequence":initial_timers}}),
    )
}

/// Filtering moves the second timer to slot zero with its original age.
/// Without resetting the surviving timer, every complete history has elapsed time below 1,
/// including a zero-time pulse loop after the carry. With the
/// reset, setup at 1/2 and later pulses every 1/2 give unbounded elapsed time.
/// Every divergent continuation has constant P=true and therefore ratio 1.
#[trace("FR-204-AC-43", "FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn general_collection_carry_distinguishes_bounded_source_from_divergence() {
    for divergent in [true, false] {
        let world = collection_source(true, divergent, false);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = world.system();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        assert!(timed.carries_clocks());
        let origin = initial(&timed, &mut exec);
        let before = wait(&timed, &origin, &ratio(1, 2), &mut exec);
        let steps = timed
            .steps(&before, &mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        assert!(
            steps.iter().any(|(step, _)| {
                step.operation().contains("Call/setup\"")
                    && step.carries().iter().any(|(to, from)| to != from)
            }),
            "setup actually moves a clock between collection slots"
        );
        let after = take(&timed, &before, "setup", &mut exec);
        let survivors: Vec<_> = live_clocks(&timed, &after, &exec)
            .into_iter()
            .filter(|(name, _, _)| name == "ts.[slot].x")
            .collect();
        assert_eq!(
            survivors,
            vec![("ts.[slot].x".to_owned(), vec![0], ratio(1, 2))]
        );
        assert_concrete_continuation(&timed, &after, divergent, &mut exec);
        assert_source_value(&world, divergent);
    }
}

/// A fresh timer changes the live set from the sole x to x plus a new age
/// zero. It never resets the original x. The same global bound proves zero
/// in the first model; only the second model's pulse resets that bound.
#[trace("FR-204-AC-43", "FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn general_new_live_clock_distinguishes_bounded_source_from_divergence() {
    for divergent in [true, false] {
        let world = collection_source(false, divergent, false);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = world.system();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let origin = initial(&timed, &mut exec);
        assert_eq!(
            timed
                .live_clocks(origin.discrete(), &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error)),
            1
        );
        let before = wait(&timed, &origin, &ratio(1, 4), &mut exec);
        let after = take(&timed, &before, "setup", &mut exec);
        assert_eq!(
            timed
                .live_clocks(after.discrete(), &exec)
                .unwrap_or_else(|error| std::panic::panic_any(error)),
            2
        );
        assert!(live_clocks(&timed, &after, &exec).contains(&(
            "ts.[slot].x".to_owned(),
            vec![0],
            ratio(0, 1)
        )));
        assert_concrete_continuation(&timed, &after, divergent, &mut exec);
        assert_source_value(&world, divergent);
    }
}

fn context_source(divergent: bool, strict: bool) -> World {
    context_source_with(divergent, strict, "")
}

/// `context_source` with `extra` declarations appended to the body.
fn context_source_with(divergent: bool, strict: bool, extra: &str) -> World {
    let cmp = if strict { "<" } else { "<=" };
    let mut package: Value = serde_json::from_slice(&timed_world::document(
        if extra.is_empty() {
            &["x", "v"]
        } else {
            &["x", "v", "y"]
        },
        &[("setup", &["phase", "v"]), ("pulse", &["x"])],
    ))
    .expect("clock package");
    package["types"][1]["fields"]
        .as_array_mut()
        .expect("fields")
        .iter_mut()
        .find(|field| field["name"] == "v")
        .expect("optional presence field")["presence"] = json!("optional");
    let pulse = if divergent { "self.x = 0 ms and " } else { "" };
    let body = format!(
        "{}\
        pre Setup using v on M::Call::setup {{ self.phase = 0 and self.x = rational(1, 2) ms }}\n\
        post SetUp using v on M::Call::setup {{ self.phase = 1 and self.v = 0 ms and present(self.v) }}\n\
        pre Pulse using v on M::Call::pulse {{ self.phase = 1 and self.x = rational(1, 2) ms }}\n\
        post Pulsed using v on M::Call::pulse {{ {pulse}present(self.v) }}\n\
        time invariant Bound when {{ true }} {{ self.x {cmp} 1 ms }}\n\
        {extra}\
        {}",
        timed_world::DENSE,
        source_claim(divergent),
    );
    timed_world::world(
        &serde_json::to_vec(&package).expect("clock JSON"),
        PROFILES,
        &body,
    )
}

/// Setup establishes the optional clock in every original initial variant;
/// each later post requires the authentic timed presence frame. A bare-model
/// failure cannot establish absence of a timed continuation. The unchanged x bounds all time in the first model; the
/// second has a concrete half-unit reset cycle while v keeps its age.
#[trace("FR-204-AC-43", "FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn general_timed_context_distinguishes_bounded_source_from_divergence() {
    for divergent in [true, false] {
        let world = context_source(divergent, false);
        let root = crate::route::TestRoot::new();
        let mut exec = root.exec();
        let system = world.system();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        let initial = timed
            .initial(&mut exec)
            .unwrap_or_else(|error| std::panic::panic_any(error));
        assert_eq!(
            initial.len(),
            2,
            "both original optional-clock variants remain"
        );
        for origin in initial {
            let refusal = system
                .actions(origin.discrete(), &mut exec)
                .expect_err("the bare model cannot authenticate the timed post-presence frame");
            assert!(
                matches!(refusal, fsl_eval::simulation::ExpansionFailure::Fault(_)),
                "the bare-model semantic refusal remains a typed expansion fault: {refusal:?}"
            );
            let actions = timed
                .actions(origin.discrete(), &mut exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .expect("the complete timed action kernel is decided");
            assert_eq!(actions.len(), 1);
            assert!(!actions[0].draws[0].successors.is_empty());
            let before = wait(&timed, &origin, &ratio(1, 2), &mut exec);
            let after = take(&timed, &before, "setup", &mut exec);
            assert_eq!(
                timed
                    .live_clocks(after.discrete(), &exec)
                    .unwrap_or_else(|error| std::panic::panic_any(error)),
                2
            );
            assert_concrete_continuation(&timed, &after, divergent, &mut exec);
        }
        assert_source_value(&world, divergent);
    }
}

fn assert_concrete_continuation(
    timed: &TimedSystem<'_, '_>,
    start: &TimedState,
    divergent: bool,
    exec: &mut EvalContext<'_>,
) {
    let bound_clock = if live_clocks(timed, start, exec)
        .iter()
        .any(|(name, _, _)| name == "x")
    {
        "x"
    } else {
        "ts.[slot].x"
    };
    if divergent {
        let mut state = start.clone();
        if live_clocks(timed, &state, exec)
            .iter()
            .any(|(name, _, age)| name == bound_clock && *age == ratio(1, 2))
        {
            state = take(timed, &state, "pulse", exec);
        }
        for _ in 0..3 {
            let x = live_clocks(timed, &state, exec)
                .into_iter()
                .find(|(name, _, _)| name == bound_clock)
                .expect("the bounding clock stays live");
            let duration = fixture_sub(&ratio(1, 2), &x.2);
            assert!(fixture_less(&ratio(0, 1), &duration));
            let next = wait(timed, &state, &duration, exec);
            state = take(timed, &next, "pulse", exec);
            let x = live_clocks(timed, &state, exec)
                .into_iter()
                .find(|(name, _, _)| name == bound_clock)
                .expect("the bounding clock stays live");
            assert_eq!(x.2, ratio(0, 1));
        }
    } else {
        assert!(
            timed
                .delay(start, &ratio(1, 1), exec)
                .unwrap_or_else(|error| std::panic::panic_any(error))
                .is_none(),
            "the unreset source clock bounds every future delay and operation history"
        );
        let x_before = live_clocks(timed, start, exec)
            .into_iter()
            .find(|(name, _, _)| name == bound_clock)
            .expect("x");
        let duration = if x_before.2 == ratio(1, 2) {
            ratio(0, 1)
        } else {
            ratio(1, 4)
        };
        let after = if duration == ratio(0, 1) {
            take(timed, start, "pulse", exec)
        } else {
            let waited = wait(timed, start, &duration, exec);
            take(timed, &waited, "pulse", exec)
        };
        let x_after = live_clocks(timed, &after, exec)
            .into_iter()
            .find(|(name, _, _)| name == bound_clock)
            .expect("x");
        assert_eq!(x_after.2, fixture_add(&x_before.2, &duration));
    }
}

/// With the strict bound `x < 1 ms` and `pulse` only at 1/2, the unreset
/// source clock still bounds every history, but a wait past the pulse window
/// that approaches the strict bound is never a lock. Dropping those waits would
/// leave the zero-time pulse cycle with no delay exit, read as a lock paying 0.
/// The free source cannot model them, so the claim stops unavailable and never
/// proves a fabricated 0. (With a pulse window that stays open to the bound,
/// no wait is dropped and the bounded-elapsed value is unchanged.)
#[trace("FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn a_strict_bound_non_divergent_source_never_proves_a_fabricated_zero() {
    for world in [
        collection_source(true, false, true),
        context_source(false, true),
    ] {
        assert_free_race_source_unavailable(&world, "Source");
    }
}

/// FR-204-AC-44: the strict bound `x < 1 ms` is only approached, but here the
/// source has no dropped wait: `pulse` is enabled on every `x > 0 ms`, so no
/// delay history ends at the bound without an operation and time is never stuck
/// there. The source is complete, the value 0 is a real answer rather than a
/// fabricated one, and producer and checker agree on it (FR-921-AC-33).
#[trace("FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn a_strict_bound_source_whose_pulse_stays_enabled_to_the_bound_keeps_its_value() {
    assert_source_value(&collection_source(false, false, true), false);
}

/// The strict-bound refusal reads the clock that binds the dead end. Here `x <= 1 ms`
/// is closed and ends every wait, while `y < 5 ms` on a second clock is strict but far above any age
/// the history reaches, so time is never stuck approaching it: the source is not
/// refused and keeps its value 0, accepted by the checker (FR-204-AC-44,
/// FR-921-AC-33).
#[trace("FR-204-AC-44", "FR-921-AC-33")]
#[test]
fn a_far_strict_bound_on_another_clock_does_not_refuse_a_closed_source() {
    let world = context_source_with(
        false,
        false,
        "time invariant Far when { true } { self.y < 5 ms }\n",
    );
    assert_source_value(&world, false);
}
