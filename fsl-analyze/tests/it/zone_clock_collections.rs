// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120-AC-26 (TC-1270) end to end through EN-6: a granted clock
//! collection with a declared maximum is a finite domain, so the zone search
//! takes a model that grants `ts: Sequence<Timer>[0, N]` and reaches its
//! values, each slot's clock a place. Also FR-230's bare-clock counts through
//! EN-6.

use filament_exact::Cancel;
use fsl_analyze::zone_check::{ZoneCheckLimits, ZoneCheckOutcome};
use fsl_replay::CounterexampleKind;
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;

use crate::timed_world::{
    document, ident, timers_document, wire_field, world_holding, World, DENSE,
};
use crate::zone_search::{claim, deadlock, deadlock_result, operations, violated, INFINITE};

mod nested;

fn fixture_zone_result<T>(result: Result<T, fsl_replay::ZoneError>, context: &str) -> T {
    match result {
        Ok(value) => value,
        Err(fsl_replay::ZoneError::Stopped(stop)) => std::panic::panic_any(stop),
        Err(error) => panic!("{context}: {error:?}"),
    }
}

/// `ts: Sequence<Timer>[0, max]` (`Timer { x: Clock; n: Phase }`) granted by
/// `grow`, with the precondition `guard` and the further text `claim`.
fn timers(max: u64, guard: &str, claim: &str) -> World {
    world_holding(
        &timers_document(max, &[("grow", &["ts"])]),
        INFINITE,
        &format!("{DENSE}pre Grow using v on M::Call::grow {{ {guard} }}\n{claim}"),
        &serde_json::json!({"ts": {"sequence": []}}),
    )
}

const SHORT: &str = "temporal Short using inf over (c: M::Call) clock \"model-steps\" on origin \
                     { always holds(size(c.ts) < 3) }\n";

/// Over `ts: Sequence<Timer>[0, 3]` and `grow`, which grants `ts` and
/// constrains nothing, EN-6 takes the model (no requires-bound refusal):
/// the deadlock-freedom item holds, and `always holds(size(c.ts) < 3)` is
/// violated by one `grow` to a three-element `ts`.
#[trace("TC-1270")]
#[test]
fn the_zone_search_reaches_a_granted_clock_collection() {
    assert!(
        matches!(
            deadlock(&timers(3, "true", "")),
            ZoneCheckOutcome::Holds { .. }
        ),
        "the deadlock-freedom item holds"
    );
    let counterexample = violated(claim(
        &timers(3, "true", SHORT),
        ZoneCheckLimits::default(),
        &Cancel::new(),
    ));
    assert_eq!(operations(&counterexample), ["grow"]);
}

/// Over `ts: Sequence<Timer>[0, 1]`, `grow` enabled only while every
/// element's clock reads at most 2 ms: each slot's clock is a place the
/// quantified guard reads, so once the element's clock passes 2 ms nothing
/// is enabled, and the deadlock-freedom item does not hold.
#[trace("TC-1270")]
#[test]
fn the_zone_search_reads_the_clocks_of_a_granted_collection() {
    let outcome = deadlock(&timers(1, "forall(e in self.ts: e.x <= 2 ms)", ""));
    assert!(
        !matches!(outcome, ZoneCheckOutcome::Holds { .. }),
        "a deadlock is reached: {outcome:?}"
    );
}

/// FR-230-AC-20 and FR-245: filtering a bounded set or bag carries a clock
/// from slot 1 to slot 0. EN-6 and its independent certificate reader apply
/// that mapping, while the evaluator agrees on the same transition.
#[trace("TC-1270")]
#[test]
fn a_set_or_bag_filter_carries_clocks_through_search_and_certificate() {
    use crate::route::TestRoot;
    use fsl_eval::model_subject::ModelInstance;
    use fsl_eval::simulation::model::{
        BehaviourLetters, BehaviourReading, ModelSystem, TimedBehaviour, TimedSystem,
    };
    use fsl_eval::temporal::{evaluate_at, TemporalOutcome, TemporalPosition};
    use fsl_replay::{CertificateCheckLimits, ZoneCertificateVerdict};

    use crate::zone_search::{check, claim, proved};

    let timer = |n: &str| serde_json::json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    for (unique, kind) in [(true, "set"), (false, "bag")] {
        let mut document: serde_json::Value =
            serde_json::from_slice(&timers_document(2, &[("drop", &["ts"])])).expect("JSON");
        let fields = document["types"][1]["fields"]
            .as_array_mut()
            .expect("Call fields");
        let ts = fields
            .iter_mut()
            .find(|field| field["name"] == "ts")
            .expect("ts");
        ts["multiplicity"]["ordered"] = serde_json::json!(false);
        ts["multiplicity"]["unique"] = serde_json::json!(unique);

        let world = world_holding(
            document.to_string().as_bytes(),
            INFINITE,
            &format!(
                r#"{DENSE}pre DropGuard using v on M::Call::drop {{ size(self.ts) = 2 }}
post DropFilter using v on M::Call::drop {{ self.ts = filter(e in pre(self.ts): e.n = 2) }}
temporal Stable using inf over (c: M::Call) clock "model-steps" on origin {{ always holds(c.phase = 0) }}
"#
            ),
            &serde_json::json!({"ts": {kind: [timer("1"), timer("2")]}}),
        );
        let system: ModelSystem<'_> = world.system();
        let root = TestRoot::new();
        let mut exec = root.exec();
        let timed = TimedSystem::new(&system, "M", &exec)
            .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
        assert!(timed.carries_clocks(), "{kind}");

        // The evaluator applies the same element match: slot 1's clock moves
        // to slot 0 when the filter removes slot 0.
        let mut behaviour = TimedBehaviour::new(
            timed
                .initial(&exec)
                .unwrap_or_else(|stop| std::panic::panic_any(stop))
                .remove(0),
            &exec,
        )
        .unwrap_or_else(|stop| std::panic::panic_any(stop));
        behaviour
            .advance_where(
                &timed,
                &fixture_rational(3, 1),
                |step, _| step.operation().contains("Call/drop\""),
                &mut exec,
            )
            .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
        let after = behaviour.last().state();
        let carried: Vec<_> = timed
            .places()
            .iter()
            .enumerate()
            .filter(|(_, place)| {
                timed.model().clock(place.clock()).map(|clock| clock.name()) == Some("ts.[slot].x")
                    && timed
                        .live(place, after.discrete(), &exec)
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
            })
            .map(|(index, place)| {
                (
                    place.slots()[0],
                    after.clocks().values()[index].fixture_copy(),
                )
            })
            .collect();
        assert_eq!(
            carried,
            [(0, fixture_rational(3, 1))],
            "the former slot 1's clock is carried to slot 0 for {kind}"
        );
        let node = &world.package.checked().temporal_clauses()[0];
        let BehaviourReading::Untimed(trace) = behaviour
            .clause_reading(&timed, node.clause().profile(), &mut exec)
            .unwrap_or_else(|refusal| std::panic::panic_any(refusal))
        else {
            panic!("the infinite-trace profile reads positions");
        };
        let letters = system
            .clause_letters(node, &exec)
            .expect("the clause's letters");
        let instance = ModelInstance {
            population: filament_checked::key::DeclarationKey {
                package: "test/timed".to_owned(),
                node: ident("calls"),
            },
            key: "c".to_owned(),
        };
        let mut letters = BehaviourLetters::new(&letters, &instance, &behaviour);
        assert!(
            matches!(
                evaluate_at(
                    node.clause(),
                    trace,
                    TemporalPosition::new(0),
                    &mut letters,
                    &mut exec,
                )
                .unwrap_or_else(|refusal| std::panic::panic_any(refusal)),
                TemporalOutcome::Holds,
            ),
            "{kind}"
        );

        let certificate = proved(claim(
            &world,
            fsl_analyze::zone_check::ZoneCheckLimits::default(),
            &Cancel::new(),
        ));
        assert!(
            matches!(
                check(&world, &certificate, CertificateCheckLimits::default())
                    .expect("the independent reader checks the certificate"),
                ZoneCertificateVerdict::Accepted,
            ),
            "{kind}"
        );
    }
}

/// `u: Sequence<Clock>`, `Bag<Clock>` or `Set<Clock>` of `[lower, upper]`
/// on `Call`, with `work` always enabled and writing nothing.
fn bare_clocks(lower: u64, upper: Option<u64>, unique: bool) -> World {
    let mut document: serde_json::Value =
        serde_json::from_slice(&document(&[], &[("work", &[])])).expect("JSON");
    let mut u = wire_field("u", "ix://filament/native/Clock");
    u["multiplicity"] = serde_json::json!({"lower": lower, "ordered": !unique, "unique": unique});
    if let Some(upper) = upper {
        u["multiplicity"]["upper"] = serde_json::json!(upper);
    }
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(u);
    world_holding(
        document.to_string().as_bytes(),
        INFINITE,
        &format!("{DENSE}pre Work using v on M::Call::work {{ true }}\n"),
        &serde_json::json!({}),
    )
}

/// FR-230-AC-47 and AC-48 (TC-685 steps 31 and 32) as EN-6 settlements: a
/// `Set<Clock>[2, 5]` holds at most one bare clock, so the subject has no
/// initial state and the deadlock-freedom item settles
/// `Undecided(NoInitialState)` (FR-239); `u: Sequence<Clock>` with no
/// declared maximum ranges its initial count up from 0, and under
/// `max_clocks` 2 the count-3 state past the bound stops the run
/// `limit-reached` on `max_clocks`, an incomplete run, never a verdict.
#[trace("TC-685")]
#[test]
fn en6_settles_the_bare_clock_counts() {
    use fsl_analyze::zone_check::{
        check_timed_model, ZoneCheckItem, ZoneCheckLimit, ZoneCheckRequest, ZoneStop, ZoneUndecided,
    };
    use fsl_eval::simulation::model::{ModelSystem, TimedSystem};
    use fsl_route::deadlock::{ItemObligation, ObligationKind};
    use fsl_route::reductions::{ObligationReductions, Reductions};

    let empty = bare_clocks(2, Some(5), true);
    let outcome = deadlock_result(&empty, &Reductions::default());
    assert!(
        matches!(
            outcome,
            Ok(ZoneCheckOutcome::Undecided {
                cause: ZoneUndecided::NoInitialState,
                ..
            })
        ),
        "{outcome:?}"
    );

    let unbounded = bare_clocks(0, None, false);
    let system: ModelSystem<'_> = unbounded.system();
    let timed = TimedSystem::with_max_clocks(
        &system,
        "M",
        std::num::NonZeroU64::new(2).expect("2"),
        &crate::route::TestRoot::new().exec(),
    )
    .unwrap_or_else(|refusal| std::panic::panic_any(refusal));
    let outcome = check_timed_model(
        ZoneCheckRequest {
            subject: &timed,
            item: ZoneCheckItem::DeadlockFreedom,
            obligation: ItemObligation {
                subject: "c",
                kind: ObligationKind::DeadlockFreedom,
                reductions: ObligationReductions::default(),
            },
            limits: ZoneCheckLimits::default(),
            reductions: &Reductions::default(),
        },
        &mut crate::route::TestRoot::new().exec(),
    );
    assert!(
        matches!(
            outcome,
            Ok(ZoneCheckOutcome::Stopped {
                cause: ZoneStop::LimitReached(ZoneCheckLimit::MaxClocks(2)),
                ..
            })
        ),
        "{outcome:?}"
    );
}

/// FR-230 "Presence bit" (TC-685) through EN-6: an absent `Option<Clock>`
/// has no valuation, so the zone search keeps no node apart by it. Over
/// `v: Option<Clock>` and `x: Clock`, `arm` (`not present(self.v) and
/// self.x >= 2 ms`, `self.v = 0 ms`) and `disarm` (`present(self.v) and
/// value(self.v) >= 1 ms`, `self.v = absent`), the state `disarm` reaches
/// is the initial absent state with a later `x`, and every node with `v`
/// absent leaves `v` free: the deadlock-freedom certificate has the two
/// initial nodes and the one `arm` reaches.
#[trace("TC-685")]
#[test]
fn the_zone_search_frees_an_absent_option_clock() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&document(&["x"], &[("arm", &["v"]), ("disarm", &["v"])]))
            .expect("JSON");
    let mut v = wire_field("v", "ix://filament/native/Clock");
    v["presence"] = serde_json::json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(v);
    let world = world_holding(
        document.to_string().as_bytes(),
        INFINITE,
        &format!(
            "{DENSE}\
             pre Arming using v on M::Call::arm {{ not present(self.v) and self.x >= 2 ms }}\n\
             post Arm using v on M::Call::arm {{ self.v = 0 ms }}\n\
             pre Disarming using v on M::Call::disarm {{ present(self.v) and value(self.v) >= 1 ms }}\n\
             post Disarm using v on M::Call::disarm {{ self.v = absent }}\n"
        ),
        &serde_json::json!({}),
    );
    let ZoneCheckOutcome::Holds { certificate, .. } = deadlock(&world) else {
        panic!("deadlock freedom holds");
    };
    // Without the free dimension, `disarm`'s state (`v >= 1`, `x >= v +
    // 2`) is a fourth node beside the initial absent one (`v = x`).
    assert_eq!(certificate.nodes.len(), 3);
    // The initial absent node relates `v` to nothing: no bound on `v`
    // from above, against `x` either way.
    let free = |zone: &fsl_replay::Zone, clock: usize| {
        let dim = zone.dim();
        let unbounded = |i: usize, j: usize| {
            let root = crate::route::TestRoot::new();
            fixture_zone_result(zone.bound(i, j, &root.exec()), "in range").is_none()
        };
        (0..dim).all(|other| other == clock || unbounded(clock, other))
            && (1..dim).all(|other| other == clock || unbounded(other, clock))
    };
    assert_eq!(
        certificate
            .nodes
            .iter()
            .filter(|node| {
                let zone = crate::timed_zone_checker::zone_of(&node.zone);
                (1..zone.dim()).any(|clock| free(&zone, clock))
            })
            .count(),
        1
    );
}

/// FR-230 "Presence bit" and FR-232 (TC-685), SR-1743002 FND-002: a
/// postcondition presence requirement reaches the zone search through the
/// timed subject's steps. `arm`, whose only postcondition is
/// `present(self.v)` and which writes no clock, steps from the present
/// initial state only; from the absent one nothing is enabled, so the
/// deadlock-freedom item does not hold. Requiring `not present(self.v)`
/// instead disables it from the present state likewise; with no
/// requirement, both states step and the item holds.
#[trace("TC-685")]
#[test]
fn a_presence_requirement_disables_the_step_in_the_zone_search() {
    let mut document: serde_json::Value =
        serde_json::from_slice(&document(&["x"], &[("arm", &["v"])])).expect("JSON");
    let mut v = wire_field("v", "ix://filament/native/Clock");
    v["presence"] = serde_json::json!("optional");
    document["types"][1]["fields"]
        .as_array_mut()
        .expect("Call fields")
        .push(v);
    let outcome = |post: &str| {
        let world = world_holding(
            document.to_string().as_bytes(),
            INFINITE,
            &format!("{DENSE}{post}"),
            &serde_json::json!({}),
        );
        deadlock(&world)
    };
    for post in [
        "post Need using v on M::Call::arm { present(self.v) }\n",
        "post Need using v on M::Call::arm { not present(self.v) }\n",
    ] {
        // A deadlock counterexample, not a refusal or an evaluation fault.
        let counterexample = violated(outcome(post));
        assert_eq!(
            counterexample.kind,
            CounterexampleKind::Deadlock,
            "{post}: a deadlock is reached"
        );
    }
    let outcome = outcome("");
    assert!(
        matches!(outcome, ZoneCheckOutcome::Holds { .. }),
        "with no requirement both states step: {outcome:?}"
    );
}
