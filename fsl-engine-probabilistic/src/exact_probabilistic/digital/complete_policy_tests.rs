// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete original Given policies through the native due frontier.

use super::*;
use filament_exact::{CancelCause, WorkScope};
use ix_trace_rs::trace;

fn native_ready(
    stop: Option<u8>,
    consume: impl FnOnce(
        &mut Builder<
            '_,
            '_,
            '_,
            '_,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        >,
        usize,
        &DState,
        &Trajectory,
        &[Window],
    ),
) {
    native_ready_with_bound(stop, 3, consume)
}

fn native_ready_with_bound(
    stop: Option<u8>,
    legal_until: u64,
    consume: impl FnOnce(
        &mut Builder<
            '_,
            '_,
            '_,
            '_,
            crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
        >,
        usize,
        &DState,
        &Trajectory,
        &[Window],
    ),
) {
    let world = crate::timed_world::mixed_due_draw_world_with(
        crate::timed_hand_models::PROFILES,
        false,
        legal_until,
        "delay M::Call::c ~ discrete { 0 ms: 1, 1 ms: 1 };\n",
    );
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Law");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    let fire = timed.delay(&initial, &one()).unwrap().unwrap();
    let cancel = Cancel::new();
    let work = WorkScope::new(system.meter_limits());
    let mut meter = work.meter();
    let mut storage = 19;
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let local = builder
        .local(fire.discrete())
        .unwrap_or_else(|_| panic!("native Fire"));
    let clocks = builder
        .digital(fire.clocks())
        .unwrap_or_else(|_| panic!("native clocks"));
    let enabled = builder
        .enabled(&local, fire.discrete(), &clocks)
        .unwrap_or_else(|_| panic!("the original A law is complete"));
    let a = enabled
        .iter()
        .find(|action| action.identity.operation.contains("Call/a"))
        .unwrap();
    let [post] = a.draws[0].posts.as_slice() else {
        panic!("native A has one post")
    };
    let mut ready = DState {
        model: builder
            .copy_model(&post.model)
            .unwrap_or_else(|_| panic!("native post copy")),
        activation: None,
        clocks: post.clocks.clone(),
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let truths = match builder
        .truths_at(&mut ready, 0, &[])
        .unwrap_or_else(|_| panic!("constant original P"))
    {
        Ok(truths) => truths,
        Err(_) => panic!("P is defined"),
    };
    let key = builder
        .key_of(&ready, 0, None, None)
        .unwrap_or_else(|_| panic!("original Ready key"));
    let root_state = builder
        .copy_state(&ready)
        .unwrap_or_else(|_| panic!("Ready root"));
    let at = builder
        .intern(
            Target {
                key,
                state: root_state,
                truths,
                resolution: None,
                trace_step: None,
            },
            None,
            None,
            0,
        )
        .unwrap_or_else(|_| panic!("original root"));
    let trajectory = builder
        .trajectory(&ready)
        .unwrap_or_else(|_| panic!("native delay trajectory"));
    let windows = builder
        .windows(&trajectory)
        .unwrap_or_else(|_| panic!("window discovery retains partial positive draws"));
    if let Some(stop) = stop {
        if stop == 1 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        builder.caller_admission = Some(Rc::new(RefCell::new(ProbabilityKeyAdmission::new(
            &mut meter,
            &mut storage,
            19,
            &cancel,
        ))));
        builder.working_bytes = None;
    }
    consume(&mut builder, at, &ready, &trajectory, &windows);
    drop(builder);
    if stop.is_some() {
        assert_eq!(storage, 19, "the failed search cannot refund its prefix");
    }
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-202-AC-8")]
#[test]
fn complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero() {
    native_ready(None, |builder, at, _, trajectory, windows| {
        let b = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/b"))
            .unwrap();
        let c = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/c"))
            .unwrap();
        assert_eq!(b.delays.iter().copied().collect::<Vec<_>>(), vec![0, 1, 2]);
        let original = vec![b.identity.clone(), c.identity.clone()];
        let free = vec![(
            builder
                .schedule_key(&b.identity)
                .unwrap_or_else(|_| panic!("B key")),
            &b.identity,
            b.delays.iter().copied().collect(),
        )];
        for given in [0, 1] {
            let drawn = vec![(c.identity.clone(), given)];
            let row = builder
                .first_complete_tick_row(trajectory, &original, &drawn, &free)
                .unwrap_or_else(|_| panic!("a later native completion exists"));
            assert_eq!(row.given, drawn);
            assert_eq!(row.free[0].1, fsl_replay::FreeDelay::Tick(given + 1));
        }
        let racers = vec![(
            c,
            vec![
                (0, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
                (1, Rational::new(1_u64.into(), 2_u64.into()).unwrap()),
            ],
        )];
        let planned = builder
            .free_delays_moves(at, trajectory, racers, windows)
            .unwrap_or_else(|_| panic!("whole original Given policies complete"));
        assert!(!planned.is_empty());
        for edge in planned {
            let taken = edge.step.as_ref().unwrap();
            let Some(ProductAction::FreeDelays(rows)) = &taken.choice else {
                panic!("full policy receipt")
            };
            assert_eq!(
                rows.len(),
                2,
                "both positive original Given tuples are covered"
            );
            assert_eq!(rows[0].given[0].1, 0);
            assert_eq!(rows[1].given[0].1, 1);
            for row in rows {
                let fsl_replay::FreeDelay::Tick(ticks) = row.free[0].1 else {
                    panic!("native Tick family")
                };
                assert!(
                    ticks > row.given[0].1,
                    "positive mixed B never wins or ties C"
                );
            }
        }
    });
}

#[trace("FR-204-AC-45", "FR-877-AC-10", "FR-196-AC-29")]
#[test]
fn complete_tick_policy_preserves_typed_stop_before_trying_another_assignment() {
    for stop in [0, 1] {
        native_ready(Some(stop), |builder, _, _, trajectory, windows| {
            let b = windows
                .iter()
                .find(|window| window.identity.operation.contains("Call/b"))
                .unwrap();
            let c = windows
                .iter()
                .find(|window| window.identity.operation.contains("Call/c"))
                .unwrap();
            let original = vec![b.identity.clone(), c.identity.clone()];
            let free = vec![(Vec::new(), &b.identity, b.delays.iter().copied().collect())];
            let result = builder.first_complete_tick_row(
                trajectory,
                &original,
                &[(c.identity.clone(), 0)],
                &free,
            );
            match (stop, result) {
                (
                    0,
                    Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Limit {
                        limit: ModelCheckLimit::CertificateMaxWorkingBytes,
                        value: 19,
                    }))),
                ) => {}
                (
                    1,
                    Err(Halt::Refusal(ProductRefusal::Stopped(ProductStop::Cancelled(
                        CancelCause::Deadline,
                    )))),
                ) => {}
                _ => panic!("a typed first stop is not a disabled assignment"),
            }
        });
    }
}

fn undefined_policy_world(free: &[&str], stop: u64) -> crate::timed_world::World {
    undefined_policy_world_with_zero_window(free, stop, false)
}

fn undefined_policy_world_with_zero_window(
    free: &[&str],
    stop: u64,
    zero_window: bool,
) -> crate::timed_world::World {
    undefined_policy_world_with_delays(free, stop, zero_window, "")
}

fn undefined_policy_world_with_delays(
    free: &[&str],
    stop: u64,
    zero_window: bool,
    additional_delays: &str,
) -> crate::timed_world::World {
    let mut operations = vec![("a", &["phase"][..])];
    operations.extend(free.iter().map(|name| (*name, &["phase"][..])));
    let mut body = String::from(crate::timed_world::DENSE);
    body.push_str("function quotient using v(divisor: Integer): Integer pure { 1 div divisor }\n");
    for (name, _) in &operations {
        let clock_guard = if zero_window && *name != "a" {
            " and self.x <= 0 ms"
        } else {
            ""
        };
        body.push_str(&format!(
            "pre Pre_{name} using v on M::Call::{name} {{ self.phase < {stop}{clock_guard} }}\n\
             post Post_{name} using v on M::Call::{name} {{ self.phase = pre(self.phase) + 1 }}\n",
        ));
    }
    body.push_str(
        "time invariant Ready when { self.phase = 0 } { self.x <= 3 ms }\n\
        delay M::Call::a ~ discrete { 2 ms: 1, 3 ms: 1 };\n",
    );
    body.push_str(additional_delays);
    body.push_str("workload W on M { weight Call::a = 1;");
    for name in free {
        body.push_str(&format!("weight Call::{name} = 1;"));
    }
    body.push_str(&format!("}}\n\
        probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
        long_run_fraction holds(quotient({stop} - c.phase) >= 0) weighted by delay <= rational(1,2) }}\n"));
    crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &operations),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &body,
        filament_semantic_value::checking::CheckMode::Kernel,
    )
}

fn native_undefined_policy(world: &crate::timed_world::World) -> UndefinedPath {
    native_undefined_policy_from(world, false)
}

fn native_undefined_policy_from(
    world: &crate::timed_world::World,
    with_parent_episode: bool,
) -> UndefinedPath {
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let mut state = DState {
        model: initial.discrete().clone(),
        activation: None,
        clocks: builder
            .digital(initial.clocks())
            .unwrap_or_else(|_| panic!("original clocks")),
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let truths = match builder
        .truths_at(&mut state, 0, &[])
        .unwrap_or_else(|_| panic!("original initial read"))
    {
        Ok(truths) => truths,
        Err(_) => panic!("initial P is defined"),
    };
    let key = builder
        .key_of(&state, 0, None, None)
        .unwrap_or_else(|_| panic!("original initial key"));
    let root = builder
        .copy_state(&state)
        .unwrap_or_else(|_| panic!("original root"));
    let at = builder
        .intern(
            Target {
                key,
                state: root,
                truths,
                resolution: None,
                trace_step: None,
            },
            None,
            None,
            0,
        )
        .unwrap_or_else(|_| panic!("original root admission"));
    let (at, state) = if with_parent_episode {
        let mut completed = native_policy_move(&mut builder, at, &state)
            .unwrap_or_else(|_| panic!("first original episode completes with defined P"));
        assert_eq!(
            completed.len(),
            2,
            "the factored graph retains one edge per Given row"
        );
        for edge in &completed {
            assert_eq!(
                edge.probability,
                Rational::new(1_u64.into(), 2_u64.into()).unwrap(),
                "factored graph-edge masses remain unchanged"
            );
            assert_eq!(
                edge.step.as_ref().unwrap().probability,
                one(),
                "only the actual visible trace merges the Given rows"
            );
        }
        let edge = completed.remove(0);
        let reached = builder
            .copy_state(&edge.target.state)
            .unwrap_or_else(|_| panic!("native completed post"));
        let after = builder
            .intern(edge.target, Some(at), edge.step, 0)
            .unwrap_or_else(|_| panic!("original parent trace is retained by the graph owner"));
        (after, reached)
    } else {
        (at, state)
    };
    match native_policy_move(&mut builder, at, &state) {
        Err(Halt::Undefined(path)) => *path,
        _ => panic!("the native first undefined P is retained"),
    }
}

fn native_policy_move(
    builder: &mut Builder<
        '_,
        '_,
        '_,
        '_,
        crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    >,
    at: usize,
    state: &DState,
) -> Step<Vec<Planned>> {
    let trajectory = builder.trajectory(state)?;
    let windows = builder.windows(&trajectory)?;
    let a = windows
        .iter()
        .find(|window| window.identity.operation.contains("Call/a"))
        .unwrap();
    let support = a.given.as_ref().unwrap();
    let total = support
        .iter()
        .fold(zero(), |mass, (_, probability)| mass.add(probability));
    let conditioned = support
        .iter()
        .map(|(ticks, probability)| (*ticks, probability.div(&total).unwrap()))
        .collect();
    builder.free_delays_moves(at, &trajectory, vec![(a, conditioned)], &windows)
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
#[test]
fn complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post() {
    let world = undefined_policy_world(&["b"], 1);
    let path = native_undefined_policy(&world);
    assert_eq!(path.steps.len(), 1);
    assert_eq!(
        path.probability,
        one(),
        "both positive Given rows yield this same original visible post"
    );
    assert_eq!(path.steps[0].probability, one());
    assert_eq!(
        path.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    );
    let Some(ProductAction::FreeDelays(rows)) = &path.steps[0].choice else {
        panic!("whole policy")
    };
    assert_eq!(rows.len(), 2);
    assert_eq!(rows[0].given[0].1, 2);
    assert_eq!(rows[1].given[0].1, 3);
    assert!(rows
        .iter()
        .all(|row| row.free[0].1 == fsl_replay::FreeDelay::Tick(0)));
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
#[test]
fn complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge() {
    let world = undefined_policy_world(&["b", "c", "d"], 2);
    let path = native_undefined_policy(&world);
    assert_eq!(path.steps.len(), 2);
    assert_eq!(
        path.steps[0].probability,
        Rational::new(1_u64.into(), 3_u64.into()).unwrap(),
        "both later second-operation histories contribute to the shared first prefix"
    );
    assert_eq!(
        path.steps[1].probability,
        Rational::new(1_u64.into(), 2_u64.into()).unwrap()
    );
    assert_eq!(
        path.probability,
        Rational::new(1_u64.into(), 6_u64.into()).unwrap(),
        "sum Given/PM2 histories once; do not sum free assignments"
    );
    assert_ne!(path.steps[0].action, path.steps[1].action);
    assert_eq!(path.position, 2);
    assert_eq!(
        path.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    );
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-187-AC-3", "FR-202-AC-8")]
#[test]
fn complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion() {
    native_ready_with_bound(None, 2, |builder, at, _, trajectory, windows| {
        let b = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/b"))
            .unwrap();
        let c = windows
            .iter()
            .find(|window| window.identity.operation.contains("Call/c"))
            .unwrap();
        assert_eq!(b.delays.iter().copied().collect::<Vec<_>>(), vec![0, 1]);
        let original = vec![b.identity.clone(), c.identity.clone()];
        let free = vec![(
            builder
                .schedule_key(&b.identity)
                .unwrap_or_else(|_| panic!("native B key")),
            &b.identity,
            b.delays.iter().copied().collect(),
        )];
        let good = builder
            .first_complete_tick_row(trajectory, &original, &[(c.identity.clone(), 0)], &free)
            .unwrap_or_else(|_| panic!("observed row is legal"));
        assert_eq!(good.free[0].1, fsl_replay::FreeDelay::Tick(1));
        let half = Rational::new(1_u64.into(), 2_u64.into()).unwrap();
        match builder.free_delays_moves(
            at,
            trajectory,
            vec![(c, vec![(0, half.clone()), (1, half)])],
            windows,
        ) {
            Err(Halt::Refusal(ProductRefusal::NotMarkov(cause)))
            | Err(Halt::Refusal(ProductRefusal::NotMarkovOutput(cause, _))) => {
                assert_eq!(cause.post_states, 0);
                assert!(cause.transition.operation.contains("Call/b"));
            }
            _ => panic!("one favorable Given row cannot supply the complete policy"),
        }
        assert!(
            builder.time_locked.is_empty(),
            "a missing legal policy cannot fabricate physical lock evidence"
        );
    });
}

#[trace(
    "FR-202-AC-8",
    "FR-202-AC-25",
    "FR-196-AC-13",
    "FR-204-AC-20",
    "FR-204-AC-21"
)]
#[test]
fn complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode() {
    let world = undefined_policy_world_with_zero_window(&["b"], 2, true);
    let path = native_undefined_policy_from(&world, true);
    assert_eq!(path.steps.len(), 2);
    assert_eq!(path.position, 2);
    assert_eq!(
        path.probability,
        one(),
        "each of two whole episodes has the same visible B post under both Given rows"
    );
    for step in &path.steps {
        assert_eq!(
            step.probability,
            one(),
            "a completed parent trace cannot retain one latent Given row's half mass"
        );
        assert!(step.action.as_ref().unwrap().operation.contains("Call/b"));
        let Some(ProductAction::FreeDelays(rows)) = &step.choice else {
            panic!("each original scheduler policy is complete")
        };
        assert_eq!(rows.len(), 2);
        assert!(rows
            .iter()
            .all(|row| row.free[0].1 == fsl_replay::FreeDelay::Tick(0)));
    }
    assert_ne!(path.steps[0].target, path.steps[1].target);
    assert_eq!(
        path.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    );
}

fn native_automatic_given_path(world: &crate::timed_world::World) -> UndefinedPath {
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "Q");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    match builder.explore() {
        Err(Halt::Undefined(path)) => *path,
        _ => panic!("the original automatic Given graph reaches its actual undefined read"),
    }
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-13", "FR-202-AC-25")]
#[test]
fn automatic_given_histories_merge_without_manufacturing_a_free_delay_policy() {
    for stop in [1, 2] {
        let world = undefined_policy_world_with_delays(
            &["b"],
            stop,
            false,
            "delay M::Call::b ~ discrete { 0 ms: 1 };\n",
        );
        let path = native_automatic_given_path(&world);
        assert_eq!(path.position, stop);
        assert_eq!(path.steps.len(), usize::try_from(stop).unwrap());
        assert_eq!(
            path.probability,
            one(),
            "both independent original Given rows produce every visible B episode"
        );
        for step in path.steps {
            assert_eq!(step.probability, one());
            assert!(
                step.choice_source.is_none(),
                "automatic Given draws do not create a scheduler decision"
            );
            assert!(matches!(step.choice, Some(ProductAction::Identity(_))));
            assert!(step.action.as_ref().unwrap().operation.contains("Call/b"));
            assert!(step.draw.as_ref().is_some_and(Vec::is_empty));
        }
    }
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-30", "FR-202-AC-25")]
#[test]
fn automatic_given_first_undefined_post_precedes_its_remaining_due_kernel() {
    let world = crate::timed_world::world_with_mode(
        &crate::timed_world::document(&["x"], &[("a", &["phase"]), ("b", &[])]),
        "profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         profile d = \"filament.value.integer-division.truncating/v1\";\n",
        &format!("{}\n\
            function quotient using v(divisor: Integer): Integer pure {{ 1 div divisor }}\n\
            pre A using v on M::Call::a {{ self.phase = 0 }}\n\
            post APost using v on M::Call::a {{ self.phase = 1 }}\n\
            pre B using v on M::Call::b {{ if self.phase = 0 then true else quotient(1 - self.phase) > 0 }}\n\
            delay M::Call::a ~ discrete {{ 0 ms: 1 }};\n\
            delay M::Call::b ~ discrete {{ 0 ms: 1 }};\n\
            workload W on M {{ weight Call::a = 1; weight Call::b = 0; }}\n\
            probabilistic Q using inf on M over (c: M::Call) under W on origin {{\
            long_run_fraction holds(quotient(1 - c.phase) >= 0) weighted by delay <= rational(1,2) }}",
            crate::timed_world::DENSE),
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let path = native_automatic_given_path(&world);
    assert_eq!(path.position, 1);
    assert_eq!(path.steps.len(), 1);
    assert_eq!(path.probability, one());
    assert_eq!(
        path.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target),
        "the first actual P read wins before any continuation precondition is queried"
    );
    assert!(path.steps[0]
        .action
        .as_ref()
        .unwrap()
        .operation
        .contains("Call/a"));
    assert!(path.steps[0].choice_source.is_none());
}

#[trace("FR-204-AC-20", "FR-196-AC-13")]
#[test]
fn automatic_given_distribution_keeps_distinct_complete_physical_chains() {
    let world = crate::timed_world::ready_zero_share_world(false, true);
    let system = world.system();
    let claim = crate::test_claims::claim_ref(world.package.checker_record(), "ZeroLaw");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        &crate::exact_probabilistic::route::native_test_operations::TestProbabilityOperations,
    )
    .unwrap();
    let initial = builder
        .explore()
        .unwrap_or_else(|_| panic!("original native Given graph"));
    let root = initial[0].2;
    let mut masses: Vec<_> = builder
        .edges
        .iter()
        .filter(|edge| edge.from == root)
        .map(|edge| edge.probability.clone())
        .collect();
    masses.sort();
    assert_eq!(
        masses,
        vec![
            Rational::new(1_u64.into(), 4_u64.into()).unwrap(),
            Rational::new(1_u64.into(), 4_u64.into()).unwrap(),
            Rational::new(1_u64.into(), 2_u64.into()).unwrap(),
        ],
        "the two C/A/B chains cannot merge merely because their first action and final state agree"
    );
}
