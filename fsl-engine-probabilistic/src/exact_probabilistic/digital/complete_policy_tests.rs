// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete original Given policies through the native due frontier.

use super::*;
use crate::exact_probabilistic::item::fixture::shared;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use fsl_replay_base::product_action::FreeDelay;
use ix_trace_rs::{implements, trace};

/// The rational `numerator / denominator` as the retained exact value the product
/// fields hold.
fn ratio(numerator: i64, denominator: i64) -> Q {
    shared(Cancel::new())
        .small(numerator, denominator)
        .expect("a small rational fits the test bounds")
}

// PORT-JUDGEMENT: `FreeDelayRow` holds plain `ScheduledIdentity` values while the
// builder works in shared `Sid`s, so the row comparison is by identity value.
fn same_given(row: &[(ScheduledIdentity, u64)], drawn: &[(Sid, u64)]) -> bool {
    row.len() == drawn.len()
        && row
            .iter()
            .zip(drawn)
            .all(|((got, got_ticks), (want, want_ticks))| got == &**want && got_ticks == want_ticks)
}

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero" => {
            complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero(scenario)
        }
        "complete_tick_policy_preserves_typed_stop_before_trying_another_assignment" => {
            complete_tick_policy_preserves_typed_stop_before_trying_another_assignment(scenario)
        }
        "complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post" => {
            complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post(scenario)
        }
        "complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge" => {
            complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge(
                scenario,
            )
        }
        "complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion" => {
            complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion(
                scenario,
            )
        }
        "complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode" => {
            complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode(scenario)
        }
        "automatic_given_histories_merge_without_manufacturing_a_free_delay_policy" => {
            automatic_given_histories_merge_without_manufacturing_a_free_delay_policy(scenario)
        }
        "automatic_given_first_undefined_post_precedes_its_remaining_due_kernel" => {
            automatic_given_first_undefined_post_precedes_its_remaining_due_kernel(scenario)
        }
        "automatic_given_distribution_keeps_distinct_complete_physical_chains" => {
            automatic_given_distribution_keeps_distinct_complete_physical_chains(scenario)
        }
        _ => return false,
    }
    true
}

#[implements("FR-204-AC-45")]
fn native_ready<'model, S: Scenario<'model>>(
    stop: Option<u8>,
    scenario: &mut S,
    consume: impl FnOnce(
        &mut Builder<'_, '_, '_, '_, S::Operations>,
        usize,
        &DState,
        &Trajectory,
        &[Window],
    ),
) {
    native_ready_with_bound(stop, 3, scenario, consume)
}

#[implements("FR-204-AC-45")]
fn native_ready_with_bound<'model, S: Scenario<'model>>(
    stop: Option<u8>,
    _legal_until: u64,
    scenario: &mut S,
    consume: impl FnOnce(
        &mut Builder<'_, '_, '_, '_, S::Operations>,
        usize,
        &DState,
        &Trajectory,
        &[Window],
    ),
) {
    let (request, claim, _) = scenario.fixture(usize::from(stop.unwrap_or(0)));
    let cancel = Cancel::new();
    let item = shared(cancel.clone());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let fire = timed
        .delay(&initial, &item.one().unwrap(), &mut item.ctx_mut())
        .unwrap()
        .unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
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
    // PORT-JUDGEMENT: the old stop 0 spent a 19-byte prefix against a 19-byte
    // bound. The storage is now the item's builder budget, so stop 0 leases
    // every free byte, and the first reservation of the search must stop.
    let exhausted = (stop == Some(0)).then(|| {
        let storage = item.storage();
        storage
            .reserve(storage.bound() - storage.live())
            .expect("the free bytes reserve")
    });
    if let Some(stop) = stop {
        if stop == 1 {
            cancel.cancel(CancelCause::Deadline);
            cancel.cancel(CancelCause::Requested);
        }
        builder.caller_admission = Some(Rc::new(RefCell::new(
            scenario.operations().admission(item),
        )));
        builder.working_bytes = None;
    }
    consume(&mut builder, at, &ready, &trajectory, &windows);
    drop(builder);
    // PORT-JUDGEMENT: `assert_eq!(storage, 19, "the failed search cannot refund
    // its prefix")` asserted a cumulative counter, which leases no longer have
    // (a failed search releases what it dropped). The exhausted stop is
    // asserted by `consume` itself.
    drop(exhausted);
}

#[trace("FR-204-AC-20", "FR-196-AC-29", "FR-202-AC-8")]
fn complete_tick_policy_searches_every_positive_given_row_beyond_candidate_zero<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    native_ready(None, scenario, |builder, at, _, trajectory, windows| {
        let item = builder.item;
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
            assert!(same_given(&row.given, &drawn));
            assert_eq!(row.free[0].1, FreeDelay::Tick(given + 1));
        }
        let racers = vec![(
            c,
            vec![(0, item.small(1, 2).unwrap()), (1, item.small(1, 2).unwrap())],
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
            for row in rows.iter() {
                let FreeDelay::Tick(ticks) = row.free[0].1 else {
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
fn complete_tick_policy_preserves_typed_stop_before_trying_another_assignment<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for stop in [0, 1] {
        native_ready(
            Some(stop),
            scenario,
            |builder, _, _, trajectory, windows| {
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
                    (0, Err(Halt::Refusal(ProductRefusal::Stopped(stopped))))
                        if stop_cause(&stopped) == Some(StopCause::StorageLimit) => {}
                    (1, Err(Halt::Refusal(ProductRefusal::Stopped(stopped))))
                        if stop_cause(&stopped) == Some(StopCause::Deadline) => {}
                    _ => panic!("a typed first stop is not a disabled assignment"),
                }
            },
        );
    }
}

#[implements("FR-202-AC-8", "FR-204-AC-20")]
fn native_undefined_policy<'model, S: Scenario<'model>>(scenario: &mut S) -> UndefinedPath {
    native_undefined_policy_from(scenario, false)
}

#[implements("FR-202-AC-8", "FR-204-AC-20")]
fn native_undefined_policy_from<'model, S: Scenario<'model>>(
    scenario: &mut S,
    with_parent_episode: bool,
) -> UndefinedPath {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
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
                ratio(1, 2),
                "factored graph-edge masses remain unchanged"
            );
            assert_eq!(
                edge.step.as_ref().unwrap().probability,
                ratio(1, 1),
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

#[implements("FR-202-AC-8", "FR-204-AC-20")]
fn native_policy_move<N: ProbabilityOperations>(
    builder: &mut Builder<'_, '_, '_, '_, N>,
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
    let item = builder.item;
    let mut total = item.zero()?;
    for (_, probability) in support {
        total = item.add(&total, probability)?;
    }
    let conditioned = support
        .iter()
        .map(|(ticks, probability)| {
            let share = item
                .div(probability, &total)?
                .ok_or_else(|| fault("given-support-has-mass"))?;
            Ok((*ticks, share))
        })
        .collect::<Step<Vec<_>>>()?;
    builder.free_delays_moves(at, &trajectory, vec![(a, conditioned)], &windows)
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
fn complete_tick_policy_merges_disjoint_given_rows_at_the_first_undefined_post<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let path = native_undefined_policy(scenario);
    assert_eq!(path.steps.len(), 1);
    assert_eq!(
        path.probability,
        ratio(1, 1),
        "both positive Given rows yield this same original visible post"
    );
    assert_eq!(path.steps[0].probability, ratio(1, 1));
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
    assert!(rows.iter().all(|row| row.free[0].1 == FreeDelay::Tick(0)));
}

#[trace("FR-202-AC-8", "FR-202-AC-25", "FR-204-AC-20", "FR-204-AC-21")]
fn complete_tick_policy_conditions_each_visible_prefix_before_later_histories_diverge<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let path = native_undefined_policy(scenario);
    assert_eq!(path.steps.len(), 2);
    assert_eq!(
        path.steps[0].probability,
        ratio(1, 3),
        "both later second-operation histories contribute to the shared first prefix"
    );
    assert_eq!(
        path.steps[1].probability,
        ratio(1, 2)
    );
    assert_eq!(
        path.probability,
        ratio(1, 6),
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
fn complete_tick_policy_refuses_an_unobserved_positive_given_row_without_a_completion<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    native_ready_with_bound(None, 2, scenario, |builder, at, _, trajectory, windows| {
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
        assert_eq!(good.free[0].1, FreeDelay::Tick(1));
        let half = ratio(1, 2);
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
fn complete_tick_policy_retains_merged_factors_in_a_completed_parent_episode<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let path = native_undefined_policy_from(scenario, true);
    assert_eq!(path.steps.len(), 2);
    assert_eq!(path.position, 2);
    assert_eq!(
        path.probability,
        ratio(1, 1),
        "each of two whole episodes has the same visible B post under both Given rows"
    );
    for step in &path.steps {
        assert_eq!(
            step.probability,
            ratio(1, 1),
            "a completed parent trace cannot retain one latent Given row's half mass"
        );
        assert!(step.action.as_ref().unwrap().operation.contains("Call/b"));
        let Some(ProductAction::FreeDelays(rows)) = &step.choice else {
            panic!("each original scheduler policy is complete")
        };
        assert_eq!(rows.len(), 2);
        assert!(rows.iter().all(|row| row.free[0].1 == FreeDelay::Tick(0)));
    }
    assert_ne!(path.steps[0].target, path.steps[1].target);
    assert_eq!(
        path.read,
        UndefinedRead::Predicate(super::super::PredicateRole::Target)
    );
}

#[implements("FR-204-AC-20", "FR-204-AC-21")]
fn native_automatic_given_path<'model, S: Scenario<'model>>(
    index: usize,
    scenario: &mut S,
) -> UndefinedPath {
    let (request, claim, _) = scenario.fixture(index);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
    )
    .unwrap();
    match builder.explore() {
        Err(Halt::Undefined(path)) => *path,
        _ => panic!("the original automatic Given graph reaches its actual undefined read"),
    }
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-13", "FR-202-AC-25")]
fn automatic_given_histories_merge_without_manufacturing_a_free_delay_policy<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for stop in [1, 2] {
        let path = native_automatic_given_path(usize::try_from(stop - 1).unwrap(), scenario);
        assert_eq!(path.position, stop);
        assert_eq!(path.steps.len(), usize::try_from(stop).unwrap());
        assert_eq!(
            path.probability,
            ratio(1, 1),
            "both independent original Given rows produce every visible B episode"
        );
        for step in path.steps {
            assert_eq!(step.probability, ratio(1, 1));
            assert!(
                step.choice_source.is_none(),
                "automatic Given draws do not create a scheduler decision"
            );
            assert!(matches!(step.choice, Some(ProductAction::Identity(_))));
            assert!(step.action.as_ref().unwrap().operation.contains("Call/b"));
            assert!(step.draw.as_ref().is_some_and(|draw| draw.is_empty()));
        }
    }
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-30", "FR-202-AC-25")]
fn automatic_given_first_undefined_post_precedes_its_remaining_due_kernel<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let path = native_automatic_given_path(0, scenario);
    assert_eq!(path.position, 1);
    assert_eq!(path.steps.len(), 1);
    assert_eq!(path.probability, ratio(1, 1));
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
fn automatic_given_distribution_keeps_distinct_complete_physical_chains<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let (request, claim, _) = scenario.fixture(0);
    let item = shared(Cancel::new());
    let system = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &scenario.exact_limits(),
        item,
        Some(false),
        scenario.operations(),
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
    // PORT-JUDGEMENT: exact rationals have no `Ord`, so the masses sort by the
    // item's exact comparison.
    masses.sort_by(|left, right| item.cmp(left, right).unwrap());
    assert_eq!(
        masses,
        vec![
            ratio(1, 4),
            ratio(1, 4),
            ratio(1, 2),
        ],
        "the two C/A/B chains cannot merge merely because their first action and final state agree"
    );
}
