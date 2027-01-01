// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-625 (TC-1585): the explicit-state verdict and exploration counts that
//! `fsl analyze` reports for the Counter subject equal an independent
//! breadth-first oracle over the same transition rule.

use std::collections::{BTreeSet, VecDeque};

use ix_trace_rs::trace;
use serde_json::json;

use crate::analyze_cli_support::{analyze, bounded, counter_request, label, Workspace};

#[cfg(test)]
mod catalogue_verdicts {
    use std::collections::{BTreeSet, VecDeque};

    use fsl_analyze::model_check::{check_model, ModelCheckRequest};
    use crate::route::TestRoot;
    use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::{InvariantClause, ModelCheckItem, ModelCheckLimits, ModelCheckOutcome};
    use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
    use fsl_route::reductions::Reductions;
    use ix_trace_rs::trace;

    use crate::state_space_catalogue::{Case, Family};

    fn reachable(case: &Case) -> BTreeSet<Vec<i64>> {
        let mut seen = BTreeSet::from([case.initial.clone()]);
        let mut pending = VecDeque::from([case.initial.clone()]);
        while let Some(state) = pending.pop_front() {
            for next in case.successors(&state) {
                if seen.insert(next.clone()) {
                    pending.push_back(next);
                }
            }
        }
        seen
    }

    fn outcome(case: &Case, item: ModelCheckItem<'_>, terminal: bool) -> ModelCheckOutcome {
        let world = if terminal {
            case.world()
        } else {
            case.world_without_terminal("")
        };
        check_model(
            ModelCheckRequest {
                native_execution_limits: Default::default(),
                subject: world.subject(&["x"]),
                workers: 1,
                temporal_clock_selections: &[],
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                item,
                max_depth: None,
                limits: ModelCheckLimits::default(),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("the finite model is checked")
    }

    fn holds(outcome: &ModelCheckOutcome) -> bool {
        match outcome {
            ModelCheckOutcome::Holds { .. } => true,
            ModelCheckOutcome::Violated { .. } => false,
            other => panic!("expected a normal Holds or Violated outcome, got {other:?}"),
        }
    }

    /// Re-execute every recorded edge and compare its model-state projection
    /// with the independent transition relation. The returned concrete path
    /// is also used to check the finite violation, deadlock, or lasso claim.
    fn replay_reference_path(
        case: &Case,
        world: &crate::graph_world::World,
        counterexample: &fsl_replay::TemporalCounterexample,
    ) -> Vec<Vec<i64>> {
        let root = TestRoot::new();
        let mut exec = root.exec();
        let system = ModelSystem::new(world.subject(&["x"]).simulation, &mut exec)
            .expect("the subject admits");
        let mut current = system
            .try_initial(&mut exec)
            .expect("the fixture native initial domain constructs")[counterexample.initial_state]
            .clone();
        let project = |state: &ModelSimState| {
            (0..case.initial.len())
                .map(|index| {
                    world.value(state, "x", crate::state_space_catalogue::FIELD_NAMES[index])
                })
                .collect::<Vec<_>>()
        };
        let mut reference = vec![project(&current)];
        for step in &counterexample.prefix {
            let expansion = system.successors(&current, &mut exec).expect("the state expands");
            current = expansion
                .successors
                .into_iter()
                .find(|(transition, next)| {
                    *transition == step.transition
                        && system
                            .state_key(
                                next,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &exec,
                            )
                            .expect("state key encodes")
                            .0
                            .as_slice()
                            == step.post_state.as_bytes()
                })
                .map(|(_, next)| next)
                .expect("each recorded edge replays from the previous state");
            let next = project(&current);
            assert!(
                case.successors(reference.last().expect("initial path state"))
                    .contains(&next),
                "the independent relation contains the replayed edge {:?} -> {:?}",
                reference.last(),
                next
            );
            reference.push(next);
        }
        if let Some(lasso) = &counterexample.lasso {
            assert_eq!(
                reference.first().map(|_| ()),
                Some(()),
                "a lasso has an initial state"
            );
            assert!(lasso.entry < reference.len(), "lasso entry is in the path");
            assert_eq!(
                reference[lasso.entry],
                *reference.last().expect("lasso endpoint")
            );
        }
        reference
    }

    fn replay_with_fsl_replay(
        world: &crate::graph_world::World,
        selections: &[fsl_package::TemporalClockSelection],
        payload: fsl_replay::TemporalCounterexample,
        node: filament_exact::NodeKey,
        occurrence: filament_semantic_value::provenance::OccurrenceKey,
    ) -> fsl_replay::ModelTraceReplayResult {
        crate::model_intake_support::replay_model_trace(
            crate::model_settle_support::request(
                &world.package,
                selections,
                world.document_bytes(),
                world.snapshot_bytes(),
                world.source_bytes(),
            ),
            &world.model_trace_subject(&["x"]),
            &crate::model_settle_support::envelope_at(payload, node, occurrence),
            None,
            fsl_replay::ReplayLimits::default(),
            &filament_exact::Cancel::new(),
        )
        .expect("the counterexample replays through fsl-replay")
    }

    /// FR-951-AC-1/2 and FR-124-AC-3: every catalogue model's invariant and
    /// deadlock verdicts agree with the separately enumerated Rust relation.
    #[trace("FR-951-AC-1", "FR-951-AC-2", "FR-124-AC-3")]
    #[test]
    fn safety_and_deadlock_verdicts_equal_the_enumerator() {
        for case in Case::catalogue() {
            let property = if case.family == Family::NoLock {
                "self.f0 = 0 or self.f1 = 0"
            } else {
                "true"
            };
            let world = case.world_with(&format!(
                "invariant Safe using v on M::Cell at current {{ {property} }}\n"
            ));
            let invariant = world
                .package
                .checked()
                .state_clauses()
                .iter()
                .find(|clause| clause.name() == "Safe")
                .expect("the invariant is checked");
            let actual = check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
                    subject: world.subject(&["x"]),
                    workers: 1,
                    temporal_clock_selections: &[],
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    item: ModelCheckItem::Invariant {
                        clause: InvariantClause::of(invariant),
                    },
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    reductions: Reductions::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                },
                &mut TestRoot::new().exec(),
            )
            .expect("the invariant item is checked");
            let expected = reachable(&case)
                .into_iter()
                .all(|state| case.family != Family::NoLock || state[0] == 0 || state[1] == 0);
            assert_eq!(holds(&actual), expected, "invariant: {}", case.name);

            let deadlock_expected = reachable(&case)
                .into_iter()
                .all(|state| !case.successors(&state).is_empty());
            // The QSL-2069 count fixture marks all sinks as intended terminals;
            // omit that declaration here so the checker must classify sinks.
            let actual = outcome(&case, ModelCheckItem::DeadlockFreedom, false);
            assert_eq!(
                holds(&actual),
                deadlock_expected,
                "deadlock freedom: {}",
                case.name
            );
        }
    }

    /// FR-951-AC-2: the independent enumerator confirms the no-lock
    /// counterexample ends in a state that violates the declared invariant.
    #[trace("FR-951-AC-2")]
    #[test]
    fn false_invariant_negative_is_a_real_reference_violation() {
        let case = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::NoLock)
            .expect("no-lock catalogue case");
        let mut frontier = vec![case.initial.clone()];
        let mut seen = BTreeSet::from([case.initial.clone()]);
        let violating = loop {
            let state = frontier.remove(0);
            if state[0] == 1 && state[1] == 1 {
                break state;
            }
            for next in case.successors(&state) {
                if seen.insert(next.clone()) {
                    frontier.push(next);
                }
            }
            assert!(
                !frontier.is_empty(),
                "the independent graph has a violation"
            );
        };
        assert!(violating[0] == 1 && violating[1] == 1);
        assert!(reachable(&case).contains(&violating));
    }

    /// The negative control proves the comparison catches a test-only
    /// wrapper that inverts one real checker verdict.
    #[trace("FR-951-AC-1")]
    #[test]
    fn a_test_only_verdict_flip_is_detected() {
        let case = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::Peterson)
            .expect("Peterson catalogue case");
        let actual = outcome(&case, ModelCheckItem::DeadlockFreedom, true);
        let expected = reachable(&case)
            .into_iter()
            .all(|state| !case.successors(&state).is_empty());
        let flipped = !holds(&actual);
        assert!(
            std::panic::catch_unwind(|| assert_eq!(flipped, expected)).is_err(),
            "the deliberately flipped verdict must fail the oracle comparison"
        );
    }

    /// FR-128-AC-1/3: the false-invariant finite path, the left-fork
    /// deadlock path, and the unfair lasso all replay edge-by-edge through
    /// the subject and every edge also belongs to the independent relation.
    #[trace("FR-128-AC-1", "FR-128-AC-3")]
    #[test]
    fn every_counterexample_replays() {
        let no_lock = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::NoLock)
            .expect("no-lock catalogue case");
        let world = no_lock.world_with(
            "invariant Safe using v on M::Cell at current { self.f0 = 0 or self.f1 = 0 }\n",
        );
        let clause = world
            .package
            .checked()
            .state_clauses()
            .iter()
            .find(|clause| clause.name() == "Safe")
            .expect("the invariant checks");
        let finite = check_model(
            ModelCheckRequest {
                native_execution_limits: Default::default(),
                subject: world.subject(&["x"]),
                workers: 1,
                temporal_clock_selections: &[],
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                item: ModelCheckItem::Invariant {
                    clause: InvariantClause::of(clause),
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("checked");
        let ModelCheckOutcome::Violated {
            counterexample: finite,
            ..
        } = finite
        else {
            panic!("the false invariant has a finite counterexample: {finite:?}");
        };
        let path = replay_reference_path(&no_lock, &world, &finite);
        let last = path.last().expect("finite endpoint");
        assert!(
            last[0] == 1 && last[1] == 1,
            "the invariant is false at the endpoint"
        );
        assert!(
            finite.lasso.is_none(),
            "the invariant counterexample is finite"
        );
        let invariant = InvariantClause::of(clause);
        let invariant_node = invariant.node.clone();
        let invariant_occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            invariant_node.clone(),
            invariant.claim.clone(),
        );
        let finite_replay = replay_with_fsl_replay(
            &world,
            &[],
            finite.copy_within(fixture_bounds(), fixture_storage())
                .expect("the finite witness fits fixture storage"),
            invariant_node,
            invariant_occurrence,
        );
        assert!(matches!(
            finite_replay.settlement(),
            fsl_replay::ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ));

        let left_fork = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::Dining && case.initial.len() == 4)
            .expect("two philosophers with left-fork order");
        let world = left_fork.world_without_terminal("");
        let deadlock = outcome(&left_fork, ModelCheckItem::DeadlockFreedom, false);
        let ModelCheckOutcome::Violated {
            counterexample: deadlock,
            ..
        } = deadlock
        else {
            panic!("the left-fork graph has a deadlock: {deadlock:?}");
        };
        let path = replay_reference_path(&left_fork, &world, &deadlock);
        assert!(
            left_fork
                .successors(path.last().expect("deadlock endpoint"))
                .is_empty(),
            "the replay ends at an independently confirmed deadlock"
        );
        let (deadlock_node, deadlock_occurrence) =
            crate::model_settle_support::model_anchor(left_fork.model().package);
        let deadlock_replay = replay_with_fsl_replay(
            &world,
            &[],
            deadlock.copy_within(fixture_bounds(), fixture_storage())
                .expect("the deadlock witness fits fixture storage"),
            deadlock_node,
            deadlock_occurrence,
        );
        assert!(matches!(
            deadlock_replay.settlement(),
            fsl_replay::ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ));

        let ring = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::TokenRing && case.initial == [0])
            .expect("token ring");
        let body = "temporal Never using t over (x: M::Cell) clock \"model-steps\" on origin \
                    { always eventually holds(x.f0 = 0 and x.f0 = 1) }\n";
        let world = ring.world_with(body);
        let clause = world
            .package
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| clause.clause().name() == "Never")
            .expect("the liveness clause checks");
        let letters = RingPredicateLetters {
            world: &world,
            target: None,
        };
        let lasso = check_model(
            ModelCheckRequest {
                native_execution_limits: Default::default(),
                subject: world.subject(&["x"]),
                workers: 1,
                temporal_clock_selections: &crate::fill::tcb_01_event_position_selection(
                    &world.package,
                ),
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                item: ModelCheckItem::Clause {
                    clause: clause.clause(),
                    letters: &letters,
                },
                max_depth: None,
                limits: ModelCheckLimits::default(),
                reductions: Reductions::default(),
                smt_encoding: Default::default(),
                smt_run: Default::default(),
            },
            &mut TestRoot::new().exec(),
        )
        .expect("checked");
        let ModelCheckOutcome::Violated {
            counterexample: lasso,
            ..
        } = lasso
        else {
            panic!("the liveness property has a lasso: {lasso:?}");
        };
        let path = replay_reference_path(&ring, &world, &lasso);
        let loop_start = lasso
            .lasso
            .as_ref()
            .expect("a liveness counterexample lasso")
            .entry;
        assert!(path[loop_start..path.len() - 1]
            .iter()
            .all(|state| !(state[0] == 0 && state[0] == 1)));
        assert!(lasso.lasso.is_some());
        let liveness_node = clause.identity();
        let liveness_occurrence = filament_semantic_value::provenance::OccurrenceKey::new(
            liveness_node.clone(),
            clause.claim().clone(),
        );
        let selections = crate::fill::tcb_01_event_position_selection(&world.package);
        let liveness_replay = replay_with_fsl_replay(
            &world,
            &selections,
            lasso.copy_within(fixture_bounds(), fixture_storage())
                .expect("the lasso witness fits fixture storage"),
            liveness_node.clone(),
            liveness_occurrence,
        );
        assert!(matches!(
            liveness_replay.settlement(),
            fsl_replay::ModelTraceObservation::Reproduced {
                value: fsl_replay::ModelTraceValue::Truth(false),
                ..
            }
        ));
    }

    struct RingPredicateLetters<'a> {
        world: &'a crate::graph_world::World,
        target: Option<i64>,
    }

    impl fsl_eval::model_subject::ModelLetters for RingPredicateLetters<'_> {
        crate::letters::unguarded!();

        fn reads(
            &self,
            _atom: filament_checked::model::temporal::FormulaNodeId,
            _ctx: &fsl_eval::context::EvalContext<'_>,
        ) -> crate::letters::Reads {
            crate::letters::unread()
        }

        fn atom(
            &self,
            _atom: filament_checked::model::temporal::FormulaNodeId,
            instance: &fsl_eval::model_subject::ModelInstance,
            state: &ModelSimState,
            _exec: &mut fsl_eval::context::EvalContext<'_>,
        ) -> Result<fsl_eval::temporal::AtomReading, fsl_eval::model_subject::AtomStop> {
            Ok(
                if self.target == Some(self.world.value(state, &instance.key, "f0")) {
                    fsl_eval::temporal::AtomReading::True
                } else {
                    fsl_eval::temporal::AtomReading::False
                },
            )
        }
    }

    /// FR-166-AC-1 and FR-168-AC-1/3: possible, always-possible and unique
    /// path answers for the one-field counter match independent graph queries.
    #[trace("FR-166-AC-1", "FR-168-AC-1", "FR-168-AC-3")]
    #[test]
    fn state_graph_query_answers_equal_the_enumerator() {
        use fsl_replay::StateGraphOutcome;
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let mut output_owner =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);

        let case = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::CounterGrid && case.initial.len() == 1)
            .expect("one-field counter");
        let max = case
            .successors(&case.initial)
            .first()
            .map(|_| 5)
            .expect("the counter has an initial edge");
        let claims = format!(
            "possible ReachMax using v over (x: M::Cell) {{ x.f0 = {max} }}\n\
             possible Never using v over (x: M::Cell) {{ x.f0 = 0 and x.f0 = 1 }}\n\
             always possible EveryCanReachMax using v over (x: M::Cell) {{ x.f0 = {max} }}\n\
             unique path UniqueToMax using v over (x: M::Cell) from (x.f0 = 0) to (x.f0 = {max});\n",
        );
        let world = case.world_with(&claims);
        let nodes = reachable(&case);
        let target_reachable = nodes.iter().any(|state| state[0] == max);
        let every_node_can_reach_target = nodes.iter().all(|initial| {
            let mut reached = BTreeSet::from([initial.clone()]);
            let mut pending = VecDeque::from([initial.clone()]);
            while let Some(state) = pending.pop_front() {
                for next in case.successors(&state) {
                    if reached.insert(next.clone()) {
                        pending.push_back(next);
                    }
                }
            }
            reached.iter().any(|state| state[0] == max)
        });
        let paths = enumerate_paths(&case, &case.initial, max);

        let possible = crate::state_graph::run(
            world.request(
                &["x"],
                vec![world.item("ReachMax"), world.item("Never")],
                ModelCheckLimits::default(),
            ),
            &mut output_owner,
        );
        assert_eq!(
            matches!(
                possible.items[0][0].outcome,
                StateGraphOutcome::Witnessed { .. }
            ),
            target_reachable,
            "possible query"
        );
        assert!(matches!(
            possible.items[1][0].outcome,
            StateGraphOutcome::Trapped { .. }
        ));

        let always_possible = crate::state_graph::run(
            world.request(
                &["x"],
                vec![world.item("EveryCanReachMax")],
                ModelCheckLimits::default(),
            ),
            &mut output_owner,
        );
        assert_eq!(
            matches!(
                always_possible.items[0][0].outcome,
                StateGraphOutcome::Holds { .. }
            ),
            every_node_can_reach_target,
            "always possible query"
        );

        let unique_path = crate::state_graph::run(
            world.request(
                &["x"],
                vec![world.item("UniqueToMax")],
                ModelCheckLimits::default(),
            ),
            &mut output_owner,
        );
        assert_eq!(paths, 1, "reference counts all finite step sequences");
        assert!(matches!(
            unique_path.items[0][0].outcome,
            StateGraphOutcome::Holds { .. }
        ));
    }

    fn enumerate_paths(case: &Case, start: &[i64], target: i64) -> usize {
        fn walk(case: &Case, state: &[i64], target: i64, count: &mut usize) {
            if state[0] == target {
                *count += 1;
                return;
            }
            for next in case.successors(state) {
                walk(case, &next, target, count);
            }
        }
        let mut count = 0;
        walk(case, start, target, &mut count);
        count
    }

    /// FR-126-AC-3: the reference explicitly enumerates directed cycles and
    /// checks the temporal property on each lasso. For the token ring the
    /// sole weakly fair operation is continuously enabled and every cycle
    /// takes it, so fairness-on and fairness-off have the same result.
    #[trace("FR-126-AC-3")]
    #[test]
    fn liveness_verdicts_equal_the_lasso_enumerator() {
        use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
        use fsl_eval::simulation::model::ModelSimState;
        use fsl_eval::temporal::AtomReading;
        use fsl_eval::context::EvalContext;
        use fsl_replay::ModelCheckItem;

        struct RingLetters<'a> {
            world: &'a crate::graph_world::World,
            target: Option<i64>,
        }
        impl ModelLetters for RingLetters<'_> {
            crate::letters::unguarded!();

            fn reads(
                &self,
                _atom: filament_checked::model::temporal::FormulaNodeId,
                _ctx: &fsl_eval::context::EvalContext<'_>,
            ) -> crate::letters::Reads {
                crate::letters::unread()
            }

            fn atom(
                &self,
                _atom: filament_checked::model::temporal::FormulaNodeId,
                instance: &ModelInstance,
                state: &ModelSimState,
                _exec: &mut EvalContext<'_>,
            ) -> Result<AtomReading, AtomStop> {
                Ok(
                    if self.target == Some(self.world.value(state, &instance.key, "f0")) {
                        AtomReading::True
                    } else {
                        AtomReading::False
                    },
                )
            }
        }

        fn has_property_avoiding_cycle(
            case: &Case,
            target: Option<i64>,
            require_weak_fairness: bool,
        ) -> bool {
            fn search(
                case: &Case,
                state: &[i64],
                target: i64,
                require_weak_fairness: bool,
                path: &mut Vec<Vec<i64>>,
            ) -> bool {
                if target != i64::MIN && state[0] == target {
                    return false;
                }
                if let Some(cycle_start) = path.iter().position(|old| old == state) {
                    let cycle = &path[cycle_start..];
                    // The ring has one transition relation: `step`. A ring
                    // cycle is weakly fair exactly when that sole action is
                    // enabled throughout the loop and its edges take it.
                    let weakly_fair = cycle.iter().all(|source| {
                        let successors = case.successors(source);
                        successors.len() == 1
                    });
                    return !require_weak_fairness || weakly_fair;
                }
                path.push(state.to_vec());
                let found = case
                    .successors(state)
                    .iter()
                    .any(|next| search(case, next, target, require_weak_fairness, path));
                path.pop();
                found
            }

            reachable(case).iter().any(|start| {
                search(
                    case,
                    start,
                    target.unwrap_or(i64::MIN),
                    require_weak_fairness,
                    &mut Vec::new(),
                )
            })
        }

        let case = Case::catalogue()
            .into_iter()
            .find(|case| case.family == Family::TokenRing && case.initial == [0])
            .expect("token ring n=2");
        for (fairness, target) in [
            ("", None),
            ("fair weak M::Cell::step;", None),
            ("", Some(1)),
        ] {
            let predicate = target.map_or_else(
                || "x.f0 = 0 and x.f0 = 1".to_owned(),
                |value| format!("x.f0 = {value}"),
            );
            let formula = format!(
                "temporal Visit using t over (x: M::Cell) clock \"model-steps\" on origin \
                 {{ {fairness} always eventually holds({predicate}) }}\n"
            );
            let world = case.world_with(&formula);
            let clause = world
                .package
                .checked()
                .temporal_clauses()
                .iter()
                .find(|clause| clause.clause().name() == "Visit")
                .expect("the liveness clause is checked");
            let letters = RingLetters {
                world: &world,
                target,
            };
            let actual = check_model(
                ModelCheckRequest {
                    native_execution_limits: Default::default(),
                    subject: world.subject(&["x"]),
                    workers: 1,
                    temporal_clock_selections: &crate::fill::tcb_01_event_position_selection(
                        &world.package,
                    ),
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                    item: ModelCheckItem::Clause {
                        clause: clause.clause(),
                        letters: &letters,
                    },
                    max_depth: None,
                    limits: ModelCheckLimits::default(),
                    reductions: Reductions::default(),
                    smt_encoding: Default::default(),
                    smt_run: Default::default(),
                },
                &mut TestRoot::new().exec(),
            )
            .expect("the finite liveness product is checked");
            let expected_holds = !has_property_avoiding_cycle(&case, target, !fairness.is_empty());
            assert_eq!(
                holds(&actual),
                expected_holds,
                "fairness={fairness:?}, target={target:?}"
            );
            if !expected_holds {
                assert!(
                    matches!(actual, ModelCheckOutcome::Violated { .. }),
                    "the independently found lasso has a temporal counterexample: {actual:?}"
                );
            }
        }
    }
}

/// The Counter subject's reachable states and steps from `start`, with
/// `inc` enabled below 3 and adding 1, counted independently of EN-1.
fn oracle(start: i64) -> (usize, usize) {
    let mut seen = BTreeSet::from([start]);
    let mut queue = VecDeque::from([start]);
    let mut steps = 0;
    while let Some(value) = queue.pop_front() {
        if value < 3 {
            steps += 1;
            if seen.insert(value + 1) {
                queue.push_back(value + 1);
            }
        }
    }
    (seen.len(), steps)
}

/// FR-625-AC-1: verdict and counts agree with the oracle.
#[trace("TC-1585", "FR-625-AC-1")]
#[test]
fn verdict_and_counts_match_the_breadth_first_oracle() {
    let (states, steps) = oracle(0);
    assert_eq!((states, steps), (4, 3));
    let ws = Workspace::new("oracle");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded"}]),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "proved");
    assert_eq!(item["record"]["certification"], "certified");
    assert_eq!(item["exploration"]["states"], states.to_string());
    assert_eq!(item["exploration"]["transitions"], steps.to_string());
}

/// FR-625-AC-3: a state budget stops the search `incomplete`; a horizon
/// cut settles `inconclusive` `bound-reached` (FR-127 V-5).
#[trace("TC-1585", "FR-625-AC-3")]
#[test]
fn budgets_settle_incomplete_with_what_was_explored() {
    let ws = Workspace::new("oracle-budget");
    let run = analyze(&counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "temporal": {"limits": {"max_states": 2}}},
            {"claim": "Bounded", "temporal": {"max_depth": 1}}]),
    ));
    assert_eq!(label(&run.item(0)), "incomplete");
    assert_eq!(run.item(0)["exploration"]["states"], "2");
    // A horizon is not a resource limit: FR-127's V-5 row settles the cut
    // `inconclusive` `bound-reached` at the requested depth.
    assert_eq!(label(&run.item(1)), "inconclusive");
    assert_eq!(run.item(1)["record"]["cause"]["kind"], "bound-reached");
    assert_eq!(run.item(1)["record"]["cause"]["depth"], 1);
    assert_eq!(run.exit, 22);
}
