// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete coverage controls over the checked native counter relation.

use fsl_eval::simulation::model::{
    assess_bounded_model_coverage, run_guided_model_suite, sample_model_walk,
    BoundedCoverageClosure, BoundedCoverageError, BoundedCoverageLimits, BoundedCoverageStop,
    CoverageReplayPath, GuidedSuiteRequest, GuidedSuiteStop, SeededProposalLimits,
};

use super::*;

fn scalar_counter(operations: &[&str], clauses: &str) -> World {
    let operations = operations
        .iter()
        .map(|name| operation(name, &[], None, frame(&["value"], false, false)))
        .collect();
    let mut document: Json = serde_json::from_slice(&counters_document(operations, false)).unwrap();
    let types = document["types"].as_array_mut().unwrap();
    *types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Level"))
        .unwrap() = bound_type("Level", 5);
    let counter = types
        .iter_mut()
        .find(|ty| ty["identity"] == ident("Counter"))
        .unwrap();
    counter["fields"]
        .as_array_mut()
        .unwrap()
        .retain(|field| field["name"] != "next");
    build_world_document(document.to_string().into_bytes(), clauses, false, false)
        .expect("the scalar counter checks")
}

fn scalar_root(world: &mut World, name: &str, value: i64) -> DocumentRef {
    let root = world.start(name, &[Obj("c1", value, 0, None)]);
    let bytes = world
        .snapshots
        .get_mut(&root)
        .expect("the selected snapshot");
    let mut document: Json = serde_json::from_slice(bytes).unwrap();
    document["populations"][0]["objects"][0]["fields"]
        .as_object_mut()
        .unwrap()
        .remove("next")
        .expect("the generic counter fixture declares next");
    *bytes = document.to_string().into_bytes();
    root
}

fn limits() -> BoundedCoverageLimits {
    BoundedCoverageLimits {
        horizon: 2,
        max_path_steps: 2,
        position_limit: 10_000,
        max_contexts: 64,
        max_transition_visits: 256,
        max_suite_paths: 16,
        max_suite_steps: 32,
        max_report_bytes: 1 << 20,
    }
}

#[trace("FR-1074-AC-2")]
#[test]
fn native_walks_cover_every_edge_without_covering_any_pair() {
    let clauses = format!("{INC}\n{RESET}\n{JAM}");
    let mut fixture = scalar_counter(&["inc", "reset", "jam"], &clauses);
    let roots = (0..=5)
        .map(|value| scalar_root(&mut fixture, &format!("s{value}"), value))
        .collect();
    let system = system(&fixture, roots, &["c1"]);
    let bounds = route::bounds();
    let ctx = &mut route::root(&bounds);
    let traces: Vec<_> = (0..=5)
        .map(|root| {
            sample_model_walk(
                &system,
                root,
                10_000,
                &sampler(),
                7,
                0,
                1,
                None,
                |_| false,
                ctx,
            )
            .expect("each admitted root has one enabled application")
        })
        .collect();
    let suite: Vec<_> = traces
        .iter()
        .map(|trace| CoverageReplayPath {
            initial: &trace.initial,
            steps: &trace.steps,
        })
        .collect();

    let report = assess_bounded_model_coverage(&system, &suite, limits(), ctx).unwrap();
    assert_eq!(report.closure, BoundedCoverageClosure::ClosedWithinBound);
    assert_eq!(report.feasible_edges, report.observed_edges);
    assert_eq!(report.feasible_edges.len(), 6);
    assert_eq!(
        report
            .feasible_edges
            .iter()
            .filter(|edge| edge.transition.operation().contains("/inc"))
            .count(),
        5
    );
    assert_eq!(report.feasible_pairs.len(), 6);
    assert!(report.observed_pairs.is_empty());
    assert_eq!(report.uncovered_edges().count(), 0);
    assert_eq!(report.uncovered_pairs().count(), 6);
    assert!(!report
        .feasible_edges
        .iter()
        .any(|edge| edge.transition.operation().contains("/jam")));

    let shorter = BoundedCoverageLimits {
        horizon: 1,
        ..limits()
    };
    let report = assess_bounded_model_coverage(&system, &suite, shorter, ctx).unwrap();
    assert_eq!(report.closure, BoundedCoverageClosure::ClosedWithinBound);
    assert_eq!(report.feasible_edges, report.observed_edges);
    assert!(report.feasible_pairs.is_empty());

    let stopped = BoundedCoverageLimits {
        max_transition_visits: 1,
        ..limits()
    };
    let report = assess_bounded_model_coverage(&system, &suite, stopped, ctx).unwrap();
    assert_eq!(
        report.closure,
        BoundedCoverageClosure::Undetermined(BoundedCoverageStop::TransitionLimit(1))
    );
    assert_eq!(report.feasible_edges.len(), 1);
    assert_eq!(report.observed_edges.len(), 6);
}

#[trace("FR-1074-AC-2")]
#[test]
fn native_closure_retains_both_incoming_edges_and_rejects_a_forged_endpoint() {
    let clauses = format!(
        "{INC}\n{RESET}\n\
        pre CanAlso using v on M::Counter::also {{ self.value < 5 }}\n\
        post Also using v on M::Counter::also {{ self.value = pre(self.value) + 1 }}"
    );
    let mut fixture = scalar_counter(&["inc", "also", "reset"], &clauses);
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let bounds = route::bounds();
    let ctx = &mut route::root(&bounds);
    let mut trace = sample_model_walk(
        &system,
        0,
        10_000,
        &sampler(),
        7,
        0,
        2,
        None,
        |_| false,
        ctx,
    )
    .unwrap();
    let suite = [CoverageReplayPath {
        initial: &trace.initial,
        steps: &trace.steps,
    }];
    let report = assess_bounded_model_coverage(&system, &suite, limits(), ctx).unwrap();
    assert_eq!(report.closure, BoundedCoverageClosure::ClosedWithinBound);
    assert_eq!(report.feasible_edges.len(), 4);
    assert_eq!(report.feasible_pairs.len(), 4);
    assert_eq!(report.observed_pairs.len(), 1);
    let pair = report.observed_pairs.first().unwrap();
    assert_eq!(
        report
            .feasible_pairs
            .iter()
            .filter(|other| other.second == pair.second)
            .count(),
        2
    );

    // The generic findings replay can accept a recorded transition and
    // ordinal while reconstructing a different successor key.
    trace.steps[0].key = trace.steps[1].key.clone();
    let forged = [CoverageReplayPath {
        initial: &trace.initial,
        steps: &trace.steps,
    }];
    assert!(matches!(
        assess_bounded_model_coverage(&system, &forged, limits(), ctx),
        Err(BoundedCoverageError::Coordinate(0))
    ));
}

#[trace("FR-1074-AC-1", "FR-1074-AC-2")]
#[test]
fn guided_windows_keep_the_same_selected_native_pairs_at_each_width() {
    use std::num::NonZeroUsize;

    use fsl_eval::simulation::SimulationTraceStep;

    let clauses = format!(
        "{INC}\n{RESET}\n\
        pre CanAlso using v on M::Counter::also {{ self.value < 5 }}\n\
        post Also using v on M::Counter::also {{ self.value = pre(self.value) + 1 }}"
    );
    let mut fixture = scalar_counter(&["inc", "also", "reset"], &clauses);
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let profile = sampler();
    let window = NonZeroUsize::new(4).unwrap();
    let run = |proposals| {
        run_guided_model_suite(
            &system,
            GuidedSuiteRequest {
                sampler: &profile,
                seed: 7,
                candidate_cases: 12,
                window_cases: window,
                walk_horizon: 2,
                coverage: limits(),
                proposals,
            },
            &mut route::root(&route::bounds()),
        )
        .unwrap()
    };
    let serial = run(None);
    assert!(
        serial.stopped.is_none(),
        "suite stopped: {:?}",
        serial.stopped
    );
    assert_eq!(serial.coverage.feasible_pairs.len(), 4);
    assert_eq!(
        serial.selected.first().unwrap().ordinal,
        0,
        "an equal score keeps the first native ordinal"
    );
    assert!(!serial.coverage.observed_pairs.is_empty());
    assert!(serial
        .selected
        .windows(2)
        .all(|cases| cases[0].ordinal / 4 < cases[1].ordinal / 4));

    let replay_steps: Vec<Vec<_>> = serial
        .selected
        .iter()
        .map(|case| {
            case.steps
                .iter()
                .map(|edge| SimulationTraceStep {
                    transition: edge.transition.clone(),
                    ordinal: edge.ordinal,
                    key: edge.target.clone(),
                })
                .collect()
        })
        .collect();
    let replay: Vec<_> = serial
        .selected
        .iter()
        .zip(&replay_steps)
        .map(|(case, steps)| CoverageReplayPath {
            initial: &case.initial,
            steps,
        })
        .collect();
    let independently_replayed = assess_bounded_model_coverage(
        &system,
        &replay,
        limits(),
        &mut route::root(&route::bounds()),
    )
    .unwrap();
    assert_eq!(serial.coverage, independently_replayed);
    assert_eq!(run(None).selected, serial.selected);

    for width in [1, 2, 4] {
        let scratch = SeededProposalLimits {
            workers: NonZeroUsize::new(width).unwrap(),
            window_cases: NonZeroUsize::MIN,
            scratch_bytes: 256 << 20,
            return_bytes: 1 << 20,
            candidate_visits: 16_000_000,
        };
        let proposed = run(Some(scratch));
        assert!(proposed.stopped.is_none());
        assert_eq!(proposed.selected, serial.selected);
        assert_eq!(proposed.coverage, serial.coverage);
        assert_eq!(proposed.proposal_stats.validated_windows, 3);
        assert_eq!(proposed.proposal_stats.matching_cases, 12);
        assert_eq!(proposed.proposal_stats.discarded_windows, 0);

        let fallback = run(Some(SeededProposalLimits {
            return_bytes: 1,
            ..scratch
        }));
        assert_eq!(fallback.selected, serial.selected);
        assert_eq!(fallback.coverage, serial.coverage);
        assert_eq!(fallback.proposal_stats.discarded_windows, 3);
        assert_eq!(fallback.proposal_stats.matching_cases, 0);
    }
}

#[trace("FR-1074-AC-2", "FR-1074-AC-5")]
#[test]
fn guided_incomplete_closure_reports_undetermined_without_global_claim() {
    use std::num::NonZeroUsize;

    let mut fixture = scalar_counter(&["inc", "reset"], &format!("{INC}\n{RESET}"));
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let invalid_sampler = DefinitionRef::new("test", "unknown-sampler").unwrap();
    let valid_sampler = sampler();
    let run = |sampler, coverage| {
        run_guided_model_suite(
            &system,
            GuidedSuiteRequest {
                sampler,
                seed: 7,
                candidate_cases: 4,
                window_cases: NonZeroUsize::new(2).unwrap(),
                walk_horizon: 2,
                coverage,
                proposals: None,
            },
            &mut route::root(&route::bounds()),
        )
        .unwrap()
    };

    let refused = run(&invalid_sampler, limits());
    assert_eq!(
        refused.coverage.closure,
        BoundedCoverageClosure::ClosedWithinBound
    );
    assert!(matches!(
        refused.stopped,
        Some(GuidedSuiteStop::Replay { ordinal: 0, .. })
    ));
    assert_eq!(refused.coverage.feasible_pairs.len(), 1);
    assert!(refused.coverage.observed_edges.is_empty());
    assert!(refused.coverage.observed_pairs.is_empty());
    assert!(refused.selected.is_empty());

    let partial = run(
        &valid_sampler,
        BoundedCoverageLimits {
            max_transition_visits: 1,
            ..limits()
        },
    );
    assert_eq!(
        partial.coverage.closure,
        BoundedCoverageClosure::Undetermined(BoundedCoverageStop::TransitionLimit(1))
    );
    assert!(matches!(
        partial.stopped,
        Some(GuidedSuiteStop::Denominator)
    ));
    assert_eq!(partial.coverage.feasible_edges.len(), 1);
    assert!(partial.coverage.observed_edges.is_empty());
    assert!(partial.selected.is_empty());
}

#[trace("FR-1074-AC-2")]
#[test]
fn guided_long_candidate_walk_credits_only_closed_denominator_facts() {
    use std::num::NonZeroUsize;

    let mut fixture = scalar_counter(&["inc", "reset"], &format!("{INC}\n{RESET}"));
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let profile = sampler();
    let mut coverage = limits();
    coverage.horizon = 7;
    coverage.max_path_steps = 17;
    coverage.max_contexts = 4_096;
    coverage.max_transition_visits = 100_000;
    coverage.max_suite_paths = 4;
    coverage.max_suite_steps = 4 * 17;
    let suite = run_guided_model_suite(
        &system,
        GuidedSuiteRequest {
            sampler: &profile,
            seed: 23,
            candidate_cases: 4,
            window_cases: NonZeroUsize::new(4).unwrap(),
            walk_horizon: 17,
            coverage,
            proposals: None,
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();

    assert!(
        suite.stopped.is_none(),
        "suite stopped: {:?}",
        suite.stopped
    );
    assert_eq!(
        suite.coverage.closure,
        BoundedCoverageClosure::ClosedWithinBound
    );
    assert!(suite
        .coverage
        .observed_edges
        .is_subset(&suite.coverage.feasible_edges));
    assert!(suite
        .coverage
        .observed_pairs
        .is_subset(&suite.coverage.feasible_pairs));
    assert!(suite.selected.iter().all(|case| case.steps.len() <= 17));

    let selected = suite
        .selected
        .first()
        .expect("the guided suite selected one closed-denominator path");
    assert!(selected.steps.len() > coverage.horizon);
    let selected_edges = selected
        .steps
        .iter()
        .filter(|edge| suite.coverage.feasible_edges.contains(*edge))
        .cloned()
        .collect::<std::collections::BTreeSet<_>>();
    let selected_pairs = selected
        .steps
        .windows(2)
        .filter_map(|edges| {
            let pair = fsl_eval::simulation::model::ConcreteModelPair {
                first: edges[0].clone(),
                second: edges[1].clone(),
            };
            suite
                .coverage
                .feasible_pairs
                .contains(&pair)
                .then_some(pair)
        })
        .collect::<std::collections::BTreeSet<_>>();
    assert_eq!(suite.coverage.observed_edges, selected_edges);
    assert_eq!(suite.coverage.observed_pairs, selected_pairs);
}

#[trace("FR-1074-AC-2")]
#[test]
fn guided_candidate_keeps_its_full_walk_but_credits_the_closed_prefix() {
    use std::num::NonZeroUsize;

    let mut fixture = scalar_counter(&["inc"], INC);
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let profile = sampler();
    let suite = run_guided_model_suite(
        &system,
        GuidedSuiteRequest {
            sampler: &profile,
            seed: 31,
            candidate_cases: 1,
            window_cases: NonZeroUsize::new(1).unwrap(),
            walk_horizon: 3,
            coverage: limits(),
            proposals: None,
        },
        &mut route::root(&route::bounds()),
    )
    .unwrap();

    assert!(
        suite.stopped.is_none(),
        "suite stopped: {:?}",
        suite.stopped
    );
    assert_eq!(suite.selected.len(), 1);
    let selected = &suite.selected[0];
    assert_eq!(selected.steps.len(), 3);
    assert_eq!(suite.coverage.feasible_edges.len(), 2);
    assert_eq!(suite.coverage.observed_edges, suite.coverage.feasible_edges);
    assert_eq!(suite.coverage.feasible_pairs.len(), 1);
    assert_eq!(suite.coverage.observed_pairs, suite.coverage.feasible_pairs);
    assert!(!suite
        .coverage
        .feasible_edges
        .contains(selected.steps.last().unwrap()));
}

#[trace("FR-1074-AC-5")]
#[test]
fn guided_native_draw_stop_precedes_scoring_and_credits_nothing() {
    use std::num::{NonZeroU64, NonZeroUsize};

    let mut fixture = scalar_counter(&["inc"], INC);
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let profile = sampler();
    let request = || GuidedSuiteRequest {
        sampler: &profile,
        seed: 31,
        candidate_cases: 1,
        window_cases: NonZeroUsize::new(1).unwrap(),
        walk_horizon: 3,
        coverage: limits(),
        proposals: None,
    };

    let mut observed_stop = None;
    for stop_step in 1..=256 {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds).stopping_at(filament_eval::StopAtStep {
            step: NonZeroU64::new(stop_step).unwrap(),
            cause: CancelCause::Requested,
        });
        let suite = run_guided_model_suite(&system, request(), &mut ctx).unwrap();
        let stopped_at_candidate_zero = match suite.stopped.as_ref() {
            Some(GuidedSuiteStop::StoppedWalk { ordinal: 0, .. }) => true,
            Some(GuidedSuiteStop::Replay { ordinal: 0, cause }) => matches!(
                cause.as_ref(),
                fsl_eval::simulation::model::ModelSampleError::NotSimulated(
                    fsl_eval::simulation::NotSimulated::Stopped(_)
                ) | fsl_eval::simulation::model::ModelSampleError::Replay(
                    fsl_eval::simulation::ReplayError::Stopped { .. }
                )
            ),
            _ => false,
        };
        if stopped_at_candidate_zero {
            assert!(suite.coverage.observed_edges.is_empty());
            assert!(suite.coverage.observed_pairs.is_empty());
            assert!(suite.selected.is_empty());
            observed_stop = Some(stop_step);
            break;
        }
    }
    assert!(
        observed_stop.is_some(),
        "no candidate draw stop was observed"
    );
}

#[trace("FR-1074-AC-2", "FR-1074-AC-3")]
#[test]
fn guided_selected_walk_executes_and_matches_independent_native_check() {
    use std::num::NonZeroUsize;

    use fsl_eval::simulation::SimulationTraceStep;

    let mut fixture = scalar_counter(&["inc", "reset"], &format!("{INC}\n{RESET}"));
    let root = scalar_root(&mut fixture, "s0", 0);
    let system = system(&fixture, vec![root], &["c1"]);
    let profile = sampler();
    let mut coverage = limits();
    coverage.horizon = 3;
    coverage.max_path_steps = 3;
    coverage.max_contexts = 512;
    coverage.max_transition_visits = 4_096;
    coverage.max_suite_paths = 4;
    coverage.max_suite_steps = 4 * 3;
    let request = GuidedSuiteRequest {
        sampler: &profile,
        seed: 31,
        candidate_cases: 4,
        window_cases: NonZeroUsize::new(4).unwrap(),
        walk_horizon: 3,
        coverage,
        proposals: None,
    };
    let suite =
        run_guided_model_suite(&system, request, &mut route::root(&route::bounds())).unwrap();
    assert!(
        suite.stopped.is_none(),
        "suite stopped: {:?}",
        suite.stopped
    );
    assert_eq!(suite.selected.len(), 1);

    let selected = &suite.selected[0];
    let steps = selected
        .steps
        .iter()
        .map(|edge| SimulationTraceStep {
            transition: edge.transition.clone(),
            ordinal: edge.ordinal,
            key: edge.target.clone(),
        })
        .collect::<Vec<_>>();
    let checked = assess_bounded_model_coverage(
        &system,
        &[CoverageReplayPath {
            initial: &selected.initial,
            steps: &steps,
        }],
        coverage,
        &mut route::root(&route::bounds()),
    )
    .expect("the selected path passes the separate native check");
    assert_eq!(checked.observed_edges, suite.coverage.observed_edges);
    assert_eq!(checked.observed_pairs, suite.coverage.observed_pairs);
    assert!(checked.observed_edges.is_subset(&checked.feasible_edges));
    assert!(checked.observed_pairs.is_subset(&checked.feasible_pairs));
}
