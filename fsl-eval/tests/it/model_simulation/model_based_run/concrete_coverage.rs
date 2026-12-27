// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete coverage controls over the checked native counter relation.

use fsl_eval::simulation::model::{
    assess_bounded_model_coverage, sample_model_walk, BoundedCoverageClosure, BoundedCoverageError,
    BoundedCoverageLimits, BoundedCoverageStop, CoverageReplayPath,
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
