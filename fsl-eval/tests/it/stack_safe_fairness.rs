// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-11 (TC-902): the fairness filter's public entry point
//! [`fsl_eval::fairness::analyze`] refines a component as deep as the input
//! asks, and the witness tree it returns is read, cloned, compared, printed
//! and dropped, all on a 512 KiB stack.
//!
//! Each refinement level of `analyze` reads the whole remaining component
//! against every constraint, so a refinement `n` levels deep costs on the
//! order of `n^3` constraint reads whatever the walk does. The input here is
//! therefore 2,000 levels deep: far past the depth a native recursion of the
//! filter fits in 512 KiB, and still a few seconds of work. The witness tree
//! itself is taken 100,000 levels deep by the in-module tests of
//! `fairness::refine`.

use std::collections::BTreeSet;

use filament_exact::Cancel;
use fsl_eval::fairness::{
    analyze, Analysis, Constraint, EdgeLabel, FairnessRefinementStep, Graph, Identity, Outcome,
};
use ix_trace_rs::trace;

/// Refinement levels of the deep input. Each level of the fairness filter
/// rereads the whole remaining component against every constraint, so the
/// walk costs on the order of `LEVELS^3` reads; 2,000 levels is far past
/// what the recursive filter fits in 512 KiB.
const LEVELS: usize = 2_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

/// The identity of the transition into vertex `index`, the one strong
/// constraint `index` covers.
fn into(index: usize) -> Identity {
    Identity::new(u64::try_from(index).expect("fits"))
}

/// Vertices `0..=levels` on a chain with an edge each way between
/// neighbours, so every suffix `k..=levels` is one component. Strong
/// constraint `k` is enabled at vertex `k` alone and taken only by the edge
/// into it from `k - 1`; the backward edges take a transition no constraint
/// covers. On the suffix from `k`, the edge into `k` is gone, so constraint
/// `k` fails and refining removes vertex `k` alone: the refinement is
/// `levels` deep and ends in the trivial last vertex.
fn refining_chain(levels: usize) -> (Graph, Vec<Constraint>) {
    let mut graph = Graph::new();
    let vertices: Vec<_> = (0..=levels)
        .map(|index| graph.add_vertex([into(index)]))
        .collect();
    let back = EdgeLabel::Transition(into(levels + 1));
    for pair in vertices.windows(2) {
        let [from, to] = pair else {
            unreachable!("windows of two")
        };
        graph
            .add_edge(*from, *to, EdgeLabel::Transition(into(to.index())))
            .expect("both vertices exist");
        graph
            .add_edge(*to, *from, back)
            .expect("both vertices exist");
    }
    let constraints = (0..levels)
        .map(|index| Constraint::strong([into(index)]))
        .collect();
    (graph, constraints)
}

/// The deep witness tree is the chain the input asks for: level `k` is the
/// suffix from `k`, refined by constraint `k`, and the last level is the
/// trivial last vertex.
fn assert_refines_one_vertex_per_level(analyses: &[Analysis], levels: usize) {
    let mut depth = 0;
    for step in Analysis::steps(analyses) {
        let FairnessRefinementStep::Enter(analysis) = step else {
            continue;
        };
        let first = analysis.vertices().first().map(|vertex| vertex.index());
        assert_eq!(first, Some(depth), "level {depth} starts at vertex {depth}");
        assert_eq!(analysis.vertices().len(), levels + 1 - depth);
        match analysis.outcome() {
            Outcome::UnfairStrong { constraints, sub } => {
                assert_eq!(constraints, &[depth]);
                assert_eq!(sub.len(), 1);
            }
            Outcome::Trivial => assert_eq!(depth, levels, "only the last vertex is trivial"),
            other => panic!("level {depth}: {other:?}"),
        }
        depth += 1;
    }
    assert_eq!(depth, levels + 1);
}

/// FR-356-AC-5: a 2,000-level strong-fairness refinement runs through
/// `analyze` on a 512 KiB stack, and its witness tree is read, cloned,
/// compared, printed and dropped there.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn analyze_refines_a_deep_component_on_a_small_stack() {
    on_small_stack(|| {
        let (graph, constraints) = refining_chain(LEVELS);
        let within: BTreeSet<_> = graph.vertices().collect();
        let analyses =
            analyze(&graph, &within, &constraints, &Cancel::new()).expect("the filter runs");
        assert_eq!(analyses.len(), 1);
        assert_refines_one_vertex_per_level(&analyses, LEVELS);
        assert!(Analysis::first_fair_in(&analyses).is_none());
        assert_eq!(Analysis::fair_in(&analyses).count(), 0);

        let copy = analyses.clone();
        assert_eq!(copy, analyses);
        let printed = format!("{copy:?}");
        assert!(printed.starts_with("[Analysis { vertices: [Vertex(0), "));
        assert_eq!(printed.matches("UnfairStrong").count(), LEVELS);
        drop(copy);
    });
}
