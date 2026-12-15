// SPDX-License-Identifier: AGPL-3.0-or-later
//! The driver graph consumes canonical visit IDs after native equality.

use super::super::Stop;
use super::{DiagnosticBudget, Graph, ProjectionStop};
use crate::simulation::protocol::history::{source_tests::LIMITS, witness};
use filament_canonical::Limits;
use filament_exact::{Cancel, CancelCause, ChargePoint, Integer, LimitKind};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::budget::BudgetStop;
use fsl_foundation::diagnostic::LoadBufferingWarning;
use ix_trace_rs::trace;

fn budget(bytes: u64, work: u64) -> DiagnosticBudget {
    let mut limits = LIMITS;
    limits.work_units = work;
    DiagnosticBudget::new(bytes, limits, &Cancel::new())
}

#[trace("FR-226-AC-12", "FR-226-AC-16")]
#[test]
fn seed_and_diamond_wait_for_a_real_cross_edge_return() {
    let owner = budget(10_000, 1_000);
    let mut graph = Graph::new(&owner).unwrap();
    let root = graph.discover(None, &owner).unwrap();
    assert!(!graph.revisit(None, root, &owner).unwrap());
    assert!(graph.terminal(root, &owner).unwrap());
    let left = graph.discover(Some(root), &owner).unwrap();
    let right = graph.discover(Some(root), &owner).unwrap();
    let join = graph.discover(Some(left), &owner).unwrap();
    assert!(graph.terminal(right, &owner).unwrap());
    assert!(!graph.revisit(Some(right), join, &owner).unwrap());
    assert!(!graph.terminal(right, &owner).unwrap());
    // The discovery tree cannot prove this cycle. Only right -> join can.
    assert!(graph.revisit(Some(join), right, &owner).unwrap());
    assert_eq!(
        graph
            .finish_cycle(join, || Ok(()), |id| id == left || id == root, &owner)
            .unwrap(),
        None
    );
    assert!(graph.revisit(Some(left), left, &owner).unwrap());
    // Reset both search columns before considering this separate self-loop.
    assert_eq!(
        graph
            .finish_cycle(left, || Ok(()), |id| id == right, &owner)
            .unwrap(),
        None
    );
    assert_eq!(
        graph
            .finish_cycle(left, || Ok(()), |id| id == left, &owner)
            .unwrap(),
        Some(left)
    );
}

#[trace("FR-226-AC-16")]
#[test]
fn first_intermediate_dependency_excludes_incoming_and_outgoing_tails() {
    let owner = budget(10_000, 1_000);
    let mut graph = Graph::new(&owner).unwrap();
    let before = graph.discover(None, &owner).unwrap();
    let target = graph.discover(Some(before), &owner).unwrap();
    let outside = graph.discover(Some(target), &owner).unwrap();
    let early = graph.discover(Some(target), &owner).unwrap();
    let late = graph.discover(Some(early), &owner).unwrap();
    let source = graph.discover(Some(late), &owner).unwrap();
    assert!(graph.revisit(Some(source), target, &owner).unwrap());
    let owed = [before, outside, early, late];
    assert_eq!(
        graph
            .finish_cycle(source, || Ok(()), |id| owed.contains(&id), &owner)
            .unwrap(),
        Some(early)
    );
}

// Two top-level headers, then two adjacency headers, two marks and one
// stack slot per vertex, plus both directions of every edge.
const RETAINED: u64 = 2 * 256 + 3 * (2 * 256 + 2 + 8) + 3 * (8 + 8);
// Two initialized slots per vertex and edge, two walks each resetting
// three marks and visiting three vertices and edges, then three debt probes.
const WORK: u64 = 2 * (3 + 3) + 2 * (3 + 3 + 3) + 3;

fn triangle(owner: &DiagnosticBudget) -> Result<Graph, ProjectionStop> {
    let mut graph = Graph::new(owner)?;
    for parent in [None, Some(0), Some(1)] {
        graph.discover(parent, owner)?;
    }
    assert!(graph.revisit(Some(2), 0, owner)?);
    Ok(graph)
}

#[trace("FR-226-AC-13")]
#[test]
fn original_graph_grants_admit_exactly_the_initialized_slots_and_walks() {
    for (bytes, work) in [(RETAINED, WORK), (RETAINED + 1, WORK), (RETAINED, WORK + 1)] {
        let owner = budget(bytes, work);
        let mut graph = triangle(&owner).unwrap();
        assert_eq!(
            graph
                .finish_cycle(2, || Ok(()), |id| id == 2, &owner)
                .unwrap(),
            Some(2)
        );
        assert_eq!(owner.usage().work_units, WORK);
        assert_eq!(owner.usage().retained_bytes, RETAINED);
    }
    let owner = budget(RETAINED - 1, WORK);
    assert!(
        matches!(triangle(&owner), Err(ProjectionStop::Owned(BudgetStop::Limit(limit)))
        if limit.setting() == fsl_foundation::Setting::AnalysisRetainedBytes
        && limit.actual() == u128::from(RETAINED)
        && limit.configured_bound() == RETAINED - 1)
    );
    assert_eq!(owner.usage().retained_bytes, RETAINED - 8);
}

#[trace("FR-226-AC-13", "FR-226-AC-16")]
#[test]
fn a_late_graph_denial_keeps_the_projected_pair_and_the_first_stop() {
    let transition = |operation: &str| {
        ModelTransition::new(operation.to_owned(), None, Vec::new(), Limits::new(1024)).unwrap()
    };
    let load = transition("\"Lx\"");
    let store = transition("\"Sy\"");
    let owner = budget(10_000, WORK - 1);
    let mut graph = triangle(&owner).unwrap();
    let mut warnings = Vec::new();
    let result = graph.finish_cycle(
        2,
        || {
            witness::add_pair(&mut warnings, &load, &store, &owner)?;
            Ok(())
        },
        |id| id == 2,
        &owner,
    );
    owner.cancel(CancelCause::Requested);
    let Err(Stop::Projection(ProjectionStop::Owned(BudgetStop::Accounting(record)))) = result
    else {
        panic!("the final visit owes one diagnostic work unit");
    };
    assert_eq!(record.charge_point, ChargePoint::GraphEdge);
    assert_eq!(record.limit_kind, LimitKind::WorkUnits);
    assert_eq!(record.limit, WORK - 1);
    assert_eq!(record.consumed, WORK - 1);
    assert_eq!(record.next_charge, Integer::one());
    assert_eq!(
        warnings,
        [LoadBufferingWarning::LoadBufferingShape { load, store }]
    );
}

#[trace("FR-226-AC-13")]
#[test]
fn cancellation_after_projection_stops_before_scanning_for_debt() {
    let owner = budget(RETAINED, WORK);
    let mut graph = triangle(&owner).unwrap();
    let result = graph.finish_cycle(
        2,
        || {
            owner.cancel(CancelCause::Deadline);
            Ok(())
        },
        |_| panic!("no debt lookup after cancellation"),
        &owner,
    );
    assert!(matches!(
        result,
        Err(Stop::Projection(ProjectionStop::Owned(
            BudgetStop::Cancelled(CancelCause::Deadline)
        )))
    ));
    assert_eq!(owner.usage().work_units, 21);
}
