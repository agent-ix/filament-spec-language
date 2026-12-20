// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepare original checked-source point products with the request owner.

use ix_trace_rs::implements;

use std::cell::RefCell;

use fsl_foundation::budget::DiagnosticBudget;

use super::producer::Producers;

/// Prepare the actual source authorities and point rows used by native entry.
/// `bodies` are the selected Program's original source bodies; imported callable,
/// state and operation bodies are obtained from their original graph owners.
/// Tests use this same preparation path and the same Producers ledger.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn prepare_source_points<'a>(
    graph: &'a filament_checked::CheckedGraph,
    bodies: &[&'a filament_checked::CheckedBody],
    owner: &'a DiagnosticBudget,
    producers: &Producers<'_>,
) -> Result<crate::value::PreparedDiagnosticPoints<'a>, super::native::Stop> {
    if !producers.shares_owner_with(owner) {
        return Err(point_fault(
            "point-preparation-shares-the-request-producer-owner",
        ));
    }
    let mut points = crate::value::PreparedDiagnosticPoints::prepare(
        crate::value::PreparedDiagnosticPointOwner::Source(graph),
        owner,
    )
    .map_err(super::native::Stop::Frame)?;
    let mut index = 0usize;
    loop {
        super::driver::work(owner, 1)?;
        let Some(source) = points.source_graph(index) else {
            break;
        };
        add_recorded_source_points(&mut points, source, owner)?;
        let mut function = 0usize;
        loop {
            super::driver::work(owner, 1)?;
            let Some(callable) = source.functions().function_state(function) else {
                break;
            };
            add_source_body_points(
                &mut points,
                source,
                callable.body().body(),
                owner,
                producers,
            )?;
            function = function.checked_add(1).ok_or_else(point_overflow)?;
        }
        for clause in source.state_clauses() {
            super::driver::work(owner, 1)?;
            add_source_body_points(
                &mut points,
                source,
                clause.body(),
                owner,
                producers,
            )?;
        }
        for clause in source.operation_clauses() {
            super::driver::work(owner, 1)?;
            add_source_body_points(
                &mut points,
                source,
                clause.body(),
                owner,
                producers,
            )?;
        }
        index = index.checked_add(1).ok_or_else(point_overflow)?;
    }
    for body in bodies {
        super::driver::work(owner, 1)?;
        add_source_body_points(&mut points, graph, body, owner, producers)?;
    }
    Ok(points)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn add_recorded_source_points<'a>(
    points: &mut crate::value::PreparedDiagnosticPoints<'a>,
    graph: &'a filament_checked::CheckedGraph,
    owner: &DiagnosticBudget,
) -> Result<(), super::native::Stop> {
    // The rows borrow the graph's own keys and origins; nothing is copied.
    graph
        .try_for_each_diagnostic_point(
            &mut PointBudget(owner),
            &mut |location, occurrence, _| points.push_source(graph, location, occurrence),
        )
        .map_err(super::native::Stop::Frame)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn add_source_body_points<'a>(
    points: &mut crate::value::PreparedDiagnosticPoints<'a>,
    graph: &'a filament_checked::CheckedGraph,
    body: &'a filament_checked::CheckedBody,
    owner: &DiagnosticBudget,
    producers: &Producers<'_>,
) -> Result<(), super::native::Stop> {
    if !producers.shares_owner_with(owner) {
        return Err(point_fault(
            "point-preparation-shares-the-request-producer-owner",
        ));
    }
    let mut budget = PointBudget(owner);
    if !points
        .authenticates_source_clause(graph, owner)
        .map_err(super::native::Stop::Frame)?
        || !graph
            .authenticates_checked_body_with_work(body, &mut |units| {
                filament_checked::budget::GraphBudget::work(&mut budget, units)
            })
            .map_err(super::native::Stop::Frame)?
    {
        return Err(point_fault(
            "a-prepared-point-body-has-its-original-checked-authority",
        ));
    }
    let budget = RefCell::new(budget);
    body.try_for_each_location_with_work(
        &mut |units| filament_checked::budget::GraphBudget::work(&mut *budget.borrow_mut(), units),
        &mut |location| {
            let occurrence =
                graph.diagnostic_point_at_with_budget(location, &mut *budget.borrow_mut())?;
            points.push_source(graph, location, occurrence)
        },
    )
    .map_err(super::native::Stop::Frame)
}

/// Graph lookups of point preparation under the request owner's bounds:
/// each lookup step polls its cancellation.
pub(super) struct PointBudget<'a>(pub(super) &'a DiagnosticBudget);

impl filament_checked::budget::GraphBudget for PointBudget<'_> {
    type Error = fsl_foundation::diagnostic::DiagnosticFrameError;

    fn work(&mut self, _units: u64) -> Result<(), Self::Error> {
        point_poll(self.0)
    }

    fn compare(
        &mut self,
        _left: &filament_exact::NodeKey,
        _right: &filament_exact::NodeKey,
        _count: u64,
    ) -> Result<(), Self::Error> {
        point_poll(self.0)
    }
}

fn point_poll(
    owner: &DiagnosticBudget,
) -> Result<(), fsl_foundation::diagnostic::DiagnosticFrameError> {
    owner
        .bounds()
        .poll()
        .map_err(fsl_foundation::budget::BudgetStop::from)
        .map_err(fsl_foundation::diagnostic::DiagnosticFrameError::Budget)
}

pub(super) fn point_overflow() -> super::native::Stop {
    super::native::Stop::Frame(fsl_foundation::diagnostic::DiagnosticFrameError::SizeOverflow)
}

pub(super) fn point_fault(invariant: &'static str) -> super::native::Stop {
    super::native::Stop::Frame(fsl_foundation::diagnostic::DiagnosticFrameError::Fault(
        filament_semantic_value::catalog::InternalFault::new(
            "diagnostic-point-preparation",
            invariant,
        ),
    ))
}
