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
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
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
        add_recorded_source_points(&mut points, source, producers, session)?;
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
                session,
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
                session,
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
                session,
            )?;
        }
        index = index.checked_add(1).ok_or_else(point_overflow)?;
    }
    for body in bodies {
        super::driver::work(owner, 1)?;
        add_source_body_points(&mut points, graph, body, owner, producers, session)?;
    }
    Ok(points)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
fn add_recorded_source_points<'a>(
    points: &mut crate::value::PreparedDiagnosticPoints<'a>,
    graph: &'a filament_checked::CheckedGraph,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<(), super::native::Stop> {
    use crate::simulation::model::ModelKeyError;
    use filament_exact::ReservationDenied;

    let mut point_failure = None;
    let built = producers.construct_value(
        &mut |_meter, _session, admission| {
            graph
                .try_for_each_diagnostic_point(
                    &mut fsl_semantics::model::footprint::GraphFootprint(admission),
                    &mut |location, occurrence, adapter| {
                        if let Some((node, _)) = occurrence {
                            adapter.0.retain_node_input(node)?;
                        }
                        if let Err(original) = points.push_source(graph, location, occurrence) {
                            point_failure = Some(original);
                            return Err(ReservationDenied);
                        }
                        Ok::<(), ReservationDenied>(())
                    },
                )
                .map_err(|_| ModelKeyError::Denied)?;
            Ok(None)
        },
        session,
    );
    finish_point_construction(built, point_failure)?;
    // The callback never constructs a Value: it owns metadata inspection and
    // actual source-point references only, under the unchanged request owner.
    Ok(())
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn add_source_body_points<'a>(
    points: &mut crate::value::PreparedDiagnosticPoints<'a>,
    graph: &'a filament_checked::CheckedGraph,
    body: &'a filament_checked::CheckedBody,
    owner: &DiagnosticBudget,
    producers: &mut Producers<'_>,
    session: filament_eval::SessionLimits,
) -> Result<(), super::native::Stop> {
    use crate::simulation::model::ModelKeyError;
    use filament_exact::ReservationDenied;

    if !producers.shares_owner_with(owner) {
        return Err(point_fault(
            "point-preparation-shares-the-request-producer-owner",
        ));
    }
    if !points
        .authenticates_source_clause(graph, owner)
        .map_err(super::native::Stop::Frame)?
        || !graph
            .authenticates_checked_body_with_work(body, &mut |units| {
                owner
                    .charge(
                        filament_exact::Charge::new(filament_exact::ChargePoint::CollectionVisit)
                            .work(filament_exact::Integer::from(units)),
                    )
                    .map_err(fsl_foundation::diagnostic::DiagnosticFrameError::Budget)
            })
            .map_err(super::native::Stop::Frame)?
    {
        return Err(point_fault(
            "a-prepared-point-body-has-its-original-checked-authority",
        ));
    }
    let mut point_failure = None;
    let built = producers.construct_value(
        &mut |_meter, _session, admission| {
            let admission = RefCell::new(admission);
            body.try_for_each_location_with_work(
                &mut |units| admission.borrow_mut().work(units),
                &mut |location| -> Result<(), ReservationDenied> {
                    let mut admission = admission.borrow_mut();
                    let occurrence = graph.diagnostic_point_at_with_budget(
                        location,
                        &mut fsl_semantics::model::footprint::GraphFootprint(&mut **admission),
                    )?;
                    if let Some((node, _)) = occurrence {
                        admission.retain_node_input(node)?;
                    }
                    if let Err(original) = points.push_source(graph, location, occurrence) {
                        point_failure = Some(original);
                        return Err(ReservationDenied);
                    }
                    Ok(())
                },
            )
            .map_err(|_| ModelKeyError::Denied)?;
            Ok(None)
        },
        session,
    );
    finish_point_construction(built, point_failure)
}

#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(super) fn finish_point_construction(
    built: Result<Option<filament_exact::Value>, super::values::ValueConstructionStop>,
    point_failure: Option<fsl_foundation::diagnostic::DiagnosticFrameError>,
) -> Result<(), super::native::Stop> {
    if let Some(original) = point_failure {
        return Err(super::native::Stop::Frame(original));
    }
    match built {
        Ok(None) => Ok(()),
        Ok(Some(_)) => Err(point_fault("point-preparation-constructs-no-runtime-value")),
        Err(super::values::ValueConstructionStop::Projection(original)) => {
            Err(super::native::Stop::Projection(original))
        }
        Err(super::values::ValueConstructionStop::Expansion(original)) => {
            Err(super::native::Stop::Expansion(original))
        }
    }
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
