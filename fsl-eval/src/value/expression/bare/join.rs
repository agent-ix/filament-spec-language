// SPDX-License-Identifier: AGPL-3.0-or-later
//! Package predicate functions use the ordinary and original diagnostic machines.

use filament_eval::{Evaluation, SessionLimits};
use filament_exact::{NodeKey, Value};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::diagnostic::DiagnosticFrameError;
use fsl_package_read::{BarePackage, BareWorld};
use fsl_semantics::model::object_environment::{ObjectEnvironment, ReferenceOrigins};
use ix_trace_rs::implements;

use super::super::evaluate::reader_source::ReaderNode;
use super::super::evaluate::Machine;
use super::{diagnostic_context, run_prepared_package_protocol_frame, stopped_evaluation};
use crate::context::EvalContext;

/// Execute an admitted join function through the package expression machine.
#[implements("FR-895-AC-36")]
pub(crate) fn evaluate_join_predicate(
    package: &BarePackage<'_>,
    function: &NodeKey,
    arguments: Vec<Value>,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, InternalFault> {
    let fault = || InternalFault::new("protocol-join", "admitted-function-is-readable");
    let stopped = |failure: fsl_package_read::BareSelectionFailure| {
        let stop = failure.into_stop().map_err(selection_fault)?;
        Ok(stopped_evaluation(stop, ctx))
    };
    let projection = match package.project_clause_function(function, ctx.bounds(), ctx.builder()) {
        Ok(projection) => projection,
        Err(failure) => return stopped(failure),
    };
    let slots = projection.selected_function().ok_or_else(fault)?.slots;
    let world = match package.world(ctx.bounds(), ctx.builder()) {
        Ok(world) => world,
        Err(failure) => return stopped(failure),
    };
    let objects = ObjectEnvironment::default();
    Machine::from_bare_package(&world, &objects, ctx).run(
        ReaderNode::root(&projection),
        slots,
        arguments,
    )
}

/// Execute the original prepared package join with its native points and ledger.
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn evaluate_prepared_package_join_with_points_diagnostic(
    prepared: (
        &BareWorld,
        &fsl_semantics::model::clock_reference::normalization::ClockDeclarationTable,
    ),
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    invocation: (
        SessionLimits,
        filament_semantic_value::identity_limits::IdentityLimits,
    ),
    owner: &fsl_foundation::budget::DiagnosticBudget,
    points: &super::super::diagnostic::PreparedDiagnosticPoints<'_>,
) -> Result<fsl_foundation::diagnostic::DiagnosticEvaluation<ReferenceOrigins>, DiagnosticFrameError>
{
    let (world, declarations) = prepared;
    points.clear_invocation();
    if !points.authenticates_package(world) {
        return Err(DiagnosticFrameError::Fault(InternalFault::new(
            "diagnostic-points",
            "join-points-belong-to-the-original-entry-world",
        )));
    }
    points.covers_package(projection, owner)?;
    points.before_invocation(owner)?;
    let slots = projection
        .selected_function()
        .ok_or_else(|| {
            DiagnosticFrameError::Fault(InternalFault::new(
                "S6a",
                "join-predicate-function-resolves",
            ))
        })?
        .slots;
    let frame = super::super::prepare_join_frame(arguments, slots, owner)?;
    owner.retain(24).map_err(DiagnosticFrameError::Budget)?;
    let declarations = declarations.clone();
    let objects = ObjectEnvironment::default();
    let mut ctx = diagnostic_context(owner);
    let result = run_prepared_package_protocol_frame(
        world,
        projection,
        frame,
        &objects,
        declarations,
        (&mut ctx, invocation.0, invocation.1),
        (owner, Some(points)),
    )
    .map_err(DiagnosticFrameError::Fault);
    if matches!(
        &result,
        Ok(fsl_foundation::diagnostic::DiagnosticEvaluation::Completed { .. })
    ) {
        points.clear_invocation();
    }
    result
}

/// A valid checked Boolean join cannot encounter a selection refusal; retain an
/// original projection fault and distinguish the typed admission classes.
fn selection_fault(failure: fsl_package_read::BareSelectionFailure) -> InternalFault {
    use fsl_package_read::{BareSelectionFailure, SlotSelectionFailure};
    let invariant = match failure {
        BareSelectionFailure::Slot(SlotSelectionFailure::Fault(original)) => return original,
        BareSelectionFailure::Identity(_) => "join-identity-supply-is-admitted",
        BareSelectionFailure::Equality(_) => "join-equality-supply-is-admitted",
        BareSelectionFailure::NativeJoin(_) => "join-world-is-available-after-admission",
        BareSelectionFailure::Slot(_) => "join-function-slot-is-admitted",
        BareSelectionFailure::Unsupported(_) => "join-function-body-is-admitted",
        BareSelectionFailure::FunctionParameterType { .. } => {
            "join-parameters-are-checked-booleans"
        }
        BareSelectionFailure::FunctionResultType { .. } => "join-result-is-a-checked-boolean",
        BareSelectionFailure::AmbiguousClaimName { .. } => "join-function-body-is-admitted",
    };
    InternalFault::new("protocol-join", invariant)
}
