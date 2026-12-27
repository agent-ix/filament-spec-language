// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure-function calls over a world already prepared by the invocation.

use super::*;
use ix_trace_rs::implements;

pub(crate) fn call_prepared_package_function(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
) -> Result<Evaluation, CallFailure> {
    let mut run = SuppliedRun::new(
        SuppliedLimits::default(),
        ctx.bounds().clone(),
        ctx.builder().clone(),
    )
    .map_err(CallFailure::Supplied)?;
    call(world, projection, arguments, objects, ctx, &mut run)
}

/// Evaluate a previously projected package function under the caller's
/// existing supplied-value meter and a world admitted for that projection.
#[implements("FR-945-AC-4")]
pub fn call_prepared_package_function_with_run(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    run: &mut SuppliedRun,
) -> Result<Evaluation, CallFailure> {
    call(world, projection, arguments, objects, ctx, run)
}

#[implements("FR-1039-AC-20")]
pub(super) fn call(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    ctx: &mut EvalContext<'_>,
    run: &mut SuppliedRun,
) -> Result<Evaluation, CallFailure> {
    let selected = projection.selected_function().ok_or_else(|| {
        CallFailure::Fault(InternalFault::new(
            "FR-945",
            "bare-call-has-selected-function",
        ))
    })?;
    let parameters = super::selected_parameters(selected.parameters, ctx)?;
    super::super::admit_arguments(
        &parameters,
        &arguments,
        objects,
        world.types(),
        run,
        ctx.bounds(),
        ctx.builder(),
    )?;
    Machine::from_bare_package(world, objects, ctx)
        .run_call(ReaderNode::root(projection), selected.slots, arguments)
        .map_err(CallFailure::Fault)
}
