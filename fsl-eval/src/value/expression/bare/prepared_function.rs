// SPDX-License-Identifier: AGPL-3.0-or-later
//! Pure-function calls over a world already prepared by the invocation.

use super::*;
use ix_trace_rs::implements;

pub(crate) fn call_prepared_package_function(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
) -> Result<Evaluation, CallFailure> {
    let mut run = SuppliedRun::new(SuppliedLimits::default(), filament_exact::Cancel::new())
        .map_err(|stop| CallFailure::from(SuppliedFailure::Stop(stop)))?;
    call(world, projection, arguments, objects, meter, &mut run)
}

#[implements("FR-1039-AC-20")]
pub(super) fn call(
    world: &BareWorld,
    projection: &fsl_package_read::reader_protocol_projection::ReaderProtocolProjection,
    arguments: Vec<Value>,
    objects: &ObjectEnvironment,
    meter: &mut Meter,
    run: &mut SuppliedRun,
) -> Result<Evaluation, CallFailure> {
    let selected = projection.selected_function().ok_or_else(|| {
        CallFailure::Fault(InternalFault::new(
            "FR-945",
            "bare-call-has-selected-function",
        ))
    })?;
    let parameters = selected
        .parameters
        .iter()
        .map(|parameter| (parameter.name.clone(), parameter.value_type.clone()))
        .collect::<Vec<_>>();
    super::super::admit_arguments(&parameters, &arguments, objects, world.types(), run)?;
    if let Err(incomplete) = meter.charge(Charge::new(ChargePoint::FunctionCall)) {
        return Ok(Evaluation {
            outcome: FamilyOutcome::Evaluated(Outcome::Incomplete(incomplete)),
            location: selected
                .body_location
                .or_else(|| projection.location(selected.body))
                .cloned(),
            losses: Vec::new(),
            frame_depth: 0,
            peak_live_occurrences: 0,
        });
    }
    Machine::from_bare_package(world, objects, meter)
        .run(ReaderNode::root(projection), selected.slots, arguments)
        .map_err(CallFailure::Fault)
}
