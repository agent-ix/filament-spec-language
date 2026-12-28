// SPDX-License-Identifier: AGPL-3.0-or-later
//! Materialize a reached union through the original checked constructor.

use super::*;
use crate::shape::Shape;
use crate::term::ShapeId;
use crate::transport::{reify_node, ActiveField, ActiveNode, ReifiedValue, TransportError};
use filament_exact::StorageBudget;

pub(super) fn union<'source>(
    program: &Program<'source>,
    instruction: &Instruction<'source>,
    shape: ShapeId,
    slots: &[Option<RuntimeSlot>],
    (bounds, storage): (&Bounds, &StorageBudget),
    invalid: Diagnostic<'source>,
) -> Result<Value, ProofRefusal<'source>> {
    let tag = instruction.constructor_tag().ok_or(invalid)?;
    let Some(Shape::Sum { arms, .. }) = program.shape(shape) else {
        return Err(invalid.into());
    };
    let arm = arms.get(tag.position() as usize).ok_or(invalid)?;
    let fields = arm.payload();
    let inputs = instruction.inputs();
    if inputs.len() != fields.len() || !arm.clock_places().is_empty() {
        return Err(invalid.into());
    }
    let refuse = |error| match error {
        TransportError::Stopped(stop) => ProofRefusal::Stopped(stop),
        _ => invalid.into(),
    };
    let mut scratch = storage.reserve(0)?;
    let mut values = Vec::new();
    memory::reserve(&mut values, inputs.len(), &mut scratch, storage)?;
    for (input, field) in inputs.iter().zip(fields) {
        let (_, value) = value_at(slots, *input, bounds, invalid)?;
        values.push(
            ReifiedValue::leaf(
                program,
                field.shape(),
                value.checked_copy(bounds, storage)?,
                bounds,
                storage,
            )
            .map_err(refuse)?,
        );
    }
    let active = memory::boxed(
        fields
            .iter()
            .zip(&values)
            .map(|(field, value)| ActiveField::Present(field.name(), value)),
        &mut scratch,
        storage,
    )?;
    reify_node(
        program,
        shape,
        ActiveNode::Arm(tag, &active),
        bounds,
        storage,
    )
    .map(ReifiedValue::into_exact)
    .map_err(refuse)
}
