// SPDX-License-Identifier: AGPL-3.0-or-later
//! Bind and lend the checked deterministic packed action positions through C3.

use super::*;
use crate::simulation::NativeKernelProviderFailure;
use fsl_eval_kernel::row_view::RowField;

use super::super::super::{
    native_ir::NativeFrameObject, NativeScalarPlan, NativeScalarPositionOutcome,
};

pub(in crate::simulation::model::borrowed_relation) struct PackedPositions<'s> {
    pub(in crate::simulation::model::borrowed_relation) plan: Box<dyn NativeScalarPlan + 's>,
    positions: Vec<Option<Position<'s>>>,
}

pub(super) struct Position<'s> {
    index: u32,
    pub(super) arguments: Vec<(String, Value)>,
    pub(super) writes: Vec<(&'s DeclarationKey, RowField)>,
    write_mask: u64,
}

impl<'s> PreparedActions<'s> {
    pub(in crate::simulation::model::borrowed_relation) fn bind_packed_positions(
        &self,
        plan: Box<dyn NativeScalarPlan + 's>,
        model: &'s super::super::NativeModelIr,
        system: &ModelSystem<'_>,
        layout: &PackedLayout,
        eval: &EvalContext<'_>,
    ) -> Result<Option<PackedPositions<'s>>, ModelKeyExpansionError> {
        if layout.has_reference_fields() || !model.homogeneous_scalar_receivers() {
            return Ok(None);
        }
        let count = plan.action_count();
        let total = self.actions.last().map_or(0, |action| action.bindings.end);
        if total != u128::from(count) {
            return Ok(None);
        }
        let mut positions = Vec::new();
        positions
            .try_reserve_exact(count as usize)
            .map_err(|_| allocation::<Option<Position<'_>>>())?;
        positions.resize_with(count as usize, || None);
        for index in 0..count {
            eval.bounds().poll().map_err(ExpansionFailure::from_stop)?;
            let (operation, receiver, tuple) =
                plan.action_binding(index).ok_or_else(|| stop(BROKEN))?;
            let operation = &model.operations[operation];
            let object = &model.layout.objects[receiver];
            let reference = &model
                .layout
                .references
                .iter()
                .find(|reference| object.contains_reference(reference))
                .ok_or_else(|| stop(BROKEN))?
                .reference;
            let Some(action) = self.actions.iter().find(|action| {
                action.application.key == operation.declaration
                    && action.population == object.identity.population
                    && &action.receiver == reference
            }) else {
                return Ok(None);
            };
            let binding = action
                .bindings
                .start
                .checked_add(tuple as u128)
                .ok_or_else(|| stop(BROKEN))?;
            if !action.bindings.contains(&binding) {
                return Ok(None);
            }
            let arguments = action.arguments_at(binding, eval)?;
            let label = &plan.action(index).ok_or_else(|| stop(BROKEN))?.transition;
            if label.arguments().len() != arguments.len() {
                return Ok(None);
            }
            for ((_, value), text) in arguments.iter().zip(label.arguments()) {
                if frames::text_of(value, system.typing())? != *text {
                    return Ok(None);
                }
            }
            let mut write_mask = 0;
            let mut writes = Vec::new();
            writes
                .try_reserve_exact(operation.frame.len())
                .map_err(|_| allocation::<(&DeclarationKey, RowField)>())?;
            for effect in &operation.frame {
                let super::super::super::native_ir::NativeFrameAction::WriteField {
                    object: target,
                    field,
                    ..
                } = effect
                else {
                    return Ok(None);
                };
                match target {
                    NativeFrameObject::Receiver(0) => {}
                    NativeFrameObject::Fixed(slot)
                        if usize::try_from(*slot).ok() == Some(receiver) => {}
                    _ => return Ok(None),
                }
                let field = object.variants[0]
                    .fields
                    .iter()
                    .find(|candidate| candidate.index == *field)
                    .ok_or_else(|| stop(BROKEN))?;
                let bits = u64::BITS
                    .checked_sub(u32::from(field.bit_width))
                    .and_then(|unused| u64::MAX.checked_shr(unused))
                    .and_then(|mask| mask.checked_shl(u32::try_from(field.bit_offset).ok()?))
                    .ok_or_else(|| stop(BROKEN))?;
                if write_mask & bits != 0 {
                    return Err(stop(BROKEN).into());
                }
                write_mask |= bits;
                let handle = layout
                    .field_id(&action.population, reference, &field.declaration)
                    .and_then(|field| layout.field(field))
                    .map_err(read_failure)?;
                writes.push((&field.declaration, handle));
            }
            let slot = &mut positions[usize::try_from(binding).map_err(|_| stop(BROKEN))?];
            if slot
                .replace(Position {
                    index,
                    arguments,
                    writes,
                    write_mask,
                })
                .is_some()
            {
                return Err(stop(BROKEN).into());
            }
        }
        if positions.iter().any(Option::is_none) {
            return Err(stop(BROKEN).into());
        }
        Ok(Some(PackedPositions { plan, positions }))
    }

    pub(in crate::simulation::model::borrowed_relation) fn install_packed_positions(
        &mut self,
        positions: PackedPositions<'s>,
    ) {
        self.packed_positions = Some(positions);
    }
}

impl PackedPositions<'_> {
    pub(in crate::simulation::model::borrowed_relation) fn retained_table_bytes(
        &self,
    ) -> Option<u64> {
        let mut bytes = self
            .positions
            .capacity()
            .checked_mul(std::mem::size_of::<Option<Position<'_>>>())?;
        for position in self.positions.iter().flatten() {
            bytes = bytes.checked_add(
                position
                    .writes
                    .capacity()
                    .checked_mul(std::mem::size_of::<(&DeclarationKey, RowField)>())?,
            )?;
            bytes = bytes.checked_add(
                position
                    .arguments
                    .capacity()
                    .checked_mul(std::mem::size_of::<(String, Value)>())?,
            )?;
            for (name, _) in &position.arguments {
                bytes = bytes.checked_add(name.capacity())?;
            }
        }
        u64::try_from(bytes).ok()
    }

    pub(super) fn position(&self, binding: u128) -> Option<&Position<'_>> {
        self.positions.get(usize::try_from(binding).ok()?)?.as_ref()
    }

    pub(super) fn label(&self, position: &Position<'_>) -> Option<&NativeScalarAction> {
        self.plan.action(position.index)
    }

    pub(super) fn execute(
        &self,
        position: &Position<'_>,
        parent: RowRef<'_>,
        post: &mut [u8; 8],
    ) -> Result<NativeScalarPositionOutcome, NativeKernelProviderFailure> {
        let malformed = NativeKernelProviderFailure::MalformedOutput;
        let executor = self.plan.position_executor().ok_or(malformed)?;
        let outcome = executor.execute_position(position.index, parent.bytes(), post)?;
        if outcome != NativeScalarPositionOutcome::Enabled {
            return Ok(outcome);
        }
        let before = u64::from_le_bytes(parent.bytes().try_into().map_err(|_| malformed)?);
        if (before ^ u64::from_le_bytes(*post)) & !position.write_mask != 0 {
            return Err(malformed);
        }
        Ok(outcome)
    }
}
