// SPDX-License-Identifier: AGPL-3.0-or-later
//! Select a reached nominal union arm from its original checked member.

use filament_exact::{Bounds, UnionValue, Value, ValueArc};

use crate::shape::{Shape, SumDeclaration, Tag};
use crate::term::{Child, Diagnostic, Instruction, Program, ProofRefusal};

use super::{value_at, RuntimeSlot};

pub(super) fn select<'program, 'source>(
    program: &'program Program<'source>,
    instruction: &'program Instruction<'source>,
    tags: &[Tag],
    slots: &[Option<RuntimeSlot>],
    bounds: &Bounds,
    invalid: Diagnostic<'source>,
) -> Result<Option<(&'program Child, ValueArc<UnionValue>)>, ProofRefusal<'source>> {
    let [operand] = instruction.inputs() else {
        return Err(invalid.into());
    };
    let shape = program
        .slot_shape(*operand)
        .and_then(|shape| program.shape(shape))
        .ok_or(invalid)?;
    let Shape::Sum {
        declaration: SumDeclaration::Union(_),
        arms,
    } = shape
    else {
        return Ok(None);
    };
    let (_, Value::Union(union)) = value_at(slots, *operand, bounds, invalid)? else {
        return Err(invalid.into());
    };
    let children = instruction.children();
    if tags.len() != children.len() {
        return Err(invalid.into());
    }
    for (tag, child @ (block, captures)) in tags.iter().zip(children) {
        bounds.poll()?;
        let arm = arms.get(tag.position() as usize).ok_or(invalid)?;
        if arm.tag() != *tag {
            return Err(invalid.into());
        }
        if arm.member() != Some(union.member()) {
            continue;
        }
        let block = &program.blocks()[block.ordinal() as usize];
        let formals = block.params().get(captures.len()..).ok_or(invalid)?;
        if arm.payload().len() != union.payload().len() || arm.payload().len() != formals.len() {
            return Err(invalid.into());
        }
        for (field, (slot, shape)) in arm.payload().iter().zip(formals) {
            bounds.poll()?;
            if slot.site().is_some() || field.shape() != *shape {
                return Err(invalid.into());
            }
        }
        return Ok(Some((child, ValueArc::clone(union))));
    }
    Err(invalid.into())
}
