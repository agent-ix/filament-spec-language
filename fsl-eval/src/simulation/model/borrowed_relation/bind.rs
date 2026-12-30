// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve checked frame assignments once, before the first borrowed visit.

use super::super::native_ir::{
    NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
};
use super::super::PackedLayout;
use super::conditions::{Conditions, Domain, Expression, Phase};
use super::ExpansionFailure;
use filament_exact::ObjectReference;
use fsl_eval_kernel::row_view::{FieldId, RowRef};

pub(super) struct Assignment {
    pub(super) field: usize,
    pub(super) value: Expression,
    pub(super) domain: Domain,
}

pub(super) struct Action {
    pub(super) operation: usize,
    pub(super) object: usize,
    pub(super) reference: usize,
    guard: Conditions,
    pub(super) writes: Vec<Assignment>,
}

pub(super) struct Plan {
    pub(super) fields: Vec<(usize, u8, Domain)>,
    pub(super) invariants: Vec<Conditions>,
    pub(super) actions: Vec<Action>,
}

impl Action {
    // Compute all right-hand sides from one immutable row. A result outside
    // its finite target has no satisfying post-state.
    pub(super) fn evaluate(
        &self,
        plan: &Plan,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        results: &mut Vec<i128>,
    ) -> Result<bool, ExpansionFailure> {
        results.clear();
        if !self.guard.holds(plan, row, stack)? {
            return Ok(false);
        }
        results.try_reserve(self.writes.len()).map_err(|_| {
            ExpansionFailure::allocation(
                self.writes
                    .len()
                    .saturating_mul(std::mem::size_of::<i128>()),
            )
        })?;
        for write in &self.writes {
            let value = write.value.evaluate(plan, row, stack)?;
            if !write.domain.contains(value) {
                return Ok(false);
            }
            results.push(value);
        }
        Ok(true)
    }
}

struct Fields<'a> {
    fields: &'a [NativeFieldLayout],
    ids: Vec<FieldId>,
    reference: usize,
}

impl Fields<'_> {
    fn index(&self, slot: u32) -> Option<usize> {
        self.fields.iter().position(|f| f.index == slot)
    }

    fn field(&self, slot: u32) -> Option<FieldId> {
        self.ids.get(self.index(slot)?).copied()
    }

    fn action(
        &self,
        index: usize,
        object: usize,
        operation: &NativeOperation,
        single: bool,
    ) -> Option<Action> {
        if !operation.parameters.is_empty() {
            return None;
        }
        let mut frame = Vec::new();
        for item in &operation.frame {
            let NativeFrameAction::WriteField {
                object: target,
                field,
                ..
            } = item
            else {
                return None;
            };
            if !matches!(target, NativeFrameObject::Receiver(0))
                && !(single && matches!(target, NativeFrameObject::Fixed(0)))
            {
                return None;
            }
            let index = self.index(*field)?;
            if frame.contains(&index) {
                return None;
            }
            frame.push(index);
        }
        let mut guard = Conditions::default();
        for clause in &operation.preconditions {
            guard.bind(clause, Phase::Guard, |slot| self.field(slot), |_, _| None)?;
        }
        let mut writes = Vec::new();
        for clause in &operation.postconditions {
            guard.bind(
                clause,
                Phase::Relation,
                |slot| self.field(slot),
                |slot, value| {
                    let field = self.index(slot)?;
                    if !frame.contains(&field)
                        || writes.iter().any(|w: &Assignment| w.field == field)
                    {
                        return None;
                    }
                    writes.push(Assignment {
                        field,
                        value,
                        domain: Domain::bind(&self.fields[field].domain)?,
                    });
                    Some(())
                },
            )?;
        }
        // Every legal post-state is now determined. An unconstrained dimension
        // requires the general finite enumerator, never an implicit no-op.
        if writes.len() != frame.len() {
            return None;
        }
        writes.sort_by_key(|w| frame.iter().position(|slot| *slot == w.field));
        Some(Action {
            guard,
            writes,
            operation: index,
            object,
            reference: self.reference,
        })
    }
}

impl Plan {
    pub(super) fn bind(ir: &NativeModelIr, layout: &PackedLayout, invariant: &str) -> Option<Self> {
        if !ir.homogeneous_scalar_receivers() {
            return None;
        }
        let [property] = ir.invariants.as_slice() else {
            return None;
        };
        if property.name != invariant {
            return None;
        }
        let mut reads = Vec::new();
        let mut invariants = Vec::new();
        let mut receivers = Vec::new();
        for object in &ir.layout.objects {
            let variant = &object.variants[0];
            let receiver = ir
                .layout
                .references
                .iter()
                .position(|r| object.contains_reference(r))?;
            let reference: &ObjectReference = &ir.layout.references[receiver].reference;
            let mut ids = Vec::new();
            for field in &variant.fields {
                let domain = Domain::bind(&field.domain)?;
                if field.optional {
                    return None;
                }
                let id = layout
                    .field_id(&object.identity.population, reference, &field.declaration)
                    .ok()?;
                // Require C1's exact field order,
                // never interpret an ordinal in a different layout.
                if usize::try_from(id.ordinal()).ok()? != reads.len() {
                    return None;
                }
                ids.push(id);
                reads.push((field.bit_offset, field.bit_width, domain));
            }
            let fields = Fields {
                fields: &variant.fields,
                ids,
                reference: receiver,
            };
            let mut invariant = Conditions::default();
            invariant.bind(
                property,
                Phase::Invariant,
                |slot| fields.field(slot),
                |_, _| None,
            )?;
            invariants.push(invariant);
            receivers.push(fields);
        }
        let mut actions = Vec::new();
        for (index, operation) in ir.operations.iter().enumerate() {
            let variant = &ir.layout.objects[0].variants[0];
            if operation.receiver_variant != variant.declaration {
                return None;
            }
            for (object, fields) in receivers.iter().enumerate() {
                actions.push(fields.action(index, object, operation, receivers.len() == 1)?);
            }
        }
        Some(Self {
            fields: reads,
            invariants,
            actions,
        })
    }
}
