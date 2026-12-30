// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve checked frame assignments once, before the first borrowed visit.

use super::super::native_ir::{
    NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
    NativeValueDomain,
};
use super::super::PackedLayout;
use super::conditions::{Conditions, Phase};
use filament_exact::{FieldValue, Integer, ObjectReference, Value};
use fsl_eval_kernel::row_view::FieldId;

pub(super) struct Assignment {
    pub(super) field: usize,
    pub(super) value: FieldValue,
}

pub(super) struct Action {
    pub(super) guard: Conditions,
    pub(super) writes: Vec<Assignment>,
}

pub(super) struct Plan {
    pub(super) receiver: usize,
    pub(super) fields: Vec<(usize, u8, u64)>,
    pub(super) invariant: Conditions,
    pub(super) actions: Vec<Action>,
}

struct Fields<'a> {
    fields: &'a [NativeFieldLayout],
    ids: Vec<FieldId>,
}

impl Fields<'_> {
    fn index(&self, slot: u32) -> Option<usize> {
        self.fields.iter().position(|f| f.index == slot)
    }

    fn field(&self, slot: u32) -> Option<FieldId> {
        self.ids.get(self.index(slot)?).copied()
    }

    fn action(&self, operation: &NativeOperation) -> Option<Action> {
        if !operation.parameters.is_empty() {
            return None;
        }
        let mut frame = Vec::new();
        for item in &operation.frame {
            let NativeFrameAction::WriteField {
                object: NativeFrameObject::Receiver(0) | NativeFrameObject::Fixed(0),
                field,
                ..
            } = item
            else {
                return None;
            };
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
                |slot, literal| {
                    let field = self.index(slot)?;
                    if !frame.contains(&field)
                        || writes.iter().any(|w: &Assignment| w.field == field)
                    {
                        return None;
                    }
                    let NativeValueDomain::Integer { upper, .. } = &self.fields[field].domain
                    else {
                        return None;
                    };
                    if literal > upper.parse::<u64>().ok()? {
                        return None;
                    }
                    writes.push(Assignment {
                        field,
                        value: FieldValue::Present(Value::Integer(Integer::from(literal))),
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
        Some(Action { guard, writes })
    }
}

impl Plan {
    pub(super) fn bind(ir: &NativeModelIr, layout: &PackedLayout, invariant: &str) -> Option<Self> {
        let [object] = ir.layout.objects.as_slice() else {
            return None;
        };
        let [variant] = object.variants.as_slice() else {
            return None;
        };
        let [property] = ir.invariants.as_slice() else {
            return None;
        };
        if property.name != invariant {
            return None;
        }
        let receiver = ir
            .layout
            .references
            .iter()
            .position(|r| object.contains_reference(r))?;
        let reference: &ObjectReference = &ir.layout.references[receiver].reference;
        let mut ids = Vec::new();
        let mut reads = Vec::new();
        for field in &variant.fields {
            let NativeValueDomain::Integer { lower, upper, .. } = &field.domain else {
                return None;
            };
            if field.optional || lower != "0" || upper.parse::<u64>().is_err() {
                return None;
            }
            let id = layout
                .field_id(&object.identity.population, reference, &field.declaration)
                .ok()?;
            // Single fixed object and variant. Require C1's exact field order,
            // never interpret an ordinal in a different layout.
            if usize::try_from(id.ordinal()).ok()? != reads.len() {
                return None;
            }
            ids.push(id);
            reads.push((field.bit_offset, field.bit_width, upper.parse().ok()?));
        }
        let fields = Fields {
            fields: &variant.fields,
            ids,
        };
        let mut invariant = Conditions::default();
        invariant.bind(
            property,
            Phase::Invariant,
            |slot| fields.field(slot),
            |_, _| None,
        )?;
        let mut actions = Vec::new();
        for operation in &ir.operations {
            if operation.receiver_variant != variant.declaration {
                return None;
            }
            actions.push(fields.action(operation)?);
        }
        Some(Self {
            receiver,
            fields: reads,
            invariant,
            actions,
        })
    }
}
