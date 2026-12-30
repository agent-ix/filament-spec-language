// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve checked frame assignments once, before the first borrowed visit.

use super::super::native_ir::{
    NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
};
use super::super::PackedLayout;
use super::super::{walk::stop, ExpansionFailure, BROKEN};
use super::conditions::{Argument, Conditions, Domain, Expression, Phase};
use filament_exact::ObjectReference;
use fsl_eval_kernel::row_view::{FieldId, RowRef};

pub(super) struct Assignment {
    pub(super) field: usize,
    value: Source,
    pub(super) domain: Domain,
}

enum Source {
    Computed(Expression),
    Dimension { stride: usize, count: usize },
}

pub(super) struct Action {
    pub(super) positions: std::ops::Range<usize>,
    pub(super) arguments: Vec<Argument>,
    pub(super) width: usize,
    residual: Conditions,
    pub(super) operation: usize,
    pub(super) object: usize,
    pub(super) reference: usize,
    pub(super) guard: Conditions,
    pub(super) writes: Vec<Assignment>,
}

pub(super) struct Invariant {
    pub(super) property: usize,
    pub(super) reference: usize,
    pub(super) condition: Conditions,
}

pub(super) struct Plan {
    pub(super) selected: usize,
    pub(super) fields: Vec<(usize, u8, Domain)>,
    pub(super) invariants: Vec<Invariant>,
    pub(super) actions: Vec<Action>,
}

impl Action {
    pub(super) fn binding(&self, index: usize) -> usize {
        (index - self.positions.start) / self.width
    }

    // Compute all right-hand sides from one immutable row. A result outside
    // its finite target has no satisfying post-state.
    pub(super) fn evaluate(
        &self,
        index: usize,
        plan: &Plan,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        results: &mut Vec<i128>,
    ) -> Result<bool, ExpansionFailure> {
        results.clear();
        results.try_reserve(self.writes.len()).map_err(|_| {
            ExpansionFailure::allocation(
                self.writes
                    .len()
                    .saturating_mul(std::mem::size_of::<i128>()),
            )
        })?;
        for write in &self.writes {
            let value = match &write.value {
                Source::Computed(expr) => {
                    expr.evaluate(plan, row, stack, &[], self.binding(index))?
                }
                Source::Dimension { stride, count } => {
                    let rank = (index - self.positions.start) / stride % count;
                    write
                        .domain
                        .decode(rank as u128)
                        .ok_or_else(|| stop(BROKEN))?
                }
            };
            if !write.domain.contains(value) {
                return Ok(false);
            }
            results.push(value);
        }
        self.residual
            .holds(plan, row, stack, results, self.binding(index))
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
        start: usize,
    ) -> Option<Action> {
        let mut arguments = Vec::new();
        let mut bindings = 1usize;
        for slot in 0..operation.parameters.len() {
            let argument = Argument::bind(&operation.parameters, slot)?;
            bindings = bindings.checked_mul(argument.domain.count()?)?;
            arguments.push(argument);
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
            guard.bind(
                clause,
                Phase::Guard,
                &operation.parameters,
                |slot| self.field(slot),
                |_, _| None,
            )?;
        }
        let mut residual = Conditions::default();
        let mut width = 1usize;
        let writes = if let Some((computed, tests)) = self.computed(operation, &frame) {
            residual = tests;
            computed
        } else {
            // The last frame dimension advances first. Keep the strides, not a
            // materialized Cartesian product, so a retained choice is seekable.
            let ids = frame
                .iter()
                .map(|&field| self.ids[field])
                .collect::<Vec<_>>();
            for clause in &operation.postconditions {
                residual.bind(
                    clause,
                    Phase::Residual(&ids, None),
                    &operation.parameters,
                    |slot| self.field(slot),
                    |_, _| None,
                )?;
            }
            let mut writes = Vec::new();
            for &field in frame.iter().rev() {
                let domain = Domain::bind(&self.fields[field].domain)?;
                let count = domain.count()?;
                writes.push(Assignment {
                    field,
                    domain,
                    value: Source::Dimension {
                        stride: width,
                        count,
                    },
                });
                width = width.checked_mul(count)?;
            }
            writes.reverse();
            writes
        };
        Some(Action {
            guard,
            residual,
            writes,
            positions: start..start.checked_add(bindings.checked_mul(width)?)?,
            arguments,
            width,
            operation: index,
            object,
            reference: self.reference,
        })
    }

    fn computed(
        &self,
        operation: &NativeOperation,
        frame: &[usize],
    ) -> Option<(Vec<Assignment>, Conditions)> {
        let mut guard = Conditions::default();
        let mut writes = Vec::new();
        for clause in &operation.postconditions {
            guard.bind(
                clause,
                Phase::Relation,
                &operation.parameters,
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
                        value: Source::Computed(value),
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
        Some((writes, guard))
    }
}

impl Plan {
    pub(super) fn action(&self, index: usize) -> Option<&Action> {
        self.actions
            .get(self.actions.partition_point(|a| a.positions.end <= index))
    }

    pub(super) fn runs(
        &self,
        selected: Option<usize>,
    ) -> Result<impl Iterator<Item = (&Action, std::ops::Range<usize>)>, ExpansionFailure> {
        let actions = match selected {
            None => self.actions.as_slice(),
            Some(index) => std::slice::from_ref(self.action(index).ok_or_else(|| stop(BROKEN))?),
        };
        Ok(actions.iter().flat_map(move |action| {
            let groups = match selected {
                Some(index) => action.binding(index)..action.binding(index) + 1,
                None => 0..action.positions.len() / action.width,
            };
            groups.map(move |binding| {
                let start = action.positions.start + binding * action.width;
                let positions = match selected {
                    Some(index) => index..index + 1,
                    None => start..start + action.width,
                };
                (action, positions)
            })
        }))
    }

    pub(super) fn bind(ir: &NativeModelIr, layout: &PackedLayout, invariant: &str) -> Option<Self> {
        if !ir.homogeneous_scalar_receivers() {
            return None;
        }
        let selected = ir
            .invariants
            .iter()
            .position(|property| property.name == invariant)?;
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
            receivers.push(fields);
        }
        // Findings are ordered by clause name and then exact object reference.
        let mut references = receivers.iter().collect::<Vec<_>>();
        references.sort_by_key(|fields| &ir.layout.references[fields.reference].reference);
        for (index, property) in ir.invariants.iter().enumerate() {
            for fields in &references {
                let mut condition = Conditions::default();
                condition.bind(
                    property,
                    Phase::Invariant,
                    &[],
                    |slot| fields.field(slot),
                    |_, _| None,
                )?;
                invariants.push(Invariant {
                    property: index,
                    reference: fields.reference,
                    condition,
                });
            }
        }
        // Keep physical offsets and FieldIds in the packed layout's order.
        // FR-120 enumerates receivers by population and raw object key.
        let mut order: Vec<_> = (0..receivers.len()).collect();
        order.sort_by_key(|&object| &ir.layout.objects[object].identity);
        let mut actions = Vec::new();
        let mut start = 0;
        for (index, operation) in ir.operations.iter().enumerate() {
            let variant = &ir.layout.objects[0].variants[0];
            if operation.receiver_variant != variant.declaration {
                return None;
            }
            for &object in &order {
                let fields = &receivers[object];
                let action =
                    fields.action(index, object, operation, receivers.len() == 1, start)?;
                start = action.positions.end;
                actions.push(action);
            }
        }
        Some(Self {
            fields: reads,
            selected,
            invariants,
            actions,
        })
    }
}
