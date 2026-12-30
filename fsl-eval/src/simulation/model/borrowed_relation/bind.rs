// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve checked frame assignments once, before the first borrowed visit.

use super::super::native_ir::{
    NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
};
use super::super::PackedLayout;
use super::super::{
    frames::RESULT_ORDER_LIMIT, native_export::ResultDomains, walk::stop, ExpansionFailure, BROKEN,
    EXHAUSTED,
};
use super::conditions::{Argument, Conditions, Expression, Phase, RegisterRange};
use super::membership::Membership;
use super::results::Signature;
use crate::context::EvalContext;
use crate::simulation::runtime_contract::RowLayout;
use filament_exact::ObjectReference;
use fsl_eval_kernel::row_view::{RowField, RowObject, RowRef, ValueRef};
use ix_trace_rs::implements;

pub(super) struct Assignment {
    pub(super) field: usize,
    pub(super) target: Load,
    value: Source,
    pub(super) domain: RegisterRange,
}

enum Source {
    Computed(Expression),
    Dimension { stride: usize, count: usize },
}

/// Logical index into this plan's prepared C1 handles. Independent of the
/// owner's field numbering and physical order.
#[derive(Clone, Copy, Eq, PartialEq)]
pub(super) struct Load(usize);

pub(super) struct Action {
    pub(super) membership: Option<Membership>,
    pub(super) signature: triomphe::Arc<Signature>,
    pub(super) positions: std::ops::Range<usize>,
    pub(super) arguments: Vec<Argument>,
    pub(super) width: usize,
    residual: Conditions,
    pub(super) operation: usize,
    pub(super) object: usize,
    pub(super) reference: usize,
    pub(super) guards: Vec<Conditions>,
    pub(super) writes: Vec<Assignment>,
}

pub(super) struct Invariant {
    pub(super) object: usize,
    pub(super) property: usize,
    pub(super) reference: usize,
    pub(super) condition: Conditions,
}

pub(super) struct Plan {
    pub(super) selected: usize,
    layout: triomphe::Arc<PackedLayout>,
    fields: Vec<RowField>,
    objects: Vec<RowObject>,
    pub(super) invariants: Vec<Invariant>,
    pub(super) actions: Vec<Action>,
}

pub(super) enum Evaluation<'a> {
    Disabled,
    Enabled(Option<ValueRef<'a>>),
    Packed([u8; 8]),
    /// C1 already wrote the checked candidate for a compiled residual predicate.
    Filtered,
}

impl Action {
    pub(super) fn binding(&self, index: usize) -> usize {
        (index - self.positions.start) / self.width
    }

    // Compute all right-hand sides from one immutable row. A result outside
    // its finite target has no satisfying post-state.
    pub(super) fn assignments(
        &self,
        index: usize,
        plan: &Plan,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        results: &mut Vec<i128>,
    ) -> Result<bool, ExpansionFailure> {
        results.clear();
        let slots = self
            .writes
            .len()
            .saturating_add(usize::from(self.signature.result.is_some()));
        results.try_reserve(slots).map_err(|_| {
            ExpansionFailure::allocation(slots.saturating_mul(std::mem::size_of::<i128>()))
        })?;
        for write in &self.writes {
            let value = match &write.value {
                Source::Computed(expr) => {
                    expr.evaluate(plan, row, stack, &[], self.binding(index))?
                }
                Source::Dimension { stride, count } => {
                    let rank = (index - self.positions.start) / stride % count;
                    write.domain.at(rank as u128).ok_or_else(|| stop(BROKEN))?
                }
            };
            if !write.domain.contains(value) {
                return Ok(false);
            }
            results.push(value);
        }
        Ok(true)
    }

    #[implements("FSpec-FR-804-AC-7", "FR-226-AC-9", "FR-1097-AC-9")]
    pub(super) fn evaluate(
        &self,
        index: usize,
        plan: &Plan,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        results: &mut Vec<i128>,
        candidates: &mut super::super::NativeCandidateMeter,
        eval: &EvalContext<'_>,
    ) -> Result<Evaluation<'_>, ExpansionFailure> {
        if !self.assignments(index, plan, row, stack, results)? {
            return Ok(Evaluation::Disabled);
        }
        let binding = self.binding(index);
        let Some(result) = &self.signature.result else {
            return Ok(
                if self.residual.holds(plan, row, stack, results, binding)? {
                    Evaluation::Enabled(None)
                } else {
                    Evaluation::Disabled
                },
            );
        };

        // Exact orders integers numerically and enum members by checked
        // declaration rank, even for unordered enums. Each domain here is
        // injective, so the reference key tie-breaker cannot change that order.
        let domain = result.domain;
        let count = domain.count().ok_or_else(|| stop(EXHAUSTED))?;
        if count as u128 > RESULT_ORDER_LIMIT {
            return Err(stop(EXHAUSTED));
        }
        for rank in 0..count {
            candidates.advance(eval)?;
            let value = domain.at(rank as u128).ok_or_else(|| stop(BROKEN))?;
            results.push(value);
            let holds = self.residual.holds(plan, row, stack, results, binding)?;
            results.pop();
            if holds {
                return Ok(Evaluation::Enabled(Some(result.select(value)?)));
            }
        }
        Ok(Evaluation::Disabled)
    }
}

pub(super) struct Fields<'a> {
    fields: &'a [NativeFieldLayout],
    ids: Vec<Load>,
    pub(super) reference: usize,
}

impl Fields<'_> {
    fn index(&self, slot: u32) -> Option<usize> {
        self.fields.iter().position(|f| f.index == slot)
    }

    pub(super) fn field(&self, slot: u32) -> Option<Load> {
        self.ids.get(self.index(slot)?).copied()
    }

    fn action(
        &self,
        index: usize,
        object: usize,
        operation: &NativeOperation,
        domains: &ResultDomains,
        signature: &triomphe::Arc<Signature>,
        receivers: &[Fields<'_>],
        ir: &NativeModelIr,
        start: usize,
    ) -> Option<Action> {
        let single = receivers.len() == 1;
        let mut arguments = Vec::new();
        let mut bindings = 1usize;
        for slot in 0..operation.parameters.len() {
            let argument = Argument::bind(&operation.parameters, slot)?;
            bindings = bindings.checked_mul(argument.domain.count()?)?;
            arguments.push(argument);
        }
        let membership = if operation.frame.iter().any(|action| {
            matches!(
                action,
                NativeFrameAction::Create { .. } | NativeFrameAction::DeleteMatchingType { .. }
            )
        }) {
            Some(Membership::bind(ir, operation, object)?)
        } else {
            None
        };
        let mut frame = Vec::new();
        for item in &operation.frame {
            if membership.is_some() {
                break;
            }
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
        let mut guards = Vec::new();
        for clause in &operation.preconditions {
            let mut guard = Conditions::default();
            guard.bind(
                clause,
                Phase::Guard(self.reference, receivers),
                &operation.parameters,
                |slot| self.field(slot),
                |_, _| None,
            )?;
            guards.push(guard);
        }
        let declared = domains.get(&operation.declaration);
        let mut residual = Conditions::default();
        let mut width = membership.as_ref().map_or(1, Membership::width);
        let computed = if signature.result.is_some() {
            None
        } else {
            self.computed(operation, &frame)
        };
        let writes = if let Some((computed, tests)) = computed {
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
                    Phase::Residual(&ids, declared),
                    &operation.parameters,
                    |slot| self.field(slot),
                    |_, _| None,
                )?;
            }
            let mut writes = Vec::new();
            for &field in frame.iter().rev() {
                let domain = RegisterRange::bind(&self.fields[field].domain)?;
                let count = domain.count()?;
                writes.push(Assignment {
                    target: self.ids[field],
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
            membership,
            guards,
            residual,
            writes,
            positions: start..start.checked_add(bindings.checked_mul(width)?)?,
            arguments,
            signature: signature.clone(),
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
                        target: self.ids[field],
                        field,
                        value: Source::Computed(value),
                        domain: RegisterRange::bind(&self.fields[field].domain)?,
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
    pub(super) fn active(&self, row: RowRef<'_>, object: usize) -> Result<bool, ExpansionFailure> {
        let handle = self.objects.get(object).ok_or_else(|| stop(BROKEN))?;
        self.layout.contains(row, handle).map_err(|_| stop(BROKEN))
    }

    pub(super) fn live_mask(&self, row: RowRef<'_>) -> Result<u64, ExpansionFailure> {
        let mut live = 0;
        for index in 0..self.objects.len() {
            if self.active(row, index)? {
                live |= 1u64 << index;
            }
        }
        Ok(live)
    }

    pub(super) fn field_mask(&self, id: Load) -> Option<u64> {
        let field = self.fields.get(id.0)?;
        self.layout.field_word_mask(field)
    }

    // The optimized expression stack consumes values only after C1 checks
    // ownership, membership, variant and domain. It has no row offsets.
    pub(super) fn scalar(&self, row: RowRef<'_>, id: Load) -> Result<i128, ExpansionFailure> {
        let field = self.fields.get(id.0).ok_or_else(|| stop(BROKEN))?;
        match self.layout.read(row, field).map_err(|_| stop(BROKEN))? {
            ValueRef::Bool(value) => Ok(i128::from(value)),
            ValueRef::Enumeration { ordinal, .. } => {
                i128::try_from(ordinal).map_err(|_| stop(BROKEN))
            }
            ValueRef::BoundedInteger { lower, offset } => lower
                .to_i128()
                .and_then(|v| v.checked_add(i128::from(offset)))
                .ok_or_else(|| stop(BROKEN)),
            _ => Err(stop(BROKEN)),
        }
    }

    pub(super) fn admits_row(
        &self,
        model: &NativeModelIr,
        row: RowRef<'_>,
        fixed: Option<u64>,
    ) -> bool {
        let Ok(live) = self.live_mask(row) else {
            return false;
        };
        if fixed.is_some_and(|required| required != live) {
            return false;
        }
        let mut fields = self.fields.iter();
        for (index, object) in model.layout.objects.iter().enumerate() {
            for _ in &object.variants[0].fields {
                let Some(field) = fields.next() else {
                    return false;
                };
                if live & (1 << index) != 0 && self.layout.read(row, field).is_err() {
                    return false;
                }
            }
        }
        fields.next().is_none()
    }

    pub(super) fn action(&self, index: usize) -> Option<&Action> {
        self.actions
            .get(self.actions.partition_point(|a| a.positions.end <= index))
    }

    pub(super) fn runs(
        &self,
        selected: Option<usize>,
        live: u64,
    ) -> Result<impl Iterator<Item = (&Action, std::ops::Range<usize>)>, ExpansionFailure> {
        let actions = match selected {
            None => self.actions.as_slice(),
            Some(index) => std::slice::from_ref(self.action(index).ok_or_else(|| stop(BROKEN))?),
        };
        Ok(actions
            .iter()
            .filter(move |action| live & (1 << action.object) != 0)
            .flat_map(move |action| {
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

    pub(super) fn bind(
        ir: &NativeModelIr,
        layout: &triomphe::Arc<PackedLayout>,
        invariant: &str,
        domains: &ResultDomains,
        bounds: &filament_exact::Bounds,
    ) -> Result<Option<Self>, ExpansionFailure> {
        let mut signatures = Vec::new();
        signatures
            .try_reserve_exact(ir.operations.len())
            .map_err(|_| {
                ExpansionFailure::allocation(
                    ir.operations
                        .len()
                        .saturating_mul(std::mem::size_of::<triomphe::Arc<Signature>>()),
                )
            })?;
        for operation in &ir.operations {
            let Some(signature) =
                Signature::prepare(operation, domains.get(&operation.declaration), bounds)?
            else {
                return Ok(None);
            };
            signatures.push(signature);
        }
        Ok(Self::bind_plan(ir, layout, invariant, domains, &signatures))
    }

    fn bind_plan(
        ir: &NativeModelIr,
        layout: &triomphe::Arc<PackedLayout>,
        invariant: &str,
        domains: &ResultDomains,
        signatures: &[triomphe::Arc<Signature>],
    ) -> Option<Self> {
        if ir.layout.objects.len() > 64 || !ir.homogeneous_scalar_receivers() {
            return None;
        }
        let selected = ir
            .invariants
            .iter()
            .position(|property| property.name == invariant)?;
        let mut reads = Vec::new();
        let mut objects = Vec::new();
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
            let object_id = layout
                .object_id(&object.identity.population, reference)
                .ok()?;
            objects.push(layout.object(object_id).ok()?);
            let mut ids = Vec::new();
            for field in &variant.fields {
                RegisterRange::bind(&field.domain)?;
                if field.optional {
                    return None;
                }
                let id = layout
                    .field_id(&object.identity.population, reference, &field.declaration)
                    .ok()?;
                ids.push(Load(reads.len()));
                reads.push(layout.field(id).ok()?);
            }
            let fields = Fields {
                fields: &variant.fields,
                ids,
                reference: receiver,
            };
            receivers.push(fields);
        }
        // Findings are ordered by clause name and then exact object reference.
        let mut references = receivers.iter().enumerate().collect::<Vec<_>>();
        references.sort_by_key(|(_, fields)| &ir.layout.references[fields.reference].reference);
        for (index, property) in ir.invariants.iter().enumerate() {
            for &(object, fields) in &references {
                let mut condition = Conditions::default();
                condition.bind(
                    property,
                    Phase::Invariant(fields.reference, &receivers),
                    &[],
                    |slot| fields.field(slot),
                    |_, _| None,
                )?;
                invariants.push(Invariant {
                    object,
                    property: index,
                    reference: fields.reference,
                    condition,
                });
            }
        }
        // Prepare once in schema order.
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
                let action = fields.action(
                    index,
                    object,
                    operation,
                    domains,
                    &signatures[index],
                    &receivers,
                    ir,
                    start,
                )?;
                start = action.positions.end;
                actions.push(action);
            }
        }
        Some(Self {
            layout: layout.clone(),
            objects,
            fields: reads,
            selected,
            invariants,
            actions,
        })
    }
}
