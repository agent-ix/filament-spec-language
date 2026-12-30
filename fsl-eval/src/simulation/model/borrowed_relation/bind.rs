// SPDX-License-Identifier: AGPL-3.0-or-later
//! Resolve checked frame assignments once, before the first borrowed visit.

use super::super::native_ir::{
    NativeFieldLayout, NativeFrameAction, NativeFrameObject, NativeModelIr, NativeOperation,
    NativeValueDomain,
};
use super::super::PackedLayout;
use super::super::{
    frames::RESULT_ORDER_LIMIT, native_export::ResultDomains, walk::stop, ExpansionFailure, BROKEN,
    EXHAUSTED,
};
use super::conditions::{Argument, Conditions, Domain, Expression, Phase};
use super::membership::Membership;
use super::results::{ResultDomain, SelectedResult};
use crate::context::EvalContext;
use filament_exact::ObjectReference;
use fsl_eval_kernel::row_view::{FieldId, RowRef};
use ix_trace_rs::implements;

pub(super) struct Assignment {
    pub(super) field: usize,
    value: Source,
    pub(super) domain: Domain,
}

enum Source {
    Computed(Expression),
    Dimension { stride: usize, count: usize },
}

struct Family<'a>(&'a filament_exact::NodeKey);

impl filament_canonical::Encode for Family<'_> {
    fn encode_into<S: filament_canonical::Sink + ?Sized>(
        &self,
        writer: &mut filament_canonical::Writer<'_, S>,
    ) -> Result<(), filament_canonical::Error> {
        fsl_foundation::node_wire::encode_node_key(self.0, writer)
    }
}

// Both arguments and selected results identify the enum by its owner alone.
// The checked member ordinal travels separately.
pub(super) fn family(domain: &NativeValueDomain) -> Option<Option<Vec<u8>>> {
    let NativeValueDomain::Enumeration { declaration, .. } = domain else {
        return Some(None);
    };
    filament_canonical::to_vec(&Family(declaration), super::super::frames::text_limits())
        .ok()
        .map(Some)
}

pub(super) struct Action {
    pub(super) membership: Option<Membership>,
    pub(super) families: Vec<Option<Vec<u8>>>,
    pub(super) positions: std::ops::Range<usize>,
    pub(super) arguments: Vec<Argument>,
    pub(super) width: usize,
    residual: Conditions,
    pub(super) result: Option<ResultDomain>,
    pub(super) operation: usize,
    pub(super) object: usize,
    pub(super) reference: usize,
    pub(super) guards: Vec<Conditions>,
    pub(super) writes: Vec<Assignment>,
}

pub(super) struct Invariant {
    pub(super) presence: usize,
    pub(super) object: usize,
    pub(super) property: usize,
    pub(super) reference: usize,
    pub(super) condition: Conditions,
}

pub(super) struct Plan {
    pub(super) dynamic_membership: bool,
    pub(super) selected: usize,
    pub(super) fields: Vec<(usize, u8, Domain)>,
    pub(super) invariants: Vec<Invariant>,
    pub(super) actions: Vec<Action>,
}

pub(super) enum Evaluation<'a> {
    Disabled,
    Enabled(Option<SelectedResult<'a>>),
    Packed([u8; 8]),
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
            .saturating_add(usize::from(self.result.is_some()));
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
        let Some(result) = &self.result else {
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
            let value = domain.decode(rank as u128).ok_or_else(|| stop(BROKEN))?;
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
    presence: usize,
    fields: &'a [NativeFieldLayout],
    ids: Vec<FieldId>,
    pub(super) reference: usize,
}

impl Fields<'_> {
    fn index(&self, slot: u32) -> Option<usize> {
        self.fields.iter().position(|f| f.index == slot)
    }

    pub(super) fn field(&self, slot: u32) -> Option<FieldId> {
        self.ids.get(self.index(slot)?).copied()
    }

    fn action(
        &self,
        index: usize,
        object: usize,
        operation: &NativeOperation,
        domains: &ResultDomains,
        receivers: &[Fields<'_>],
        ir: &NativeModelIr,
        start: usize,
    ) -> Option<Action> {
        let single = receivers.len() == 1;
        let mut arguments = Vec::new();
        let mut families = Vec::new();
        let mut bindings = 1usize;
        for slot in 0..operation.parameters.len() {
            let argument = Argument::bind(&operation.parameters, slot)?;
            bindings = bindings.checked_mul(argument.domain.count()?)?;
            families.push(family(&operation.parameters[slot].domain)?);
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
        let result = match declared {
            Some(domain) => Some(ResultDomain::bind(domain)?),
            None => None,
        };
        let mut residual = Conditions::default();
        let mut width = membership.as_ref().map_or(1, Membership::width);
        let computed = if result.is_some() {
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
            membership,
            guards,
            residual,
            result,
            writes,
            positions: start..start.checked_add(bindings.checked_mul(width)?)?,
            arguments,
            families,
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
        layout: &PackedLayout,
        invariant: &str,
        domains: &ResultDomains,
    ) -> Option<Self> {
        if ir.layout.objects.len() > 64 || !ir.homogeneous_scalar_receivers() {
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
                presence: object.presence_bit,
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
                    presence: fields.presence,
                    object,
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
                    fields.action(index, object, operation, domains, &receivers, ir, start)?;
                start = action.positions.end;
                actions.push(action);
            }
        }
        Some(Self {
            dynamic_membership: actions.iter().any(|action| action.membership.is_some()),
            fields: reads,
            selected,
            invariants,
            actions,
        })
    }
}
