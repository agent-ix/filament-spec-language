// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower total guarded assignments to a masked test and a simultaneous write.
//! Fixed live receivers, one variant, mandatory Boolean, enum or bounded integer fields.
//! Every operation is parameterless and resultless, with total preconditions and
//! one fully determined write per modified field. Checked equalities on the
//! predecessor are guards. Labels are unique, so a post-key tie is impossible.
//! No contract here can become undefined between discovery and FIFO dequeue.

mod borrowed;
pub(super) use borrowed::compile_predicates;

use super::provider::{bind_clause_locals, PreparedNativeModel, RunError};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_eval::simulation::{
    model::ModelSystem, NativeClause, NativeExpression as Expr, NativeFieldLayout,
    NativeFrameAction, NativeFrameObject, NativeKernelProviderFailure, NativeLiteral,
    NativeObservation, NativeScalarAction, NativeScalarPlan, NativeValueDomain as Domain,
};
use ix_trace_rs::implements;

#[derive(Clone, Copy, Default)]
struct Bits {
    mask: u64,
    value: u64,
}

impl Bits {
    fn merge(&mut self, other: Self) -> Option<()> {
        if (self.value ^ other.value) & self.mask & other.mask != 0 {
            return None;
        }
        self.mask |= other.mask;
        self.value |= other.value;
        Some(())
    }

    // Union of two equal-width tests is a single test exactly when
    // the alternatives differ in at most one constrained bit.
    fn union(self, other: Self) -> Option<Self> {
        let differing = self.value ^ other.value;
        if self.mask != other.mask || differing.count_ones() > 1 {
            return None;
        }
        Some(Self {
            mask: self.mask & !differing,
            value: self.value & !differing,
        })
    }
}

#[derive(Default)]
struct Action {
    guard: Bits,
    predicates: Vec<BoundGuard>,
    write: Bits,
    copies: Vec<FieldCopy>,
}

struct BoundGuard {
    entry: usize,
    receiver: u64,
    locals: Vec<u128>,
}

struct FieldCopy {
    source_mask: u64,
    source_shift: usize,
    destination_shift: usize,
    // Source minimum expressed as a rank in the destination domain.
    bias: u64,
}

struct Plan<'a> {
    model: &'a PreparedNativeModel,
    root: u64,
    actions: Vec<Action>,
    labels: Vec<NativeScalarAction>,
    invariant: usize,
    locals: Vec<Vec<u128>>,
    shift: u32,
    bits: u32,
}

#[implements("FR-1070-AC-1")]
impl NativeScalarPlan for Plan<'_> {
    fn key_bits(&self) -> u32 {
        self.bits
    }

    fn scalar_key(&self, row: u64) -> u64 {
        if self.locals.len() == 1 {
            return row >> self.shift;
        }
        // Constant membership and tag bits separate equal-width field runs.
        let width = self.bits / self.locals.len() as u32;
        let mask = (1_u64 << width) - 1;
        let mut key = 0;
        for slot in 0..self.locals.len() as u32 {
            let offset = self.shift + slot * (self.shift + width);
            key |= ((row.checked_shr(offset).unwrap_or(0)) & mask) << (slot * width);
        }
        key
    }

    fn root(&self) -> u64 {
        self.root
    }

    fn action_count(&self) -> u32 {
        self.actions.len() as u32
    }

    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, NativeKernelProviderFailure> {
        let bytes = parent.to_le_bytes();
        'actions: for (index, action) in self.actions.iter().enumerate() {
            for predicate in &action.predicates {
                if !self
                    .model
                    .clauses
                    .evaluate(
                        predicate.entry,
                        &bytes,
                        &bytes,
                        &predicate.locals,
                        predicate.receiver,
                    )
                    .map_err(|_| NativeKernelProviderFailure::Backend)?
                {
                    if !emit(index as u32, None) {
                        return Ok(index as u32 + 1);
                    }
                    continue 'actions;
                }
            }
            if parent & action.guard.mask != action.guard.value {
                if !emit(index as u32, None) {
                    return Ok(index as u32 + 1);
                }
                continue;
            }
            let mut successor = (parent & !action.write.mask) | action.write.value;
            for copy in &action.copies {
                let rank = (parent & copy.source_mask) >> copy.source_shift;
                successor |= (rank + copy.bias) << copy.destination_shift;
            }
            if !emit(index as u32, Some(successor)) {
                return Ok(index as u32 + 1);
            }
        }
        Ok(self.action_count())
    }

    fn holds(&self, state: u64) -> Option<bool> {
        let bytes = state.to_le_bytes();
        for (receiver, locals) in self.locals.iter().enumerate() {
            if !self
                .model
                .clauses
                .evaluate(self.invariant, &bytes, &bytes, locals, receiver as u64)
                .ok()?
            {
                return Some(false);
            }
        }
        Some(true)
    }

    fn action(&self, index: u32) -> Option<&NativeScalarAction> {
        self.labels.get(index as usize)
    }
}

fn interval(domain: &Domain) -> Option<(i128, i128)> {
    if matches!(domain, Domain::Boolean) {
        return Some((0, 1));
    }
    let Domain::Integer { lower, upper, .. } = domain else {
        return None;
    };
    Some((lower.parse().ok()?, upper.parse().ok()?))
}

// Enum ranks are storage codes only. They must never enter numeric coercions.
fn codes(domain: &Domain) -> Option<(i128, i128)> {
    match domain {
        Domain::Enumeration { variants, .. } => {
            Some((0, variants.len().checked_sub(1)?.try_into().ok()?))
        }
        _ => interval(domain),
    }
}

fn compatible(source: &Domain, target: &Domain) -> bool {
    matches!(
        (source, target),
        (Domain::Integer { .. }, Domain::Integer { .. })
    ) || source == target
}

fn encode(field: &NativeFieldLayout, value: i128) -> Option<Bits> {
    let (lower, upper) = codes(&field.domain)?;
    if field.optional
        || !(lower..=upper).contains(&value)
        || field.bit_width == 0
        || field.bit_offset + usize::from(field.bit_width) > 64
    {
        return None;
    }
    let mask = 1u64.checked_shl(field.bit_width.into())? - 1;
    let rank = u64::try_from(value.checked_sub(lower)?).ok()?;
    (rank <= mask).then_some(Bits {
        mask: mask << field.bit_offset,
        value: rank << field.bit_offset,
    })
}

fn operand(clause: &NativeClause, mut index: usize) -> Option<(usize, bool)> {
    let mut pre = false;
    for _ in 0..clause.nodes.len() {
        match clause.nodes.get(index)?.expression {
            Expr::IntegerIdentity(child) => index = child,
            // Checked equality widens a singleton literal to the field's
            // interval. Its numeric value is unchanged, but its rank can
            // change. Recover the value from the original literal domain.
            Expr::Coerce { value, .. } => {
                let (lo, hi) = interval(&clause.nodes.get(value)?.domain)?;
                let (target_lo, target_hi) = interval(&clause.nodes[index].domain)?;
                if lo < target_lo || hi > target_hi {
                    return None;
                }
                index = value;
            }
            Expr::Pre(child) => {
                pre = true;
                index = child;
            }
            _ => return Some((index, pre)),
        }
    }
    None
}

fn field_operand<'a>(
    clause: &NativeClause,
    (index, wrapped): (usize, bool),
    fields: &'a [NativeFieldLayout],
) -> Option<(bool, &'a NativeFieldLayout)> {
    let Expr::Field {
        object,
        field,
        observation,
    } = clause.nodes.get(index)?.expression
    else {
        return None;
    };
    if let Some(obj) = object {
        let Expr::Local(slot) = clause.nodes.get(obj)?.expression else {
            return None;
        };
        clause
            .parameters
            .iter()
            .find(|p| p.slot == slot && p.name.as_deref() == Some("self"))?;
    }
    if observation == NativeObservation::Current {
        return None;
    }
    let slot = fields.iter().find(|f| f.index == field)?;
    compatible(&clause.nodes[index].domain, &slot.domain)
        .then_some((wrapped || observation == NativeObservation::Pre, slot))
}

fn copy_assignment(
    action: &mut Action,
    clause: &NativeClause,
    a: usize,
    b: usize,
    fields: &[NativeFieldLayout],
) -> Option<()> {
    let left = field_operand(clause, operand(clause, a)?, fields)?;
    let right = field_operand(clause, operand(clause, b)?, fields)?;
    let (source, target) = match (left, right) {
        ((true, source), (false, target)) | ((false, target), (true, source)) => (source, target),
        _ => return None,
    };
    let (low, high) = codes(&source.domain)?;
    let (base, top) = codes(&target.domain)?;
    if low < base || high > top || !compatible(&source.domain, &target.domain) {
        return None;
    }
    let clear = encode(target, base)?;
    if action.write.mask & clear.mask != 0 {
        return None;
    }
    action.write.merge(clear)?;
    action.copies.push(FieldCopy {
        source_mask: encode(source, low)?.mask,
        source_shift: source.bit_offset,
        destination_shift: target.bit_offset,
        bias: low.checked_sub(base)?.try_into().ok()?,
    });
    Some(())
}

fn equality(
    clause: &NativeClause,
    index: usize,
    fields: &[NativeFieldLayout],
) -> Option<(bool, Bits)> {
    let Expr::Equal(a, b) = clause.nodes.get(index)?.expression else {
        return None;
    };
    let mut left = operand(clause, a)?;
    let mut right = operand(clause, b)?;
    if matches!(clause.nodes[left.0].expression, Expr::Literal(_)) {
        std::mem::swap(&mut left, &mut right);
    }
    let (pre, field) = field_operand(clause, left, fields)?;
    let literal = &clause.nodes[right.0];
    if !compatible(&literal.domain, &field.domain) {
        return None;
    }
    let value = match (&literal.expression, &literal.domain) {
        (Expr::Literal(NativeLiteral::Integer(rank)), Domain::Integer { .. }) => {
            let (lo, hi) = interval(&literal.domain)?;
            let value = lo.checked_add((*rank).into())?;
            (value <= hi).then_some(value)?
        }
        (Expr::Literal(NativeLiteral::Boolean(value)), Domain::Boolean) => i128::from(*value),
        (Expr::Literal(NativeLiteral::EnumMember(rank)), Domain::Enumeration { .. }) => {
            i128::from(*rank)
        }
        _ => return None,
    };
    Some((pre, encode(field, value)?))
}

fn lower(
    action: &mut Action,
    clause: &NativeClause,
    fields: &[NativeFieldLayout],
    pending: &mut Vec<usize>,
) -> Option<()> {
    pending.clear();
    pending.push(clause.root);
    let mut remaining = clause.nodes.len();
    while let Some(index) = pending.pop() {
        remaining = remaining.checked_sub(1)?;
        match clause.nodes.get(index)?.expression {
            Expr::And(a, b) => pending.extend([b, a]),
            Expr::Literal(NativeLiteral::Boolean(true)) => {}
            Expr::Or(a, b) => {
                let (true, x) = equality(clause, a, fields)? else {
                    return None;
                };
                let (true, y) = equality(clause, b, fields)? else {
                    return None;
                };
                action.guard.merge(x.union(y)?)?;
            }
            Expr::Equal(a, b) => {
                let Some((pre, bits)) = equality(clause, index, fields) else {
                    copy_assignment(action, clause, a, b, fields)?;
                    continue;
                };
                if pre {
                    action.guard.merge(bits)?;
                } else {
                    if action.write.mask & bits.mask != 0 {
                        return None;
                    }
                    action.write.merge(bits)?;
                }
            }
            _ => return None,
        }
    }
    Some(())
}

// Only total reads of the bound receiver and total scalar
// comparisons. In particular an option unwrap, narrowing, history read or
// additional local must never be treated as a false predicate.
fn pure_predicate(clause: &NativeClause, phase: NativeObservation) -> bool {
    let receiver = |slot| {
        clause
            .parameters
            .iter()
            .any(|p| p.slot == slot && p.name.as_deref() == Some("self"))
    };
    clause.nodes.iter().all(|node| match node.expression {
        Expr::Local(slot) => receiver(slot),
        Expr::Field {
            object,
            observation,
            ..
        } => {
            (observation == phase
                || (phase == NativeObservation::Post && observation == NativeObservation::Pre))
                && object.is_none_or(|index| {
                    matches!(clause.nodes.get(index).map(|n| &n.expression),
                Some(Expr::Local(slot)) if receiver(*slot))
                })
        }
        Expr::Coerce { value, .. } => {
            let source = clause.nodes.get(value).and_then(|n| interval(&n.domain));
            matches!((source, interval(&node.domain)),
                (Some((lo,hi)),Some((a,b))) if a <= lo && hi <= b)
        }
        Expr::Literal(NativeLiteral::EnumMember(rank)) => matches!(&node.domain,
            Domain::Enumeration { variants, .. } if (rank as usize) < variants.len()),
        Expr::Pre(_) => phase == NativeObservation::Post,
        Expr::Literal(NativeLiteral::Integer(_) | NativeLiteral::Boolean(_))
        | Expr::IntegerIdentity(_)
        | Expr::IntegerAdd(..)
        | Expr::IntegerSubtract(..)
        | Expr::IntegerModulo(..)
        | Expr::IntegerMultiply(..)
        | Expr::IntegerQuotient(..)
        | Expr::And(..)
        | Expr::Or(..)
        | Expr::Not(_)
        | Expr::Implies(..)
        | Expr::Equal(..)
        | Expr::NotEqual(..)
        | Expr::Greater(..)
        | Expr::GreaterEqual(..)
        | Expr::Less(..)
        | Expr::LessEqual(..) => true,
        _ => false,
    })
}

struct Shape {
    shift: u32,
    bits: u32,
    largest: u64,
}

fn shape(model: &PreparedNativeModel, root: u64, invariant: &str) -> Option<Shape> {
    let ir = &model.ir;
    if !ir.homogeneous_scalar_receivers() {
        return None;
    }
    let object = ir.layout.objects.first()?;
    let [variant] = object.variants.as_slice() else {
        return None;
    };
    let [property] = ir.invariants.as_slice() else {
        return None;
    };
    if property.name != invariant
        || !pure_predicate(property, NativeObservation::Current)
        || object.presence_bit != 0
        || object.variant_bit != 1
        || variant.effective.is_none()
    {
        return None;
    }
    let shift = object
        .variant_bit
        .checked_add(usize::from(object.variant_width))?;
    let mut end = 0usize;
    if ir.layout.bit_len > 64
        || root & (1u64.checked_shl(object.presence_bit.try_into().ok()?)?) == 0
        || (variant.declaration != property.locus.declaration
            && !variant.conforms_to.contains(&property.locus.declaration))
    {
        return None;
    }
    let mut largest = root;
    for object in &ir.layout.objects {
        if object.presence_bit != end
            || object.variant_bit != end + 1
            || root & (1u64.checked_shl(end.try_into().ok()?)?) == 0
        {
            return None;
        }
        end = end.checked_add(shift)?;
        for field in &object.variants[0].fields {
            if field.optional || field.bit_width == 0 || field.bit_offset != end {
                return None;
            }
            end = end.checked_add(usize::from(field.bit_width))?;
            let (lo, hi) = codes(&field.domain)?;
            let max_rank = u64::try_from(hi.checked_sub(lo)?).ok()?;
            if end > 64
                || max_rank.checked_shr(field.bit_width.into())? != 0
                || ((root >> field.bit_offset) & ((1u64 << field.bit_width) - 1)) > max_rank
            {
                return None;
            }
            let longest = if let Domain::Enumeration {
                declaration,
                variants,
                ..
            } = &field.domain
            {
                // Plain identifiers need no escaping in the canonical key. Refuse
                // other spellings here rather than underestimate the witness size.
                if variants.iter().any(|v| {
                    v.owner() != declaration
                        || !v
                            .case()
                            .bytes()
                            .all(|b| b.is_ascii_alphanumeric() || b == b'_')
                }) {
                    return None;
                }
                variants
                    .iter()
                    .enumerate()
                    .max_by_key(|(_, v)| v.case().len())?
                    .0
                    .try_into()
                    .ok()?
            } else if matches!(field.domain, Domain::Boolean)
                || lo.to_string().len() > hi.to_string().len()
            {
                lo
            } else {
                hi
            };
            let bits = encode(field, longest)?;
            largest = (largest & !bits.mask) | bits.value;
        }
    }
    if end != ir.layout.bit_len {
        return None;
    }
    u32::try_from(ir.operations.len().checked_mul(ir.layout.objects.len())?).ok()?;
    if ir.layout.objects.len() > 1
        && ir.operations.iter().flat_map(|op| &op.frame).any(|frame| {
            matches!(
                frame,
                NativeFrameAction::WriteField {
                    object: NativeFrameObject::Fixed(_),
                    ..
                }
            )
        })
    {
        return None;
    }
    Some(Shape {
        shift: shift as u32,
        bits: (end - shift * ir.layout.objects.len()) as u32,
        largest,
    })
}

fn lower_operation(
    op: &fsl_eval::simulation::NativeOperation,
    fields: &[NativeFieldLayout],
    mut action: Action,
    pending: &mut Vec<usize>,
) -> Option<Action> {
    if !op.parameters.is_empty() {
        return None;
    }
    let mut frame = 0;
    for item in &op.frame {
        let NativeFrameAction::WriteField {
            field,
            object: NativeFrameObject::Receiver(0) | NativeFrameObject::Fixed(0),
            ..
        } = item
        else {
            return None;
        };
        let slot = fields.iter().find(|f| f.index == *field)?;
        let mask = encode(slot, codes(&slot.domain)?.0)?.mask;
        if frame & mask != 0 {
            return None;
        }
        frame |= mask;
    }
    for clause in &op.postconditions {
        lower(&mut action, clause, fields, pending)?;
    }
    if action.write.mask != frame {
        return None;
    }
    Some(action)
}

#[implements("FR-1070-AC-1")]
pub(super) fn prepare<'a>(
    model: &'a PreparedNativeModel,
    system: &ModelSystem<'_>,
    root: u64,
    invariant: &str,
    ctx: &EvalContext<'_>,
) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
    let Some(shape) = shape(model, root, invariant) else {
        return Ok(None);
    };
    let ir = &model.ir;
    let invalid = || ModelKeyError::Unsupported("invalid checked scalar model");
    let binding_error = |error| -> ModelKeyExpansionError {
        match error {
            RunError::Provider(NativeKernelProviderFailure::Allocation) => allocation(usize::MAX),
            RunError::Semantic(failure) => failure.into(),
            _ => invalid().into(),
        }
    };
    let count = ir.operations.len() * ir.layout.objects.len();
    let mut actions = reserved(count)?;
    let max_nodes = ir
        .operations
        .iter()
        .flat_map(|op| &op.postconditions)
        .map(|c| c.nodes.len())
        .max()
        .unwrap_or(0);
    let mut pending = reserved(max_nodes.saturating_add(1))?;
    for (receiver, object) in ir.layout.objects.iter().enumerate() {
        let fields = &object.variants[0].fields;
        for (operation, op) in ir.operations.iter().enumerate() {
            ctx.bounds().poll()?;
            if !op
                .preconditions
                .iter()
                .all(|clause| pure_predicate(clause, NativeObservation::Pre))
            {
                return Ok(None);
            }
            let action = Action {
                copies: reserved(fields.len())?,
                ..Action::default()
            };
            let Some(mut action) = lower_operation(op, fields, action, &mut pending) else {
                return Ok(None);
            };
            let entries = model
                .clauses
                .precondition_indices(operation)
                .ok_or_else(invalid)?;
            if entries.len() != op.preconditions.len() {
                return Err(invalid().into());
            }
            action.predicates = reserved(entries.len())?;
            for (&entry, clause) in entries.iter().zip(&op.preconditions) {
                let receiver = receiver as u64;
                let locals = bind_clause_locals(clause, Some(op), &[], ir, receiver)
                    .map_err(binding_error)?;
                action.predicates.push(BoundGuard {
                    entry,
                    receiver,
                    locals,
                });
            }
            actions.push(action);
        }
    }
    // The exporter already refused result-bearing operations, probabilistic
    // effects and constraints before installing this kernel. Any disagreement
    // here is a broken binding, never a capability downgrade.
    if !system.native_scalar_matches(ir) {
        return Err(invalid().into());
    }
    system
        .native_scalar_state_key(shape.largest, ctx)?
        .ok_or_else(invalid)?;
    let mut pairs = reserved(actions.len())?;
    for (index, action) in actions.drain(..).enumerate() {
        ctx.bounds().poll()?;
        pairs.push((
            system.native_scalar_action(
                ir,
                index % ir.operations.len(),
                index / ir.operations.len(),
                ctx,
            )?,
            action,
        ));
    }
    pairs.sort_unstable_by(|a, b| a.0.key.cmp(&b.0.key));
    if pairs.windows(2).any(|p| p[0].0.key == p[1].0.key) {
        return Ok(None);
    }
    let mut labels = reserved(pairs.len())?;
    for (label, action) in pairs {
        labels.push(label);
        actions.push(action);
    }

    let mut locals = reserved(ir.layout.objects.len())?;
    for receiver in 0..ir.layout.objects.len() {
        locals.push(
            bind_clause_locals(&ir.invariants[0], None, &[], ir, receiver as u64)
                .map_err(binding_error)?,
        );
    }
    let invariant = *model
        .clauses
        .invariant_indices()
        .first()
        .ok_or_else(invalid)?;
    Ok(Some(Box::new(Plan {
        model,
        root,
        actions,
        labels,
        invariant,
        locals,
        shift: shape.shift,
        bits: shape.bits,
    })))
}

fn reserved<T>(count: usize) -> Result<Vec<T>, ModelKeyExpansionError> {
    let mut rows = Vec::new();
    rows.try_reserve_exact(count)
        .map_err(|_| allocation(count.saturating_mul(std::mem::size_of::<T>())))?;
    Ok(rows)
}

fn allocation(requested_bytes: usize) -> ModelKeyExpansionError {
    fsl_eval::simulation::ExpansionFailure::Allocation { requested_bytes }.into()
}

#[cfg(test)]
mod tests;
