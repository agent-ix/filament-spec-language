// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower total guarded assignments to a masked test and a simultaneous write.
//! Fixed live receivers, one variant, mandatory Boolean, enum or bounded integer fields.
//! Every operation is resultless, with fixed finite scalar arguments, total preconditions and
//! one fully determined write per modified field. Checked equalities on the
//! predecessor are guards. Labels are unique, so a post-key tie is impossible.
//! No contract here can become undefined between discovery and FIFO dequeue.

mod affine;
mod borrowed;
mod emit;
pub(super) use borrowed::compile_predicates;

use super::provider::{bind_clause_locals, read_bits, PreparedNativeModel, RunError};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ModelKeyError, ModelKeyExpansionError, NativeScalarPositionExecutor,
    NativeScalarPositionOutcome,
};
use fsl_eval::simulation::{
    model::ModelSystem, NativeClause, NativeExpression as Expr, NativeFieldLayout,
    NativeFrameAction, NativeFrameObject, NativeKernelProviderFailure, NativeLiteral,
    NativeObservation, NativeOperation, NativeScalarAction, NativeScalarPlan,
    NativeValueDomain as Domain,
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
    arithmetic: Option<PreparedArithmeticEffect>,
    projection: Option<RegisterProjection>,
}

// A prepared invocation can use register instructions even when its physical
// row spans several words. Only the fields used by the checked effect enter
// the register. Guards still receive the original predecessor bytes.
struct RegisterProjection {
    lanes: Vec<FieldLane>,
}

#[derive(Clone, Copy)]
struct FieldLane {
    row_offset: usize,
    width: u8,
    register_offset: usize,
}

struct ActionSlot {
    binding: (usize, usize, usize),
    effect: Option<Action>,
}

// The arms share the action's checked binding and original label. Each arm
// selects and computes a complete simultaneous write from the parent row.
struct PreparedArithmeticEffect {
    arms: Vec<PreparedArithmeticArm>,
}

struct PreparedArithmeticArm {
    guards: Vec<PreparedArithmeticGuard>,
    writes: Vec<PreparedArithmeticWrite>,
}

struct PreparedArithmeticGuard {
    left: PreparedArithmeticExpr,
    comparison: ArithmeticComparison,
    right: PreparedArithmeticExpr,
}

#[derive(Clone, Copy)]
enum ArithmeticComparison {
    Equal,
    NotEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

#[derive(PartialEq, Eq)]
enum PreparedArithmeticExpr {
    Constant(i128),
    ParentField(PackedArithmeticField),
    Add(Box<Self>, Box<Self>),
    Subtract(Box<Self>, Box<Self>),
}

#[derive(Clone, Copy, PartialEq, Eq)]
struct PackedArithmeticField {
    mask: u64,
    shift: usize,
    lower: i128,
    upper: i128,
}

struct PreparedArithmeticWrite {
    target: PackedArithmeticField,
    value: PreparedArithmeticExpr,
}

impl PreparedArithmeticEffect {
    fn add_retained_bytes(&self, bytes: &mut usize) -> Option<()> {
        add_table_bytes(bytes, &self.arms)?;
        for arm in &self.arms {
            add_table_bytes(bytes, &arm.guards)?;
            add_table_bytes(bytes, &arm.writes)?;
            for guard in &arm.guards {
                guard.left.add_child_bytes(bytes)?;
                guard.right.add_child_bytes(bytes)?;
            }
            for write in &arm.writes {
                write.value.add_child_bytes(bytes)?;
            }
        }
        Some(())
    }
}

impl PreparedArithmeticExpr {
    fn add_child_bytes(&self, bytes: &mut usize) -> Option<()> {
        match self {
            Self::Constant(_) | Self::ParentField(_) => Some(()),
            Self::Add(left, right) | Self::Subtract(left, right) => {
                *bytes = bytes.checked_add(2 * std::mem::size_of::<Self>())?;
                left.add_child_bytes(bytes)?;
                right.add_child_bytes(bytes)
            }
        }
    }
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
    fixed_root: Option<Vec<u8>>,
    actions: Vec<ActionSlot>,
    labels: Vec<NativeScalarAction>,
    invariant: Option<usize>,
    locals: Vec<Vec<u128>>,
    complete: bool,
    shift: u32,
    bits: u32,
}

#[implements("FR-1070-AC-1")]
impl NativeScalarPlan for Plan<'_> {
    fn key_bits(&self) -> u32 {
        self.bits
    }

    fn scalar_key(&self, row: u64) -> u64 {
        let receivers = self.model.ir.layout.objects.len() as u32;
        if receivers == 1 {
            return row >> self.shift;
        }
        // Constant membership and tag bits separate equal-width field runs.
        let width = self.bits / receivers;
        let mask = (1_u64 << width) - 1;
        let mut key = 0;
        for slot in 0..receivers {
            let offset = self.shift + slot * (self.shift + width);
            key |= ((row.checked_shr(offset).unwrap_or(0)) & mask) << (slot * width);
        }
        key
    }

    fn root(&self) -> u64 {
        self.root
    }

    fn fixed_root(&self) -> Option<&[u8]> {
        self.fixed_root.as_deref()
    }

    fn action_count(&self) -> u32 {
        self.actions.len() as u32
    }

    fn visit_positions(
        &self,
        parent: u64,
        emit: &mut dyn FnMut(u32, Option<u64>) -> bool,
    ) -> Result<u32, NativeKernelProviderFailure> {
        emit::visit(self, parent, emit)
    }

    fn supports_invariant(&self) -> bool {
        self.invariant.is_some()
    }

    fn holds(&self, state: u64) -> Option<bool> {
        let invariant = self.invariant?;
        let bytes = state.to_le_bytes();
        for (receiver, locals) in self.locals.iter().enumerate() {
            if !self
                .model
                .clauses
                .evaluate(invariant, &bytes, &bytes, locals, receiver as u64)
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

    fn action_binding(&self, index: u32) -> Option<(usize, usize, usize)> {
        self.actions
            .get(index as usize)
            .map(|action| action.binding)
    }

    fn position_executor(&self) -> Option<&dyn NativeScalarPositionExecutor> {
        Some(self)
    }

    fn retained_fused_bytes(&self) -> Option<u64> {
        let mut bytes = std::mem::size_of_val(self);
        add_table_bytes(&mut bytes, &self.actions)?;
        if let Some(root) = &self.fixed_root {
            add_table_bytes(&mut bytes, root)?;
        }
        for action in self.actions.iter().filter_map(|slot| slot.effect.as_ref()) {
            if let Some(effect) = &action.arithmetic {
                effect.add_retained_bytes(&mut bytes)?;
            }
            add_table_bytes(&mut bytes, &action.copies)?;
            if let Some(projection) = &action.projection {
                add_table_bytes(&mut bytes, &projection.lanes)?;
            }
            add_table_bytes(&mut bytes, &action.predicates)?;
            for predicate in &action.predicates {
                add_table_bytes(&mut bytes, &predicate.locals)?;
            }
        }
        add_table_bytes(&mut bytes, &self.locals)?;
        for locals in &self.locals {
            add_table_bytes(&mut bytes, locals)?;
        }
        add_table_bytes(&mut bytes, &self.labels)?;
        for label in &self.labels {
            bytes = bytes.checked_add(label.transition.retained_bytes())?;
        }
        u64::try_from(bytes).ok()
    }
}

#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
impl NativeScalarPositionExecutor for Plan<'_> {
    fn supports_reselection(&self) -> bool {
        true
    }

    fn supports_position(&self, index: u32) -> bool {
        self.actions
            .get(index as usize)
            .is_some_and(|slot| slot.effect.is_some())
    }

    fn execute_position(
        &self,
        index: u32,
        parent: &[u8],
        post: &mut [u8],
    ) -> Result<NativeScalarPositionOutcome, NativeKernelProviderFailure> {
        emit::execute_position(self, index, parent, post)
    }
}

fn add_table_bytes<T>(bytes: &mut usize, table: &Vec<T>) -> Option<()> {
    *bytes = bytes.checked_add(table.capacity().checked_mul(std::mem::size_of::<T>())?)?;
    Some(())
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

fn argument_count(domain: &Domain) -> Option<usize> {
    let (lower, upper) = codes(domain)?;
    usize::try_from(upper.checked_sub(lower)?.checked_add(1)?).ok()
}

fn argument_index(clause: &NativeClause, operation: &NativeOperation, slot: u32) -> Option<usize> {
    let local = clause
        .parameters
        .iter()
        .find(|parameter| parameter.slot == slot)?;
    operation
        .parameters
        .iter()
        .position(|parameter| parameter.name == local.name && parameter.domain == local.domain)
}

#[derive(Clone, Copy)]
struct BoundArguments<'a> {
    operation: &'a NativeOperation,
    ranks: &'a [u128],
}

impl BoundArguments<'_> {
    fn value(self, clause: &NativeClause, slot: u32) -> Option<i128> {
        let index = argument_index(clause, self.operation, slot)?;
        let (lower, upper) = codes(&self.operation.parameters[index].domain)?;
        let value = lower.checked_add(i128::try_from(*self.ranks.get(index)?).ok()?)?;
        (value <= upper).then_some(value)
    }
}

fn encode(field: &NativeFieldLayout, value: i128) -> Option<Bits> {
    let (lower, upper) = codes(&field.domain)?;
    if field.optional
        || !(lower..=upper).contains(&value)
        || field.bit_width == 0
        || field.bit_offset.checked_add(usize::from(field.bit_width))? > 64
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
    arguments: Option<BoundArguments<'_>>,
) -> Option<(bool, Bits)> {
    let Expr::Equal(a, b) = clause.nodes.get(index)?.expression else {
        return None;
    };
    let mut left = operand(clause, a)?;
    let mut right = operand(clause, b)?;
    if field_operand(clause, left, fields).is_none() {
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
        (Expr::Local(slot), _) => arguments?.value(clause, *slot)?,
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
    lower_with_arguments(action, clause, fields, pending, None)
}

fn lower_with_arguments(
    action: &mut Action,
    clause: &NativeClause,
    fields: &[NativeFieldLayout],
    pending: &mut Vec<usize>,
    arguments: Option<BoundArguments<'_>>,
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
                let (true, x) = equality(clause, a, fields, arguments)? else {
                    return None;
                };
                let (true, y) = equality(clause, b, fields, arguments)? else {
                    return None;
                };
                action.guard.merge(x.union(y)?)?;
            }
            Expr::Equal(a, b) => {
                let Some((pre, bits)) = equality(clause, index, fields, arguments) else {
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
    pure_predicate_with_operation(clause, phase, None)
}

fn pure_predicate_with_operation(
    clause: &NativeClause,
    phase: NativeObservation,
    operation: Option<&NativeOperation>,
) -> bool {
    let receiver = |slot| {
        clause
            .parameters
            .iter()
            .any(|p| p.slot == slot && p.name.as_deref() == Some("self"))
    };
    clause.nodes.iter().all(|node| match node.expression {
        Expr::Local(slot) => {
            receiver(slot)
                || operation
                    .and_then(|operation| {
                        argument_index(clause, operation, slot).map(|i| &operation.parameters[i])
                    })
                    .is_some_and(|parameter| argument_count(&parameter.domain).is_some())
        }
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
        // The ordinary cursor can keep arithmetic preconditions exact until
        // this compiler proves their demanded intermediates total.
        Expr::IntegerAdd(..)
        | Expr::IntegerSubtract(..)
        | Expr::IntegerModulo(..)
        | Expr::IntegerMultiply(..)
        | Expr::IntegerQuotient(..) => phase != NativeObservation::Pre,
        Expr::Literal(NativeLiteral::Integer(_) | NativeLiteral::Boolean(_))
        | Expr::IntegerIdentity(_)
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
}

fn shape(model: &PreparedNativeModel, root: &[u8], largest: &mut [u8]) -> Option<Shape> {
    let ir = &model.ir;
    if !ir.homogeneous_scalar_receivers() {
        return None;
    }
    let object = ir.layout.objects.first()?;
    let [variant] = object.variants.as_slice() else {
        return None;
    };
    if object.presence_bit != 0 || object.variant_bit != 1 || variant.effective.is_none() {
        return None;
    }
    let shift = object
        .variant_bit
        .checked_add(usize::from(object.variant_width))?;
    let mut end = 0usize;
    for object in &ir.layout.objects {
        if object.presence_bit != end
            || object.variant_bit != end + 1
            || read_bits(root, end, 1).ok()? == 0
            || read_bits(root, object.variant_bit, usize::from(object.variant_width)).ok()? != 0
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
            if max_rank.checked_shr(field.bit_width.into())? != 0
                || read_bits(root, field.bit_offset, usize::from(field.bit_width)).ok()? > max_rank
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
            let rank = u64::try_from(longest.checked_sub(lo)?).ok()?;
            write_lane(largest, field.bit_offset, field.bit_width, rank)?;
        }
    }
    if end != ir.layout.bit_len {
        return None;
    }
    u32::try_from(ir.operations.len().checked_mul(ir.layout.objects.len())?).ok()?;
    Some(Shape {
        shift: shift as u32,
        bits: u32::try_from(end.checked_sub(shift.checked_mul(ir.layout.objects.len())?)?).ok()?,
    })
}

fn write_lane(row: &mut [u8], offset: usize, width: u8, value: u64) -> Option<()> {
    for bit in 0..usize::from(width) {
        let absolute = offset.checked_add(bit)?;
        let byte = row.get_mut(absolute / 8)?;
        let mask = 1 << (absolute % 8);
        *byte &= !mask;
        if value & (1_u64.checked_shl(bit.try_into().ok()?)?) != 0 {
            *byte |= mask;
        }
    }
    Some(())
}

fn position_projection(
    operation: &NativeOperation,
    fields: &[NativeFieldLayout],
) -> Result<Option<(Vec<NativeFieldLayout>, RegisterProjection)>, ModelKeyExpansionError> {
    let mut local_fields = reserved(fields.len())?;
    let mut lanes = reserved(fields.len())?;
    let mut offset = 0_usize;
    for field in fields {
        let read = operation.postconditions.iter().any(|clause| {
            clause.nodes.iter().any(|node| {
                matches!(node.expression, Expr::Field { field: index, .. } if index == field.index)
            })
        });
        let written = operation.frame.iter().any(|action| {
            matches!(action, NativeFrameAction::WriteField { field: index, .. } if *index == field.index)
        });
        if !read && !written {
            continue;
        }
        let Some(end) = offset
            .checked_add(usize::from(field.bit_width))
            .filter(|end| *end <= 64)
        else {
            return Ok(None);
        };
        lanes.push(FieldLane {
            row_offset: field.bit_offset,
            width: field.bit_width,
            register_offset: offset,
        });
        let mut field = field.clone();
        field.bit_offset = offset;
        local_fields.push(field);
        offset = end;
    }
    Ok(Some((local_fields, RegisterProjection { lanes })))
}

fn frame_mask(op: &NativeOperation, fields: &[NativeFieldLayout]) -> Option<u64> {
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
    Some(frame)
}

fn lower_operation(
    op: &NativeOperation,
    fields: &[NativeFieldLayout],
    mut action: Action,
    pending: &mut Vec<usize>,
    ranks: &[u128],
    frame: u64,
) -> Option<Action> {
    for clause in &op.postconditions {
        if ranks.is_empty() {
            lower(&mut action, clause, fields, pending)?;
        } else {
            lower_with_arguments(
                &mut action,
                clause,
                fields,
                pending,
                Some(BoundArguments {
                    operation: op,
                    ranks,
                }),
            )?;
        }
    }
    if action.write.mask != frame {
        return None;
    }
    Some(action)
}

const MAX_ARITHMETIC_ARMS: usize = 32;
const MAX_ARITHMETIC_DEPTH: usize = 64;
const MAX_ARITHMETIC_TERMS: usize = 256;

// Expand only bounded, checked Boolean structure. Expression atoms stay in
// source order, and every admitted atom must be total before becoming a guard.
fn arithmetic_terms(
    clause: &NativeClause,
    index: usize,
    depth: usize,
    remaining: &mut usize,
) -> Result<Option<Vec<Vec<usize>>>, ModelKeyExpansionError> {
    let Some(next) = remaining.checked_sub(1) else {
        return Ok(None);
    };
    if depth == MAX_ARITHMETIC_DEPTH {
        return Ok(None);
    }
    *remaining = next;
    let (left, right, and) = match clause.nodes[index].expression {
        Expr::And(left, right) => (left, right, true),
        Expr::Or(left, right) => (left, right, false),
        _ => {
            let mut arm = reserved(1)?;
            arm.push(index);
            let mut terms = reserved(1)?;
            terms.push(arm);
            return Ok(Some(terms));
        }
    };
    if left >= index || right >= index {
        return Ok(None);
    }
    let (Some(mut left), Some(right)) = (
        arithmetic_terms(clause, left, depth + 1, remaining)?,
        arithmetic_terms(clause, right, depth + 1, remaining)?,
    ) else {
        return Ok(None);
    };
    let combinations = if and {
        left.len() * right.len()
    } else {
        left.len() + right.len()
    };
    if combinations > MAX_ARITHMETIC_ARMS {
        return Ok(None);
    }
    if !and {
        left.try_reserve_exact(right.len())
            .map_err(|_| allocation(combinations * std::mem::size_of::<Vec<usize>>()))?;
        left.extend(right);
        return Ok(Some(left));
    }
    let mut result = reserved(combinations)?;
    for a in &left {
        for b in &right {
            let count = a.len() + b.len();
            if count > MAX_ARITHMETIC_TERMS {
                return Ok(None);
            }
            let mut arm = reserved(count)?;
            arm.extend_from_slice(a);
            arm.extend_from_slice(b);
            result.push(arm);
        }
    }
    Ok(Some(result))
}

fn packed_arithmetic_field(field: &NativeFieldLayout) -> Option<PackedArithmeticField> {
    if !matches!(field.domain, Domain::Integer { .. }) {
        return None;
    }
    let (lower, upper) = interval(&field.domain)?;
    Some(PackedArithmeticField {
        mask: encode(field, upper)?.mask,
        shift: field.bit_offset,
        lower,
        upper,
    })
}

fn arithmetic_expr(
    clause: &NativeClause,
    index: usize,
    fields: &[NativeFieldLayout],
    arguments: BoundArguments<'_>,
    force_pre: bool,
    depth: usize,
    remaining: &mut usize,
) -> Option<PreparedArithmeticExpr> {
    use PreparedArithmeticExpr as Arithmetic;
    let node = clause.nodes.get(index)?;
    if depth == MAX_ARITHMETIC_DEPTH || !matches!(node.domain, Domain::Integer { .. }) {
        return None;
    }
    *remaining = remaining.checked_sub(1)?;
    let mut child = |child, pre| {
        (child < index)
            .then(|| arithmetic_expr(clause, child, fields, arguments, pre, depth + 1, remaining))?
    };
    let expression = match node.expression {
        Expr::Literal(NativeLiteral::Integer(rank)) => {
            let (lower, upper) = interval(&node.domain)?;
            let value = lower.checked_add(rank.into())?;
            (value <= upper).then_some(Arithmetic::Constant(value))?
        }
        Expr::Local(slot) => Arithmetic::Constant(arguments.value(clause, slot)?),
        Expr::Field { .. } => {
            let (true, field) = field_operand(clause, (index, force_pre), fields)? else {
                return None;
            };
            Arithmetic::ParentField(packed_arithmetic_field(field)?)
        }
        Expr::Pre(inner) => child(inner, true)?,
        Expr::IntegerIdentity(inner) => child(inner, force_pre)?,
        Expr::Coerce { value, .. } => {
            let inner = child(value, force_pre)?;
            let (min, max) = inner.bounds(&[])?;
            let (lower, upper) = interval(&node.domain)?;
            (lower <= min && max <= upper).then_some(inner)?
        }
        Expr::IntegerAdd(left, right) | Expr::IntegerSubtract(left, right, _) => {
            let lhs = Box::new(child(left, force_pre)?);
            let rhs = Box::new(child(right, force_pre)?);
            if matches!(node.expression, Expr::IntegerAdd(..)) {
                Arithmetic::Add(lhs, rhs)
            } else {
                Arithmetic::Subtract(lhs, rhs)
            }
        }
        _ => return None,
    };
    expression.bounds(&[])?;
    Some(expression)
}

impl ArithmeticComparison {
    fn reversed(self) -> Self {
        match self {
            Self::Equal | Self::NotEqual => self,
            Self::Less => Self::Greater,
            Self::LessEqual => Self::GreaterEqual,
            Self::Greater => Self::Less,
            Self::GreaterEqual => Self::LessEqual,
        }
    }

    fn ordering_mask(self) -> u8 {
        match self {
            Self::Less => 1,
            Self::Equal => 2,
            Self::Greater => 4,
            Self::LessEqual => 3,
            Self::NotEqual => 5,
            Self::GreaterEqual => 6,
        }
    }

    fn restrict(self, value: i128, (lo, hi): (i128, i128)) -> Option<(i128, i128)> {
        let (lo, hi) = match self {
            Self::Equal => (lo.max(value), hi.min(value)),
            Self::NotEqual if value == lo => (lo.checked_add(1)?, hi),
            Self::NotEqual if value == hi => (lo, hi.checked_sub(1)?),
            Self::NotEqual => (lo, hi),
            Self::Less => (lo, hi.min(value.checked_sub(1)?)),
            Self::LessEqual => (lo, hi.min(value)),
            Self::Greater => (lo.max(value.checked_add(1)?), hi),
            Self::GreaterEqual => (lo.max(value), hi),
        };
        (lo <= hi).then_some((lo, hi))
    }
}

impl PreparedArithmeticGuard {
    fn restriction(&self) -> Option<(&PreparedArithmeticExpr, ArithmeticComparison, i128)> {
        match (&self.left, &self.right) {
            (expression, PreparedArithmeticExpr::Constant(value)) => {
                Some((expression, self.comparison, *value))
            }
            (PreparedArithmeticExpr::Constant(value), expression) => {
                Some((expression, self.comparison.reversed(), *value))
            }
            _ => None,
        }
    }

    fn excludes(&self, other: &Self) -> bool {
        let comparison = if self.left == other.left && self.right == other.right {
            Some(other.comparison)
        } else if self.left == other.right && self.right == other.left {
            Some(other.comparison.reversed())
        } else {
            None
        };
        comparison.is_some_and(|comparison| {
            self.comparison.ordering_mask() & comparison.ordering_mask() == 0
        })
    }
}

impl PreparedArithmeticExpr {
    fn bounds(&self, guards: &[PreparedArithmeticGuard]) -> Option<(i128, i128)> {
        self.bounds_using(guards.iter())
    }

    fn bounds_using<'a>(
        &self,
        mut guards: impl Iterator<Item = &'a PreparedArithmeticGuard> + Clone,
    ) -> Option<(i128, i128)> {
        let bounds = match self {
            Self::Constant(value) => (*value, *value),
            Self::ParentField(field) => (field.lower, field.upper),
            Self::Add(lhs, rhs) => {
                let (lo, hi) = lhs.bounds_using(guards.clone())?;
                let (min, max) = rhs.bounds_using(guards.clone())?;
                (lo.checked_add(min)?, hi.checked_add(max)?)
            }
            Self::Subtract(lhs, rhs) => {
                let (lo, hi) = lhs.bounds_using(guards.clone())?;
                let (min, max) = rhs.bounds_using(guards.clone())?;
                (lo.checked_sub(max)?, hi.checked_sub(min)?)
            }
        };
        guards.try_fold(bounds, |bounds, guard| {
            if let Some((expression, comparison, value)) = guard.restriction() {
                if expression == self {
                    return comparison.restrict(value, bounds);
                }
            }
            Some(bounds)
        })
    }
}

fn disjoint_arithmetic_arms(left: &PreparedArithmeticArm, right: &PreparedArithmeticArm) -> bool {
    left.guards.iter().any(|guard| {
        if right.guards.iter().any(|other| guard.excludes(other)) {
            return true;
        }
        let Some((expression, _, _)) = guard.restriction() else {
            return false;
        };
        match (
            expression.bounds(&left.guards),
            expression.bounds(&right.guards),
        ) {
            (Some((a, b)), Some((c, d))) => b < c || d < a,
            _ => false,
        }
    })
}

fn arithmetic_comparison(expression: &Expr) -> Option<(usize, ArithmeticComparison, usize)> {
    use ArithmeticComparison as Comparison;
    Some(match *expression {
        Expr::Equal(left, right) => (left, Comparison::Equal, right),
        Expr::NotEqual(left, right) => (left, Comparison::NotEqual, right),
        Expr::Less(left, right) => (left, Comparison::Less, right),
        Expr::LessEqual(left, right) => (left, Comparison::LessEqual, right),
        Expr::Greater(left, right) => (left, Comparison::Greater, right),
        Expr::GreaterEqual(left, right) => (left, Comparison::GreaterEqual, right),
        _ => return None,
    })
}

fn bounded_arithmetic_expr(
    clause: &NativeClause,
    index: usize,
    fields: &[NativeFieldLayout],
    arguments: BoundArguments<'_>,
) -> Option<PreparedArithmeticExpr> {
    let mut remaining = MAX_ARITHMETIC_TERMS;
    arithmetic_expr(clause, index, fields, arguments, false, 0, &mut remaining)
}

// The original checked preconditions still execute ahead of every arm.
// Recognized conjuncts can prove assignment ranges without being evaluated a
// second time. Unrecognized facts impose no compiler assumptions.
fn arithmetic_precondition_facts(
    fields: &[NativeFieldLayout],
    arguments: BoundArguments<'_>,
) -> Result<Vec<PreparedArithmeticGuard>, ModelKeyExpansionError> {
    let mut facts = Vec::new();
    for clause in &arguments.operation.preconditions {
        if clause.root >= clause.nodes.len() {
            continue;
        }
        let mut remaining = MAX_ARITHMETIC_TERMS;
        let Some(terms) = arithmetic_terms(clause, clause.root, 0, &mut remaining)? else {
            continue;
        };
        let [terms] = terms.as_slice() else {
            continue;
        };
        facts.try_reserve(terms.len()).map_err(|_| {
            allocation(terms.len() * std::mem::size_of::<PreparedArithmeticGuard>())
        })?;
        for &index in terms {
            let Some((left, comparison, right)) =
                arithmetic_comparison(&clause.nodes[index].expression)
            else {
                continue;
            };
            if let (Some(left), Some(right)) = (
                bounded_arithmetic_expr(clause, left, fields, arguments),
                bounded_arithmetic_expr(clause, right, fields, arguments),
            ) {
                facts.push(PreparedArithmeticGuard {
                    left,
                    comparison,
                    right,
                });
            }
        }
    }
    Ok(facts)
}

fn arithmetic_arm(
    clause: &NativeClause,
    terms: &[usize],
    fields: &[NativeFieldLayout],
    arguments: BoundArguments<'_>,
    frame: u64,
    facts: &[PreparedArithmeticGuard],
) -> Result<Option<PreparedArithmeticArm>, ModelKeyExpansionError> {
    let mut guards = reserved(terms.len())?;
    let mut writes = reserved(terms.len())?;
    let mut pending = reserved(terms.len())?;
    let mut targets = 0;
    let post = |index| {
        let (pre, field) = field_operand(clause, operand(clause, index)?, fields)?;
        if pre {
            return None;
        }
        packed_arithmetic_field(field)
    };
    let expression = |index| bounded_arithmetic_expr(clause, index, fields, arguments);
    for &index in terms {
        let atom = &clause.nodes[index].expression;
        if matches!(atom, Expr::Literal(NativeLiteral::Boolean(true))) {
            continue;
        }
        let Some((left, comparison, right)) = arithmetic_comparison(atom) else {
            return Ok(None);
        };
        if matches!(comparison, ArithmeticComparison::Equal) {
            if let Some((target, value)) = post(left)
                .map(|target| (target, right))
                .or_else(|| post(right).map(|target| (target, left)))
            {
                let Some(value) = expression(value) else {
                    pending.push((left, right));
                    continue;
                };
                if targets & target.mask != 0 {
                    return Ok(None);
                }
                targets |= target.mask;
                writes.push(PreparedArithmeticWrite { target, value });
                continue;
            }
        }
        let (Some(left), Some(right)) = (expression(left), expression(right)) else {
            if matches!(comparison, ArithmeticComparison::Equal) {
                pending.push((left, right));
                continue;
            }
            return Ok(None);
        };
        guards.push(PreparedArithmeticGuard {
            left,
            comparison,
            right,
        });
    }
    let mut arm = PreparedArithmeticArm { guards, writes };
    if pending.is_empty() {
        if targets != frame
            || !arm.writes.iter().all(|write| {
                write
                    .value
                    .bounds_using(facts.iter().chain(&arm.guards))
                    .is_some_and(|(lower, upper)| {
                        write.target.lower <= lower && upper <= write.target.upper
                    })
            })
        {
            return Ok(None);
        }
    } else if !affine::complete_arm(clause, &pending, fields, arguments, frame, &mut arm)? {
        return Ok(None);
    }
    Ok(Some(arm))
}

#[implements("FR-1070-AC-1", "FR-1097-AC-9")]
fn lower_arithmetic_operation(
    op: &NativeOperation,
    fields: &[NativeFieldLayout],
    ranks: &[u128],
    frame: u64,
    ctx: &EvalContext<'_>,
) -> Result<Option<PreparedArithmeticEffect>, ModelKeyExpansionError> {
    let [clause] = op.postconditions.as_slice() else {
        return Ok(None);
    };
    if clause.root >= clause.nodes.len() {
        return Ok(None);
    }
    let mut remaining = MAX_ARITHMETIC_TERMS;
    let Some(terms) = arithmetic_terms(clause, clause.root, 0, &mut remaining)? else {
        return Ok(None);
    };
    let arguments = BoundArguments {
        operation: op,
        ranks,
    };
    let facts = arithmetic_precondition_facts(fields, arguments)?;
    let mut arms = reserved(terms.len())?;
    for terms in terms {
        ctx.bounds().poll()?;
        let Some(mut arm) = arithmetic_arm(clause, &terms, fields, arguments, frame, &facts)?
        else {
            return Ok(None);
        };
        if !arms
            .iter()
            .all(|previous| disjoint_arithmetic_arms(previous, &arm))
            && !affine::coalesce_arm(&arms, &mut arm)?
        {
            return Ok(None);
        }
        arms.push(arm);
    }
    Ok(Some(PreparedArithmeticEffect { arms }))
}

fn lower_site(
    op: &NativeOperation,
    fields: &[NativeFieldLayout],
    pending: &mut Vec<usize>,
    ranks: &[u128],
    frame: u64,
    ctx: &EvalContext<'_>,
) -> Result<Option<Action>, ModelKeyExpansionError> {
    let action = Action {
        copies: reserved(fields.len())?,
        ..Action::default()
    };
    if let Some(action) = lower_operation(op, fields, action, pending, ranks, frame) {
        return Ok(Some(action));
    }
    Ok(
        lower_arithmetic_operation(op, fields, ranks, frame, ctx)?.map(|arithmetic| Action {
            arithmetic: Some(arithmetic),
            ..Action::default()
        }),
    )
}

#[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
pub(super) fn prepare<'a>(
    model: &'a PreparedNativeModel,
    system: &ModelSystem<'_>,
    root: u64,
    invariant: &str,
    ctx: &EvalContext<'_>,
) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
    prepare_rows(model, system, &root.to_le_bytes(), false, invariant, ctx)
}

pub(super) fn prepare_fixed<'a>(
    model: &'a PreparedNativeModel,
    system: &ModelSystem<'_>,
    root: &[u8],
    invariant: &str,
    ctx: &EvalContext<'_>,
) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
    prepare_rows(model, system, root, true, invariant, ctx)
}

fn prepare_rows<'a>(
    model: &'a PreparedNativeModel,
    system: &ModelSystem<'_>,
    root: &[u8],
    fixed: bool,
    invariant: &str,
    ctx: &EvalContext<'_>,
) -> Result<Option<Box<dyn NativeScalarPlan + 'a>>, ModelKeyExpansionError> {
    // The synthetic largest-row check proves a bound for the whole profile.
    // A smaller caller limit must be enforced at the real row that reaches it.
    if system.identity_limits() != Default::default() {
        return Ok(None);
    }
    let ir = &model.ir;
    let Some(property_index) = system.native_scalar_invariant_index(ir, invariant) else {
        return Ok(None);
    };
    let Some(property) = ir.invariants.get(property_index) else {
        return Ok(None);
    };
    let mut largest = reserved(root.len())?;
    largest.extend_from_slice(root);
    let Some(shape) = shape(model, root, &mut largest) else {
        return Ok(None);
    };
    let wide = root.len() != 8;
    let invalid = || ModelKeyError::Unsupported("invalid checked scalar model");
    let binding_error = |error| -> ModelKeyExpansionError {
        match error {
            RunError::Provider(NativeKernelProviderFailure::Allocation) => allocation(usize::MAX),
            RunError::Semantic(failure) => failure.into(),
            _ => invalid().into(),
        }
    };
    let mut widths = reserved(ir.operations.len())?;
    let mut total = 0_usize;
    for operation in &ir.operations {
        ctx.bounds().poll()?;
        let Some(width) = operation
            .parameters
            .iter()
            .try_fold(1_usize, |total, parameter| {
                total.checked_mul(argument_count(&parameter.domain)?)
            })
        else {
            return Ok(None);
        };
        let Some(next) = total.checked_add(width) else {
            return Ok(None);
        };
        total = next;
        widths.push(width);
    }
    let Some(count) = total
        .checked_mul(ir.layout.objects.len())
        .filter(|count| u32::try_from(*count).is_ok())
        .filter(|count| {
            u64::try_from(*count)
                .is_ok_and(|count| count <= system.native_candidate_meter().limit())
        })
    else {
        return Ok(None);
    };
    let mut pairs = reserved(count)?;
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
        for (operation, (op, &width)) in ir.operations.iter().zip(&widths).enumerate() {
            ctx.bounds().poll()?;
            let fixed_receiver = ir.layout.objects.len() > 1
                && op.frame.iter().any(|action| {
                    matches!(
                        action,
                        NativeFrameAction::WriteField {
                            object: NativeFrameObject::Fixed(_),
                            ..
                        }
                    )
                });
            let projected = if wide {
                position_projection(op, fields)?
            } else {
                None
            };
            let effect_fields = projected
                .as_ref()
                .map_or(fields.as_slice(), |(fields, _)| fields);
            let frame = frame_mask(op, effect_fields).filter(|_| {
                !fixed_receiver
                    && (!wide || projected.is_some())
                    && op.preconditions.iter().all(|clause| {
                        pure_predicate_with_operation(clause, NativeObservation::Pre, Some(op))
                    })
            });
            let entries = model
                .clauses
                .precondition_indices(operation)
                .ok_or_else(invalid)?;
            if entries.len() != op.preconditions.len() {
                return Err(invalid().into());
            }
            let mut ranks = reserved(op.parameters.len())?;
            ranks.resize(op.parameters.len(), 0_u128);
            for tuple in 0..width {
                ctx.bounds().poll()?;
                let mut remaining = tuple;
                for (rank, parameter) in ranks.iter_mut().zip(&op.parameters).rev() {
                    let count = argument_count(&parameter.domain).ok_or_else(invalid)?;
                    *rank = (remaining % count) as u128;
                    remaining /= count;
                }
                let mut effect = match frame {
                    Some(frame) => lower_site(op, effect_fields, &mut pending, &ranks, frame, ctx)?,
                    None => None,
                };
                if let Some(action) = &mut effect {
                    if let Some((_, projection)) = &projected {
                        let mut lanes = reserved(projection.lanes.len())?;
                        lanes.extend_from_slice(&projection.lanes);
                        action.projection = Some(RegisterProjection { lanes });
                    }
                    action.predicates = reserved(entries.len())?;
                    for (&entry, clause) in entries.iter().zip(&op.preconditions) {
                        let receiver = receiver as u64;
                        let locals = bind_clause_locals(clause, Some(op), &ranks, ir, receiver)
                            .map_err(binding_error)?;
                        action.predicates.push(BoundGuard {
                            entry,
                            receiver,
                            locals,
                        });
                    }
                }
                pairs.push((
                    system.native_scalar_bound_action(ir, operation, receiver, &ranks, ctx)?,
                    ActionSlot {
                        binding: (operation, receiver, tuple),
                        effect,
                    },
                ));
            }
        }
    }
    // The exporter already refused result-bearing operations, probabilistic
    // effects and constraints before installing this kernel. Any disagreement
    // here is a broken binding, never a capability downgrade.
    if !system.native_scalar_matches(ir) {
        return Err(invalid().into());
    }
    system
        .native_fixed_state_key(&largest, ctx)?
        .ok_or_else(invalid)?;
    pairs.sort_unstable_by(|a, b| a.0.key.cmp(&b.0.key));
    if pairs.windows(2).any(|p| p[0].0.key == p[1].0.key) {
        return Ok(None);
    }
    let mut labels = reserved(pairs.len())?;
    let mut actions = reserved(pairs.len())?;
    for (label, action) in pairs {
        labels.push(label);
        actions.push(action);
    }

    let variant = &ir.layout.objects[0].variants[0];
    let legacy_property = pure_predicate(property, NativeObservation::Current)
        && (variant.declaration == property.locus.declaration
            || variant.conforms_to.contains(&property.locus.declaration));
    let mut locals = Vec::new();
    let invariant = if legacy_property && !wide {
        locals = reserved(ir.layout.objects.len())?;
        for receiver in 0..ir.layout.objects.len() {
            locals.push(
                bind_clause_locals(property, None, &[], ir, receiver as u64)
                    .map_err(binding_error)?,
            );
        }
        Some(
            *model
                .clauses
                .invariant_indices()
                .get(property_index)
                .ok_or_else(invalid)?,
        )
    } else {
        None
    };
    let complete = !wide && actions.iter().all(|slot| slot.effect.is_some());
    let fixed_root = if fixed {
        let mut bytes = reserved(root.len())?;
        bytes.extend_from_slice(root);
        Some(bytes)
    } else {
        None
    };
    Ok(Some(Box::new(Plan {
        model,
        root: root.try_into().map(u64::from_le_bytes).unwrap_or_default(),
        fixed_root,
        actions,
        labels,
        invariant,
        locals,
        complete,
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
