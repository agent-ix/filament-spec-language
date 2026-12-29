// SPDX-License-Identifier: AGPL-3.0-or-later
//! Lower total guarded assignments to a masked test and a simultaneous write.
//! One live object, one variant, required bounded integers and a fixed frame.
//! Every operation is parameterless and resultless, with no precondition and
//! one fully determined write per modified field. Checked equalities on the
//! predecessor are guards. Labels are unique, so a post-key tie is impossible.
//! No contract here can become undefined between discovery and FIFO dequeue.

use super::provider::{bind_clause_locals, PreparedNativeModel};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use fsl_eval::simulation::{
    model::ModelSystem, NativeClause, NativeExpression as Expr, NativeFieldLayout,
    NativeFrameAction, NativeFrameObject, NativeLiteral, NativeObservation, NativeScalarAction,
    NativeScalarPlan, NativeValueDomain as Domain,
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
    write: Bits,
}

struct Plan<'a> {
    model: &'a PreparedNativeModel,
    root: u64,
    actions: Vec<Action>,
    labels: Vec<NativeScalarAction>,
    invariant: usize,
    locals: Vec<u128>,
    shift: u32,
    bits: u32,
}

#[implements("FR-1070-AC-1")]
impl NativeScalarPlan for Plan<'_> {
    fn key_bits(&self) -> u32 {
        self.bits
    }

    fn dense_key(&self, row: u64) -> u32 {
        (row >> self.shift) as u32
    }

    fn root(&self) -> u64 {
        self.root
    }

    fn action_count(&self) -> u32 {
        self.actions.len() as u32
    }

    fn expand(&self, parent: u64, emit: &mut dyn FnMut(u32, u64) -> bool) -> u32 {
        for (index, action) in self.actions.iter().enumerate() {
            if parent & action.guard.mask != action.guard.value {
                continue;
            }
            let successor = (parent & !action.write.mask) | action.write.value;
            if !emit(index as u32, successor) {
                return index as u32 + 1;
            }
        }
        self.action_count()
    }

    fn holds(&self, state: u64) -> Option<bool> {
        let bytes = state.to_le_bytes();
        self.model
            .clauses
            .evaluate(self.invariant, &bytes, &bytes, &self.locals, 0)
            .ok()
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

fn encode(field: &NativeFieldLayout, value: i128) -> Option<Bits> {
    let (lower, upper) = interval(&field.domain)?;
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
    let Expr::Field {
        object,
        field,
        observation,
    } = clause.nodes[left.0].expression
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
    let pre = left.1 || observation == NativeObservation::Pre;
    if !pre && observation != NativeObservation::Post {
        return None;
    }
    let literal = &clause.nodes[right.0];
    let value = match literal.expression {
        Expr::Literal(NativeLiteral::Integer(rank)) => {
            interval(&literal.domain)?.0.checked_add(rank.into())?
        }
        Expr::Literal(NativeLiteral::Boolean(value)) => i128::from(value),
        _ => return None,
    };
    let field = fields.iter().find(|f| f.index == field)?;
    Some((pre, encode(field, value)?))
}

fn lower(action: &mut Action, clause: &NativeClause, fields: &[NativeFieldLayout]) -> Option<()> {
    let mut pending = vec![clause.root];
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
            Expr::Equal(..) => {
                let (pre, bits) = equality(clause, index, fields)?;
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

// Only total reads of the current receiver and total Boolean/integer
// comparisons. In particular an option unwrap, narrowing, history read or
// additional local must never be treated as a false predicate.
fn pure_predicate(clause: &NativeClause) -> bool {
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
            observation: NativeObservation::Current,
            ..
        } => object.is_none_or(|index| {
            matches!(clause.nodes.get(index).map(|n| &n.expression),
                Some(Expr::Local(slot)) if receiver(*slot))
        }),
        Expr::Coerce { value, .. } => {
            let source = clause.nodes.get(value).and_then(|n| interval(&n.domain));
            matches!((source, interval(&node.domain)),
                (Some((lo,hi)),Some((a,b))) if a <= lo && hi <= b)
        }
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
    largest: u64,
    actions: Vec<Action>,
}

fn shape(model: &PreparedNativeModel, root: u64, invariant: &str) -> Option<Shape> {
    let ir = &model.ir;
    let [object] = ir.layout.objects.as_slice() else {
        return None;
    };
    let [variant] = object.variants.as_slice() else {
        return None;
    };
    let [property] = ir.invariants.as_slice() else {
        return None;
    };
    if property.name != invariant
        || !pure_predicate(property)
        || object.presence_bit != 0
        || object.variant_bit != 1
        || variant.effective.is_none()
    {
        return None;
    }
    let shift = object
        .variant_bit
        .checked_add(usize::from(object.variant_width))?;
    let mut end = shift;
    if ir.layout.bit_len > 64
        || root & (1u64.checked_shl(object.presence_bit.try_into().ok()?)?) == 0
        || (variant.declaration != property.locus.declaration
            && !variant.conforms_to.contains(&property.locus.declaration))
    {
        return None;
    }
    let mut largest = root;
    for field in &variant.fields {
        if field.optional || field.bit_offset != end {
            return None;
        }
        end = end.checked_add(usize::from(field.bit_width))?;
        let (lo, hi) = interval(&field.domain)?;
        let max_rank = u64::try_from(hi.checked_sub(lo)?).ok()?;
        if end > 64
            || max_rank.checked_shr(field.bit_width.into())? != 0
            || ((root >> field.bit_offset) & ((1u64 << field.bit_width) - 1)) > max_rank
        {
            return None;
        }
        let longest = if matches!(field.domain, Domain::Boolean)
            || lo.to_string().len() > hi.to_string().len()
        {
            lo
        } else {
            hi
        };
        let bits = encode(field, longest)?;
        largest = (largest & !bits.mask) | bits.value;
    }
    if end != ir.layout.bit_len || end.checked_sub(shift)? > 32 {
        return None;
    }
    u32::try_from(ir.operations.len()).ok()?;
    let mut actions = Vec::new();
    for op in &ir.operations {
        if !op.parameters.is_empty() || !op.preconditions.is_empty() {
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
            let slot = variant.fields.iter().find(|f| f.index == *field)?;
            let mask = encode(slot, interval(&slot.domain)?.0)?.mask;
            if frame & mask != 0 {
                return None;
            }
            frame |= mask;
        }
        let mut action = Action::default();
        for clause in &op.postconditions {
            lower(&mut action, clause, &variant.fields)?;
        }
        if action.write.mask != frame {
            return None;
        }
        actions.push(action);
    }
    Some(Shape {
        shift: shift as u32,
        bits: (end - shift) as u32,
        largest,
        actions,
    })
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
    if !system.native_scalar_matches(ir) {
        return Err(invalid().into());
    }
    system
        .native_scalar_state_key(shape.largest, ctx)?
        .ok_or_else(invalid)?;
    let mut pairs = Vec::new();
    pairs
        .try_reserve_exact(shape.actions.len())
        .map_err(|_| allocation())?;
    for (index, action) in shape.actions.into_iter().enumerate() {
        ctx.bounds().poll()?;
        pairs.push((system.native_scalar_action(ir, index, ctx)?, action));
    }
    pairs.sort_unstable_by(|a, b| a.0.key.cmp(&b.0.key));
    if pairs.windows(2).any(|p| p[0].0.key == p[1].0.key) {
        return Ok(None);
    }
    let (labels, actions) = pairs.into_iter().unzip();
    let locals = bind_clause_locals(&ir.invariants[0], None, &[], ir, 0).map_err(|_| invalid())?;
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

fn allocation() -> ModelKeyExpansionError {
    fsl_eval::simulation::ExpansionFailure::Allocation {
        requested_bytes: usize::MAX,
    }
    .into()
}
