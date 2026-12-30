// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-120 assignments and FR-851 bounds over admitted packed scalar clauses.

use super::compile::{decimal_cmp, decimal_distance, meter_table, CompiledClauses};
use super::provider::{
    allocation_failed, bind_clause_locals, broken, compile_failure, read_bits, RunError,
};
use super::CompileError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::{
    ExpansionFailure, NativeClause, NativeExpression as Expr, NativeFieldLayout, NativeFrameAction,
    NativeFrameObject, NativeKernelPreparationMeter, NativeModelIr, NativeObservation,
    NativeOperation, NativeValueDomain as Domain,
};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

mod alternatives;
pub(super) use alternatives::Solutions;

#[derive(Clone, Copy)]
pub(super) struct FieldRange {
    pub(super) first: u128,
    pub(super) end: u128,
    pub(super) stride: u128,
}

impl FieldRange {
    fn full(count: u128) -> Self {
        Self {
            first: 0,
            end: count,
            stride: 1,
        }
    }

    pub(super) fn len(self) -> u128 {
        self.end.saturating_sub(self.first).div_ceil(self.stride)
    }

    fn intersect(&mut self, other: Self) {
        self.first = self.first.max(other.first);
        self.end = self.end.min(other.end);
        self.stride = self.stride.max(other.stride);
    }
}

#[derive(Clone, Copy)]
enum Comparison {
    Equal,
    IeeeEqual,
    Less,
    LessEqual,
    Greater,
    GreaterEqual,
}

impl Comparison {
    fn flipped(self) -> Self {
        match self {
            Self::Less => Self::Greater,
            Self::LessEqual => Self::GreaterEqual,
            Self::Greater => Self::Less,
            Self::GreaterEqual => Self::LessEqual,
            equation => equation,
        }
    }
}

#[derive(Clone, Copy)]
enum TargetObject {
    Receiver,
    Argument(u32),
}

#[derive(Clone, Copy)]
struct Target {
    object: TargetObject,
    field: u32,
    comparison: Comparison,
    right: Right,
}

#[derive(Clone, Copy)]
enum Right {
    Boolean(bool),
    Node(usize),
}

fn post_field(clause: &NativeClause, mut index: usize) -> Option<(TargetObject, u32)> {
    while let Expr::IntegerIdentity(child) = clause.nodes.get(index)?.expression {
        index = child;
    }
    let Expr::Field {
        object,
        field,
        observation: NativeObservation::Post,
    } = &clause.nodes.get(index)?.expression
    else {
        return None;
    };
    let object = if let Some(index) = object {
        let Expr::Local(slot) = clause.nodes.get(*index)?.expression else {
            return None;
        };
        let parameter = clause
            .parameters
            .iter()
            .find(|parameter| parameter.slot == slot)?;
        if parameter.name.as_deref() == Some("self") {
            TargetObject::Receiver
        } else if matches!(&parameter.domain, Domain::Reference { .. }) {
            TargetObject::Argument(slot)
        } else {
            return None;
        }
    } else {
        TargetObject::Receiver
    };
    Some((object, *field))
}

/// Track whether a shared arena node can be evaluated once per application.
/// An unwrap that could stop must be left to the full clause.
fn pre_only(
    clause: &NativeClause,
    meter: &mut dyn NativeKernelPreparationMeter,
) -> Result<Vec<bool>, CompileError> {
    let mut output = Vec::<[bool; 2]>::with_capacity(clause.nodes.len());
    for node in &clause.nodes {
        meter
            .visit()
            .map_err(|_| CompileError::PreparationStopped)?;
        let known = |index: usize, pre: bool| {
            output
                .get(index)
                .is_some_and(|value| value[usize::from(pre)])
        };
        let classify = |pre| match node.expression {
            Expr::Literal(_) | Expr::Local(_) => true,
            Expr::Pre(child) => known(child, true),
            Expr::Field {
                observation,
                object,
                ..
            } => {
                let live_binding = object.is_none_or(|index| {
                    clause.nodes.get(index).is_some_and(|node| {
                        matches!(node.expression, Expr::Local(_))
                            && matches!(node.domain, Domain::Reference { .. })
                    })
                });
                (pre || observation == NativeObservation::Pre) && live_binding
            }
            Expr::Unwrap(_) => false,
            Expr::Present(child)
            | Expr::IntegerQuotient(child, ..)
            | Expr::IntegerModulo(child, ..)
            | Expr::Some(child)
            | Expr::Not(child)
            | Expr::Coerce { value: child, .. }
            | Expr::IntegerIdentity(child) => known(child, pre),
            Expr::And(left, right)
            | Expr::IntegerMultiply(left, right)
            | Expr::IntegerAdd(left, right)
            | Expr::IntegerSubtract(left, right, _)
            | Expr::Or(left, right)
            | Expr::Implies(left, right)
            | Expr::Equal(left, right)
            | Expr::IeeeEqual(left, right)
            | Expr::NotEqual(left, right)
            | Expr::Less(left, right)
            | Expr::LessEqual(left, right)
            | Expr::Greater(left, right)
            | Expr::GreaterEqual(left, right) => known(left, pre) && known(right, pre),
        };
        output.push([classify(false), classify(true)]);
    }
    Ok(output.into_iter().map(|entry| entry[0]).collect())
}

fn target(clause: &NativeClause, index: usize, pre: &[bool]) -> Option<Target> {
    let boolean = |operand, value| {
        let (object, field) = post_field(clause, operand)?;
        (matches!(object, TargetObject::Receiver)
            && matches!(&clause.nodes.get(operand)?.domain, Domain::Boolean))
        .then_some(Target {
            object,
            field,
            comparison: Comparison::Equal,
            right: Right::Boolean(value),
        })
    };
    let (left, right, comparison) = match clause.nodes.get(index)?.expression {
        Expr::Equal(left, right) => (left, right, Comparison::Equal),
        Expr::IeeeEqual(left, right) => (left, right, Comparison::IeeeEqual),
        Expr::Less(left, right) => (left, right, Comparison::Less),
        Expr::LessEqual(left, right) => (left, right, Comparison::LessEqual),
        Expr::Greater(left, right) => (left, right, Comparison::Greater),
        Expr::GreaterEqual(left, right) => (left, right, Comparison::GreaterEqual),
        Expr::Field { .. } => return boolean(index, true),
        Expr::Not(operand) => return boolean(operand, false),
        _ => return None,
    };
    let oriented = |left: usize, right: usize, comparison: Comparison| {
        let (object, field) = post_field(clause, left)?;
        let is_argument = matches!(object, TargetObject::Argument(_));
        if !*pre.get(right)? || (is_argument && !matches!(comparison, Comparison::Equal)) {
            return None;
        }
        Some(Target {
            object,
            field,
            comparison,
            right: Right::Node(right),
        })
    };
    oriented(left, right, comparison).or_else(|| oriented(right, left, comparison.flipped()))
}

fn plain(clause: &NativeClause, mut index: usize) -> bool {
    let is_plain_field = |index: usize| {
        matches!(post_field(clause, index), Some((TargetObject::Receiver, _)))
            && matches!(
                &clause.nodes[index].domain,
                Domain::Boolean | Domain::Enumeration { .. } | Domain::Integer { .. }
            )
    };
    let operand = |index: usize| match clause.nodes[index].expression {
        Expr::Literal(_) => true,
        Expr::Local(slot) => clause
            .parameters
            .iter()
            .any(|parameter| parameter.slot == slot && parameter.name.as_deref() != Some("self")),
        Expr::Pre(child) => is_plain_field(child),
        _ => is_plain_field(index),
    };
    loop {
        match clause.nodes[index].expression {
            Expr::Not(child) => index = child,
            Expr::Literal(_) => return true,
            Expr::Equal(left, right)
            | Expr::NotEqual(left, right)
            | Expr::Less(left, right)
            | Expr::LessEqual(left, right)
            | Expr::Greater(left, right)
            | Expr::GreaterEqual(left, right) => {
                return operand(left) && operand(right);
            }
            _ => return false,
        }
    }
}

pub(super) struct RelationClause {
    alternatives: Box<[alternatives::Term]>,
    entry: usize,
    nodes: Box<[(usize, usize)]>,
    pre: Box<[bool]>,
}

impl RelationClause {
    pub(super) fn compile(
        clause: &NativeClause,
        entry: usize,
        meter: &mut dyn NativeKernelPreparationMeter,
    ) -> Result<(Self, Vec<usize>), CompileError> {
        let pre = pre_only(clause, meter)?;
        let mut nodes = BTreeMap::new();
        let mut roots = Vec::new();
        let mut retain = |index: usize| {
            nodes.entry(index).or_insert_with(|| {
                roots.push(index);
                roots.len() - 1
            });
        };
        let alternatives = alternatives::prepare(clause, &pre, meter, &mut retain)?;
        let mut pending = vec![clause.root];
        let mut visited = vec![false; clause.nodes.len()];
        while let Some(index) = pending.pop() {
            meter
                .visit()
                .map_err(|_| CompileError::PreparationStopped)?;
            if std::mem::replace(
                visited.get_mut(index).ok_or(CompileError::MalformedIr)?,
                true,
            ) {
                continue;
            }
            match clause.nodes[index].expression {
                Expr::And(left, right) => pending.extend([right, left]),
                Expr::Or(left, right) | Expr::Implies(left, right) if pre[left] => {
                    retain(left);
                    pending.push(right);
                }
                Expr::Or(left, right) if pre[right] => {
                    retain(right);
                    pending.push(left);
                }
                _ => {
                    if let Some(Target {
                        right: Right::Node(value),
                        ..
                    }) = target(clause, index, &pre)
                    {
                        retain(value);
                    }
                }
            }
        }
        meter_table::<(usize, usize)>(meter, nodes.len())?;
        meter_table::<bool>(meter, pre.len())?;
        Ok((
            Self {
                alternatives,
                entry,
                nodes: nodes.into_iter().collect(),
                pre: pre.into_boxed_slice(),
            },
            roots,
        ))
    }
}

type Slot = (usize, u32);
pub(super) type FieldRanges = BTreeMap<Slot, FieldRange>;

#[implements("FR-120-AC-29", "FR-120-AC-44", "FR-851-AC-6", "FR-851-AC-7")]
pub(super) fn application_ranges(
    clauses: &CompiledClauses,
    plans: &[RelationClause],
    ir: &NativeModelIr,
    operation: &NativeOperation,
    pre: &[u8],
    arguments: &[u128],
    receiver: u64,
    ctx: &EvalContext<'_>,
    successors_only: bool,
) -> Result<(FieldRanges, Option<Solutions>), RunError> {
    let mut solutions = None;
    let mut ranges = FieldRanges::new();
    let mut assignments = BTreeSet::new();
    for (plan, clause) in plans.iter().zip(&operation.postconditions) {
        let locals = bind_clause_locals(clause, Some(operation), arguments, ir, receiver)?;
        let binding = Binding {
            ir,
            clause,
            pre,
            locals: &locals,
            receiver,
        };
        let mut ranks = Vec::new();
        ranks
            .try_reserve_exact(plan.nodes.len())
            .map_err(|_| allocation_failed())?;
        ranks.resize(plan.nodes.len(), 0);
        if !ranks.is_empty() {
            clauses
                .ranks(plan.entry, pre, &locals, receiver, &mut ranks)
                .map_err(compile_failure)?;
        }
        let value = |index| {
            let slot = plan
                .nodes
                .binary_search_by_key(&index, |(node, _)| *node)
                .map_err(|_| broken())?;
            ranks.get(plan.nodes[slot].1).copied().ok_or_else(broken)
        };
        if successors_only
            && plans.len() == 1
            && !operation.frame.is_empty()
            && !plan.alternatives.is_empty()
        {
            solutions = alternatives::solve(&plan.alternatives, operation, &binding, value, ctx)?;
        }
        let mut pending = vec![clause.root];
        let mut until_poll = 256;
        while let Some(index) = pending.pop() {
            until_poll -= 1;
            if until_poll == 0 {
                ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
                until_poll = 256;
            }
            match clause.nodes[index].expression {
                Expr::And(left, right) => {
                    pending.extend([right, left]);
                    continue;
                }
                Expr::Or(left, right) | Expr::Implies(left, right) if plan.pre[left] => {
                    let implies = matches!(clause.nodes[index].expression, Expr::Implies(..));
                    if (value(left)? != 0) == implies {
                        pending.push(right);
                    }
                    continue;
                }
                Expr::Or(left, right) if plan.pre[right] => {
                    if value(right)? == 0 {
                        pending.push(left);
                    } else if !defined_tree(&binding, plan, left, ctx)? {
                        break;
                    }
                    continue;
                }
                _ => {}
            }
            let Some(target) = target(clause, index, &plan.pre) else {
                if plain(clause, index) {
                    continue;
                }
                break;
            };
            let Some((slot, field)) = binding.target_field(&target)? else {
                break;
            };
            let is_equation =
                matches!(target.comparison, Comparison::Equal | Comparison::IeeeEqual);
            let key = (slot, target.field);
            let writable = operation.frame.iter().any(|action| match action {
                NativeFrameAction::WriteField { object, field, .. } if *field == target.field => {
                    match object {
                        NativeFrameObject::Fixed(index) => *index as usize == slot,
                        NativeFrameObject::Receiver(0) => receiver == slot as u64,
                        _ => false,
                    }
                }
                _ => false,
            });
            if !writable {
                continue;
            }
            if is_equation && !assignments.insert(key) {
                return Ok((FieldRanges::new(), None));
            }
            let count = super::odometer::cardinality(&field.domain).ok_or_else(broken)?;
            let position = match target.right {
                Right::Boolean(value) => Position::Inside(u128::from(value)),
                Right::Node(index) => {
                    position(value(index)?, &clause.nodes[index].domain, &field.domain)?
                }
            };
            let interval = interval(target.comparison, position, count);
            ranges
                .entry(key)
                .or_insert_with(|| FieldRange::full(count))
                .intersect(interval);
        }
    }
    Ok((ranges, solutions))
}

/// A right-hand true guard cannot skip a possibly undefined left operand.
/// A checked, live argument equation extends the prefix, even when the
/// already-deciding guard means its equation must not narrow a field.
#[implements("FR-851-AC-9")]
fn defined_tree(
    binding: &Binding<'_>,
    plan: &RelationClause,
    root: usize,
    ctx: &EvalContext<'_>,
) -> Result<bool, RunError> {
    let clause = binding.clause;
    let mut pending = vec![root];
    let mut visited = BTreeSet::new();
    while let Some(index) = pending.pop() {
        ctx.bounds().poll().map_err(ExpansionFailure::from_stop)?;
        if !visited.insert(index) {
            continue;
        }
        match clause.nodes[index].expression {
            Expr::And(left, right) | Expr::Or(left, right) | Expr::Implies(left, right) => {
                pending.extend([left, right]);
            }
            Expr::Not(child) => pending.push(child),
            _ if plan.pre[index] || plain(clause, index) => {}
            _ => {
                let Some(candidate) = target(clause, index, &plan.pre) else {
                    return Ok(false);
                };
                if binding.target_field(&candidate)?.is_none() {
                    return Ok(false);
                }
            }
        }
    }
    Ok(true)
}

struct Binding<'a> {
    ir: &'a NativeModelIr,
    clause: &'a NativeClause,
    pre: &'a [u8],
    locals: &'a [u128],
    receiver: u64,
}

impl Binding<'_> {
    fn target_field(
        &self,
        target: &Target,
    ) -> Result<Option<(usize, &NativeFieldLayout)>, RunError> {
        let Some(slot) = target_slot(
            self.ir,
            self.clause,
            self.pre,
            self.locals,
            self.receiver,
            target.object,
        )?
        else {
            return Ok(None);
        };
        let object = self.ir.layout.objects.get(slot).ok_or_else(broken)?;
        let variant = usize::try_from(read_bits(
            self.pre,
            object.variant_bit,
            usize::from(object.variant_width),
        )?)
        .map_err(|_| broken())?;
        let is_equation = matches!(target.comparison, Comparison::Equal | Comparison::IeeeEqual);
        Ok(object
            .variants
            .get(variant)
            .ok_or_else(broken)?
            .fields
            .iter()
            .find(|field| {
                field.index == target.field
                    && !field.optional
                    && supported(&field.domain, target.object, is_equation)
            })
            .map(|field| (slot, field)))
    }
}

fn supported(domain: &Domain, object: TargetObject, equation: bool) -> bool {
    if !equation {
        return matches!(domain, Domain::Integer { .. });
    }
    match domain {
        Domain::Optional { inner, .. } => {
            !matches!(inner.as_ref(), Domain::Binary64)
                && supported(inner, TargetObject::Argument(0), true)
        }
        Domain::Binary64 => matches!(object, TargetObject::Receiver),
        _ => true,
    }
}

fn target_slot(
    ir: &NativeModelIr,
    clause: &NativeClause,
    pre: &[u8],
    locals: &[u128],
    receiver: u64,
    object: TargetObject,
) -> Result<Option<usize>, RunError> {
    let TargetObject::Argument(slot) = object else {
        return usize::try_from(receiver).map(Some).map_err(|_| broken());
    };
    let Some(Domain::Reference { identities, .. }) = clause
        .parameters
        .iter()
        .find(|parameter| parameter.slot == slot)
        .map(|parameter| &parameter.domain)
    else {
        return Ok(None);
    };
    let rank =
        usize::try_from(*locals.get(slot as usize).ok_or_else(broken)?).map_err(|_| broken())?;
    let reference = identities.get(rank).ok_or_else(broken)?;
    let mut selected: Option<(usize, &fsl_eval::simulation::NativeObjectLayout)> = None;
    for (index, object) in ir.layout.objects.iter().enumerate() {
        if !object.contains_reference(reference) || read_bits(pre, object.presence_bit, 1)? == 0 {
            continue;
        }
        let variant =
            read_bits(pre, object.variant_bit, usize::from(object.variant_width))? as usize;
        if object.variants.get(variant).is_some_and(|variant| {
            variant.effective.as_ref() == Some(reference.reference.object_type())
        }) {
            if selected.is_none_or(|(_, current)| object.identity < current.identity) {
                selected = Some((index, object));
            }
        }
    }
    Ok(selected.map(|(index, _)| index))
}

enum Position {
    Below,
    Inside(u128),
    Above,
}

fn position(rank: u128, source: &Domain, field: &Domain) -> Result<Position, RunError> {
    if source == field {
        return Ok(Position::Inside(rank));
    }
    if let (
        Domain::Reference {
            identities: source, ..
        },
        Domain::Reference {
            identities: field, ..
        },
    ) = (source, field)
    {
        let index = usize::try_from(rank).map_err(|_| broken())?;
        let reference = source.get(index).ok_or_else(broken)?;
        return Ok(field
            .iter()
            .position(|candidate| candidate == reference)
            .map_or(Position::Above, |index| Position::Inside(index as u128)));
    }
    let (Domain::Integer { lower: source, .. }, Domain::Integer { lower: field, .. }) =
        (source, field)
    else {
        return Ok(Position::Above);
    };
    if decimal_cmp(source, field).ok_or_else(broken)?.is_lt() {
        let Some(distance) = decimal_distance(field, source) else {
            return Ok(Position::Below);
        };
        Ok(rank
            .checked_sub(u128::from(distance))
            .map_or(Position::Below, Position::Inside))
    } else {
        Ok(
            decimal_distance(source, field).map_or(Position::Above, |distance| {
                Position::Inside(rank + u128::from(distance))
            }),
        )
    }
}

fn interval(comparison: Comparison, position: Position, count: u128) -> FieldRange {
    let pair = match (comparison, position) {
        (Comparison::IeeeEqual, Position::Inside(rank)) if f64::from_bits(rank as u64).is_nan() => {
            (0, 0)
        }
        (Comparison::IeeeEqual, Position::Inside(rank)) if rank & ((1_u128 << 63) - 1) == 0 => {
            return FieldRange {
                first: 0,
                end: 1_u128 << 64,
                stride: 1_u128 << 63,
            };
        }
        (Comparison::Equal | Comparison::IeeeEqual, Position::Inside(rank)) => (rank, rank + 1),
        (Comparison::Less, Position::Inside(rank)) => (0, rank),
        (Comparison::LessEqual, Position::Inside(rank)) => (0, rank + 1),
        (Comparison::Greater, Position::Inside(rank)) => (rank + 1, count),
        (Comparison::GreaterEqual, Position::Inside(rank)) => (rank, count),
        (Comparison::Greater | Comparison::GreaterEqual, Position::Below)
        | (Comparison::Less | Comparison::LessEqual, Position::Above) => (0, count),
        _ => (0, 0),
    };
    FieldRange {
        first: pair.0,
        end: pair.1.min(count),
        stride: 1,
    }
}
