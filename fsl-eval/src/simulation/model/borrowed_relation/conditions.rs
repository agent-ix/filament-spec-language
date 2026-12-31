// SPDX-License-Identifier: AGPL-3.0-or-later
//! Total checked expressions over the predecessor and candidate field values.
//! Only unconditional post-field equalities define deterministic writes.

mod current;
mod preparation;
pub(super) use current::CurrentPredicates;

use super::super::native_ir::{
    NativeClause, NativeExpression as Expr, NativeLiteral, NativeObservation, NativeParameter,
    NativeValueDomain,
};
use super::super::{walk::stop, ExpansionFailure, BROKEN};
use super::bind::Load;
use super::bind::{Fields, Plan};
use filament_exact::{FieldValue, Integer, Value};
use fsl_eval_kernel::row_view::RowRef;

#[derive(Clone, Copy)]
pub(super) enum Phase<'a> {
    Guard(usize, &'a [Fields<'a>]),
    Relation,
    Residual(&'a [Load], Option<&'a NativeValueDomain>),
    Invariant(usize, &'a [Fields<'a>]),
}

/// Proven range of an optimized register. Type and representation remain
/// with the checked domain and C1. Only ordered enumeration uses these bounds.
#[derive(Clone, Copy)]
pub(super) struct RegisterRange {
    pub(super) lower: i128,
    upper: i128,
}

impl RegisterRange {
    pub(super) fn bind(domain: &NativeValueDomain) -> Option<Self> {
        let (lower, upper) = match domain {
            NativeValueDomain::Boolean => (0, 1),
            NativeValueDomain::Enumeration { variants, .. } => {
                (0, i128::try_from(variants.len().checked_sub(1)?).ok()?)
            }
            NativeValueDomain::Integer {
                lower_value,
                upper_value,
                ..
            } => (lower_value.to_i128()?, upper_value.to_i128()?),
            _ => return None,
        };
        u64::try_from(upper.checked_sub(lower)?).ok()?;
        Some(Self { lower, upper })
    }

    pub(super) fn count(self) -> Option<usize> {
        usize::try_from(self.upper - self.lower + 1).ok()
    }

    pub(super) fn at(self, rank: u128) -> Option<i128> {
        let value = self.lower.checked_add(i128::try_from(rank).ok()?)?;
        self.contains(value).then_some(value)
    }

    pub(super) fn contains(self, value: i128) -> bool {
        (self.lower..=self.upper).contains(&value)
    }

    pub(super) fn field_value(
        self,
        value: i128,
        domain: &NativeValueDomain,
    ) -> Result<FieldValue, ExpansionFailure> {
        if !self.contains(value) {
            return Err(stop(BROKEN));
        }
        Ok(FieldValue::Present(match domain {
            NativeValueDomain::Enumeration { variants, .. } => {
                let rank = u32::try_from(value).map_err(|_| stop(BROKEN))?;
                let variant = variants.get(rank as usize).ok_or_else(|| stop(BROKEN))?;
                Value::Enum(filament_exact::EnumMember::construct(variant.clone(), rank))
            }
            NativeValueDomain::Boolean => Value::Boolean(value != 0),
            NativeValueDomain::Integer { .. } => Value::Integer(Integer::from(value)),
            _ => return Err(stop(BROKEN)),
        }))
    }
}

/// The last declared parameter varies fastest. A binding can be recovered
/// from its ordinal without allocating a parameter product.
#[derive(Clone, Copy)]
pub(super) struct Argument {
    pub(super) domain: RegisterRange,
    count: usize,
    stride: usize,
}

impl Argument {
    pub(super) fn bind(parameters: &[NativeParameter], index: usize) -> Option<Self> {
        let domain = RegisterRange::bind(&parameters.get(index)?.domain)?;
        let stride = parameters[index + 1..]
            .iter()
            .try_fold(1usize, |stride, p| {
                stride.checked_mul(RegisterRange::bind(&p.domain)?.count()?)
            })?;
        Some(Self {
            domain,
            count: domain.count()?,
            stride,
        })
    }

    pub(super) fn rank(self, binding: usize) -> u128 {
        ((binding / self.stride) % self.count) as u128
    }

    pub(super) fn value(self, binding: usize) -> Result<i128, ExpansionFailure> {
        self.domain
            .at(self.rank(binding))
            .ok_or_else(|| stop(BROKEN))
    }
}

#[derive(Clone, Copy)]
enum Op {
    Literal(i128),
    Field(Load),
    Candidate(usize),
    Argument(Argument),
    Not,
    Modulo(i128),
    Quotient(i128),
    Multiply,
    Add,
    Subtract,
    Eq,
    Ne,
    Lt,
    Le,
    Gt,
    Ge,
    And,
    Or,
    Implies,
}

fn receiver(clause: &NativeClause, object: Option<usize>) -> Option<()> {
    if let Some(object) = object {
        let Expr::Local(slot) = clause.nodes.get(object)?.expression else {
            return None;
        };
        clause
            .parameters
            .iter()
            .find(|p| p.slot == slot && p.name.as_deref() == Some("self"))?;
    }
    Some(())
}

fn widening(clause: &NativeClause, child: usize, index: usize) -> Option<()> {
    let source = &clause.nodes.get(child)?.domain;
    if !matches!(source, NativeValueDomain::Integer { .. }) {
        return None;
    }
    let RegisterRange { lower, upper } = RegisterRange::bind(source)?;
    let target = RegisterRange::bind(&clause.nodes.get(index)?.domain)?;
    (target.contains(lower) && target.contains(upper)).then_some(())
}

fn target(clause: &NativeClause, mut index: usize) -> Option<u32> {
    for _ in 0..clause.nodes.len() {
        match clause.nodes.get(index)?.expression {
            Expr::IntegerIdentity(child) | Expr::Coerce { value: child, .. } => {
                widening(clause, child, index)?;
                index = child;
            }
            Expr::Field {
                object,
                field,
                observation: NativeObservation::Post,
            } => {
                receiver(clause, object)?;
                return Some(field);
            }
            _ => return None,
        }
    }
    None
}

/// Stack code is bound once. The only arithmetic admitted by the checked
/// export has a finite image and a constant nonzero divisor. Both sides of
/// a Boolean expression are total; no branch can hide an undefined read.
pub(super) struct Expression(Vec<Op>);

enum Pending {
    Node(usize, bool),
    Emit(Op),
}

impl Expression {
    fn bind(
        clause: &NativeClause,
        root: usize,
        phase: Phase<'_>,
        parameters: &[NativeParameter],
        field: &impl Fn(u32) -> Option<Load>,
    ) -> Option<Self> {
        let mut pending = vec![Pending::Node(root, false)];
        let mut code = Vec::new();
        let mut remaining = clause.nodes.len();
        while let Some(item) = pending.pop() {
            let (index, before) = match item {
                Pending::Node(index, before) => (index, before),
                Pending::Emit(op) => {
                    code.push(op);
                    continue;
                }
            };
            remaining = remaining.checked_sub(1)?;
            let node = clause.nodes.get(index)?;
            if let Phase::Guard(reference, _) | Phase::Invariant(reference, _) = phase {
                match node.expression {
                    Expr::Local(_) if receiver(clause, Some(index)).is_some() => {
                        code.push(Op::Literal(reference as i128));
                        continue;
                    }
                    Expr::Literal(NativeLiteral::ObjectIdentity(rank)) => {
                        code.push(Op::Literal(i128::from(rank)));
                        continue;
                    }
                    _ => {}
                }
            }
            let domain = RegisterRange::bind(&node.domain)?;
            let pair = match node.expression {
                Expr::Local(slot) => {
                    let local = clause.parameters.iter().find(|p| p.slot == slot)?;
                    let name = local.name.as_deref()?;
                    if name == "result" {
                        let Phase::Residual(frame, Some(result)) = phase else {
                            return None;
                        };
                        if result != &local.domain || before {
                            return None;
                        }
                        // The result follows all simultaneous frame values.
                        code.push(Op::Candidate(frame.len()));
                        continue;
                    }
                    let index = parameters.iter().position(|p| {
                        p.name.as_deref() == Some(name) && p.domain == local.domain
                    })?;
                    code.push(Op::Argument(Argument::bind(parameters, index)?));
                    continue;
                }
                Expr::Literal(NativeLiteral::EnumMember(rank)) => {
                    code.push(Op::Literal(domain.at(u128::from(rank))?));
                    continue;
                }
                Expr::Literal(NativeLiteral::Integer(rank)) => {
                    code.push(Op::Literal(domain.at(u128::from(rank))?));
                    continue;
                }
                Expr::Literal(NativeLiteral::Boolean(value)) => {
                    code.push(Op::Literal(i128::from(value)));
                    continue;
                }
                Expr::Field {
                    object,
                    field: slot,
                    observation,
                } => {
                    let read = match (phase, object) {
                        (Phase::Guard(_, receivers) | Phase::Invariant(_, receivers), Some(id))
                            if matches!(
                                clause.nodes.get(id)?.expression,
                                Expr::Literal(NativeLiteral::ObjectIdentity(_))
                            ) =>
                        {
                            let Expr::Literal(NativeLiteral::ObjectIdentity(rank)) =
                                clause.nodes.get(id)?.expression
                            else {
                                return None;
                            };
                            receivers
                                .iter()
                                .find(|r| r.reference == rank as usize)?
                                .field(slot)?
                        }
                        _ => {
                            receiver(clause, object)?;
                            field(slot)?
                        }
                    };
                    match (phase, observation) {
                        (Phase::Invariant(..), NativeObservation::Current)
                        | (
                            Phase::Guard(..) | Phase::Relation | Phase::Residual(..),
                            NativeObservation::Pre,
                        ) => {}
                        (Phase::Relation | Phase::Residual(..), NativeObservation::Post)
                            if before => {}
                        (Phase::Residual(frame, _), NativeObservation::Post) => {
                            let id = field(slot)?;
                            if let Some(pos) = frame.iter().position(|f| *f == id) {
                                code.push(Op::Candidate(pos));
                                continue;
                            }
                            // An unmodified field retains its predecessor value.
                        }
                        _ => return None,
                    }
                    code.push(Op::Field(read));
                    continue;
                }
                Expr::Pre(child) if matches!(phase, Phase::Relation | Phase::Residual(..)) => {
                    pending.push(Pending::Node(child, true));
                    continue;
                }
                Expr::IntegerIdentity(child) | Expr::Coerce { value: child, .. } => {
                    widening(clause, child, index)?;
                    pending.push(Pending::Node(child, before));
                    continue;
                }
                Expr::Not(child) => {
                    pending.extend([Pending::Emit(Op::Not), Pending::Node(child, before)]);
                    continue;
                }
                Expr::IntegerMultiply(a, b) => (a, b, Op::Multiply),
                Expr::IntegerQuotient(child, divisor, _) if divisor != 0 => {
                    pending.extend([
                        Pending::Emit(Op::Quotient(i128::from(divisor))),
                        Pending::Node(child, before),
                    ]);
                    continue;
                }
                Expr::IntegerModulo(child, modulus, _) if modulus != 0 => {
                    pending.extend([
                        Pending::Emit(Op::Modulo(i128::from(modulus))),
                        Pending::Node(child, before),
                    ]);
                    continue;
                }
                Expr::IntegerAdd(a, b) => (a, b, Op::Add),
                Expr::IntegerSubtract(a, b, _) => (a, b, Op::Subtract),
                Expr::Equal(a, b) => (a, b, Op::Eq),
                Expr::NotEqual(a, b) => (a, b, Op::Ne),
                Expr::Less(a, b) => (a, b, Op::Lt),
                Expr::LessEqual(a, b) => (a, b, Op::Le),
                Expr::Greater(a, b) => (a, b, Op::Gt),
                Expr::GreaterEqual(a, b) => (a, b, Op::Ge),
                Expr::And(a, b) => (a, b, Op::And),
                Expr::Or(a, b) => (a, b, Op::Or),
                Expr::Implies(a, b) => (a, b, Op::Implies),
                _ => return None,
            };
            pending.extend([
                Pending::Emit(pair.2),
                Pending::Node(pair.1, before),
                Pending::Node(pair.0, before),
            ]);
        }
        Some(Self(code))
    }

    pub(super) fn evaluate(
        &self,
        layout: &Plan,
        parent: RowRef<'_>,
        stack: &mut Vec<i128>,
        candidate: &[i128],
        binding: usize,
    ) -> Result<i128, ExpansionFailure> {
        stack.clear();
        stack.try_reserve(self.0.len()).map_err(|_| {
            ExpansionFailure::allocation(self.0.len().saturating_mul(std::mem::size_of::<i128>()))
        })?;
        let invalid = || stop(BROKEN);
        for &op in &self.0 {
            let mut pop = || stack.pop().ok_or_else(invalid);
            let value = match op {
                Op::Literal(value) => value,
                Op::Argument(argument) => argument.value(binding)?,
                Op::Candidate(pos) => *candidate.get(pos).ok_or_else(invalid)?,
                Op::Field(id) => layout.scalar(parent, id)?,
                Op::Not => i128::from(pop()? == 0),
                Op::Quotient(d) => pop()?.checked_div(d).ok_or_else(invalid)?,
                Op::Modulo(m) => pop()?.rem_euclid(m),
                _ => {
                    let b = pop()?;
                    let a = pop()?;
                    match op {
                        Op::Multiply => a.checked_mul(b).ok_or_else(invalid)?,
                        Op::Add => a.checked_add(b).ok_or_else(invalid)?,
                        Op::Subtract => a.checked_sub(b).ok_or_else(invalid)?,
                        Op::Eq => i128::from(a == b),
                        Op::Ne => i128::from(a != b),
                        Op::Lt => i128::from(a < b),
                        Op::Le => i128::from(a <= b),
                        Op::Gt => i128::from(a > b),
                        Op::Ge => i128::from(a >= b),
                        Op::And => i128::from(a != 0 && b != 0),
                        Op::Or => i128::from(a != 0 || b != 0),
                        Op::Implies => i128::from(a == 0 || b != 0),
                        _ => return Err(invalid()),
                    }
                }
            };
            stack.push(value);
        }
        match stack.as_slice() {
            [value] => Ok(*value),
            _ => Err(invalid()),
        }
    }
}

#[derive(Default)]
pub(super) struct Conditions(Vec<Expression>);

impl Conditions {
    pub(super) fn holds(
        &self,
        layout: &Plan,
        row: RowRef<'_>,
        stack: &mut Vec<i128>,
        candidate: &[i128],
        binding: usize,
    ) -> Result<bool, ExpansionFailure> {
        for test in &self.0 {
            if test.evaluate(layout, row, stack, candidate, binding)? == 0 {
                return Ok(false);
            }
        }
        Ok(true)
    }

    pub(super) fn bind(
        &mut self,
        clause: &NativeClause,
        phase: Phase<'_>,
        parameters: &[NativeParameter],
        field: impl Fn(u32) -> Option<Load>,
        mut assign: impl FnMut(u32, Expression) -> Option<()>,
    ) -> Option<()> {
        let mut pending = vec![clause.root];
        let mut remaining = clause.nodes.len();
        while let Some(root) = pending.pop() {
            remaining = remaining.checked_sub(1)?;
            match clause.nodes.get(root)?.expression {
                Expr::And(left, right) => {
                    pending.extend([right, left]);
                    continue;
                }
                Expr::Equal(left, right) if matches!(phase, Phase::Relation) => {
                    if let Some(slot) = target(clause, left) {
                        assign(
                            slot,
                            Expression::bind(clause, right, phase, parameters, &field)?,
                        )?;
                        continue;
                    }
                    if let Some(slot) = target(clause, right) {
                        assign(
                            slot,
                            Expression::bind(clause, left, phase, parameters, &field)?,
                        )?;
                        continue;
                    }
                }
                _ => {}
            }
            self.0
                .push(Expression::bind(clause, root, phase, parameters, &field)?);
        }
        Some(())
    }
}
