// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-side projection of checked authored induction onto the exact grid.

use super::exact::Role;
use super::grid::{Family, Grid};
use super::{
    Comparison, Encoder, Encoding, InductionBody, InductionEncodingRefusal as Refusal, IntLiteral,
    Term,
};
use filament_checked::node::{Arithmetic, CheckedLiteral, Connective, NodeKind, OrderedKind};
use filament_exact::{
    ArithmeticOperator, Integer, IntegerArithmetic, OrderingOperator, RoundingMode, Value,
};
use filament_semantic_value::declaration::EqualityOperator;
use fsl_eval::smt::exact_domain::ExactDomain;
use ix_trace_rs::implements;

#[derive(Clone, Copy, Eq, PartialEq)]
enum Kind {
    Boolean,
    Integer,
    Exact,
}

struct Expression {
    kind: Kind,
    role: Role,
}

impl Expression {
    fn term(kind: Kind, value: Term) -> Self {
        Self {
            kind,
            role: Role::total(value),
        }
    }

    fn expect(self, kind: Kind, role: &'static str) -> Encoding<Role> {
        if self.kind == kind {
            Ok(self.role)
        } else {
            Err(Refusal::Expression(role))
        }
    }
}

pub(super) struct Projection<'p, 'a, 'e> {
    pub(super) grid: Grid,
    pub(super) encoder: &'p mut Encoder<'a, 'e>,
    pub(super) nonlinear_integer: bool,
    candidates: u64,
}

impl<'p, 'a, 'e> Projection<'p, 'a, 'e> {
    pub(super) fn new(family: Family, encoder: &'p mut Encoder<'a, 'e>, candidates: u64) -> Self {
        Self {
            grid: Grid::new(family),
            encoder,
            nonlinear_integer: false,
            candidates,
        }
    }

    pub(super) fn include_domain(&mut self, domain: ExactDomain<'_>) -> Encoding<()> {
        self.encoder.visit()?;
        let ctx = self.encoder.ctx;
        if domain
            .raw_candidate_count(ctx.bounds(), ctx.builder())?
            .is_none_or(|count| count > self.candidates)
        {
            return Err(Refusal::Size);
        }
        match domain {
            ExactDomain::Rational(domain) if self.grid.family() == Family::Rational => {
                let range = domain.denominator();
                let mut denominator = range
                    .lower()
                    .checked_copy(self.encoder.ctx.bounds(), self.encoder.ctx.builder())?;
                loop {
                    self.grid.rational_denominator(&denominator, self.encoder)?;
                    if &denominator == range.upper() {
                        break;
                    }
                    denominator = self
                        .encoder
                        .arithmetic(IntegerArithmetic::Add(&denominator, &Integer::one()))?;
                }
            }
            ExactDomain::Decimal(domain)
                if self.grid.family() == Family::Decimal
                    && domain.rounding() == RoundingMode::Exact =>
            {
                self.grid.decimal_scale(domain.max_scale(), self.encoder)?;
            }
            _ => return Err(Refusal::Domain),
        }
        Ok(())
    }

    pub(super) fn scan(&mut self, body: &InductionBody<'_>, role: &'static str) -> Encoding<()> {
        match body {
            InductionBody::Source(root) => {
                self.scan_nodes(root.id(), |node| Some(root.at(node).kind()), role)
            }
            InductionBody::Package { projection, root } => self.scan_nodes(
                *root,
                |node| projection.nodes.get(node).map(|node| &node.kind),
                role,
            ),
        }
    }

    fn scan_nodes<'n, C: Copy + 'n>(
        &mut self,
        root: C,
        kind: impl Fn(C) -> Option<&'n NodeKind<C, CheckedLiteral>>,
        role: &'static str,
    ) -> Encoding<()> {
        let mut pending = vec![root];
        while let Some(id) = pending.pop() {
            self.encoder.visit()?;
            let node = kind(id).ok_or(Refusal::Expression(role))?;
            match node {
                NodeKind::Literal(CheckedLiteral(Value::Rational(value)))
                    if self.grid.family() == Family::Rational =>
                {
                    self.grid
                        .rational_denominator(value.denominator(), self.encoder)?;
                }
                NodeKind::Literal(CheckedLiteral(Value::Decimal(value)))
                    if self.grid.family() == Family::Decimal =>
                {
                    self.grid
                        .decimal_scale(value.normalized().scale(), self.encoder)?;
                }
                _ => {}
            }
            if let Some(domain) = result_domain(node) {
                self.include_domain(domain)?;
            }
            pending.extend(children(node, role)?.into_iter().rev().flatten());
        }
        Ok(())
    }

    pub(super) fn members(&mut self, domain: ExactDomain<'_>) -> Encoding<Vec<(Term, Value)>> {
        let ctx = self.encoder.ctx;
        let count = domain
            .raw_candidate_count(ctx.bounds(), ctx.builder())?
            .ok_or(Refusal::Size)?;
        self.candidates = self.candidates.checked_sub(count).ok_or(Refusal::Size)?;
        let capacity = usize::try_from(count).map_err(|_| Refusal::Size)?;
        self.encoder.grow_storage(
            filament_exact::length_amount(capacity)
                .saturating_mul(std::mem::size_of::<(Term, Value)>() as u64),
        )?;
        let mut members = Vec::new();
        members
            .try_reserve_exact(capacity)
            .map_err(|_| Refusal::Size)?;
        let mut failure = None;
        domain.visit_values(ctx.bounds(), ctx.builder(), |value| {
            match self
                .grid
                .coordinate(&value, self.encoder)
                .and_then(|coordinate| self.encoder.int(&coordinate))
            {
                Ok(term) => members.push((term, value)),
                Err(error) => {
                    failure = Some(error);
                    return Ok(false);
                }
            }
            Ok(true)
        })?;
        if let Some(error) = failure {
            return Err(error);
        }
        Ok(members)
    }

    pub(super) fn membership(&mut self, term: &Term, members: &[(Term, Value)]) -> Encoding<Term> {
        let mut choices = Vec::new();
        self.encoder.grow_storage(
            filament_exact::length_amount(members.len())
                .saturating_mul(std::mem::size_of::<Term>() as u64),
        )?;
        choices
            .try_reserve_exact(members.len())
            .map_err(|_| Refusal::Size)?;
        for (member, _) in members {
            self.encoder.admit_copies([term, member])?;
            choices.push(term.clone().equal(member.clone()));
        }
        Ok(Term::any(choices))
    }

    pub(super) fn role(
        &mut self,
        body: &InductionBody<'_>,
        locals: &[Term],
        role: &'static str,
    ) -> Encoding<Role> {
        let result = match body {
            InductionBody::Source(root) => {
                self.project(root.id(), |node| Some(root.at(node).kind()), locals, role)
            }
            InductionBody::Package { projection, root } => self.project(
                *root,
                |node| projection.nodes.get(node).map(|node| &node.kind),
                locals,
                role,
            ),
        }?;
        let result = result.expect(
            if role == "order" {
                Kind::Integer
            } else {
                Kind::Boolean
            },
            role,
        )?;
        if role == "order" {
            self.rank_shape(&result.value)?;
        }
        Ok(result)
    }

    fn rank_shape(&mut self, value: &Term) -> Encoding<()> {
        let mut work = vec![(value, true)];
        while let Some((term, outer)) = work.pop() {
            self.encoder.visit()?;
            match term {
                Term::If(guard, then, otherwise) if outer => {
                    work.extend([
                        (otherwise.as_ref(), true),
                        (then.as_ref(), true),
                        (guard.as_ref(), false),
                    ]);
                }
                Term::If(..) => return Err(Refusal::Expression("order")),
                other => work.extend(other.operands().map(|part| (part, false))),
            }
        }
        Ok(())
    }

    fn project<'n, C: Copy + 'n>(
        &mut self,
        root: C,
        kind: impl Fn(C) -> Option<&'n NodeKind<C, CheckedLiteral>>,
        locals: &[Term],
        role: &'static str,
    ) -> Encoding<Expression> {
        let fail = || Refusal::Expression(role);
        let mut pending = vec![(root, false)];
        let mut values = Vec::new();
        while let Some((id, exit)) = pending.pop() {
            let node = kind(id).ok_or_else(fail)?;
            self.encoder.visit()?;
            if exit {
                let value = self.combine(node, &mut values, role)?;
                values.push(value);
                continue;
            }
            let literal = match node {
                NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => {
                    Some(Expression::term(Kind::Boolean, Term::literal(*value)))
                }
                NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                    Some(Expression::term(Kind::Integer, self.encoder.int(value)?))
                }
                NodeKind::Literal(CheckedLiteral(
                    value @ (Value::Rational(_) | Value::Decimal(_)),
                )) => {
                    let coordinate = self.grid.coordinate(value, self.encoder)?;
                    Some(Expression::term(
                        Kind::Exact,
                        self.encoder.int(&coordinate)?,
                    ))
                }
                NodeKind::Local(slot) => {
                    let local = locals.get(*slot).ok_or_else(fail)?;
                    self.encoder.admit_copies([local])?;
                    Some(Expression::term(Kind::Exact, local.clone()))
                }
                _ => None,
            };
            if let Some(value) = literal {
                values.push(value);
            } else {
                pending.push((id, true));
                pending.extend(
                    children(node, role)?
                        .into_iter()
                        .rev()
                        .flatten()
                        .map(|kid| (kid, false)),
                );
            }
        }
        match values.pop() {
            Some(value) if values.is_empty() => Ok(value),
            _ => Err(fail()),
        }
    }

    #[implements("FR-1064-AC-14", "FSpec-FR-837-AC-1")]
    fn combine<C>(
        &mut self,
        node: &NodeKind<C, CheckedLiteral>,
        values: &mut Vec<Expression>,
        role: &'static str,
    ) -> Encoding<Expression> {
        use Kind::{Boolean, Exact, Integer};
        let fail = || Refusal::Expression(role);
        let mut pop = || values.pop().ok_or_else(fail);
        let (kind, value, defined) = match node {
            NodeKind::Not(_) => {
                let inner = pop()?.expect(Boolean, role)?;
                (Boolean, !inner.value, inner.defined)
            }
            NodeKind::Negate(_) | NodeKind::RationalNegate(..) | NodeKind::DecimalNegate(..) => {
                let kind = if matches!(node, NodeKind::Negate(_)) {
                    Integer
                } else {
                    Exact
                };
                let inner = pop()?.expect(kind, role)?;
                (kind, inner.value.negated(), inner.defined)
            }
            NodeKind::Arithmetic(operator, ..) => {
                let right = pop()?.expect(Integer, role)?;
                let left = pop()?.expect(Integer, role)?;
                let value = match operator {
                    Arithmetic::Add => left.value.plus(right.value),
                    Arithmetic::Subtract => left.value.minus(right.value),
                    Arithmetic::Multiply => left.value.times(right.value).ok_or_else(fail)?,
                };
                (Integer, value, Term::all([left.defined, right.defined]))
            }
            NodeKind::Rational { operator, .. } | NodeKind::Decimal { operator, .. } => {
                let right = pop()?.expect(Exact, role)?;
                let left = pop()?.expect(Exact, role)?;
                let (value, exact) = match operator {
                    ArithmeticOperator::Add => (left.value.plus(right.value), Term::truth(true)),
                    ArithmeticOperator::Subtract => {
                        (left.value.minus(right.value), Term::truth(true))
                    }
                    ArithmeticOperator::Multiply => {
                        self.nonlinear_integer = true;
                        let product = left.value.clone().product(right.value.clone());
                        let denominator = self.grid.denominator(self.encoder)?;
                        let value = product.clone().integer_quotient(denominator.clone());
                        let exact = product.equal(value.clone().product(denominator));
                        (value, exact)
                    }
                    ArithmeticOperator::Divide => {
                        self.nonlinear_integer = true;
                        let denominator = self.grid.denominator(self.encoder)?;
                        let numerator = denominator.product(left.value.clone());
                        let zero = Term::Int(IntLiteral::zero());
                        let nonzero = !right.value.clone().equal(zero.clone());
                        let quotient = numerator.clone().integer_quotient(right.value.clone());
                        let exact = numerator.equal(quotient.clone().product(right.value.clone()));
                        self.encoder.admit_copies([&nonzero, &exact])?;
                        let value = nonzero.clone().select(quotient, zero);
                        (value, Term::all([nonzero, exact]))
                    }
                };
                (
                    Exact,
                    value,
                    Term::all([left.defined, right.defined, exact]),
                )
            }
            NodeKind::Equality(operator, ..) => {
                let right = pop()?;
                let left = pop()?.expect(right.kind, role)?;
                let equality = left.value.equal(right.role.value);
                let value = match operator {
                    EqualityOperator::Equal => equality,
                    EqualityOperator::NotEqual => !equality,
                };
                (
                    Boolean,
                    value,
                    Term::all([left.defined, right.role.defined]),
                )
            }
            NodeKind::Order(operator, ordering, ..) => {
                let kind = match ordering {
                    OrderedKind::Integers => Integer,
                    OrderedKind::Rationals if self.grid.family() == Family::Rational => Exact,
                    OrderedKind::Decimals if self.grid.family() == Family::Decimal => Exact,
                    _ => return Err(fail()),
                };
                let right = pop()?.expect(kind, role)?;
                let left = pop()?.expect(kind, role)?;
                let comparison = match operator {
                    OrderingOperator::Less => Comparison::Less,
                    OrderingOperator::LessOrEqual => Comparison::LessOrEqual,
                    OrderingOperator::Greater => Comparison::Greater,
                    OrderingOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
                };
                (
                    Boolean,
                    left.value.compare(comparison, right.value),
                    Term::all([left.defined, right.defined]),
                )
            }
            NodeKind::Connective(connective, _, ..) => {
                let right = pop()?.expect(Boolean, role)?;
                let left = pop()?.expect(Boolean, role)?;
                self.encoder.admit_copies([&left.value])?;
                let (value, right_demand) = match connective {
                    Connective::And => (Term::all([left.value.clone(), right.value]), left.value),
                    Connective::Or => (Term::any([left.value.clone(), right.value]), !left.value),
                    Connective::Implies => (left.value.clone().implies(right.value), left.value),
                };
                (
                    Boolean,
                    value,
                    Term::all([left.defined, right_demand.implies(right.defined)]),
                )
            }
            NodeKind::If { .. } => {
                let otherwise = pop()?;
                let kind = otherwise.kind;
                let then = pop()?.expect(kind, role)?;
                let condition = pop()?.expect(Boolean, role)?;
                self.encoder.admit_copies([&condition.value])?;
                let value = condition
                    .value
                    .clone()
                    .select(then.value, otherwise.role.value);
                // The guard remains demanded even when both branches are total.
                let defined = if role == "order"
                    && matches!(then.defined, Term::Cond(true))
                    && matches!(otherwise.role.defined, Term::Cond(true))
                {
                    Term::truth(true)
                } else {
                    condition.value.select(then.defined, otherwise.role.defined)
                };
                (kind, value, Term::all([condition.defined, defined]))
            }
            _ => return Err(fail()),
        };
        let defined = match result_domain(node) {
            Some(domain) => {
                let members = self.members(domain)?;
                Term::all([defined, self.membership(&value, &members)?])
            }
            None => defined,
        };
        Ok(Expression {
            kind,
            role: Role { value, defined },
        })
    }
}

fn result_domain<C>(node: &NodeKind<C, CheckedLiteral>) -> Option<ExactDomain<'_>> {
    match node {
        NodeKind::Rational { domain, .. } | NodeKind::RationalNegate(_, domain) => {
            Some(ExactDomain::Rational(domain))
        }
        NodeKind::Decimal { target, .. } | NodeKind::DecimalNegate(_, target) => {
            Some(ExactDomain::Decimal(target))
        }
        _ => None,
    }
}

fn children<C: Copy>(
    node: &NodeKind<C, CheckedLiteral>,
    role: &'static str,
) -> Encoding<[Option<C>; 3]> {
    Ok(match node {
        NodeKind::Literal(_) | NodeKind::Local(_) => [None, None, None],
        NodeKind::Not(value)
        | NodeKind::Negate(value)
        | NodeKind::RationalNegate(value, _)
        | NodeKind::DecimalNegate(value, _) => [Some(*value), None, None],
        NodeKind::Arithmetic(_, left, right)
        | NodeKind::Equality(_, _, left, right)
        | NodeKind::Order(_, _, left, right)
        | NodeKind::Connective(_, _, left, right)
        | NodeKind::Rational { left, right, .. }
        | NodeKind::Decimal { left, right, .. } => [Some(*left), Some(*right), None],
        NodeKind::If {
            condition,
            then,
            otherwise,
        } => [Some(*condition), Some(*then), Some(*otherwise)],
        _ => return Err(Refusal::Expression(role)),
    })
}
