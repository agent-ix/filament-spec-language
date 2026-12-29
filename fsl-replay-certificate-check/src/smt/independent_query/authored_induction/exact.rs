// SPDX-License-Identifier: AGPL-3.0-or-later
//! Rebuild the exact finite induction's canonical proof queries from the wire.

use super::exact_domain::{Domain, Grid};
use super::read::ExactSelection;
use super::{integer_term, AuthoredQueries, AuthoredQueryFailure as Failure, Meter, Result};
use crate::certificate::exact_ops::Route;
use crate::certificate::smt::independent_query::script::{
    Comparison, Script, Sort, Term, MAX_SCRIPT_BYTES,
};
use filament_checked::node::{Arithmetic, CheckedLiteral, Connective, NodeKind, OrderedKind};
use filament_exact::{length_amount, ArithmeticOperator, OrderingOperator, Value};
use filament_semantic_value::{declaration::EqualityOperator, provenance::OccurrenceKey};
use fsl_package_read::reader_protocol_projection::ReaderProtocolProjection;

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Boolean,
    Integer,
    Exact,
}

struct Expression {
    value: Term,
    defined: Term,
    kind: Kind,
}

impl Expression {
    fn plain(kind: Kind, value: Term) -> Self {
        Self {
            value,
            kind,
            defined: Term::truth(true),
        }
    }

    fn require(self, kind: Kind) -> Result<Self> {
        if self.kind == kind {
            Ok(self)
        } else {
            Err(Failure::Unencodable)
        }
    }

    fn true_in(&self, meter: &mut Meter<'_>) -> Result<Term> {
        Ok(Term::all([
            meter.copy(&self.defined)?,
            meter.copy(&self.value)?,
        ]))
    }

    fn false_in(&self, meter: &mut Meter<'_>) -> Result<Term> {
        Ok(Term::all([
            meter.copy(&self.defined)?,
            !meter.copy(&self.value)?,
        ]))
    }

    fn failing(&self, meter: &mut Meter<'_>) -> Result<Term> {
        Ok(Term::any([
            !meter.copy(&self.defined)?,
            self.false_in(meter)?,
        ]))
    }
}

pub(crate) fn encode(
    package: &fsl_package_read::BarePackage<'_>,
    occurrence: &OccurrenceKey,
    route: &dyn Route,
) -> Result<AuthoredQueries> {
    let mut meter = Meter {
        route,
        remaining: super::MAX_EXPRESSION_WORK,
        held: route.storage().reserve(0)?,
    };
    let selected = ExactSelection::of(package, occurrence, &mut meter)?;
    let domain = Domain::parameter(&selected.domain)?;
    let [property, base, step, rank] = &selected.roles;
    let mut grid = Grid::new(domain);
    grid.include_domain(domain, &mut meter)?;
    for role in &selected.roles {
        read_grid(&mut grid, role, &mut meter)?;
    }

    let x = Term::constant("p0");
    let y = Term::constant("p1");
    let edge = project(&grid, step, &[&x, &y], Kind::Boolean, &mut meter)?;
    let difference = super::predecessor_offset(&edge.value, &x, &y, route)?;
    let previous = meter.copy(&x)?.minus(Term::Int(difference));

    let original_base = project(&grid, base, &[&x], Kind::Boolean, &mut meter)?;
    let property_next = project(&grid, property, &[&x], Kind::Boolean, &mut meter)?;
    let coverage_edge = project(&grid, step, &[&previous, &x], Kind::Boolean, &mut meter)?;
    let rank_next = rank_expression(&grid, rank, &[&x], &mut meter)?;
    let original = grid.membership(&x, domain, &mut meter)?;
    let previous = grid.membership(&previous, domain, &mut meter)?;
    let base_property = Term::any([
        !meter.copy(&original_base.defined)?,
        Term::all([
            original_base.true_in(&mut meter)?,
            property_next.failing(&mut meter)?,
        ]),
    ]);
    let coverage = Term::all([
        original_base.false_in(&mut meter)?,
        Term::any([
            !meter.copy(&previous)?,
            Term::all([previous, coverage_edge.failing(&mut meter)?]),
        ]),
    ]);
    let below_floor = Term::any(meter.rank_branches(rank_next.value, Term::int(0), true)?);
    let floor = Term::any([
        !meter.copy(&rank_next.defined)?,
        Term::all([rank_next.defined, below_floor]),
    ]);
    let base_predicate = Term::all([original, Term::any([base_property, coverage, floor])]);

    let earlier_property = project(&grid, property, &[&x], Kind::Boolean, &mut meter)?;
    let later_property = project(&grid, property, &[&y], Kind::Boolean, &mut meter)?;
    let earlier_rank = rank_expression(&grid, rank, &[&x], &mut meter)?;
    let later_rank = rank_expression(&grid, rank, &[&y], &mut meter)?;
    let left_domain = grid.membership(&x, domain, &mut meter)?;
    let right_domain = grid.membership(&y, domain, &mut meter)?;
    let preservation = Term::any([
        !meter.copy(&edge.defined)?,
        Term::all([
            edge.true_in(&mut meter)?,
            Term::any([
                !meter.copy(&earlier_property.defined)?,
                Term::all([
                    earlier_property.true_in(&mut meter)?,
                    later_property.failing(&mut meter)?,
                ]),
            ]),
        ]),
    ]);
    let nondecrease =
        Term::any(meter.rank_branches(earlier_rank.value, later_rank.value, false)?);
    let descent = Term::all([
        edge.true_in(&mut meter)?,
        Term::any([
            !meter.copy(&earlier_rank.defined)?,
            Term::all([
                earlier_rank.defined,
                Term::any([
                    !meter.copy(&later_rank.defined)?,
                    Term::all([later_rank.defined, nondecrease]),
                ]),
            ]),
        ]),
    ]);
    let step_predicate = Term::all([
        left_domain,
        right_domain,
        Term::any([preservation, descent]),
    ]);
    print([base_predicate, step_predicate], meter)
}

fn rank_expression(
    grid: &Grid,
    role: &ReaderProtocolProjection,
    locals: &[&Term],
    meter: &mut Meter<'_>,
) -> Result<Expression> {
    let rank = project(grid, role, locals, Kind::Integer, meter)?;
    let mut branches = vec![&rank.value];
    while let Some(branch) = branches.pop() {
        meter.visit()?;
        let mut operands = if let Term::If(guard, yes, no) = branch {
            branches.extend([no.as_ref(), yes.as_ref()]);
            vec![guard.as_ref()]
        } else {
            branch.operands().collect()
        };
        while let Some(operand) = operands.pop() {
            meter.visit()?;
            if matches!(operand, Term::If(..)) {
                return Err(Failure::Unencodable);
            }
            operands.extend(operand.operands());
        }
    }
    Ok(rank)
}

fn print(predicates: [Term; 2], mut meter: Meter<'_>) -> Result<AuthoredQueries> {
    let mut bytes = [Vec::new(), Vec::new()];
    let mut remaining = length_amount(MAX_SCRIPT_BYTES);
    for (position, (predicate, output)) in predicates.into_iter().zip(&mut bytes).enumerate() {
        meter.fund_print(&predicate)?;
        let mut script = Script::with_max_bytes(remaining);
        for symbol in ["p0", "p1"].into_iter().take(position + 1) {
            script.declare(symbol, Sort::Int);
        }
        script.assert(&predicate, meter.route)?;
        if script.closing_command_exceeded() {
            return Err(Failure::Unencodable);
        }
        *output = script.render();
        remaining -= length_amount(output.len());
    }
    Ok(AuthoredQueries {
        parts: bytes,
        _held: meter.held,
    })
}

fn read_grid(
    grid: &mut Grid,
    role: &ReaderProtocolProjection,
    meter: &mut Meter<'_>,
) -> Result<()> {
    let root = role.selected_function().ok_or(Failure::Unencodable)?.body;
    let mut pending = vec![root];
    while let Some(index) = pending.pop() {
        meter.visit()?;
        let node = role.kind(index).ok_or(Failure::Unencodable)?;
        if let NodeKind::Literal(CheckedLiteral(value)) = node {
            grid.include_literal(value, meter)?;
        }
        if let Some(domain) = result_domain(node) {
            grid.include_domain(domain, meter)?;
        }
        let children = role.children(index).ok_or(Failure::Unencodable)?;
        pending.extend(children.iter().rev().copied());
    }
    Ok(())
}

fn project(
    grid: &Grid,
    role: &ReaderProtocolProjection,
    locals: &[&Term],
    result_kind: Kind,
    meter: &mut Meter<'_>,
) -> Result<Expression> {
    let root = role.selected_function().ok_or(Failure::Unencodable)?.body;
    let mut pending = vec![(root, false)];
    let mut results = Vec::new();
    while let Some((index, done)) = pending.pop() {
        meter.visit()?;
        let node = role.kind(index).ok_or(Failure::Unencodable)?;
        if done {
            let term = combine(grid, node, &mut results, result_kind, meter)?;
            results.push(term);
            continue;
        }
        let simple = match node {
            NodeKind::Local(slot) => Some(Expression::plain(
                Kind::Exact,
                meter.copy(locals.get(*slot).ok_or(Failure::Unencodable)?)?,
            )),
            NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => Some(Expression::plain(
                Kind::Integer,
                integer_term(crate::certificate::exact_ops::copy_integer(
                    value,
                    meter.route,
                )?),
            )),
            NodeKind::Literal(CheckedLiteral(Value::Boolean(value))) => {
                Some(Expression::plain(Kind::Boolean, Term::literal(*value)))
            }
            NodeKind::Literal(CheckedLiteral(value)) => Some(Expression::plain(
                Kind::Exact,
                grid.exact_value(value, meter.route)?,
            )),
            _ => None,
        };
        if let Some(simple) = simple {
            results.push(simple);
        } else {
            let children = role.children(index).ok_or(Failure::Unencodable)?;
            if !(1..=3).contains(&children.len()) {
                return Err(Failure::Unencodable);
            }
            pending.push((index, true));
            pending.extend(children.iter().rev().map(|child| (*child, false)));
        }
    }
    match results.pop() {
        Some(value) if results.is_empty() => value.require(result_kind),
        _ => Err(Failure::Unencodable),
    }
}

fn combine<C>(
    grid: &Grid,
    node: &NodeKind<C, CheckedLiteral>,
    values: &mut Vec<Expression>,
    result_kind: Kind,
    meter: &mut Meter<'_>,
) -> Result<Expression> {
    use Kind::{Boolean, Exact, Integer};
    let mut pop = || values.pop().ok_or(Failure::Unencodable);
    let mut projected = match node {
        NodeKind::If { .. } => {
            let other = pop()?;
            let yes = pop()?.require(other.kind)?;
            let condition = pop()?.require(Boolean)?;
            let selector = meter.copy(&condition.value)?;
            let branch_defined = if result_kind == Integer
                && yes.defined.is_truth(true)
                && other.defined.is_truth(true)
            {
                Term::truth(true)
            } else {
                condition.value.select(yes.defined, other.defined)
            };
            Expression {
                kind: other.kind,
                value: selector.select(yes.value, other.value),
                defined: Term::all([condition.defined, branch_defined]),
            }
        }
        NodeKind::Not(_) => {
            let input = pop()?.require(Boolean)?;
            Expression {
                value: !input.value,
                ..input
            }
        }
        NodeKind::Negate(_) | NodeKind::RationalNegate(..) | NodeKind::DecimalNegate(..) => {
            let kind = if matches!(node, NodeKind::Negate(_)) {
                Integer
            } else {
                Exact
            };
            let input = pop()?.require(kind)?;
            Expression {
                value: input.value.negated(),
                ..input
            }
        }
        NodeKind::Connective(connective, _, ..) => {
            let right = pop()?.require(Boolean)?;
            let left = pop()?.require(Boolean)?;
            let mut demand = meter.copy(&left.value)?;
            let value = match connective {
                Connective::And => Term::all([left.value, right.value]),
                Connective::Or => {
                    demand = !demand;
                    Term::any([left.value, right.value])
                }
                Connective::Implies => left.value.implies(right.value),
            };
            Expression {
                kind: Boolean,
                value,
                defined: Term::all([left.defined, demand.implies(right.defined)]),
            }
        }
        _ => {
            let right = pop()?;
            let left = pop()?.require(right.kind)?;
            let kind = left.kind;
            let mut defined = Term::all([left.defined, right.defined]);
            let a = left.value;
            let b = right.value;
            let (kind, value) = match node {
                NodeKind::Equality(operator, ..) => {
                    let eq = a.equal(b);
                    let result = match operator {
                        EqualityOperator::Equal => eq,
                        EqualityOperator::NotEqual => !eq,
                    };
                    (Boolean, result)
                }
                NodeKind::Order(operator, ordering, ..)
                    if matches!(
                        (ordering, kind, grid),
                        (OrderedKind::Integers, Integer, _)
                            | (OrderedKind::Rationals, Exact, Grid::Rational(_))
                            | (OrderedKind::Decimals, Exact, Grid::Decimal { .. })
                    ) =>
                {
                    let cmp = match operator {
                        OrderingOperator::Less => Comparison::Less,
                        OrderingOperator::LessOrEqual => Comparison::LessOrEqual,
                        OrderingOperator::Greater => Comparison::Greater,
                        OrderingOperator::GreaterOrEqual => Comparison::GreaterOrEqual,
                    };
                    (Boolean, a.compare(cmp, b))
                }
                NodeKind::Arithmetic(operation, ..) if kind == Integer => {
                    let value = match operation {
                        Arithmetic::Add => a.plus(b),
                        Arithmetic::Subtract => a.minus(b),
                        Arithmetic::Multiply => a.times(b).ok_or(Failure::Unencodable)?,
                    };
                    (Integer, value)
                }
                NodeKind::Rational { operator, .. } | NodeKind::Decimal { operator, .. }
                    if kind == Exact =>
                {
                    let value = match operator {
                        ArithmeticOperator::Add => a.plus(b),
                        ArithmeticOperator::Subtract => a.minus(b),
                        ArithmeticOperator::Multiply => {
                            let product = a.product(b);
                            let factor =
                                std::rc::Rc::new(crate::certificate::exact_ops::copy_integer(
                                    grid.factor(),
                                    meter.route,
                                )?);
                            let quotient =
                                meter.copy(&product)?.quotient(std::rc::Rc::clone(&factor));
                            let reconstructed = Term::Product(
                                Box::new(meter.copy(&quotient)?),
                                Box::new(Term::Int(factor)),
                            );
                            defined =
                                Term::all([defined, meter.copy(&product)?.equal(reconstructed)]);
                            quotient
                        }
                        ArithmeticOperator::Divide => {
                            let factor =
                                std::rc::Rc::new(crate::certificate::exact_ops::copy_integer(
                                    grid.factor(),
                                    meter.route,
                                )?);
                            let numerator = a.product(Term::Int(factor));
                            let denominator = b;
                            let zero = Term::Int(std::rc::Rc::new(filament_exact::Integer::zero()));
                            let nonzero = !meter.copy(&denominator)?.equal(meter.copy(&zero)?);
                            let quotient =
                                meter.copy(&numerator)?.divide(meter.copy(&denominator)?);
                            let safe_quotient = meter
                                .copy(&nonzero)?
                                .select(meter.copy(&quotient)?, meter.copy(&zero)?);
                            let reconstructed = Term::Product(
                                Box::new(meter.copy(&quotient)?),
                                Box::new(meter.copy(&denominator)?),
                            );
                            defined = Term::all([
                                defined,
                                nonzero,
                                meter.copy(&numerator)?.equal(reconstructed),
                            ]);
                            safe_quotient
                        }
                    };
                    (Exact, value)
                }
                _ => return Err(Failure::Unencodable),
            };
            Expression {
                kind,
                value,
                defined,
            }
        }
    };
    if let Some(domain) = result_domain(node) {
        let in_domain = grid.membership(&projected.value, domain, meter)?;
        projected.defined = Term::all([projected.defined, in_domain]);
    }
    Ok(projected)
}

fn result_domain<C>(node: &NodeKind<C, CheckedLiteral>) -> Option<Domain<'_>> {
    match node {
        NodeKind::Rational { domain, .. } | NodeKind::RationalNegate(_, domain) => {
            Some(Domain::Rational(domain))
        }
        NodeKind::Decimal { target, .. } | NodeKind::DecimalNegate(_, target) => {
            Some(Domain::Decimal(target))
        }
        _ => None,
    }
}
