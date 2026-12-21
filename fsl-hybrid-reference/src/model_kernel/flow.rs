// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact flow integration from borrowed original checked rate expressions.

use super::polynomial;
use super::resources::{Resources, Stop};
use super::source::{Cursor, Head, Instruction, Source};
use filament_exact::{Integer, Rational, RationalArithmetic};
use fsl_semantics::check::ArithmeticOp;
use ix_trace_rs::implements;
use std::collections::BTreeSet;

enum ConstantTask<'a> {
    Read(Cursor<'a>),
    Negate,
    Binary(ArithmeticOp),
}

/// A closed arithmetic constant. Range guards are deliberately not erased:
/// the old denominator rule accepts only closed numeric arithmetic forms.
fn constant<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Option<Rational>, Stop> {
    let mut pending = vec![ConstantTask::Read(root)];
    let mut values: Vec<Option<Rational>> = Vec::new();
    while let Some(task) = pending.pop() {
        resources.poll()?;
        match task {
            ConstantTask::Read(cursor) => match source.head(cursor, resources)? {
                Head::Node(Instruction::Number(value)) => values.push(Some(value)),
                Head::Node(Instruction::Negate(value)) => {
                    pending.push(ConstantTask::Negate);
                    pending.push(ConstantTask::Read(value));
                }
                Head::Node(Instruction::Arithmetic(op, left, right)) => {
                    pending.push(ConstantTask::Binary(op));
                    pending.push(ConstantTask::Read(right));
                    pending.push(ConstantTask::Read(left));
                }
                _ => values.push(None),
            },
            ConstantTask::Negate => {
                let value = match values.pop().expect("constant operand") {
                    Some(value) => Some(
                        resources
                            .numbers()
                            .rational_arithmetic(RationalArithmetic::Negate(&value))?,
                    ),
                    None => None,
                };
                values.push(value);
            }
            ConstantTask::Binary(op) => {
                let right = values.pop().expect("constant right operand");
                let left = values.pop().expect("constant left operand");
                values.push(match (left, right) {
                    (Some(left), Some(right)) => {
                        if op == ArithmeticOp::Div && right.is_zero() {
                            None
                        } else {
                            let operation = match op {
                                ArithmeticOp::Add => RationalArithmetic::Add(&left, &right),
                                ArithmeticOp::Sub => RationalArithmetic::Subtract(&left, &right),
                                ArithmeticOp::Mul => RationalArithmetic::Multiply(&left, &right),
                                ArithmeticOp::Div => RationalArithmetic::Divide(&left, &right),
                            };
                            Some(resources.numbers().rational_arithmetic(operation)?)
                        }
                    }
                    _ => None,
                });
            }
        }
    }
    Ok(values.pop().expect("constant root"))
}

fn dependencies<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    resources: &Resources<'_>,
) -> Result<Option<BTreeSet<usize>>, Stop> {
    let mut pending = vec![root];
    let mut result = BTreeSet::new();
    while let Some(cursor) = pending.pop() {
        match source.head(cursor, resources)? {
            Head::Node(Instruction::Number(_)) => {}
            Head::Node(Instruction::Variable(index)) => {
                result.insert(index);
            }
            Head::Node(Instruction::Negate(value) | Instruction::Ranged(value, ..)) => {
                pending.push(value)
            }
            Head::Node(Instruction::Arithmetic(ArithmeticOp::Div, left, right)) => {
                if !constant(source, right, resources)?.is_some_and(|value| !value.is_zero()) {
                    return Ok(None);
                }
                pending.push(left);
            }
            Head::Node(Instruction::Arithmetic(_, left, right)) => pending.extend([left, right]),
            _ => return Ok(None),
        }
    }
    Ok(Some(result))
}

enum PolyTask<'a> {
    Read(Cursor<'a>),
    Negate,
    Binary(ArithmeticOp),
    Divide(Rational),
}

/// A source value as coefficients in time over already solved variables.
pub(super) fn poly_of<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    solved: &[Option<Vec<Rational>>],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    source.scoped(|source| poly_of_inner(source, root, solved, resources))
}

fn poly_of_inner<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    solved: &[Option<Vec<Rational>>],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    let mut pending = vec![PolyTask::Read(root)];
    let mut values: Vec<Option<Vec<Rational>>> = Vec::new();
    while let Some(task) = pending.pop() {
        resources.poll()?;
        match task {
            PolyTask::Read(cursor) => match source.head(cursor, resources)? {
                Head::Node(Instruction::Number(value)) => {
                    values.push(Some(polynomial::canonical(vec![value], resources)?))
                }
                Head::Node(Instruction::Variable(index)) => values.push(
                    solved
                        .get(index)
                        .and_then(Option::as_ref)
                        .map(|polynomial| {
                            polynomial
                                .iter()
                                .map(|coefficient| resources.numbers().copy_rational(coefficient))
                                .collect::<Result<Vec<_>, _>>()
                        })
                        .transpose()?,
                ),
                Head::Node(Instruction::Negate(value)) => {
                    pending.push(PolyTask::Negate);
                    pending.push(PolyTask::Read(value));
                }
                Head::Node(Instruction::Ranged(value, ..)) => pending.push(PolyTask::Read(value)),
                Head::Node(Instruction::Arithmetic(ArithmeticOp::Div, left, right)) => {
                    let Some(divisor) = constant(source, right, resources)? else {
                        values.push(None);
                        continue;
                    };
                    if divisor.is_zero() {
                        values.push(None);
                        continue;
                    }
                    let one = resources.numbers().from_integer(&Integer::one())?;
                    let inverse = resources
                        .numbers()
                        .rational_arithmetic(RationalArithmetic::Divide(&one, &divisor))?;
                    pending.push(PolyTask::Divide(inverse));
                    pending.push(PolyTask::Read(left));
                }
                Head::Node(Instruction::Arithmetic(op, left, right)) => {
                    pending.push(PolyTask::Binary(op));
                    pending.push(PolyTask::Read(right));
                    pending.push(PolyTask::Read(left));
                }
                _ => values.push(None),
            },
            PolyTask::Negate => {
                let value = match values.pop().expect("polynomial operand") {
                    Some(value) => Some(polynomial::negate(&value, resources)?),
                    None => None,
                };
                values.push(value);
            }
            PolyTask::Divide(inverse) => {
                let value = match values.pop().expect("polynomial numerator") {
                    Some(value) => Some(polynomial::multiply(&value, &[inverse], resources)?),
                    None => None,
                };
                values.push(value);
            }
            PolyTask::Binary(op) => {
                let right = values.pop().expect("polynomial right operand");
                let left = values.pop().expect("polynomial left operand");
                let value = match (left, right) {
                    (Some(left), Some(right)) => Some(match op {
                        ArithmeticOp::Add => polynomial::add(&left, &right, resources)?,
                        ArithmeticOp::Sub => polynomial::add(
                            &left,
                            &polynomial::negate(&right, resources)?,
                            resources,
                        )?,
                        ArithmeticOp::Mul => polynomial::multiply(&left, &right, resources)?,
                        ArithmeticOp::Div => unreachable!("division retains its closed divisor"),
                    }),
                    _ => None,
                };
                values.push(value);
            }
        }
    }
    Ok(values.pop().expect("one polynomial root"))
}

pub(super) fn solution<'a>(
    source: &mut Source<'a>,
    rates: &[Cursor<'a>],
    start: &[Rational],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Vec<Rational>>>, Stop> {
    source.scoped(|source| solution_inner(source, rates, start, resources))
}

#[implements("FR-1019-AC-10")]
fn solution_inner<'a>(
    source: &mut Source<'a>,
    rates: &[Cursor<'a>],
    start: &[Rational],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Vec<Rational>>>, Stop> {
    let mut reads = Vec::with_capacity(rates.len());
    for rate in rates {
        resources.poll()?;
        let Some(dependencies) = dependencies(source, *rate, resources)? else {
            return Ok(None);
        };
        for index in &dependencies {
            resources.poll()?;
            if *index >= rates.len() {
                return Ok(None);
            }
        }
        reads.push(dependencies);
    }
    let mut solved = (0..rates.len())
        .map(|_| None)
        .collect::<Vec<Option<Vec<Rational>>>>();
    let mut placed = vec![false; rates.len()];
    for _ in 0..rates.len() {
        resources.poll()?;
        let mut next = None;
        'candidate: for index in 0..rates.len() {
            resources.poll()?;
            if placed[index] {
                continue;
            }
            for dependency in &reads[index] {
                resources.poll()?;
                if *dependency == index || !placed[*dependency] {
                    continue 'candidate;
                }
            }
            next = Some(index);
            break;
        }
        let Some(next) = next else {
            return Ok(None);
        };
        let rate = poly_of(source, rates[next], &solved, resources)?
            .expect("polynomial form with solved dependencies");
        let initial = match start.get(next) {
            Some(value) => resources.numbers().copy_rational(value)?,
            None => resources.numbers().from_integer(&Integer::zero())?,
        };
        solved[next] = Some(polynomial::integrate(&rate, &initial, resources)?);
        placed[next] = true;
    }
    Ok(Some(
        solved
            .into_iter()
            .map(|value| value.expect("all variables solved"))
            .collect(),
    ))
}

pub(super) fn guard_instants<'a>(
    source: &mut Source<'a>,
    guard: Cursor<'a>,
    solution: &[Vec<Rational>],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    source.scoped(|source| guard_instants_inner(source, guard, solution, resources))
}

#[implements("FR-1019-AC-10")]
fn guard_instants_inner<'a>(
    source: &mut Source<'a>,
    guard: Cursor<'a>,
    solution: &[Vec<Rational>],
    resources: &Resources<'_>,
) -> Result<Option<Vec<Rational>>, Stop> {
    let solved = solution
        .iter()
        .map(|polynomial| {
            polynomial
                .iter()
                .map(|coefficient| resources.numbers().copy_rational(coefficient))
                .collect::<Result<Vec<_>, _>>()
                .map(Some)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let mut pending = vec![guard];
    let mut result = Vec::new();
    while let Some(cursor) = pending.pop() {
        let Head::Node(instruction) = source.head(cursor, resources)? else {
            continue;
        };
        match instruction {
            Instruction::Compare(_, left, right) => {
                let Some(left) = poly_of(source, left, &solved, resources)? else {
                    return Ok(None);
                };
                let Some(right) = poly_of(source, right, &solved, resources)? else {
                    return Ok(None);
                };
                let difference =
                    polynomial::add(&left, &polynomial::negate(&right, resources)?, resources)?;
                let Some(roots) = polynomial::rational_roots(&difference, resources)? else {
                    return Ok(None);
                };
                for root in roots {
                    resources.poll()?;
                    if !root.numerator().is_negative() && !result.contains(&root) {
                        result.push(root);
                    }
                }
            }
            instruction => {
                pending.extend(super::structure::children(instruction).into_iter().rev())
            }
        }
    }
    for index in 1..result.len() {
        let mut at = index;
        while at > 0
            && resources.numbers().compare(
                &result[at],
                &result[at - 1],
                filament_exact::OrderingOperator::Less,
            )?
        {
            result.swap(at, at - 1);
            at -= 1;
        }
    }
    Ok(Some(result))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::{CompareOp, HybridTerm, VariableIndex};
    use ix_trace_rs::trace;

    fn q(value: i64) -> Rational {
        fixture_rational(value, 1)
    }

    #[trace("FR-1019-AC-10")]
    #[test]
    fn coast_source_solution_and_claim_boundary_retain_exact_three() {
        let graph = super::super::test_support::graph();
        let rate = HybridTerm::Constant(q(-1));
        let atom = HybridTerm::Compare(
            CompareOp::Gt,
            Box::new(HybridTerm::Variable(VariableIndex::new(0))),
            Box::new(HybridTerm::Constant(q(5))),
        );
        let mut source = Source::new(&graph);
        let rate = source.root(&rate);
        let atom = source.root(&atom);
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let solved = solution(&mut source, &[rate], &[q(8)], &resources)
            .unwrap()
            .unwrap();
        assert_eq!(solved, vec![vec![q(8), q(-1)]]);
        assert_eq!(
            guard_instants(&mut source, atom, &solved, &resources).unwrap(),
            Some(vec![q(3)])
        );
    }

    #[trace("FSpec-FR-193-AC-12")]
    #[test]
    fn closed_divisor_is_a_factor_and_self_dependent_rate_stays_nonpolynomial_flow() {
        let graph = super::super::test_support::graph();
        let rate = HybridTerm::Arithmetic(
            ArithmeticOp::Div,
            Box::new(HybridTerm::Constant(q(6))),
            Box::new(HybridTerm::Constant(q(3))),
        );
        let cycle = HybridTerm::Variable(VariableIndex::new(0));
        let mut source = Source::new(&graph);
        let cancel = Cancel::new();
        let resources = Resources::new(&cancel, None);
        let cursor = source.root(&rate);
        assert_eq!(
            solution(&mut source, &[cursor], &[q(1)], &resources).unwrap(),
            Some(vec![vec![q(1), q(2)]])
        );
        let cursor = source.root(&cycle);
        assert_eq!(
            solution(&mut source, &[cursor], &[q(1)], &resources).unwrap(),
            None
        );
    }
}
