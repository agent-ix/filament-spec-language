// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct definedness continuations over original checked source cursors.

use filament_exact::{Rational, ValueType};
use fsl_replay::{HybridTri, TermLocus, UndefinedCause};
use fsl_semantics::check::{ArithmeticOp, LogicOp};
use ix_trace_rs::implements;

use super::expression::{self, Reads};
use super::interval;
use super::resources::{Resources, Stop};
use super::source::{Cursor, Entered, Instruction, RangeRole, Source};

/// An intermediate reading result, not a second public undefinedness DTO.
#[derive(Clone, Debug)]
pub(super) enum Def {
    Yes,
    #[cfg_attr(
        not(test),
        expect(
            dead_code,
            reason = "FSpec-FR-193-AC-12's existing zero_division_keeps_its_original_locus_and_false_and_skips_it unit reader checks both original facts; production uses definedness while retaining the same payload flow."
        )
    )]
    No {
        locus: TermLocus,
        cause: UndefinedCause,
    },
    Maybe,
}

impl Def {
    pub(super) fn is_yes(&self) -> bool {
        matches!(self, Self::Yes)
    }
}

fn both(left: Def, right: Def) -> Def {
    match (&left, &right) {
        (Def::No { .. }, _) => left,
        (_, Def::No { .. }) => right,
        (Def::Yes, Def::Yes) => Def::Yes,
        _ => Def::Maybe,
    }
}

enum Task<'a> {
    Enter(Cursor<'a>),
    Arithmetic(Cursor<'a>, ArithmeticOp, Cursor<'a>),
    Both,
    Logic(LogicOp, Cursor<'a>, Cursor<'a>),
    YesOrMaybe,
    Conditional(Cursor<'a>, Cursor<'a>, Cursor<'a>),
    Branches,
    Range(Cursor<'a>, Cursor<'a>, &'a ValueType, RangeRole),
}

/// Internal definedness spends no additional outer reading units.
pub(super) fn raw<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &Resources<'_>,
) -> Result<Def, Stop> {
    source.scoped(|source| raw_inner(source, root, reads, delta, resources))
}

#[implements("FSpec-FR-193-AC-12", "FSpec-FR-652-AC-19")]
fn raw_inner<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &Resources<'_>,
) -> Result<Def, Stop> {
    let mut pending = vec![Task::Enter(root)];
    let mut values = Vec::new();
    while let Some(task) = pending.pop() {
        resources.poll()?;
        match task {
            Task::Enter(cursor) => match source.inspect(cursor, resources)? {
                Instruction::Number(_)
                | Instruction::Boolean(_)
                | Instruction::Variable(_)
                | Instruction::Activation(_)
                | Instruction::Capture(_)
                | Instruction::Register(_) => values.push(Def::Yes),
                Instruction::Forward(value)
                | Instruction::Negate(value)
                | Instruction::Not(value) => pending.push(Task::Enter(value)),
                Instruction::Arithmetic(op, left, right) => {
                    pending.push(Task::Arithmetic(cursor, op, right));
                    pending.push(Task::Enter(right));
                    pending.push(Task::Enter(left));
                }
                Instruction::Compare(_, left, right) => {
                    pending.push(Task::Both);
                    pending.push(Task::Enter(right));
                    pending.push(Task::Enter(left));
                }
                Instruction::Logic(op, left, right) => {
                    pending.push(Task::Logic(op, left, right));
                    pending.push(Task::Enter(left));
                }
                Instruction::Conditional(condition, yes, no) => {
                    pending.push(Task::Conditional(condition, yes, no));
                    pending.push(Task::Enter(condition));
                }
                Instruction::Ranged(value, ty, role) => {
                    pending.push(Task::Range(cursor, value, ty, role));
                    pending.push(Task::Enter(value));
                }
                Instruction::Let(slot, value, body) => {
                    pending.push(Task::Enter(source.let_body(cursor, slot, value, body)?))
                }
                Instruction::Call(function, arguments) => {
                    match source.enter(cursor, function, arguments, resources)? {
                        Entered::Body(body) => pending.push(Task::Enter(body)),
                        Entered::Recursive { .. } => values.push(Def::Maybe),
                    }
                }
            },
            Task::Arithmetic(cursor, op, divisor) => {
                let right = values.pop().expect("right operand definedness");
                let left = values.pop().expect("left operand definedness");
                let joined = both(left, right);
                if matches!(joined, Def::No { .. }) {
                    values.push(joined);
                    continue;
                }
                if op == ArithmeticOp::Div {
                    let divisor =
                        expression::raw(source, divisor, reads, delta, resources)?.number();
                    if divisor.lower.as_ref().is_some_and(Rational::is_zero)
                        && divisor.upper.as_ref().is_some_and(Rational::is_zero)
                    {
                        values.push(Def::No {
                            locus: source.locus(cursor),
                            cause: UndefinedCause::DivisionByZero,
                        });
                        continue;
                    }
                    if interval::contains_zero(&divisor, resources)? {
                        values.push(Def::Maybe);
                        continue;
                    }
                }
                values.push(joined);
            }
            Task::Both => {
                let right = values.pop().expect("right operand definedness");
                let left = values.pop().expect("left operand definedness");
                values.push(both(left, right));
            }
            Task::Logic(op, left, right) => {
                let definition = values.pop().expect("left operand definedness");
                if !definition.is_yes() {
                    values.push(definition);
                    continue;
                }
                let truth = expression::raw(source, left, reads, delta, resources)?.truth();
                if matches!(
                    (op, truth),
                    (LogicOp::And, HybridTri::False)
                        | (LogicOp::Or, HybridTri::True)
                        | (LogicOp::Implies, HybridTri::False)
                ) {
                    values.push(Def::Yes);
                } else {
                    if truth == HybridTri::Unknown {
                        pending.push(Task::YesOrMaybe);
                    }
                    pending.push(Task::Enter(right));
                }
            }
            Task::YesOrMaybe => {
                let definition = values.pop().expect("right operand definedness");
                values.push(if definition.is_yes() {
                    Def::Yes
                } else {
                    Def::Maybe
                });
            }
            Task::Conditional(condition, yes, no) => {
                let definition = values.pop().expect("condition definedness");
                if !definition.is_yes() {
                    values.push(definition);
                    continue;
                }
                match expression::raw(source, condition, reads, delta, resources)?.truth() {
                    HybridTri::True => pending.push(Task::Enter(yes)),
                    HybridTri::False => pending.push(Task::Enter(no)),
                    HybridTri::Unknown => {
                        pending.push(Task::Branches);
                        pending.push(Task::Enter(no));
                        pending.push(Task::Enter(yes));
                    }
                }
            }
            Task::Branches => {
                let no = values.pop().expect("else definedness");
                let yes = values.pop().expect("then definedness");
                values.push(match (&yes, &no) {
                    (Def::Yes, Def::Yes) => Def::Yes,
                    (Def::No { .. }, Def::No { .. }) => yes,
                    _ => Def::Maybe,
                });
            }
            Task::Range(cursor, value, ty, role) => {
                let definition = values.pop().expect("range operand definedness");
                if matches!(definition, Def::No { .. }) {
                    values.push(definition);
                    continue;
                }
                let found = expression::raw(source, value, reads, delta, resources)?.number();
                let bound = interval::numeric_bounds(ty, resources)?
                    .expect("source guards have numeric ranges");
                let numbers = resources.numbers();
                let below = matches!((&bound.lower, &found.upper), (Some(lower), Some(upper)) if numbers.compare(upper, lower, filament_exact::OrderingOperator::Less)?);
                let above = matches!((&bound.upper, &found.lower), (Some(upper), Some(lower)) if numbers.compare(lower, upper, filament_exact::OrderingOperator::Greater)?);
                if below || above {
                    values.push(Def::No {
                        locus: source.locus(cursor),
                        cause: match role {
                            RangeRole::Parameter(function, parameter) => {
                                UndefinedCause::OutsideParameterRange {
                                    function,
                                    parameter,
                                }
                            }
                            RangeRole::Result(function) => {
                                UndefinedCause::OutsideResultRange { function }
                            }
                        },
                    });
                    continue;
                }
                let inside = match bound.lower.as_ref() {
                    None => true,
                    Some(lower) => match found.lower.as_ref() {
                        Some(value) => numbers.compare(
                            value,
                            lower,
                            filament_exact::OrderingOperator::GreaterOrEqual,
                        )?,
                        None => false,
                    },
                } && match bound.upper.as_ref() {
                    None => true,
                    Some(upper) => match found.upper.as_ref() {
                        Some(value) => numbers.compare(
                            value,
                            upper,
                            filament_exact::OrderingOperator::LessOrEqual,
                        )?,
                        None => false,
                    },
                };
                values.push(if inside { definition } else { Def::Maybe });
            }
        }
    }
    Ok(values.pop().expect("one root definedness"))
}

/// One original definedness-reading charge.
pub(super) fn read<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &mut Resources<'_>,
) -> Result<Def, Stop> {
    resources.poll()?;
    raw(source, root, reads, delta, resources)
}

/// Truth and definedness share the original single reading checkpoint.
pub(super) fn reading<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &mut Resources<'_>,
) -> Result<(HybridTri, Def), Stop> {
    resources.poll()?;
    let definition = raw(source, root, reads, delta, resources)?;
    let truth = if definition.is_yes() {
        expression::raw(source, root, reads, delta, resources)?.truth()
    } else {
        HybridTri::Unknown
    };
    Ok((truth, definition))
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::HybridTerm;
    use ix_trace_rs::trace;

    #[trace("FSpec-FR-193-AC-12")]
    #[test]
    fn zero_division_keeps_its_original_locus_and_false_and_skips_it() {
        let graph = super::super::test_support::graph();
        let number = |value| HybridTerm::Constant(fixture_rational(value, 1));
        let bad = HybridTerm::Arithmetic(
            ArithmeticOp::Div,
            Box::new(number(1_i64)),
            Box::new(number(0_i64)),
        );
        let shortcut = HybridTerm::Logic(
            LogicOp::And,
            Box::new(HybridTerm::Boolean(false)),
            Box::new(HybridTerm::Compare(
                fsl_semantics::check::CompareOp::Eq,
                Box::new(
                    bad.checked_copy(
                        fsl_replay_base::test_support::fixture_bounds(),
                        fsl_replay_base::test_support::fixture_storage(),
                    )
                    .expect("bounded term copy"),
                ),
                Box::new(number(0_i64)),
            )),
        );
        let mut source = Source::new(&graph);
        let cancel = Cancel::new();
        let mut resources = Resources::new(&cancel, None);
        let reads = Reads {
            current: &[],
            activation: &[],
            captures: &[],
        };
        let delta = fixture_rational(0, 1);
        let root = source.root(&bad);
        assert!(
            matches!(read(&mut source, root, &reads, &delta, &mut resources).unwrap(), Def::No { locus, cause: UndefinedCause::DivisionByZero } if locus == TermLocus::default())
        );
        let root = source.root(&shortcut);
        assert!(matches!(
            reading(&mut source, root, &reads, &delta, &mut resources).unwrap(),
            (HybridTri::False, Def::Yes)
        ));
    }
}
