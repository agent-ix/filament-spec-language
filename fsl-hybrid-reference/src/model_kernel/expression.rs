// SPDX-License-Identifier: AGPL-3.0-or-later
//! Direct interval execution of original hybrid terms and checked bodies.
//!
//! One caller-selected read is one original charge. Continuations, lexical
//! substitution and exact endpoint operations poll the original controls but
//! do not create an additional work allowance or accounting boundary.

use filament_exact::{Rational, ValueType};
use fsl_replay::{HybridInterval, HybridTri};
use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};
use ix_trace_rs::implements;

use super::interval;
use super::resources::{Resources, Stop};
use super::source::{Cursor, Entered, Instruction, Source};

/// An execution register, never a model or serialized expression DTO.
#[derive(Debug, PartialEq)]
pub(super) enum Scalar {
    Number(HybridInterval),
    Boolean(HybridTri),
}

fn copy_scalar(value: &Scalar, resources: &Resources<'_>) -> Result<Scalar, Stop> {
    Ok(match value {
        Scalar::Number(interval) => Scalar::Number(resources.numbers().copy_interval(interval)?),
        Scalar::Boolean(value) => Scalar::Boolean(*value),
    })
}

impl Scalar {
    pub(super) fn number(self) -> HybridInterval {
        match self {
            Self::Number(value) => value,
            Self::Boolean(_) => interval::whole(),
        }
    }

    pub(super) fn truth(&self) -> HybridTri {
        match self {
            Self::Boolean(value) => *value,
            Self::Number(_) => HybridTri::Unknown,
        }
    }
}

/// Original current/activation/capture bindings, in their declaration order.
pub(super) struct Reads<'a> {
    pub(super) current: &'a [HybridInterval],
    pub(super) activation: &'a [HybridInterval],
    pub(super) captures: &'a [Scalar],
}

#[derive(Clone, Copy)]
enum Binary {
    Arithmetic(ArithmeticOp),
    Compare(CompareOp),
    Logic(LogicOp),
}

enum Task<'a> {
    Eval(Cursor<'a>, bool),
    Negate,
    Not,
    Range(&'a ValueType),
    Left(Binary, Cursor<'a>, bool),
    Right(Binary, Scalar),
    Conditional(Cursor<'a>, Cursor<'a>, bool),
    JoinLeft(Cursor<'a>, bool),
    JoinRight(Scalar),
    RecursiveArguments {
        at: Cursor<'a>,
        function: fsl_semantics::check::CheckedFunctionRef,
        count: usize,
        measured: Vec<bool>,
        result: &'a ValueType,
    },
    RecursiveResult(Scalar),
}

fn whole_result(ty: &ValueType, resources: &Resources<'_>) -> Result<Scalar, Stop> {
    Ok(match interval::numeric_bounds(ty, resources)? {
        Some(value) => Scalar::Number(value),
        None => Scalar::Boolean(HybridTri::Unknown),
    })
}

fn ranged(value: Scalar, ty: &ValueType, resources: &Resources<'_>) -> Result<Scalar, Stop> {
    Ok(match (value, interval::numeric_bounds(ty, resources)?) {
        (Scalar::Number(value), Some(bound)) => Scalar::Number(
            interval::intersect(&value, &bound, resources)?.unwrap_or_else(interval::whole),
        ),
        (value, _) => value,
    })
}

fn join(left: Scalar, right: Scalar, resources: &Resources<'_>) -> Result<Scalar, Stop> {
    Ok(match (left, right) {
        (Scalar::Number(left), Scalar::Number(right)) => {
            Scalar::Number(interval::hull(&left, &right, resources)?)
        }
        (Scalar::Boolean(left), Scalar::Boolean(right)) if left == right => Scalar::Boolean(left),
        _ => Scalar::Boolean(HybridTri::Unknown),
    })
}

/// A raw value read. `None` is an undecided recursive-body continuation,
/// distinct from an interval spanning all reals or an unknown Boolean.
pub(super) fn raw<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &Resources<'_>,
) -> Result<Scalar, Stop> {
    source.scoped(|source| raw_inner(source, root, reads, delta, resources))
}

#[implements("FSpec-FR-193-AC-12")]
fn raw_inner<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &Resources<'_>,
) -> Result<Scalar, Stop> {
    let mut pending = vec![Task::Eval(root, false)];
    let mut values: Vec<Option<Scalar>> = Vec::new();
    let mut registers: Vec<Scalar> = Vec::new();
    while let Some(task) = pending.pop() {
        resources.poll()?;
        match task {
            Task::Eval(cursor, recursive) => match source.inspect(cursor, resources)? {
                Instruction::Register(index) => {
                    values.push(Some(copy_scalar(&registers[index], resources)?))
                }
                Instruction::Number(value) => {
                    values.push(Some(Scalar::Number(interval::point(value, resources)?)))
                }
                Instruction::Boolean(value) => values.push(Some(Scalar::Boolean(if value {
                    HybridTri::True
                } else {
                    HybridTri::False
                }))),
                Instruction::Variable(index) => values.push(Some(Scalar::Number(
                    if recursive {
                        None
                    } else {
                        reads.current.get(index)
                    }
                    .map(|value| resources.numbers().copy_interval(value))
                    .transpose()?
                    .unwrap_or_else(interval::whole),
                ))),
                Instruction::Activation(index) => values.push(Some(Scalar::Number(
                    reads
                        .activation
                        .get(index)
                        .map(|value| resources.numbers().copy_interval(value))
                        .transpose()?
                        .unwrap_or_else(interval::whole),
                ))),
                Instruction::Capture(index) => values.push(Some(
                    reads
                        .captures
                        .get(index)
                        .map(|value| copy_scalar(value, resources))
                        .transpose()?
                        .unwrap_or_else(|| Scalar::Number(interval::whole())),
                )),
                Instruction::Forward(value) => pending.push(Task::Eval(value, recursive)),
                Instruction::Negate(value) => {
                    pending.push(Task::Negate);
                    pending.push(Task::Eval(value, recursive));
                }
                Instruction::Not(value) => {
                    pending.push(Task::Not);
                    pending.push(Task::Eval(value, recursive));
                }
                Instruction::Ranged(value, ty, _) => {
                    pending.push(Task::Range(ty));
                    pending.push(Task::Eval(value, recursive));
                }
                Instruction::Arithmetic(op, left, right) => {
                    pending.push(Task::Left(Binary::Arithmetic(op), right, recursive));
                    pending.push(Task::Eval(left, recursive));
                }
                Instruction::Compare(op, left, right) => {
                    pending.push(Task::Left(Binary::Compare(op), right, recursive));
                    pending.push(Task::Eval(left, recursive));
                }
                Instruction::Logic(op, left, right) => {
                    pending.push(Task::Left(Binary::Logic(op), right, recursive));
                    pending.push(Task::Eval(left, recursive));
                }
                Instruction::Conditional(condition, yes, no) => {
                    pending.push(Task::Conditional(yes, no, recursive));
                    pending.push(Task::Eval(condition, recursive));
                }
                Instruction::Let(slot, value, body) => pending.push(Task::Eval(
                    source.let_body(cursor, slot, value, body)?,
                    recursive,
                )),
                Instruction::Call(function, arguments) => {
                    match source.enter(cursor, function, arguments, resources)? {
                        Entered::Body(body) => pending.push(Task::Eval(body, recursive)),
                        Entered::Recursive {
                            function,
                            arguments,
                            measured,
                            result,
                        } => {
                            pending.push(Task::RecursiveArguments {
                                at: cursor,
                                function,
                                count: arguments.len(),
                                measured,
                                result,
                            });
                            pending.extend(
                                arguments
                                    .into_iter()
                                    .rev()
                                    .map(|value| Task::Eval(value, recursive)),
                            );
                        }
                    }
                }
            },
            Task::Negate => {
                let value = values
                    .pop()
                    .expect("one pending unary operand")
                    .map(|value| interval::negate(&value.number(), resources).map(Scalar::Number))
                    .transpose()?;
                values.push(value);
            }
            Task::Not => {
                let value = values
                    .pop()
                    .expect("one pending unary operand")
                    .map(|value| Scalar::Boolean(interval::not(value.truth())));
                values.push(value);
            }
            Task::Range(ty) => {
                let value = values
                    .pop()
                    .expect("one pending range operand")
                    .map(|value| ranged(value, ty, resources))
                    .transpose()?;
                values.push(value);
            }
            Task::Left(op, right, recursive) => match values
                .pop()
                .expect("one pending left operand")
            {
                None => values.push(None),
                Some(left) => {
                    let shortcut = match (op, left.truth()) {
                        (Binary::Logic(LogicOp::And), HybridTri::False) => Some(HybridTri::False),
                        (Binary::Logic(LogicOp::Or), HybridTri::True)
                        | (Binary::Logic(LogicOp::Implies), HybridTri::False) => {
                            Some(HybridTri::True)
                        }
                        _ => None,
                    };
                    if let Some(value) = shortcut {
                        values.push(Some(Scalar::Boolean(value)));
                    } else {
                        pending.push(Task::Right(op, left));
                        pending.push(Task::Eval(right, recursive));
                    }
                }
            },
            Task::Right(op, left) => {
                let value = values.pop().expect("one pending right operand").map(
                    |right| -> Result<Scalar, Stop> {
                        Ok(match op {
                            Binary::Arithmetic(op) => Scalar::Number(interval::arithmetic(
                                op,
                                &left.number(),
                                &right.number(),
                                resources,
                            )?),
                            Binary::Compare(op) => Scalar::Boolean(interval::compare(
                                op,
                                &left.number(),
                                &right.number(),
                                delta,
                                resources,
                            )?),
                            Binary::Logic(op) => {
                                Scalar::Boolean(interval::logic(op, left.truth(), right.truth()))
                            }
                        })
                    },
                );
                let value = value.transpose()?;
                values.push(value);
            }
            Task::Conditional(yes, no, recursive) => {
                match values.pop().expect("one pending condition") {
                    None => values.push(None),
                    Some(condition) => match condition.truth() {
                        HybridTri::True => pending.push(Task::Eval(yes, recursive)),
                        HybridTri::False => pending.push(Task::Eval(no, recursive)),
                        HybridTri::Unknown if recursive => values.push(None),
                        HybridTri::Unknown => {
                            pending.push(Task::JoinLeft(no, recursive));
                            pending.push(Task::Eval(yes, recursive));
                        }
                    },
                }
            }
            Task::JoinLeft(no, recursive) => {
                match values.pop().expect("first conditional branch") {
                    None => values.push(None),
                    Some(yes) => {
                        pending.push(Task::JoinRight(yes));
                        pending.push(Task::Eval(no, recursive));
                    }
                }
            }
            Task::JoinRight(yes) => {
                let value = values
                    .pop()
                    .expect("second conditional branch")
                    .map(|no| join(yes, no, resources));
                let value = value.transpose()?;
                values.push(value);
            }
            Task::RecursiveArguments {
                at,
                function,
                count,
                measured,
                result,
            } => {
                let start = values
                    .len()
                    .checked_sub(count)
                    .expect("one value per argument");
                let arguments = values.split_off(start);
                let Some(arguments) = arguments.into_iter().collect::<Option<Vec<_>>>() else {
                    values.push(None);
                    continue;
                };
                let whole = whole_result(result, resources)?;
                let definite = measured.iter().zip(&arguments).all(|(measured, value)| !measured || matches!(value, Scalar::Number(HybridInterval { lower: Some(lower), upper: Some(upper) }) if lower == upper));
                if !definite {
                    values.push(Some(whole));
                    continue;
                }
                let mut bindings = Vec::with_capacity(arguments.len());
                for argument in arguments {
                    resources.poll()?;
                    let index = registers.len();
                    registers.push(argument);
                    bindings.push(source.register(index, at));
                }
                let body = source.body(at, function, &bindings)?;
                // The original body expansion checks even branches that this
                // invocation will not take. It spends no outer read unit.
                source.validate(body, resources)?;
                pending.push(Task::RecursiveResult(whole));
                pending.push(Task::Eval(body, true));
            }
            Task::RecursiveResult(whole) => {
                let value = match values.pop().expect("one recursive result") {
                    None => whole,
                    Some(Scalar::Number(value)) => match whole {
                        Scalar::Number(range) => Scalar::Number(
                            interval::intersect(&value, &range, resources)?
                                .unwrap_or_else(interval::whole),
                        ),
                        Scalar::Boolean(_) => Scalar::Number(value),
                    },
                    Some(value) => value,
                };
                values.push(Some(value));
            }
        }
    }
    Ok(values
        .pop()
        .expect("one raw root result")
        .unwrap_or(Scalar::Boolean(HybridTri::Unknown)))
}

/// Evaluate one original expression-reading boundary.
pub(super) fn read<'a>(
    source: &mut Source<'a>,
    root: Cursor<'a>,
    reads: &Reads<'_>,
    delta: &Rational,
    resources: &mut Resources<'_>,
) -> Result<Scalar, Stop> {
    resources.poll()?;
    raw(source, root, reads, delta, resources)
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_exact::Cancel;
    use fsl_replay_base::test_support::prelude::*;
    use fsl_semantics::check::{HybridTerm, VariableIndex};
    use ix_trace_rs::trace;

    fn q(value: i64) -> Rational {
        fixture_rational(value, 1)
    }

    #[trace("FSpec-FR-193-AC-12")]
    #[test]
    fn unknown_condition_joins_numeric_branches() {
        let graph = super::super::test_support::graph();
        let term = HybridTerm::Conditional(
            Box::new(HybridTerm::Compare(
                CompareOp::Lt,
                Box::new(HybridTerm::Variable(VariableIndex::new(0))),
                Box::new(HybridTerm::Constant(q(0))),
            )),
            Box::new(HybridTerm::Constant(q(3))),
            Box::new(HybridTerm::Constant(q(9))),
        );
        let mut source = Source::new(&graph);
        let root = source.root(&term);
        let cancel = Cancel::new();
        let mut resources = Resources::new(&cancel, None);
        source.validate(root, &resources).unwrap();
        let current = [HybridInterval {
            lower: Some(q(-1)),
            upper: Some(q(1)),
        }];
        let reads = Reads {
            current: &current,
            activation: &[],
            captures: &[],
        };
        assert_eq!(
            read(&mut source, root, &reads, &q(0), &mut resources).unwrap(),
            Scalar::Number(HybridInterval {
                lower: Some(q(3)),
                upper: Some(q(9))
            })
        );
    }

    #[trace("FR-356-AC-5")]
    #[test]
    fn a_deep_original_term_executes_and_releases_scratch_on_a_small_stack() {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let graph = super::super::test_support::graph();
                let mut term = HybridTerm::Constant(q(1));
                for _ in 0..100_000 {
                    term = HybridTerm::Negate(Box::new(term));
                }
                let mut source = Source::new(&graph);
                let root = source.root(&term);
                let cancel = Cancel::new();
                let mut resources = Resources::new(&cancel, None);
                let reads = Reads {
                    current: &[],
                    activation: &[],
                    captures: &[],
                };
                source.validate(root, &resources).unwrap();
                let original_scratch = source.scratch();
                for _ in 0..2 {
                    assert_eq!(
                        read(&mut source, root, &reads, &q(0), &mut resources).unwrap(),
                        Scalar::Number(interval::point(q(1), &resources).expect("bounded point"))
                    );
                    assert_eq!(source.scratch(), original_scratch);
                }
            })
            .unwrap()
            .join()
            .unwrap();
    }
}
