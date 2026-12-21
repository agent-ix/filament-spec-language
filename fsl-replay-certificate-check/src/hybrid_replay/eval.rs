// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact evaluation of an expanded expression along a dwell, where every
//! variable is a polynomial in time (FR-450 "Exact replay"): at an instant
//! every numeric subterm is a rational function of time and every decision
//! the sign of a polynomial there, decided by exact real root isolation. A
//! stretch of instants is split at the roots of every polynomial a decision
//! read, so each resulting cell takes one value throughout.

use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;

use filament_exact::Rational;
use fsl_semantics::check::{ArithmeticOp, CompareOp, LogicOp};
use ix_trace_rs::implements;

use super::counterexample::TermLocus;
use super::expand::{Exp, RangeRole};
use super::poly::Poly;
use super::poly2::{Poly2, RatFunc2};
use super::rat_func::RatFunc;
use super::real::ExactReal;
use super::{ExactGap, HybridCheck, HybridReplayRefusal, UndefinedCause};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// A capture's value, read throughout its obligation.
#[derive(Debug)]
pub(crate) enum Constant {
    Number(Rational),
    Boolean(bool),
}

/// The exact arithmetic an evaluation runs in: one real variable (the
/// instant of a dwell), or two (the instant and a quantified post-jump
/// variable).
pub(crate) trait Algebra {
    /// What a variable reads as.
    type Var;
    /// An exact numeric value: a rational function.
    type Value;
    /// What a decision's sign is read from.
    type Poly;
    fn variable(var: &Self::Var, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    fn constant(value: &Rational, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    fn add(a: &Self::Value, b: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    fn sub(a: &Self::Value, b: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    fn mul(a: &Self::Value, b: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    /// `a / b`, `b` not the zero function.
    fn div(a: &Self::Value, b: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    fn neg(a: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Value>;
    /// The polynomial that is zero exactly where `value` is zero.
    fn numerator(value: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Poly>;
    /// The polynomial whose sign is `value`'s sign wherever it is defined.
    fn sign_poly(value: &Self::Value, meter: &HybridCheck<'_>) -> Result<Self::Poly>;
}

/// A point at which an evaluation reads the sign of a polynomial.
pub(crate) trait Probe<A: Algebra> {
    fn sign(&self, poly: &A::Poly, meter: &HybridCheck<'_>) -> Result<Ordering>;
}

/// Evaluation in one real variable: the instant along a dwell.
pub(crate) struct Uni;

impl Algebra for Uni {
    type Var = Poly;
    type Value = RatFunc;
    type Poly = Poly;

    fn variable(var: &Poly, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        Ok(RatFunc::poly(var.copy(meter)?))
    }

    fn constant(value: &Rational, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        Ok(RatFunc::constant(meter.copy(value)?))
    }

    fn add(a: &RatFunc, b: &RatFunc, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        a.add(b, meter)
    }

    fn sub(a: &RatFunc, b: &RatFunc, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        a.sub(b, meter)
    }

    fn mul(a: &RatFunc, b: &RatFunc, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        a.mul(b, meter)
    }

    fn div(a: &RatFunc, b: &RatFunc, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        a.div(b, meter)
    }

    fn neg(a: &RatFunc, meter: &HybridCheck<'_>) -> Result<RatFunc> {
        a.neg(meter)
    }

    fn numerator(value: &RatFunc, meter: &HybridCheck<'_>) -> Result<Poly> {
        value.numerator.copy(meter)
    }

    fn sign_poly(value: &RatFunc, meter: &HybridCheck<'_>) -> Result<Poly> {
        value.sign_poly(meter)
    }
}

impl Probe<Uni> for ExactReal {
    fn sign(&self, poly: &Poly, meter: &HybridCheck<'_>) -> Result<Ordering> {
        self.sign_of(poly, meter)
    }
}

/// Evaluation in two real variables: the instant `t` of a dwell and a
/// quantified post-jump variable `x`.
pub(crate) struct Bi;

impl Algebra for Bi {
    type Var = Poly2;
    type Value = RatFunc2;
    type Poly = Poly2;

    fn variable(var: &Poly2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        Ok(RatFunc2::of(var.copy(meter)?))
    }

    fn constant(value: &Rational, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        Ok(RatFunc2::constant(meter.copy(value)?))
    }

    fn add(a: &RatFunc2, b: &RatFunc2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        a.add(b, meter)
    }

    fn sub(a: &RatFunc2, b: &RatFunc2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        a.sub(b, meter)
    }

    fn mul(a: &RatFunc2, b: &RatFunc2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        a.mul(b, meter)
    }

    fn div(a: &RatFunc2, b: &RatFunc2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        a.div(b, meter)
    }

    fn neg(a: &RatFunc2, meter: &HybridCheck<'_>) -> Result<RatFunc2> {
        a.neg(meter)
    }

    fn numerator(value: &RatFunc2, meter: &HybridCheck<'_>) -> Result<Poly2> {
        value.numerator.copy(meter)
    }

    fn sign_poly(value: &RatFunc2, meter: &HybridCheck<'_>) -> Result<Poly2> {
        value.sign_poly(meter)
    }
}

/// What an evaluation reads: each variable, each capture, and each
/// activation variable.
pub(crate) struct Env<'a, A: Algebra = Uni> {
    pub(crate) variables: &'a [A::Var],
    pub(crate) captures: &'a [Constant],
    pub(crate) activation: &'a [A::Var],
}

/// An exact value at one instant.
#[derive(Debug)]
pub(crate) enum Ev<V = RatFunc> {
    Number(V),
    Boolean(bool),
    /// The expression has no value there.
    Undefined {
        locus: TermLocus,
        cause: UndefinedCause,
    },
}

impl Ev {
    /// A copy under the check's bounds and storage.
    pub(crate) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self> {
        Ok(match self {
            Self::Number(value) => Self::Number(value.copy(meter)?),
            Self::Boolean(value) => Self::Boolean(*value),
            Self::Undefined { locus, cause } => Self::Undefined {
                locus: locus.clone(),
                cause: *cause,
            },
        })
    }
}

/// The value of `exp` at the instant `at`, pushing every polynomial whose
/// sign a decision read.
pub(crate) fn eval(
    exp: &Exp,
    env: &Env<'_>,
    at: &ExactReal,
    decisions: &mut Vec<Poly>,
    meter: &HybridCheck<'_>,
) -> Result<Ev> {
    eval_in::<Uni, ExactReal>(exp, env, at, decisions, meter)
}

/// [`eval`] in the arithmetic `A`, at the point `at`.
#[implements("FR-356-AC-5")]
pub(crate) fn eval_in<A: Algebra, P: Probe<A>>(
    exp: &Exp,
    env: &Env<'_, A>,
    at: &P,
    decisions: &mut Vec<A::Poly>,
    meter: &HybridCheck<'_>,
) -> Result<Ev<A::Value>> {
    /// The explicit work stack: enter a term, check the kind of the result
    /// an operand left, or finish a term from its operands' results.
    enum Task<'e> {
        Enter(&'e Exp),
        CheckNumber,
        CheckTruth,
        Negate,
        Arithmetic(&'e Exp),
        Compare(CompareOp),
        Not,
        LogicAfterLeft(&'e Exp),
        ConditionalAfterCondition(&'e Exp),
        Ranged(&'e Exp),
    }
    let sign = |value: &A::Value, decisions: &mut Vec<A::Poly>| -> Result<Ordering> {
        let poly = A::sign_poly(value, meter)?;
        let sign = at.sign(&poly, meter)?;
        decisions.push(poly);
        Ok(sign)
    };
    macro_rules! number {
        ($done:expr) => {
            match $done.pop() {
                Some(Ev::Number(value)) => value,
                _ => return Err(ExactGap::IllKindedTerm.into()),
            }
        };
    }
    macro_rules! truth {
        ($done:expr) => {
            match $done.pop() {
                Some(Ev::Boolean(value)) => value,
                _ => return Err(ExactGap::IllKindedTerm.into()),
            }
        };
    }
    let mut work = vec![Task::Enter(exp)];
    let mut done: Vec<Ev<A::Value>> = Vec::new();
    while let Some(task) = work.pop() {
        match task {
            Task::Enter(exp) => match exp {
                Exp::Variable(i) => done.push(Ev::Number(A::variable(
                    env.variables.get(*i).ok_or(ExactGap::IllKindedTerm)?,
                    meter,
                )?)),
                Exp::Activation(i) => done.push(Ev::Number(A::variable(
                    env.activation.get(*i).ok_or(ExactGap::IllKindedTerm)?,
                    meter,
                )?)),
                Exp::Capture(i) => {
                    done.push(match env.captures.get(*i).ok_or(ExactGap::IllKindedTerm)? {
                        Constant::Number(value) => Ev::Number(A::constant(value, meter)?),
                        Constant::Boolean(value) => Ev::Boolean(*value),
                    });
                }
                Exp::Parameter(_) | Exp::Recursive(_) => return Err(ExactGap::RecursiveCall.into()),
                Exp::Number(value) => done.push(Ev::Number(A::constant(value, meter)?)),
                Exp::Boolean(value) => done.push(Ev::Boolean(*value)),
                Exp::Negate(a) => {
                    work.push(Task::Negate);
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(a));
                }
                Exp::Arithmetic(_, a, b, _) => {
                    work.push(Task::Arithmetic(exp));
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(b));
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(a));
                }
                Exp::Compare(op, a, b) => {
                    work.push(Task::Compare(*op));
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(b));
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(a));
                }
                Exp::Not(a) => {
                    work.push(Task::Not);
                    work.push(Task::CheckTruth);
                    work.push(Task::Enter(a));
                }
                Exp::Logic(_, a, _) => {
                    work.push(Task::LogicAfterLeft(exp));
                    work.push(Task::CheckTruth);
                    work.push(Task::Enter(a));
                }
                Exp::Conditional(c, ..) => {
                    work.push(Task::ConditionalAfterCondition(exp));
                    work.push(Task::CheckTruth);
                    work.push(Task::Enter(c));
                }
                Exp::Ranged { value, .. } => {
                    work.push(Task::Ranged(exp));
                    work.push(Task::CheckNumber);
                    work.push(Task::Enter(value));
                }
            },
            Task::CheckNumber => match done.last() {
                Some(Ev::Number(_)) => {}
                _ => return Err(ExactGap::IllKindedTerm.into()),
            },
            Task::CheckTruth => match done.last() {
                Some(Ev::Boolean(_)) => {}
                _ => return Err(ExactGap::IllKindedTerm.into()),
            },
            Task::Negate => {
                let a = number!(done);
                done.push(Ev::Number(A::neg(&a, meter)?));
            }
            Task::Arithmetic(exp) => {
                let Exp::Arithmetic(op, _, _, locus) = exp else {
                    unreachable!("an arithmetic task")
                };
                let (b, a) = (number!(done), number!(done));
                let value = match op {
                    ArithmeticOp::Add => A::add(&a, &b, meter)?,
                    ArithmeticOp::Sub => A::sub(&a, &b, meter)?,
                    ArithmeticOp::Mul => A::mul(&a, &b, meter)?,
                    ArithmeticOp::Div => {
                        let divisor = A::numerator(&b, meter)?;
                        let zero = at.sign(&divisor, meter)? == Ordering::Equal;
                        decisions.push(divisor);
                        if zero {
                            return Ok(Ev::Undefined {
                                locus: locus.clone(),
                                cause: UndefinedCause::DivisionByZero,
                            });
                        }
                        A::div(&a, &b, meter)?
                    }
                };
                done.push(Ev::Number(value));
            }
            Task::Compare(op) => {
                let (b, a) = (number!(done), number!(done));
                let difference = A::sub(&a, &b, meter)?;
                let s = sign(&difference, decisions)?;
                done.push(Ev::Boolean(match op {
                    CompareOp::Eq => s == Ordering::Equal,
                    CompareOp::Ne => s != Ordering::Equal,
                    CompareOp::Lt => s == Ordering::Less,
                    CompareOp::Le => s != Ordering::Greater,
                    CompareOp::Gt => s == Ordering::Greater,
                    CompareOp::Ge => s != Ordering::Less,
                }));
            }
            Task::Not => {
                let a = truth!(done);
                done.push(Ev::Boolean(!a));
            }
            Task::LogicAfterLeft(exp) => {
                let Exp::Logic(op, _, b) = exp else {
                    unreachable!("a logic task")
                };
                match (op, truth!(done)) {
                    (LogicOp::And, false) => done.push(Ev::Boolean(false)),
                    (LogicOp::Or, true) | (LogicOp::Implies, false) => done.push(Ev::Boolean(true)),
                    (LogicOp::And | LogicOp::Or | LogicOp::Implies, _) => {
                        work.push(Task::CheckTruth);
                        work.push(Task::Enter(b));
                    }
                }
            }
            Task::ConditionalAfterCondition(exp) => {
                let Exp::Conditional(_, a, b, _) = exp else {
                    unreachable!("a conditional task")
                };
                work.push(Task::Enter(if truth!(done) { a } else { b }));
            }
            Task::Ranged(exp) => {
                let Exp::Ranged {
                    range, role, locus, ..
                } = exp
                else {
                    unreachable!("a ranged task")
                };
                let value = number!(done);
                let mut inside = true;
                if let Some(lower) = &range.lower {
                    let difference = A::sub(&value, &A::constant(lower, meter)?, meter)?;
                    inside &= sign(&difference, decisions)? != Ordering::Less;
                }
                if let Some(upper) = &range.upper {
                    let difference = A::sub(&A::constant(upper, meter)?, &value, meter)?;
                    inside &= sign(&difference, decisions)? != Ordering::Less;
                }
                if !inside {
                    return Ok(Ev::Undefined {
                        locus: locus.clone(),
                        cause: match role {
                            RangeRole::Parameter {
                                function,
                                parameter,
                            } => UndefinedCause::OutsideParameterRange {
                                function: *function,
                                parameter: *parameter,
                            },
                            RangeRole::Result { function } => UndefinedCause::OutsideResultRange {
                                function: *function,
                            },
                        },
                    });
                }
                done.push(Ev::Number(value));
            }
        }
    }
    Ok(done.pop().expect("the root's value"))
}

/// A stretch of a segment over which every evaluated expression takes one
/// value: the instant `low` when `point`, else the open interval
/// `(low, high)`.
#[derive(Debug)]
pub(crate) struct Cell {
    pub(crate) low: ExactReal,
    pub(crate) high: ExactReal,
    pub(crate) point: bool,
    pub(crate) values: Vec<Ev>,
}

/// A rational at or below `x`.
pub(super) fn floor_bound(x: &ExactReal) -> &Rational {
    match x {
        ExactReal::Rational(q) => q,
        ExactReal::Root(root) => root.lower(),
    }
}

/// A rational at or above `x`.
pub(super) fn ceiling_bound(x: &ExactReal) -> &Rational {
    match x {
        ExactReal::Rational(q) => q,
        ExactReal::Root(root) => root.upper(),
    }
}

/// `items` stably ordered by the fallible `cmp`: binary insertion, so each
/// comparison may stop the check.
pub(crate) fn sorted_by<T>(
    items: Vec<T>,
    mut cmp: impl FnMut(&T, &T) -> Result<Ordering>,
) -> Result<Vec<T>> {
    let mut sorted: Vec<T> = Vec::with_capacity(items.len());
    for item in items {
        let (mut low, mut high) = (0, sorted.len());
        while low < high {
            let middle = low + (high - low) / 2;
            if cmp(&sorted[middle], &item)? == Ordering::Greater {
                high = middle;
            } else {
                low = middle + 1;
            }
        }
        sorted.insert(low, item);
    }
    Ok(sorted)
}

/// `values` ascending, each distinct value once.
pub(crate) fn sort_dedup(
    values: Vec<ExactReal>,
    meter: &HybridCheck<'_>,
) -> Result<Vec<ExactReal>> {
    let sorted = sorted_by(values, |x, y| x.compare(y, meter))?;
    let mut distinct: Vec<ExactReal> = Vec::with_capacity(sorted.len());
    for value in sorted {
        let repeated = match distinct.last() {
            Some(last) => last.compare(&value, meter)? == Ordering::Equal,
            None => false,
        };
        if !repeated {
            distinct.push(value);
        }
    }
    Ok(distinct)
}

/// What `cells` splits a stretch for: the values of some expressions at an
/// instant and every polynomial whose sign the evaluation read.
pub(crate) trait Evaluate {
    fn at(&mut self, at: &ExactReal) -> Result<(Vec<Ev>, Vec<Poly>)>;
}

/// The expressions `exps` evaluated directly in `env`.
struct Direct<'a> {
    exps: &'a [Exp],
    env: &'a Env<'a>,
    meter: &'a HybridCheck<'a>,
}

impl Evaluate for Direct<'_> {
    fn at(&mut self, at: &ExactReal) -> Result<(Vec<Ev>, Vec<Poly>)> {
        let mut decisions = Vec::new();
        let mut values = Vec::with_capacity(self.exps.len());
        for exp in self.exps {
            values.push(eval(exp, self.env, at, &mut decisions, self.meter)?);
        }
        Ok((values, decisions))
    }
}

/// The cells of `[low, high]` (`[low, high)` when `!high_closed`), in
/// order, over which each of `exps` takes one value.
pub(crate) fn cells(
    exps: &[Exp],
    env: &Env<'_>,
    low: &ExactReal,
    high: &ExactReal,
    high_closed: bool,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Cell>> {
    cells_of(
        &mut Direct { exps, env, meter },
        low,
        high,
        high_closed,
        meter,
    )
}

/// The instant `at` as a cell of its own.
fn point_cell(
    evaluator: &mut impl Evaluate,
    at: &ExactReal,
    done: &mut Vec<Cell>,
    meter: &HybridCheck<'_>,
) -> Result<()> {
    let (values, _) = evaluator.at(at)?;
    done.push(Cell {
        low: at.copy(meter)?,
        high: at.copy(meter)?,
        point: true,
        values,
    });
    Ok(())
}

/// The cells of `[low, high]` (`[low, high)` when `!high_closed`), in
/// order, over which `evaluator`'s values are constant.
pub(crate) fn cells_of(
    evaluator: &mut impl Evaluate,
    low: &ExactReal,
    high: &ExactReal,
    high_closed: bool,
    meter: &HybridCheck<'_>,
) -> Result<Vec<Cell>> {
    let mut done = Vec::new();
    point_cell(evaluator, low, &mut done, meter)?;
    let mut pending = Vec::new();
    if low.compare(high, meter)? == Ordering::Less {
        if high_closed {
            point_cell(evaluator, high, &mut done, meter)?;
        }
        pending.push((low.copy(meter)?, high.copy(meter)?));
    }
    while let Some((a, b)) = pending.pop() {
        let sample = ExactReal::Rational(a.between(&b, meter)?);
        let (values, decisions) = evaluator.at(&sample)?;
        let mut splits: Vec<ExactReal> = Vec::new();
        for decision in &decisions {
            let found = decision.roots_in(floor_bound(&a), ceiling_bound(&b), meter)?;
            for root in found {
                if root.compare(&a, meter)? == Ordering::Greater
                    && root.compare(&b, meter)? == Ordering::Less
                {
                    splits.push(root);
                }
            }
        }
        if splits.is_empty() {
            done.push(Cell {
                low: a,
                high: b,
                point: false,
                values,
            });
            continue;
        }
        let mut from = a;
        for split in sort_dedup(splits, meter)? {
            point_cell(evaluator, &split, &mut done, meter)?;
            pending.push((from, split.copy(meter)?));
            from = split;
        }
        pending.push((from, b));
    }
    sorted_by(done, |x, y| {
        Ok(x.low.compare(&y.low, meter)?.then(y.point.cmp(&x.point)))
    })
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::deep::{negate_chain, on_small_stack, sum_chain, DEPTH};
    use super::super::{q, HybridReplayBounds};
    use super::*;

    /// TC-902: a 100,000-deep negation and a 100,000-deep sum evaluate on a
    /// 512 KiB stack to their exact values.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_terms_evaluate_on_a_small_stack() {
        on_small_stack(|| {
            let env = Env {
                variables: &[],
                captures: &[],
                activation: &[],
            };
            let bounds = HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&bounds);
            let at = ExactReal::Rational(q(0));
            let mut decisions = Vec::new();
            let Ok(Ev::Number(value)) =
                eval(&negate_chain(DEPTH), &env, &at, &mut decisions, &meter)
            else {
                panic!("a number")
            };
            // An even count of negations leaves 1.
            assert_eq!(value, RatFunc::constant(q(1)));
            let Ok(Ev::Number(sum)) = eval(&sum_chain(DEPTH), &env, &at, &mut decisions, &meter)
            else {
                panic!("a number")
            };
            let expected = i64::try_from(DEPTH + 1).expect("the sum fits");
            assert_eq!(sum, RatFunc::constant(q(expected)));
        });
    }
}
