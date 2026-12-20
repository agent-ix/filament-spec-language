// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 "Exact replay": a mode's polynomial flow and its solution from a
//! point. Every rate is built from constants, variables, unary `-`, `+`,
//! `-` and `*` (a quotient by a closed constant term that is not 0 counts
//! as a constant factor), and the relation "`y` occurs in `x`'s rate" has
//! no cycle, a variable occurring in its own rate included. The solution is
//! then one polynomial in time per variable, integrated in that relation's
//! order.

use std::collections::BTreeSet;

use filament_exact::Rational;
use fsl_semantics::check::ArithmeticOp;
use ix_trace_rs::implements;

use super::expand::Exp;
use super::poly::{one, Poly};
use super::{HybridCheck, HybridReplayRefusal};

type Result<T> = std::result::Result<T, HybridReplayRefusal>;

/// A mode's polynomial flow: its rates and an integration order.
#[derive(Debug)]
pub(crate) struct Flow {
    pub(crate) rates: Vec<Exp>,
    order: Vec<usize>,
}

/// The nodes under `root` that `children` reaches, each after its children,
/// the children left before right: a fold reads their results off its own
/// stack, with no native recursion (FR-356-AC-5).
fn post_order<'e>(root: &'e Exp, children: impl Fn(&'e Exp, &mut Vec<&'e Exp>)) -> Vec<&'e Exp> {
    let mut pending = vec![root];
    let mut reversed = Vec::new();
    let mut below = Vec::new();
    while let Some(node) = pending.pop() {
        reversed.push(node);
        below.clear();
        children(node, &mut below);
        pending.extend(below.iter().copied());
    }
    reversed.reverse();
    reversed
}

/// The value of a term with no variable, when it is a number.
#[implements("FR-356-AC-5")]
fn closed_constant(exp: &Exp, meter: &HybridCheck<'_>) -> Result<Option<Rational>> {
    let order = post_order(exp, |node, out| match node {
        Exp::Negate(a) => out.push(a),
        Exp::Arithmetic(_, a, b, _) => out.extend([&**a, &**b]),
        _ => {}
    });
    let mut done: Vec<Option<Rational>> = Vec::new();
    for node in order {
        let value = match node {
            Exp::Number(value) => Some(meter.copy(value)?),
            Exp::Negate(_) => match done.pop().flatten() {
                Some(a) => Some(meter.neg(&a)?),
                None => None,
            },
            Exp::Arithmetic(op, ..) => {
                let (b, a) = (done.pop().flatten(), done.pop().flatten());
                match (a, b) {
                    (Some(a), Some(b)) => match op {
                        ArithmeticOp::Add => Some(meter.add(&a, &b)?),
                        ArithmeticOp::Sub => Some(meter.sub(&a, &b)?),
                        ArithmeticOp::Mul => Some(meter.mul(&a, &b)?),
                        ArithmeticOp::Div if b.is_zero() => None,
                        ArithmeticOp::Div => Some(meter.div(&a, &b)?),
                    },
                    _ => None,
                }
            }
            _ => None,
        };
        done.push(value);
    }
    Ok(done.pop().flatten())
}

/// Whether `exp` is in the polynomial rate forms, collecting the variables
/// it reads.
#[implements("FR-356-AC-5")]
fn polynomial_form(
    exp: &Exp,
    reads: &mut BTreeSet<usize>,
    meter: &HybridCheck<'_>,
) -> Result<bool> {
    let mut pending = vec![exp];
    while let Some(node) = pending.pop() {
        match node {
            Exp::Number(_) => {}
            Exp::Variable(i) => {
                reads.insert(*i);
            }
            Exp::Negate(a) => pending.push(a),
            // A call's argument and result ranges are definedness conditions;
            // the value is the wrapped term's.
            Exp::Ranged { value, .. } => pending.push(value),
            Exp::Arithmetic(ArithmeticOp::Div, a, b, _) => {
                if !closed_constant(b, meter)?.is_some_and(|divisor| !divisor.is_zero()) {
                    return Ok(false);
                }
                pending.push(a);
            }
            Exp::Arithmetic(_, a, b, _) => pending.extend([&**a, &**b]),
            _ => return Ok(false),
        }
    }
    Ok(true)
}

/// `exp` as a polynomial in time, each variable read as `solved[i]`.
#[implements("FR-356-AC-5")]
fn as_poly<'s>(
    exp: &Exp,
    solved: impl Fn(usize) -> Option<&'s Poly>,
    meter: &HybridCheck<'_>,
) -> Result<Option<Poly>> {
    let order = post_order(exp, |node, out| match node {
        Exp::Negate(a) => out.push(a),
        Exp::Ranged { value, .. } => out.push(value),
        Exp::Arithmetic(ArithmeticOp::Div, a, _, _) => out.push(a),
        Exp::Arithmetic(_, a, b, _) => out.extend([&**a, &**b]),
        _ => {}
    });
    let mut done: Vec<Option<Poly>> = Vec::new();
    for node in order {
        let value = match node {
            Exp::Number(value) => Some(Poly::constant(meter.copy(value)?)),
            Exp::Variable(i) => solved(*i).map(|poly| poly.copy(meter)).transpose()?,
            Exp::Negate(_) => match done.pop().flatten() {
                Some(a) => Some(a.neg(meter)?),
                None => None,
            },
            Exp::Ranged { .. } => done.pop().flatten(),
            Exp::Arithmetic(ArithmeticOp::Div, _, b, _) => {
                let a = done.pop().flatten();
                match (closed_constant(b, meter)?, a) {
                    (Some(divisor), Some(a)) if !divisor.is_zero() => {
                        let inverse = meter.div(&one(), &divisor)?;
                        Some(a.scale(&inverse, meter)?)
                    }
                    _ => None,
                }
            }
            Exp::Arithmetic(op, ..) => {
                let (b, a) = (done.pop().flatten(), done.pop().flatten());
                match (a, b) {
                    (Some(a), Some(b)) => Some(match op {
                        ArithmeticOp::Add => a.add(&b, meter)?,
                        ArithmeticOp::Sub => a.sub(&b, meter)?,
                        ArithmeticOp::Mul => a.mul(&b, meter)?,
                        ArithmeticOp::Div => return Ok(None),
                    }),
                    _ => None,
                }
            }
            _ => None,
        };
        done.push(value);
    }
    Ok(done.pop().flatten())
}

/// `exp` as a polynomial in time, each variable read as `solved[i]`.
pub(crate) fn poly_of(exp: &Exp, solved: &[Poly], meter: &HybridCheck<'_>) -> Result<Option<Poly>> {
    as_poly(exp, |i| solved.get(i), meter)
}

impl Flow {
    /// The flow of `rates`, `rates[i]` the rate of variable `i`; `None` when
    /// it is not a polynomial flow.
    pub(crate) fn of(rates: Vec<Exp>, meter: &HybridCheck<'_>) -> Result<Option<Self>> {
        let mut reads = Vec::with_capacity(rates.len());
        for rate in &rates {
            let mut read = BTreeSet::new();
            if !polynomial_form(rate, &mut read, meter)? || read.iter().any(|i| *i >= rates.len()) {
                return Ok(None);
            }
            reads.push(read);
        }
        // Integrate each variable after every variable its rate reads; a
        // variable left over is on a cycle.
        let mut order = Vec::with_capacity(rates.len());
        let mut placed = vec![false; rates.len()];
        while order.len() < rates.len() {
            let Some(next) = (0..rates.len())
                .find(|&i| !placed[i] && reads[i].iter().all(|&j| placed[j] && j != i))
            else {
                return Ok(None);
            };
            placed[next] = true;
            order.push(next);
        }
        Ok(Some(Self { rates, order }))
    }

    /// The solution from `start` at local time 0, one polynomial in local
    /// time per variable.
    pub(crate) fn solve(&self, start: &[Rational], meter: &HybridCheck<'_>) -> Result<Vec<Poly>> {
        let mut solved: Vec<Option<Poly>> = (0..self.rates.len()).map(|_| None).collect();
        for &i in &self.order {
            let rate = as_poly(
                &self.rates[i],
                |j| solved.get(j).and_then(Option::as_ref),
                meter,
            )?
            .unwrap_or_else(|| {
                unreachable!("a polynomial flow's rate reads only solved variables")
            });
            let initial = match start.get(i) {
                Some(value) => meter.copy(value)?,
                None => super::trace::zero(),
            };
            solved[i] = Some(rate.integral(meter)?.add(&Poly::constant(initial), meter)?);
        }
        Ok(solved
            .into_iter()
            .map(|poly| poly.unwrap_or_else(Poly::zero))
            .collect())
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::deep::{negate_chain, on_small_stack, sum_chain, DEPTH};
    use super::super::{q, HybridReplayBounds};
    use super::*;

    /// TC-902: the closed constant, the polynomial form and the polynomial of
    /// 100,000-deep rates are read on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_rates_are_read_on_a_small_stack() {
        on_small_stack(|| {
            let bounds = HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&bounds);
            let expected = i64::try_from(DEPTH + 1).expect("the sum fits");
            assert_eq!(
                closed_constant(&sum_chain(DEPTH), &meter),
                Ok(Some(q(expected)))
            );
            assert_eq!(
                closed_constant(&negate_chain(DEPTH), &meter),
                Ok(Some(q(1)))
            );
            let mut reads = BTreeSet::new();
            assert_eq!(
                polynomial_form(&sum_chain(DEPTH), &mut reads, &meter),
                Ok(true)
            );
            assert!(reads.is_empty());
            let poly = as_poly(&sum_chain(DEPTH), |_| None, &meter)
                .expect("no stop")
                .expect("a polynomial");
            assert_eq!(poly, Poly::constant(q(expected)));
            let flow = Flow::of(vec![sum_chain(DEPTH)], &meter)
                .expect("no stop")
                .expect("a polynomial flow");
            assert_eq!(flow.rates.len(), 1);
        });
    }
}
