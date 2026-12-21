// SPDX-License-Identifier: AGPL-3.0-or-later
//! The interval reading a hybrid provider builds a certificate with: the
//! contractor, guarded parts and post images, the Picard condition and the
//! narrowed jump time are the functions FSpec FR-652's checker applies, so a
//! box a provider writes with them is a box the checker recomputes. One
//! evaluation of an expression over a box is one unit of the replay the
//! reader was given.

use filament_exact::{Integer, Rational};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridModel, CompareOp};
use ix_trace_rs::implements;

use super::super::expand::Exp;
use super::super::flow::{poly_of, Flow};
use super::super::interval::{Interval, Tri};
use super::super::poly::Poly;
use super::super::trace::zero;
use super::super::{HybridCheck, HybridReplayRefusal};
use super::flowpipe::narrowed_over;
use super::machine::{self, Machine, ModelX, Stop};

/// One interval per continuous variable of the model, in declaration order.
pub type HybridBox = Vec<Interval>;

/// Why a read stopped before it decided.
#[derive(Debug)]
pub enum ReadStop {
    /// A bound, the deadline, a cancellation or a fault of the checked model.
    Fault(HybridReplayRefusal),
}

impl From<Stop> for ReadStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Fault(fault) => Self::Fault(fault),
        }
    }
}

impl From<HybridReplayRefusal> for ReadStop {
    fn from(fault: HybridReplayRefusal) -> Self {
        Self::Fault(fault)
    }
}

type Read<T> = Result<T, ReadStop>;

/// The box of one-point intervals at `point`.
fn point_box(
    point: &[Rational],
    meter: &HybridCheck<'_>,
) -> Result<HybridBox, HybridReplayRefusal> {
    let mut bx = Vec::new();
    meter.growth(&mut bx, point.len())?;
    for value in point {
        bx.push(Interval::point(meter.copy(value)?, meter)?);
    }
    Ok(bx)
}

/// A copy of `values` under the check's bounds and storage.
fn copy_values(
    values: &[Rational],
    meter: &HybridCheck<'_>,
) -> Result<Vec<Rational>, HybridReplayRefusal> {
    let mut copied = Vec::new();
    meter.growth(&mut copied, values.len())?;
    for value in values {
        copied.push(meter.copy(value)?);
    }
    Ok(copied)
}

/// A transition that can fire from a box: its guarded part and post image.
#[derive(Debug)]
pub struct Fired {
    /// `Contract(guard, X)`.
    pub guarded: HybridBox,
    /// The reset's image of the guarded part, contracted by the target
    /// invariant.
    pub post: HybridBox,
}

/// The initial states of one initial entry as a box.
#[derive(Debug)]
pub struct InitialHull {
    /// `Hull(condition and invariant)`.
    pub hull: HybridBox,
    /// Whether the condition and the invariant are definitely defined over it.
    pub defined: bool,
}

/// A checked hybrid model read in interval arithmetic.
pub struct ModelReader<'g, 'w> {
    machine: Machine<'g, 'w>,
    mx: ModelX,
}

impl<'g, 'w> ModelReader<'g, 'w> {
    /// The reader of `model`, every expression expanded.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the expansion or a call cannot be
    /// expanded.
    pub fn new(
        graph: &'g SourceCheckedGraph,
        model: &CheckedHybridModel,
        meter: &'w HybridCheck<'w>,
    ) -> Read<Self> {
        let mut machine = Machine::new(graph, meter);
        let mx = machine.expand_model(model)?;
        Ok(Self { machine, mx })
    }

    /// The number of continuous variables.
    pub const fn variables(&self) -> usize {
        self.mx.n
    }

    /// The number of modes.
    pub fn modes(&self) -> usize {
        self.mx.modes.len()
    }

    /// The number of transitions of `mode`.
    pub fn transitions(&self, mode: usize) -> usize {
        self.mx.modes[mode].transitions.len()
    }

    /// The target mode of transition `transition` of `mode`.
    pub fn target(&self, mode: usize, transition: usize) -> usize {
        self.mx.modes[mode].transitions[transition].target
    }

    /// The number of initial entries.
    pub fn initial_entries(&self) -> usize {
        self.mx.initial.len()
    }

    /// The mode of initial entry `entry`.
    pub fn initial_mode(&self, entry: usize) -> usize {
        self.mx.initial[entry].0
    }

    /// `Hull(condition and invariant)` of initial entry `entry`; `None` when
    /// it is empty.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn initial_hull(&mut self, entry: usize) -> Read<Option<InitialHull>> {
        let (mode, condition) = &self.mx.initial[entry];
        let invariant = &self.mx.modes[*mode].invariant;
        let n = self.mx.n;
        let Some(hull) = self.machine.hull(&[condition, invariant], n)? else {
            return Ok(None);
        };
        let defined = self.machine.defined(condition, &hull)?.is_yes()
            && self.machine.defined(invariant, &hull)?.is_yes();
        Ok(Some(InitialHull { hull, defined }))
    }

    /// Whether `point` definitely satisfies and is definitely defined for
    /// initial entry `entry` and its mode's invariant.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn satisfies_initial(&mut self, entry: usize, point: &[Rational]) -> Read<bool> {
        let bx: HybridBox = point_box(point, self.machine.meter())?;
        let (mode, condition) = &self.mx.initial[entry];
        let invariant = &self.mx.modes[*mode].invariant;
        let (c, dc) = self.machine.reading(condition, &bx)?;
        let (i, di) = self.machine.reading(invariant, &bx)?;
        Ok(c == Tri::True && i == Tri::True && dc.is_yes() && di.is_yes())
    }

    /// The truth of `mode`'s invariant over `bx` and whether it is
    /// definitely defined there.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn invariant(&mut self, mode: usize, bx: &HybridBox) -> Read<(Tri, bool)> {
        let (tri, def) = self.machine.reading(&self.mx.modes[mode].invariant, bx)?;
        Ok((tri, def.is_yes()))
    }

    /// `Contract(Inv, bx)`, `None` when empty.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn contract_invariant(&mut self, mode: usize, bx: HybridBox) -> Read<Option<HybridBox>> {
        Ok(self
            .machine
            .contract(&[&self.mx.modes[mode].invariant], bx)?)
    }

    /// The rates of `mode` over `bx`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn rates(&mut self, mode: usize, bx: &HybridBox) -> Read<Vec<Interval>> {
        Ok(self.machine.rates(&self.mx.modes[mode], bx)?)
    }

    /// FSpec FR-652 rule `picard` for one step: every rate and the
    /// invariant definitely defined over `ap`, and the (contracted, for a
    /// contraction-admitted mode) tube of `bx` over `h` inside `ap`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn picard_holds(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        ap: &HybridBox,
        h: &Rational,
    ) -> Read<bool> {
        Ok(self.machine.picard_holds(&self.mx.modes[mode], bx, ap, h)?)
    }

    /// Whether every rate and the invariant of `mode` are definitely
    /// defined over `ap`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn flow_defined(&mut self, mode: usize, ap: &HybridBox) -> Read<bool> {
        let x = &self.mx.modes[mode];
        for exp in x.rates.iter().chain(std::iter::once(&x.invariant)) {
            if !self.machine.defined(exp, ap)?.is_yes() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// Whether every conditional of every rate of `mode` has its condition
    /// strictly decided over `ap` and, with `taken_only`, only the branch
    /// taken is read (FSpec FR-652 `witness-unique`).
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn rates_strictly_decided(
        &mut self,
        mode: usize,
        ap: &HybridBox,
        taken_only: bool,
    ) -> Read<bool> {
        for rate in &self.mx.modes[mode].rates {
            if !self.machine.strictly_decided(rate, ap, taken_only)? {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The advance of `bx` over `h` by the rates over `ap`, contracted by
    /// `mode`'s invariant; `None` when empty.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn next_box(
        &mut self,
        mode: usize,
        bx: &HybridBox,
        ap: &HybridBox,
        h: &Rational,
    ) -> Read<Option<HybridBox>> {
        let x = &self.mx.modes[mode];
        let rates = self.machine.rates(x, ap)?;
        let advanced = machine::advance(bx, h, &rates, self.machine.meter())?;
        Ok(self.machine.contract(&[&x.invariant], advanced)?)
    }

    /// Whether `guard` of transition `transition` of `mode` is definitely
    /// defined over `bx`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn guard_defined(&mut self, mode: usize, transition: usize, bx: &HybridBox) -> Read<bool> {
        let guard = &self.mx.modes[mode].transitions[transition].guard;
        Ok(self.machine.defined(guard, bx)?.is_yes())
    }

    /// The truth of the guard of transition `transition` of `mode` over
    /// `bx`, `Unknown` unless definitely defined there.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn guard_reading(&mut self, mode: usize, transition: usize, bx: &HybridBox) -> Read<Tri> {
        let guard = &self.mx.modes[mode].transitions[transition].guard;
        Ok(self.machine.reading(guard, bx)?.0)
    }

    /// Whether every reset of the transition is definitely defined over
    /// `guarded`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn resets_defined(
        &mut self,
        mode: usize,
        transition: usize,
        guarded: &HybridBox,
    ) -> Read<bool> {
        for (_, _, reset) in &self.mx.modes[mode].transitions[transition].resets {
            if !self.machine.defined(reset, guarded)?.is_yes() {
                return Ok(false);
            }
        }
        Ok(true)
    }

    /// The guarded part and post image of the transition when it can fire
    /// from `bx` (FSpec FR-652 "Guards").
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn fire(&mut self, mode: usize, transition: usize, bx: &HybridBox) -> Read<Option<Fired>> {
        let x = &self.mx.modes[mode].transitions[transition];
        let target = &self.mx.modes[x.target].invariant;
        Ok(self
            .machine
            .fire(x, bx, target)?
            .map(|(guarded, post)| Fired { guarded, post }))
    }

    /// FSpec FR-652's narrowed jump time of the transition from a dwell of
    /// `mode` whose first box is `first` and whose first step's start
    /// instants are `starts`: `None` when it does not apply, and
    /// `Some(None)` when it applies and is empty.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn narrowed_time(
        &mut self,
        mode: usize,
        transition: usize,
        first: &HybridBox,
        starts: &(Rational, Rational),
        horizon: &Rational,
    ) -> Read<Option<Option<Interval>>> {
        Ok(narrowed_over(
            &mut self.machine,
            &self.mx,
            mode,
            transition,
            first,
            starts,
            horizon,
        )?)
    }

    /// The solution of `mode`'s flow from the point `start` as one
    /// polynomial in time per variable, lowest coefficient first; `None`
    /// when the flow is not a polynomial flow (its rates depend on one
    /// another cyclically).
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn polynomial_solution(
        &self,
        mode: usize,
        start: &[Rational],
    ) -> Read<Option<Vec<Vec<Rational>>>> {
        let meter = self.machine.meter();
        let rates = &self.mx.modes[mode].rates;
        let mut copied = Vec::new();
        meter.growth(&mut copied, rates.len())?;
        for rate in rates {
            copied.push(rate.copy(meter)?);
        }
        let Some(flow) = Flow::of(copied, meter)? else {
            return Ok(None);
        };
        let solved = flow.solve(start, meter)?;
        let mut coefficients = Vec::new();
        meter.growth(&mut coefficients, solved.len())?;
        for poly in &solved {
            coefficients.push(copy_values(poly.coefficients(), meter)?);
        }
        Ok(Some(coefficients))
    }
}

/// `bx + [0, h] * rates` per variable.
///
/// # Errors
///
/// A stop of the check.
pub(crate) fn box_tube(
    bx: &HybridBox,
    h: &Rational,
    rates: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<HybridBox, HybridReplayRefusal> {
    machine::tube(bx, h, rates, meter)
}

/// `bx + h * rates` per variable.
///
/// # Errors
///
/// A stop of the check.
pub(crate) fn box_advance(
    bx: &HybridBox,
    h: &Rational,
    rates: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<HybridBox, HybridReplayRefusal> {
    machine::advance(bx, h, rates, meter)
}

/// The root of the nonnegative `value` when it is a perfect square. The
/// kernel has no integer square root, so the root is built bit by bit: the
/// largest `root` whose square is at most `value`, one power of two at a
/// time from the least power of two whose square exceeds it.
fn integer_root(
    value: &Integer,
    meter: &HybridCheck<'_>,
) -> Result<Option<Integer>, HybridReplayRefusal> {
    let n = meter.integer(value)?;
    let one = meter.rational_i64(1)?;
    let two = meter.rational_i64(2)?;
    let mut step = meter.copy(&one)?;
    while meter.compare(&meter.mul(&step, &step)?, &n)? != std::cmp::Ordering::Greater {
        step = meter.mul(&step, &two)?;
    }
    let mut root = zero();
    while step != one {
        step = meter.div(&step, &two)?;
        let candidate = meter.add(&root, &step)?;
        if meter.compare(&meter.mul(&candidate, &candidate)?, &n)? != std::cmp::Ordering::Greater {
            root = candidate;
        }
    }
    if meter.mul(&root, &root)? != n {
        return Ok(None);
    }
    meter.copy_integer(root.numerator()).map(Some)
}

fn rational_sqrt(
    value: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<Option<Rational>, HybridReplayRefusal> {
    if value.numerator().is_negative() {
        return Ok(None);
    }
    let (Some(numerator), Some(denominator)) = (
        integer_root(value.numerator(), meter)?,
        integer_root(value.denominator(), meter)?,
    ) else {
        return Ok(None);
    };
    meter.ratio(&numerator, &denominator).map(Some)
}

/// The rational roots of the polynomial with `coefficients` (lowest first):
/// 0 for the zero polynomial, none for a nonzero constant, and for degree 1
/// and 2 the roots that are rational; `None` above degree 2.
fn rational_roots(
    coefficients: &[Rational],
    meter: &HybridCheck<'_>,
) -> Result<Option<Vec<Rational>>, HybridReplayRefusal> {
    let mut c = coefficients;
    while let Some((last, rest)) = c.split_last() {
        if !last.is_zero() {
            break;
        }
        c = rest;
    }
    Ok(match c.len() {
        0 => Some(vec![zero()]),
        1 => Some(Vec::new()),
        2 => Some(vec![meter.div(&meter.neg(&c[0])?, &c[1])?]),
        3 => {
            let four = meter.rational_i64(4)?;
            let two = meter.rational_i64(2)?;
            let discriminant = meter.sub(
                &meter.mul(&c[1], &c[1])?,
                &meter.mul(&meter.mul(&four, &c[2])?, &c[0])?,
            )?;
            if discriminant.numerator().is_negative() {
                return Ok(Some(Vec::new()));
            }
            // A positive discriminant that is no square has irrational roots.
            let Some(root) = rational_sqrt(&discriminant, meter)? else {
                return Ok(None);
            };
            let scale = meter.mul(&two, &c[2])?;
            let minus_b = meter.neg(&c[1])?;
            let mut roots = vec![meter.div(&meter.add(&minus_b, &root)?, &scale)?];
            if !root.is_zero() {
                roots.push(meter.div(&meter.sub(&minus_b, &root)?, &scale)?);
            }
            Some(roots)
        }
        _ => None,
    })
}

#[implements("FR-356-AC-5")]
fn comparisons<'e>(exp: &'e Exp, out: &mut Vec<(&'e Exp, &'e Exp)>) {
    let mut pending = vec![exp];
    while let Some(node) = pending.pop() {
        match node {
            Exp::Compare(_, a, b) => out.push((a, b)),
            Exp::Negate(a) | Exp::Not(a) | Exp::Ranged { value: a, .. } => pending.push(a),
            Exp::Arithmetic(_, a, b, _) | Exp::Logic(_, a, b) => pending.extend([&**b, &**a]),
            Exp::Conditional(c, a, b, _) => pending.extend([&**b, &**a, &**c]),
            _ => {}
        }
    }
}

impl ModelReader<'_, '_> {
    /// The rational instants `t >= 0`, sorted, at which a comparison of the
    /// guard of transition `transition` of `mode` has a zero difference
    /// along `solution` (one polynomial in time per variable, lowest
    /// coefficient first): the instants at which the guard can change its
    /// truth. `None` when a difference has degree above 2 or is not a
    /// polynomial in time.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn guard_instants(
        &self,
        mode: usize,
        transition: usize,
        solution: &[Vec<Rational>],
    ) -> Read<Option<Vec<Rational>>> {
        let meter = self.machine.meter();
        let mut solved: Vec<Poly> = Vec::new();
        meter.growth(&mut solved, solution.len())?;
        for coefficients in solution {
            solved.push(Poly::new(copy_values(coefficients, meter)?));
        }
        let guard = &self.mx.modes[mode].transitions[transition].guard;
        let mut atoms = Vec::new();
        comparisons(guard, &mut atoms);
        let mut instants: Vec<Rational> = Vec::new();
        for (a, b) in atoms {
            let Some(left) = poly_of(a, &solved, meter)? else {
                return Ok(None);
            };
            let Some(right) = poly_of(b, &solved, meter)? else {
                return Ok(None);
            };
            let difference = left.sub(&right, meter)?;
            let Some(roots) = rational_roots(difference.coefficients(), meter)? else {
                return Ok(None);
            };
            for root in roots {
                if root.numerator().is_negative() {
                    continue;
                }
                // Kept sorted and free of repeats as it grows.
                let mut at = instants.len();
                let mut repeat = false;
                while at > 0 {
                    match meter.compare(&instants[at - 1], &root)? {
                        std::cmp::Ordering::Greater => at -= 1,
                        std::cmp::Ordering::Equal => {
                            repeat = true;
                            break;
                        }
                        std::cmp::Ordering::Less => break,
                    }
                }
                if !repeat {
                    meter.growth(&mut instants, 1)?;
                    instants.insert(at, root);
                }
            }
        }
        Ok(Some(instants))
    }

    /// The state a jump over transition `transition` of `mode` reaches from
    /// the point `pre`, when every reset conjunct is `x = e` with `e` a point
    /// over `pre`; `None` otherwise or when a reset is not defined there.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn reset_point(
        &mut self,
        mode: usize,
        transition: usize,
        pre: &[Rational],
    ) -> Read<Option<Vec<Rational>>> {
        let bx: HybridBox = point_box(pre, self.machine.meter())?;
        let x = &self.mx.modes[mode].transitions[transition];
        let mut post = copy_values(pre, self.machine.meter())?;
        for (variable, relation, value) in &x.resets {
            if *relation != CompareOp::Eq || !self.machine.defined(value, &bx)?.is_yes() {
                return Ok(None);
            }
            let found = self.machine.num(value, &bx)?;
            match (found.lower, found.upper) {
                (Some(low), Some(high)) if low == high => post[*variable] = low,
                _ => return Ok(None),
            }
        }
        Ok(Some(post))
    }

    /// The post-jump box a witness jump from `bx` over transition
    /// `transition` of `mode` needs: each `x = e` variable takes the value
    /// of `e` over `bx`, every other variable keeps its interval in `bx`;
    /// `None` when a reset is not an `=` conjunct or not defined over `bx`.
    ///
    /// # Errors
    ///
    /// [`ReadStop`] when a bound stops the read.
    pub fn reset_box(
        &mut self,
        mode: usize,
        transition: usize,
        bx: &HybridBox,
    ) -> Read<Option<HybridBox>> {
        let x = &self.mx.modes[mode].transitions[transition];
        let mut post = machine::copy_box(bx, self.machine.meter())?;
        for (variable, relation, value) in &x.resets {
            if *relation != CompareOp::Eq || !self.machine.defined(value, bx)?.is_yes() {
                return Ok(None);
            }
            post[*variable] = self.machine.num(value, bx)?;
        }
        Ok(Some(post))
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{on_small_stack, DEPTH};
    use super::*;
    use crate::hybrid_replay::q;

    /// TC-902: the comparisons of a 100,000-deep conjunction are collected
    /// in order on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn comparisons_of_a_deep_term_are_collected_on_a_small_stack() {
        on_small_stack(|| {
            let compare = || {
                Exp::Compare(
                    CompareOp::Lt,
                    Box::new(Exp::Variable(0)),
                    Box::new(Exp::Number(q(1))),
                )
            };
            let mut exp = compare();
            for _ in 0..DEPTH {
                exp = Exp::Logic(
                    fsl_semantics::check::LogicOp::And,
                    Box::new(exp),
                    Box::new(compare()),
                );
            }
            let mut out = Vec::new();
            comparisons(&exp, &mut out);
            assert_eq!(out.len(), DEPTH + 1);
        });
    }
}
