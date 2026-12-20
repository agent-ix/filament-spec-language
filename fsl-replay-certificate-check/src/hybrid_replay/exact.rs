// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 "Exact replay": FSpec FR-193 "Trace replay" exact checks 1 to 5
//! over a point trace through modes with polynomial flows, and the decisive
//! instant that makes a reproduced trace a `formula` or an
//! `undefined-evaluation` counterexample.

use fsl_replay_base::hybrid_replay::real::ExactRealExt as _;
use std::cmp::Ordering;
use std::collections::{BTreeMap, BTreeSet};
use std::{fmt, marker::PhantomData};

use filament_exact::Rational;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use fsl_semantics::check::{
    CheckedHybridClaim, CheckedHybridModel, CompareOp, HybridActivation, HybridClock,
    HybridFormula, HybridInterval, LogicOp,
};
use ix_trace_rs::implements;

use super::eval::{cells, cells_of, eval, Bi, Cell, Constant, Env, Ev, Evaluate};
use super::expand::{result_kind, Exp, Expander, ResultKind};
use super::flow::Flow;
use super::interval::Tri;
use super::poly::{one, Poly};
use super::poly2::{projection, Poly2};
use super::rat_func::RatFunc;
use super::real::ExactReal;
use super::section::Section;
use super::signal::{Piece, Signal, Span, Timeline, Window};
use super::trace::{before_pointer, jump_pointer, loop_pointer, state_pointer, zero};
use super::{
    ExactCheck, ExactGap, ExactReplay, ExpressionLocus, ExpressionSite, HybridCheck,
    HybridCounterexample, HybridCounterexampleKind, HybridReplayRefusal, HybridTrace, JsonPointer,
    UndefinedCause, UndefinedInstant,
};

mod activation;
mod cad;
mod joint;

use activation::Obligations;
use joint::Joint;

/// One state of a point trace: its time and point.
#[derive(Debug)]
struct Point {
    time: Rational,
    values: Vec<Rational>,
}

impl Point {
    fn polys(&self, meter: &HybridCheck<'_>) -> Result<Vec<Poly>, HybridReplayRefusal> {
        let mut polys = Vec::new();
        meter.growth(&mut polys, self.values.len())?;
        for value in &self.values {
            polys.push(Poly::constant(meter.copy(value)?));
        }
        Ok(polys)
    }

    fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let mut values = Vec::new();
        meter.growth(&mut values, self.values.len())?;
        for value in &self.values {
            values.push(meter.copy(value)?);
        }
        Ok(Self {
            time: meter.copy(&self.time)?,
            values,
        })
    }
}

/// A point trace: every state and every `before`, each a point.
struct PointTrace {
    states: Vec<(usize, Point)>,
    befores: Vec<Point>,
    transitions: Vec<usize>,
    end: Option<Point>,
}

impl PointTrace {
    /// The trace's points, when it is a point trace (FSpec FR-193 "Trace
    /// replay": `delta` 0, every jump carrying `before`, every interval a
    /// point).
    fn of(
        trace: &HybridTrace,
        meter: &HybridCheck<'_>,
    ) -> Result<Option<Self>, HybridReplayRefusal> {
        if trace.delta.as_ref().is_some_and(|delta| !delta.is_zero()) {
            return Ok(None);
        }
        let point = |time: &super::ExactInterval,
                     enclosure: &[super::ExactInterval]|
         -> Result<Option<Point>, HybridReplayRefusal> {
            let Some(time) = time.as_point() else {
                return Ok(None);
            };
            let mut values = Vec::new();
            meter.growth(&mut values, enclosure.len())?;
            for interval in enclosure {
                let Some(value) = interval.as_point() else {
                    return Ok(None);
                };
                values.push(meter.copy(value)?);
            }
            Ok(Some(Point {
                time: meter.copy(time)?,
                values,
            }))
        };
        let Some(start) = point(&trace.start.time, &trace.start.enclosure)? else {
            return Ok(None);
        };
        let mut states = vec![(trace.start.mode.get(), start)];
        let mut befores = Vec::with_capacity(trace.jumps.len());
        let mut transitions = Vec::with_capacity(trace.jumps.len());
        for jump in &trace.jumps {
            let Some(before) = jump.before.as_ref() else {
                return Ok(None);
            };
            let (Some(before), Some(state), Ok(transition)) = (
                point(&before.time, &before.enclosure)?,
                point(&jump.state.time, &jump.state.enclosure)?,
                usize::try_from(jump.transition),
            ) else {
                return Ok(None);
            };
            befores.push(before);
            states.push((jump.state.mode.get(), state));
            transitions.push(transition);
        }
        let end = match &trace.end {
            Some(end) => match point(&end.time, &end.enclosure)? {
                Some(end) => Some(end),
                None => return Ok(None),
            },
            None => None,
        };
        Ok(Some(Self {
            states,
            befores,
            transitions,
            end,
        }))
    }
}

/// An expression with no value, at a position of the replayed behaviour:
/// segment `segment` (the dwell from state `segment`, or the last state's
/// point), its instant `time`, `open` when it has no value just after
/// `time` only.
#[derive(Debug)]
struct Record {
    segment: usize,
    time: ExactReal,
    open: bool,
    state: usize,
    locus: ExpressionLocus,
    cause: UndefinedCause,
}

impl Record {
    fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        Ok(Self {
            segment: self.segment,
            time: self.time.copy(meter)?,
            open: self.open,
            state: self.state,
            locus: self.locus.clone(),
            cause: self.cause,
        })
    }

    fn before(&self, other: &Self, meter: &HybridCheck<'_>) -> Result<bool, HybridReplayRefusal> {
        let order = match self.segment.cmp(&other.segment) {
            Ordering::Equal => match self.time.compare(&other.time, meter)? {
                Ordering::Equal => self.open.cmp(&other.open),
                order => order,
            },
            order => order,
        };
        Ok(order == Ordering::Less)
    }
}

/// Where an undefined value is: its segment, instant, openness and state.
struct Place<'t> {
    segment: usize,
    time: &'t ExactReal,
    open: bool,
    state: usize,
}

#[derive(Default)]
struct Records(Option<Record>);

impl Records {
    /// Keep `record` when it is the earliest so far.
    fn keep(&mut self, record: Record, meter: &HybridCheck<'_>) -> Result<(), HybridReplayRefusal> {
        let earliest = match &self.0 {
            Some(kept) => record.before(kept, meter)?,
            None => true,
        };
        if earliest {
            self.0 = Some(record);
        }
        Ok(())
    }

    /// Keep the undefined value `value` at a cell.
    fn cell(
        &mut self,
        value: &Ev,
        place: Place<'_>,
        site: ExpressionSite,
        meter: &HybridCheck<'_>,
    ) -> Result<(), HybridReplayRefusal> {
        let Place {
            segment,
            time,
            open,
            state,
        } = place;
        if let Ev::Undefined { locus, cause } = value {
            self.keep(
                Record {
                    segment,
                    time: time.copy(meter)?,
                    open,
                    state,
                    locus: ExpressionLocus {
                        site,
                        term: locus.clone(),
                    },
                    cause: *cause,
                },
                meter,
            )?;
        }
        Ok(())
    }
}

/// A claim formula over expanded atoms.
pub(super) enum Formula {
    Atom(usize),
    Not(Box<Formula>),
    Logic(LogicOp, Box<Formula>, Box<Formula>),
    /// `eventually`/`always` (`past`: `once`/`historically`).
    Unary {
        window: Window,
        past: bool,
        universal: bool,
        operand: Box<Formula>,
    },
    /// `until`/`release` (`past`: `since`/`triggered`); `dual` for
    /// `release` and `triggered`.
    Binary {
        window: Window,
        past: bool,
        dual: bool,
        left: Box<Formula>,
        right: Box<Formula>,
    },
}

struct CopyFormula<'a, 'm, 'c>(PhantomData<&'a Formula>, &'m HybridCheck<'c>);

impl<'a> Fold for CopyFormula<'a, '_, '_> {
    type Node = &'a Formula;
    type Frame = (&'a Formula, Option<Window>);
    type Out = Formula;
    type Err = HybridReplayRefusal;

    #[implements("FR-356-AC-14")]
    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<Self::Frame, Self::Out>, Self::Err> {
        let window = match node {
            Formula::Unary { window, .. } | Formula::Binary { window, .. } => {
                Some(window.copy(self.1)?)
            }
            Formula::Atom(_) | Formula::Not(_) | Formula::Logic(..) => None,
        };
        match node {
            Formula::Atom(index) => return Ok(Entered::Done(Formula::Atom(*index))),
            Formula::Not(operand) | Formula::Unary { operand, .. } => kids.push(&**operand),
            Formula::Logic(_, left, right) | Formula::Binary { left, right, .. } => {
                kids.extend([&**left, &**right])
            }
        }
        Ok(Entered::Open((node, window)))
    }

    #[implements("FR-356-AC-14")]
    fn exit(
        &mut self,
        (node, window): Self::Frame,
        kids: &mut [Self::Out],
    ) -> Result<Self::Out, Self::Err> {
        let mut kids = kids
            .iter_mut()
            .map(|kid| std::mem::replace(kid, Formula::Atom(0)));
        let mut next = || Box::new(kids.next().expect("each formula operand was copied"));
        Ok(match node {
            Formula::Atom(_) => unreachable!("atoms finish on entry"),
            Formula::Not(_) => Formula::Not(next()),
            Formula::Logic(op, ..) => Formula::Logic(*op, next(), next()),
            Formula::Unary {
                past, universal, ..
            } => Formula::Unary {
                window: window.expect("a unary frame copied its window before its operand"),
                past: *past,
                universal: *universal,
                operand: next(),
            },
            Formula::Binary { past, dual, .. } => Formula::Binary {
                window: window.expect("a binary frame copied its window before its operands"),
                past: *past,
                dual: *dual,
                left: next(),
                right: next(),
            },
        })
    }
}

impl Formula {
    /// A copy under the check's bounds and storage, built without
    /// recursion.
    #[implements("FR-356-AC-14")]
    pub(super) fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        fold(&mut CopyFormula(PhantomData, meter), self)
    }
}

impl fmt::Debug for Formula {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |node| match node {
            Self::Atom(index) => DebugNode::tuple("Atom", [DebugField::Value(index)]),
            Self::Not(operand) => DebugNode::tuple("Not", [DebugField::Node(&**operand)]),
            Self::Logic(op, left, right) => DebugNode::tuple(
                "Logic",
                [
                    DebugField::Value(op),
                    DebugField::Node(&**left),
                    DebugField::Node(&**right),
                ],
            ),
            Self::Unary {
                window,
                past,
                universal,
                operand,
            } => DebugNode::record(
                "Unary",
                [
                    ("window", DebugField::Value(window)),
                    ("past", DebugField::Value(past)),
                    ("universal", DebugField::Value(universal)),
                    ("operand", DebugField::Node(&**operand)),
                ],
            ),
            Self::Binary {
                window,
                past,
                dual,
                left,
                right,
            } => DebugNode::record(
                "Binary",
                [
                    ("window", DebugField::Value(window)),
                    ("past", DebugField::Value(past)),
                    ("dual", DebugField::Value(dual)),
                    ("left", DebugField::Node(&**left)),
                    ("right", DebugField::Node(&**right)),
                ],
            ),
        })
    }
}

#[cfg(test)]
mod owned_operation_tests;

impl Drop for Formula {
    fn drop(&mut self) {
        filament_walk::drop_children(self, Self::take_children);
    }
}

impl Formula {
    /// Move the formulas nested directly under `self` onto `out`, leaving
    /// an atom in their place (the iterative drop of FR-356-AC-8).
    fn take_children(&mut self, out: &mut Vec<Self>) {
        let mut take =
            |child: &mut Box<Self>| out.push(std::mem::replace(&mut **child, Self::Atom(0)));
        match self {
            Self::Atom(_) => {}
            Self::Not(f) | Self::Unary { operand: f, .. } => take(f),
            Self::Logic(_, a, b)
            | Self::Binary {
                left: a, right: b, ..
            } => {
                take(a);
                take(b);
            }
        }
    }

    /// The subformulas of `self` with each one after its operands, left
    /// before right: a fold reads the results of a node's operands off its
    /// own stack in that order, with no native recursion (FR-356-AC-5).
    #[implements("FR-356-AC-5")]
    pub(super) fn post_order(&self) -> Vec<&Self> {
        let mut pending = vec![self];
        let mut reversed = Vec::new();
        while let Some(node) = pending.pop() {
            reversed.push(node);
            match node {
                Self::Atom(_) => {}
                Self::Not(f) | Self::Unary { operand: f, .. } => pending.push(f),
                Self::Logic(_, a, b)
                | Self::Binary {
                    left: a, right: b, ..
                } => pending.extend([a.as_ref(), b.as_ref()]),
            }
        }
        reversed.reverse();
        reversed
    }
}

/// A lasso's period in clock units: from `onset` on, a signal repeats with
/// `period`.
#[derive(Debug)]
struct Period {
    onset: Rational,
    period: Rational,
}

fn window(
    interval: Option<&HybridInterval>,
    meter: &HybridCheck<'_>,
) -> Result<Window, HybridReplayRefusal> {
    Ok(match interval {
        None => Window {
            lower: zero(),
            lower_open: false,
            upper: None,
            upper_open: false,
        },
        Some(interval) => Window {
            lower: meter.copy(&interval.lower)?,
            lower_open: interval.lower_open,
            upper: interval.upper.as_ref().map(|q| meter.copy(q)).transpose()?,
            upper_open: interval.upper_open,
        },
    })
}

pub(super) struct Converter<'x, 'g> {
    expander: &'x mut Expander<'g>,
    meter: &'x HybridCheck<'x>,
    atoms: Vec<Exp>,
    period: Option<Period>,
}

impl<'x, 'g> Converter<'x, 'g> {
    /// A converter of a claim formula with no lasso.
    pub(super) fn new(expander: &'x mut Expander<'g>, meter: &'x HybridCheck<'x>) -> Self {
        Self {
            expander,
            meter,
            atoms: Vec::new(),
            period: None,
        }
    }

    /// The atoms converted so far, in formula pre-order.
    pub(super) fn into_atoms(self) -> Vec<Exp> {
        self.atoms
    }
}

impl Converter<'_, '_> {
    /// `formula` over expanded atoms, and the clock from which its signal
    /// repeats on a lasso. On a lasso, an unbounded future window reads a
    /// bounded one that covers a whole period past its operand's onset,
    /// which reads the same positions' values.
    #[implements("FR-356-AC-5")]
    pub(super) fn convert(
        &mut self,
        formula: &HybridFormula,
    ) -> Result<(Formula, Rational), HybridReplayRefusal> {
        /// One step of the explicit work stack: enter a node (schedule its
        /// operands) or leave it (combine their results).
        enum Step<'f> {
            Enter(&'f HybridFormula),
            Leave(&'f HybridFormula),
        }
        let mut work = vec![Step::Enter(formula)];
        let mut done: Vec<(Formula, Rational)> = Vec::new();
        while let Some(step) = work.pop() {
            match step {
                Step::Enter(node) => match node {
                    HybridFormula::Holds(term) => {
                        let exp = self.expander.term(term, self.meter)?;
                        self.atoms.push(exp);
                        let onset = match &self.period {
                            Some(p) => self.meter.copy(&p.onset)?,
                            None => zero(),
                        };
                        done.push((Formula::Atom(self.atoms.len() - 1), onset));
                    }
                    HybridFormula::Not(f)
                    | HybridFormula::Always(_, f)
                    | HybridFormula::Eventually(_, f)
                    | HybridFormula::Historically(_, f)
                    | HybridFormula::Once(_, f) => {
                        work.push(Step::Leave(node));
                        work.push(Step::Enter(f));
                    }
                    HybridFormula::Logic(_, a, b)
                    | HybridFormula::Until(_, a, b)
                    | HybridFormula::Release(_, a, b)
                    | HybridFormula::Since(_, a, b)
                    | HybridFormula::Triggered(_, a, b) => {
                        work.push(Step::Leave(node));
                        work.push(Step::Enter(b));
                        work.push(Step::Enter(a));
                    }
                },
                Step::Leave(node) => match node {
                    HybridFormula::Holds(_) => {}
                    HybridFormula::Not(_) => {
                        let (f, onset) = done.pop().expect("an operand result");
                        done.push((Formula::Not(Box::new(f)), onset));
                    }
                    HybridFormula::Logic(op, ..) => {
                        let (b, onset_b) = done.pop().expect("a right result");
                        let (a, onset_a) = done.pop().expect("a left result");
                        done.push((
                            Formula::Logic(*op, Box::new(a), Box::new(b)),
                            self.meter.max(&onset_a, &onset_b)?,
                        ));
                    }
                    HybridFormula::Always(i, _)
                    | HybridFormula::Eventually(i, _)
                    | HybridFormula::Historically(i, _)
                    | HybridFormula::Once(i, _) => {
                        let past = matches!(
                            node,
                            HybridFormula::Historically(..) | HybridFormula::Once(..)
                        );
                        let universal = matches!(
                            node,
                            HybridFormula::Always(..) | HybridFormula::Historically(..)
                        );
                        let (operand, inner) = done.pop().expect("an operand result");
                        let (window, onset) =
                            self.bound(window(i.as_ref(), self.meter)?, inner, past, self.meter)?;
                        done.push((
                            Formula::Unary {
                                window,
                                past,
                                universal,
                                operand: Box::new(operand),
                            },
                            onset,
                        ));
                    }
                    HybridFormula::Until(i, ..)
                    | HybridFormula::Release(i, ..)
                    | HybridFormula::Since(i, ..)
                    | HybridFormula::Triggered(i, ..) => {
                        let past = matches!(
                            node,
                            HybridFormula::Since(..) | HybridFormula::Triggered(..)
                        );
                        let dual = matches!(
                            node,
                            HybridFormula::Release(..) | HybridFormula::Triggered(..)
                        );
                        let (right, onset_b) = done.pop().expect("a right result");
                        let (left, onset_a) = done.pop().expect("a left result");
                        let (window, onset) = self.bound(
                            window(i.as_ref(), self.meter)?,
                            self.meter.max(&onset_a, &onset_b)?,
                            past,
                            self.meter,
                        )?;
                        done.push((
                            Formula::Binary {
                                window,
                                past,
                                dual,
                                left: Box::new(left),
                                right: Box::new(right),
                            },
                            onset,
                        ));
                    }
                },
            }
        }
        Ok(done.pop().expect("the root's result"))
    }

    /// The window an operator reads on a lasso, and its output's onset.
    fn bound(
        &self,
        mut window: Window,
        inner: Rational,
        past: bool,
        meter: &HybridCheck<'_>,
    ) -> Result<(Window, Rational), HybridReplayRefusal> {
        let Some(period) = &self.period else {
            return Ok((window, zero()));
        };
        if past {
            let onset = match &window.upper {
                Some(upper) => meter.add(&inner, upper)?,
                None => meter.add(&meter.add(&inner, &window.lower)?, &period.period)?,
            };
            return Ok((window, onset));
        }
        if window.upper.is_none() {
            window.upper = Some(meter.add(&meter.add(&window.lower, &inner)?, &period.period)?);
            window.upper_open = false;
        }
        Ok((window, inner))
    }
}

/// The latest clock offset past a position whose state `formula` reads, its
/// future windows all bounded.
#[implements("FR-356-AC-5")]
fn reach(formula: &Formula, meter: &HybridCheck<'_>) -> Result<Rational, HybridReplayRefusal> {
    let positive = |q: Rational| meter.max(&q, &zero());
    let upper = |window: &Window| match &window.upper {
        Some(upper) => meter.copy(upper),
        None => Ok(zero()),
    };
    let mut done: Vec<Rational> = Vec::new();
    for node in formula.post_order() {
        let value = match node {
            Formula::Atom(_) => zero(),
            Formula::Not(_) => done.pop().expect("an operand"),
            Formula::Logic(..) => {
                let (b, a) = (done.pop().expect("right"), done.pop().expect("left"));
                meter.max(&a, &b)?
            }
            Formula::Unary { window, past, .. } => {
                let operand = done.pop().expect("an operand");
                if *past {
                    positive(meter.sub(&operand, &window.lower)?)?
                } else {
                    meter.add(&upper(window)?, &operand)?
                }
            }
            Formula::Binary { window, past, .. } => {
                let (right, left) = (done.pop().expect("right"), done.pop().expect("left"));
                if *past {
                    meter.max(&left, &positive(meter.sub(&right, &window.lower)?)?)?
                } else {
                    meter.add(&upper(window)?, &meter.max(&left, &right)?)?
                }
            }
        };
        done.push(value);
    }
    Ok(done.pop().expect("the root's reach"))
}

/// One known segment of the claim's positions.
#[derive(Debug)]
struct ClaimSegment {
    span: Span,
    values: Vec<Poly>,
    /// The dwell-timeline segment the positions are in.
    segment: usize,
    /// The trace state the positions belong to.
    state: usize,
    /// Under `model-steps`, the state's time: a position's clock counts
    /// positions there.
    time: Option<Rational>,
}

impl ClaimSegment {
    fn copy(&self, meter: &HybridCheck<'_>) -> Result<Self, HybridReplayRefusal> {
        let mut values = Vec::new();
        meter.growth(&mut values, self.values.len())?;
        for value in &self.values {
            values.push(value.copy(meter)?);
        }
        Ok(Self {
            span: self.span.copy(meter)?,
            values,
            segment: self.segment,
            state: self.state,
            time: self.time.as_ref().map(|q| meter.copy(q)).transpose()?,
        })
    }
}

/// A cut of the replayed behaviour: the positions up to an instant of a
/// dwell-timeline segment, the instant included when `inclusive`.
#[derive(Debug)]
struct Cut {
    segment: usize,
    time: ExactReal,
    inclusive: bool,
}

struct Claim<'c> {
    claim: &'c CheckedHybridClaim,
    formula: Formula,
    atoms: Vec<Exp>,
    guard: Option<Exp>,
    captures: Vec<Exp>,
    /// Set for an `on each` claim under `model-time` whose obligations read
    /// the activation position's state, decided obligation by obligation.
    each: Option<Obligations>,
}

fn substitute(
    exp: &Exp,
    posts: &[Option<Exp>],
    meter: &HybridCheck<'_>,
) -> Result<Exp, HybridReplayRefusal> {
    exp.map_variables(
        &|i| match posts.get(i) {
            Some(Some(post)) => post.copy(meter).map(Some),
            _ => Ok(None),
        },
        meter,
    )
}

fn rational_of(
    value: &RatFunc,
    meter: &HybridCheck<'_>,
) -> Result<Option<Rational>, HybridReplayRefusal> {
    let (Some(numerator), Some(denominator)) = (
        value.numerator.as_constant(meter)?,
        value.denominator.as_constant(meter)?,
    ) else {
        return Ok(None);
    };
    meter.div(&numerator, &denominator).map(Some)
}

/// The replay's state: the model, the trace's points, and every
/// expression it evaluates, expanded.
struct Replay<'m, 'x, 'g> {
    model: &'m CheckedHybridModel,
    expander: &'x mut Expander<'g>,
    meter: &'x HybridCheck<'x>,
    points: PointTrace,
    flows: BTreeMap<usize, Flow>,
    invariants: BTreeMap<usize, Exp>,
    records: Records,
}

impl Replay<'_, '_, '_> {
    fn invariant(&self, mode: usize) -> &Exp {
        self.invariants
            .get(&mode)
            .unwrap_or_else(|| unreachable!("every visited mode's invariant is expanded"))
    }

    fn point_value(
        exp: &Exp,
        point: &Point,
        meter: &HybridCheck<'_>,
    ) -> Result<Ev, HybridReplayRefusal> {
        let variables = point.polys(meter)?;
        let env = Env {
            variables: &variables,
            captures: &[],
            activation: &[],
        };
        eval(
            exp,
            &env,
            &ExactReal::Rational(meter.copy(&point.time)?),
            &mut Vec::new(),
            meter,
        )
    }

    /// The `n`-th state's point.
    fn state(&self, k: usize) -> &(usize, Point) {
        &self.points.states[k]
    }

    /// Check 1.
    fn initial(&mut self) -> Result<bool, HybridReplayRefusal> {
        let mode = self.state(0).0;
        let start = self.state(0).1.copy(self.meter)?;
        if !start.time.is_zero() {
            return Ok(false);
        }
        let invariant = Self::point_value(self.invariant(mode), &start, self.meter)?;
        let mut undefined: Option<(Ev, ExpressionSite)> = None;
        let mut satisfied = false;
        for (entry, initial) in self.model.initial.iter().enumerate() {
            if initial.mode.get() != mode {
                continue;
            }
            let condition = self.expander.term(&initial.condition, self.meter)?;
            let condition = Self::point_value(&condition, &start, self.meter)?;
            match (&condition, &invariant) {
                (Ev::Boolean(true), Ev::Boolean(true)) => {
                    satisfied = true;
                    undefined = None;
                    break;
                }
                (Ev::Boolean(false), _) | (_, Ev::Boolean(false)) => {}
                (Ev::Undefined { .. }, _) => {
                    satisfied = true;
                    if undefined.is_none() {
                        undefined = Some((
                            condition.copy(self.meter)?,
                            ExpressionSite::Initial { entry },
                        ));
                    }
                }
                (_, Ev::Undefined { .. }) => {
                    satisfied = true;
                    if undefined.is_none() {
                        undefined = Some((
                            invariant.copy(self.meter)?,
                            ExpressionSite::Invariant { mode },
                        ));
                    }
                }
                (Ev::Number(_), _) | (_, Ev::Number(_)) => {
                    return Err(ExactGap::IllKindedTerm.into());
                }
            }
        }
        if let Some((value, site)) = undefined {
            self.records.cell(
                &value,
                Place {
                    segment: 0,
                    time: &ExactReal::Rational(self.meter.copy(&start.time)?),
                    open: false,
                    state: 0,
                },
                site,
                self.meter,
            )?;
        }
        Ok(satisfied)
    }

    /// The dwell from state `k`: its span and its solution in absolute
    /// time.
    fn dwell(&self, k: usize) -> Result<(Rational, Rational, Vec<Poly>), HybridReplayRefusal> {
        let (mode, state) = self.state(k);
        let before = self
            .points
            .befores
            .get(k)
            .or(self.points.end.as_ref())
            .unwrap_or_else(|| unreachable!("a replayed dwell has an endpoint"));
        let flow = self
            .flows
            .get(mode)
            .unwrap_or_else(|| unreachable!("every dwelled mode has a flow"));
        let solution = flow
            .solve(&state.values, self.meter)?
            .into_iter()
            .map(|poly| poly.shifted(&state.time, self.meter))
            .collect::<Result<Vec<_>, _>>()?;
        Ok((
            self.meter.copy(&state.time)?,
            self.meter.copy(&before.time)?,
            solution,
        ))
    }

    /// Check 2 for the dwell from state `k`.
    fn dwell_holds(&mut self, k: usize) -> Result<bool, HybridReplayRefusal> {
        let (low, high, solution) = self.dwell(k)?;
        if self.meter.compare(&high, &low)? == Ordering::Less {
            return Ok(false);
        }
        let before = self
            .points
            .befores
            .get(k)
            .or(self.points.end.as_ref())
            .unwrap_or_else(|| unreachable!("a replayed dwell has an endpoint"));
        for (poly, value) in solution.iter().zip(&before.values) {
            if poly.eval(&high, self.meter)? != *value {
                return Ok(false);
            }
        }
        let mode = self.state(k).0;
        let rates = &self.flows[&mode].rates;
        let mut exps = Vec::new();
        self.meter.growth(&mut exps, rates.len() + 1)?;
        exps.push(self.invariant(mode).copy(self.meter)?);
        for rate in rates {
            exps.push(rate.copy(self.meter)?);
        }
        let env = Env {
            variables: &solution,
            captures: &[],
            activation: &[],
        };
        let cells = cells(
            &exps,
            &env,
            &ExactReal::Rational(low),
            &ExactReal::Rational(high),
            true,
            self.meter,
        )?;
        for cell in &cells {
            for (position, value) in cell.values.iter().enumerate() {
                if position == 0 {
                    match value {
                        Ev::Boolean(false) => return Ok(false),
                        Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                        Ev::Boolean(true) | Ev::Undefined { .. } => {}
                    }
                }
                let site = if position == 0 {
                    ExpressionSite::Invariant { mode }
                } else {
                    ExpressionSite::Rate {
                        mode,
                        variable: position - 1,
                    }
                };
                self.records.cell(
                    value,
                    Place {
                        segment: k,
                        time: &cell.low,
                        open: !cell.point,
                        state: k,
                    },
                    site,
                    self.meter,
                )?;
            }
        }
        Ok(true)
    }

    /// Check 3 for jump `k`.
    fn jump_holds(&mut self, k: usize) -> Result<bool, HybridReplayRefusal> {
        let model = self.model;
        let mode = self.state(k).0;
        let transition_index = self.points.transitions[k];
        let transition = &model.modes[mode].transitions[transition_index];
        let before = self.points.befores[k].copy(self.meter)?;
        let target = self.state(k + 1).0;
        let reached = self.state(k + 1).1.copy(self.meter)?;
        let at = ExactReal::Rational(self.meter.copy(&before.time)?);
        let guard = self.expander.term(&transition.guard, self.meter)?;
        match Self::point_value(&guard, &before, self.meter)? {
            Ev::Boolean(false) => return Ok(false),
            Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
            value => self.records.cell(
                &value,
                Place {
                    segment: k,
                    time: &at,
                    open: false,
                    state: k,
                },
                ExpressionSite::Guard {
                    mode,
                    transition: transition_index,
                },
                self.meter,
            )?,
        }
        if reached.time != before.time {
            return Ok(false);
        }
        let mut constrained = vec![false; model.variables.len()];
        for (constraint, reset) in transition.resets.iter().enumerate() {
            let variable = reset.variable.get();
            constrained[variable] = true;
            let value = self.expander.term(&reset.value, self.meter)?;
            match Self::point_value(&value, &before, self.meter)? {
                Ev::Number(value) => {
                    let value = rational_of(&value, self.meter)?.ok_or(ExactGap::IllKindedTerm)?;
                    let order = self.meter.compare(&reached.values[variable], &value)?;
                    let holds = match reset.relation {
                        CompareOp::Eq => order == Ordering::Equal,
                        CompareOp::Ne => order != Ordering::Equal,
                        CompareOp::Lt => order == Ordering::Less,
                        CompareOp::Le => order != Ordering::Greater,
                        CompareOp::Ge => order != Ordering::Less,
                        CompareOp::Gt => order == Ordering::Greater,
                    };
                    if !holds {
                        return Ok(false);
                    }
                }
                Ev::Boolean(_) => return Err(ExactGap::IllKindedTerm.into()),
                undefined @ Ev::Undefined { .. } => self.records.cell(
                    &undefined,
                    Place {
                        segment: k,
                        time: &at,
                        open: false,
                        state: k,
                    },
                    ExpressionSite::Reset {
                        mode,
                        transition: transition_index,
                        constraint,
                    },
                    self.meter,
                )?,
            }
        }
        if constrained
            .iter()
            .zip(before.values.iter().zip(&reached.values))
            .any(|(constrained, (before, after))| !constrained && before != after)
        {
            return Ok(false);
        }
        match Self::point_value(
            &self.invariant(target).copy(self.meter)?,
            &reached,
            self.meter,
        )? {
            Ev::Boolean(false) => Ok(false),
            Ev::Number(_) => Err(ExactGap::IllKindedTerm.into()),
            value => {
                self.records.cell(
                    &value,
                    Place {
                        segment: k + 1,
                        time: &at,
                        open: false,
                        state: k + 1,
                    },
                    ExpressionSite::Invariant { mode: target },
                    self.meter,
                )?;
                Ok(true)
            }
        }
    }

    /// Under `model-steps`, state `k`'s position at clock `clock`.
    fn step_segment(&self, k: usize, clock: Rational) -> Result<ClaimSegment, HybridReplayRefusal> {
        let (_, point) = self.state(k);
        let at: ExactReal = clock.into();
        Ok(ClaimSegment {
            span: Span {
                low: at.copy(self.meter)?,
                high: at,
                high_closed: true,
            },
            values: point.polys(self.meter)?,
            segment: k,
            state: k,
            time: Some(self.meter.copy(&point.time)?),
        })
    }

    /// Under `model-time`, the dwell from state `k`, `shift` seconds later.
    fn dwell_segment(
        &self,
        k: usize,
        shift: &Rational,
    ) -> Result<ClaimSegment, HybridReplayRefusal> {
        let (low, high, solution) = self.dwell(k)?;
        Ok(ClaimSegment {
            span: Span {
                low: self.meter.add(&low, shift)?.into(),
                high: self.meter.add(&high, shift)?.into(),
                high_closed: true,
            },
            values: solution
                .iter()
                .map(|p| p.shifted(shift, self.meter))
                .collect::<Result<Vec<_>, _>>()?,
            segment: k,
            state: k,
            time: None,
        })
    }

    /// The claim's known positions, and the clock value the unknown tail
    /// starts at: the whole finite trace, or, on a lasso, its periodic
    /// behaviour unrolled past `horizon` clock units.
    fn claim_segments(
        &mut self,
        clock: HybridClock,
        lasso: Option<usize>,
        horizon: &Rational,
    ) -> Result<(Vec<ClaimSegment>, ExactReal), HybridReplayRefusal> {
        let n = self.points.befores.len();
        let steps = clock == HybridClock::ModelSteps;
        let meter = self.meter;
        let count = |k: usize| meter.rational_usize(k);
        let mut segments = Vec::new();
        for k in 0..n {
            meter.visit()?;
            segments.push(if steps {
                self.step_segment(k, count(k)?)?
            } else {
                self.dwell_segment(k, &zero())?
            });
        }
        let Some(loop_to) = lasso else {
            meter.visit()?;
            if steps {
                segments.push(self.step_segment(n, count(n)?)?);
                return Ok((segments, count(n + 1)?.into()));
            }
            if self.points.end.is_some() {
                segments.push(self.dwell_segment(n, &zero())?);
                let end = self
                    .points
                    .end
                    .as_ref()
                    .unwrap_or_else(|| unreachable!("the end branch has an endpoint"));
                return Ok((segments, meter.copy(&end.time)?.into()));
            }
            let (_, last) = self.state(n);
            let at: ExactReal = meter.copy(&last.time)?.into();
            segments.push(ClaimSegment {
                span: Span {
                    low: at.copy(meter)?,
                    high: at.copy(meter)?,
                    high_closed: true,
                },
                values: last.polys(meter)?,
                segment: n,
                state: n,
                time: None,
            });
            return Ok((segments, at));
        };
        let period = if steps {
            count(n - loop_to)?
        } else {
            meter.sub(&self.state(n).1.time, &self.state(loop_to).1.time)?
        };
        let enough: ExactReal = meter.add(horizon, &period)?.into();
        let mut copy = 1_usize;
        loop {
            let shift = meter.mul(&period, &count(copy)?)?;
            for k in loop_to..n {
                meter.visit()?;
                segments.push(if steps {
                    self.step_segment(k, meter.add(&count(k)?, &shift)?)?
                } else {
                    self.dwell_segment(k, &shift)?
                });
            }
            let end = match segments.last() {
                Some(segment) => segment.span.high.copy(meter)?,
                None => zero().into(),
            };
            if end.compare(&enough, meter)? == Ordering::Greater {
                return Ok((segments, end.shifted(&one(), meter)?));
            }
            copy += 1;
        }
    }
}

/// `segments` cut at `cut`, and the clock value the unknown tail starts at.
fn cut_segments(
    segments: &[ClaimSegment],
    cut: &Cut,
    steps: bool,
    meter: &HybridCheck<'_>,
) -> Result<(Vec<ClaimSegment>, ExactReal), HybridReplayRefusal> {
    let mut kept = Vec::new();
    for segment in segments {
        if segment.segment > cut.segment {
            break;
        }
        if segment.segment < cut.segment {
            kept.push(segment.copy(meter)?);
            continue;
        }
        if steps {
            let time: ExactReal = match &segment.time {
                Some(time) => meter.copy(time)?.into(),
                None => zero().into(),
            };
            let order = time.compare(&cut.time, meter)?;
            if order == Ordering::Less || (order == Ordering::Equal && cut.inclusive) {
                kept.push(segment.copy(meter)?);
            }
            break;
        }
        let mut cut_segment = segment.copy(meter)?;
        let against_high = cut.time.compare(&segment.span.high, meter)?;
        if against_high == Ordering::Less || (against_high == Ordering::Equal && !cut.inclusive) {
            if !cut.inclusive && cut.time.compare(&segment.span.low, meter)? == Ordering::Equal {
                break;
            }
            cut_segment.span.high = cut.time.copy(meter)?;
            cut_segment.span.high_closed = cut.inclusive;
        }
        kept.push(cut_segment);
        break;
    }
    let tail = if steps {
        meter.rational_usize(kept.len())?.into()
    } else {
        cut.time.copy(meter)?
    };
    Ok((kept, tail))
}

impl Claim<'_> {
    /// The claim's value over `segments`, keeping each undefined atom.
    fn value(
        &self,
        segments: &[ClaimSegment],
        tail: ExactReal,
        meter: &HybridCheck<'_>,
        records: &mut Records,
    ) -> Result<Tri, HybridReplayRefusal> {
        if let Some(obligations) = &self.each {
            return self.each_time(obligations, segments, &tail, meter, records);
        }
        let mut spans = Vec::new();
        meter.growth(&mut spans, segments.len())?;
        for segment in segments {
            spans.push(segment.span.copy(meter)?);
        }
        let timeline = Timeline {
            spans,
            tail: Some(tail),
        };
        match &self.claim.activation {
            HybridActivation::Each { .. } if self.claim.clock == HybridClock::ModelSteps => {
                let mut claim = Tri::True;
                for (j, segment) in segments.iter().enumerate() {
                    let mut activation = Vec::new();
                    meter.growth(&mut activation, segment.values.len())?;
                    for value in &segment.values {
                        activation.push(value.copy(meter)?);
                    }
                    let Some(captures) = self.captures(segment, &activation, records, meter)?
                    else {
                        continue;
                    };
                    let guard = match &self.guard {
                        None => Tri::True,
                        Some(guard) => self.point_truth(
                            guard,
                            segment,
                            (&captures, &activation),
                            records,
                            ExpressionSite::Activation,
                            meter,
                        )?,
                    };
                    if guard == Tri::False {
                        continue;
                    }
                    let signal = self.formula_signal(
                        &timeline,
                        segments,
                        &captures,
                        &activation,
                        records,
                        meter,
                    )?;
                    let body = Timeline::value(&signal, j, &segment.span.low, meter)?;
                    claim = claim.and(guard.not().or(body));
                }
                Ok(claim)
            }
            HybridActivation::Each { .. } | HybridActivation::Origin => {
                let Some(first) = segments.first() else {
                    return Ok(Tri::Unknown);
                };
                // The captures read the state at the first position, not
                // the dwell's solution.
                let mut here = first.copy(meter)?;
                if let Some(at) = first.span.low.as_rational() {
                    let mut values = Vec::new();
                    meter.growth(&mut values, first.values.len())?;
                    for p in &first.values {
                        values.push(Poly::constant(p.eval(at, meter)?));
                    }
                    here.values = values;
                }
                let Some(captures) = self.captures(&here, &[], records, meter)? else {
                    return Ok(Tri::Unknown);
                };
                let signal =
                    self.formula_signal(&timeline, segments, &captures, &[], records, meter)?;
                timeline.at_origin(&signal, meter)
            }
        }
    }

    /// The obligation's captures at `segment`'s first position, in order;
    /// `None` when one has no value.
    fn captures(
        &self,
        segment: &ClaimSegment,
        activation: &[Poly],
        records: &mut Records,
        meter: &HybridCheck<'_>,
    ) -> Result<Option<Vec<Constant>>, HybridReplayRefusal> {
        let mut values = Vec::with_capacity(self.captures.len());
        for (capture, exp) in self.captures.iter().enumerate() {
            let env = Env {
                variables: &segment.values,
                captures: &values,
                activation,
            };
            let at = &segment.span.low;
            let site = ExpressionSite::Capture { capture };
            let time = match &segment.time {
                Some(time) => ExactReal::from(meter.copy(time)?),
                None => at.copy(meter)?,
            };
            match eval(exp, &env, at, &mut Vec::new(), meter)? {
                Ev::Boolean(value) => values.push(Constant::Boolean(value)),
                Ev::Number(value) => {
                    let value = rational_of(&value, meter)?.ok_or(ExactGap::IllKindedTerm)?;
                    let kind = match self.claim.captures.get(capture) {
                        Some(c) => result_kind(&c.ty, meter)?,
                        None => None,
                    };
                    let inside = match kind {
                        Some(ResultKind::Number(range)) => {
                            let low = match &range.lower {
                                Some(lower) => meter.compare(&value, lower)? != Ordering::Less,
                                None => true,
                            };
                            let high = match &range.upper {
                                Some(upper) => meter.compare(&value, upper)? != Ordering::Greater,
                                None => true,
                            };
                            low && high
                        }
                        Some(ResultKind::Boolean) | None => true,
                    };
                    if !inside {
                        records.keep(
                            Record {
                                segment: segment.segment,
                                time,
                                open: false,
                                state: segment.state,
                                locus: ExpressionLocus {
                                    site,
                                    term: super::TermLocus::default(),
                                },
                                cause: UndefinedCause::OutsideCaptureRange { capture },
                            },
                            meter,
                        )?;
                        return Ok(None);
                    }
                    values.push(Constant::Number(value));
                }
                undefined @ Ev::Undefined { .. } => {
                    records.cell(
                        &undefined,
                        Place {
                            segment: segment.segment,
                            time: &time,
                            open: false,
                            state: segment.state,
                        },
                        site,
                        meter,
                    )?;
                    return Ok(None);
                }
            }
        }
        Ok(Some(values))
    }

    /// The truth of `exp` at `segment`'s first position, with the captures
    /// and activation state `binding`.
    fn point_truth(
        &self,
        exp: &Exp,
        segment: &ClaimSegment,
        (captures, activation): (&[Constant], &[Poly]),
        records: &mut Records,
        site: ExpressionSite,
        meter: &HybridCheck<'_>,
    ) -> Result<Tri, HybridReplayRefusal> {
        let env = Env {
            variables: &segment.values,
            captures,
            activation,
        };
        let time = match &segment.time {
            Some(time) => ExactReal::from(meter.copy(time)?),
            None => segment.span.low.copy(meter)?,
        };
        Ok(
            match eval(exp, &env, &segment.span.low, &mut Vec::new(), meter)? {
                Ev::Boolean(value) => Tri::from_bool(value),
                Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                undefined @ Ev::Undefined { .. } => {
                    records.cell(
                        &undefined,
                        Place {
                            segment: segment.segment,
                            time: &time,
                            open: false,
                            state: segment.state,
                        },
                        site,
                        meter,
                    )?;
                    Tri::Unknown
                }
            },
        )
    }

    /// The formula's signal over the claim's positions.
    fn formula_signal(
        &self,
        timeline: &Timeline,
        segments: &[ClaimSegment],
        captures: &[Constant],
        activation: &[Poly],
        records: &mut Records,
        meter: &HybridCheck<'_>,
    ) -> Result<Signal, HybridReplayRefusal> {
        self.formula_signal_over(timeline, segments, records, meter, &mut |segment| {
            let env = Env {
                variables: &segment.values,
                captures,
                activation,
            };
            cells(
                &self.atoms,
                &env,
                &segment.span.low,
                &segment.span.high,
                segment.span.high_closed,
                meter,
            )
        })
    }

    /// The formula's signal over the claim's positions, the cells of each
    /// segment over which every atom takes one value given by `cells_of`.
    fn formula_signal_over(
        &self,
        timeline: &Timeline,
        segments: &[ClaimSegment],
        records: &mut Records,
        meter: &HybridCheck<'_>,
        provider: &mut dyn FnMut(&ClaimSegment) -> Result<Vec<Cell>, HybridReplayRefusal>,
    ) -> Result<Signal, HybridReplayRefusal> {
        let mut atoms: Vec<Signal> = Vec::new();
        meter.growth(&mut atoms, self.atoms.len())?;
        atoms.resize_with(self.atoms.len(), || Vec::with_capacity(segments.len()));
        for segment in segments {
            let cells = provider(segment)?;
            for signal in &mut atoms {
                signal.push(Vec::with_capacity(cells.len()));
            }
            for cell in &cells {
                for (atom, value) in cell.values.iter().enumerate() {
                    let truth = match value {
                        Ev::Boolean(value) => Tri::from_bool(*value),
                        Ev::Number(_) => return Err(ExactGap::IllKindedTerm.into()),
                        Ev::Undefined { .. } => {
                            let time = match &segment.time {
                                Some(time) => ExactReal::from(meter.copy(time)?),
                                None => cell.low.copy(meter)?,
                            };
                            let site = if Some(atom) == self.guard_atom() {
                                ExpressionSite::Activation
                            } else {
                                ExpressionSite::ClaimAtom { atom }
                            };
                            records.cell(
                                value,
                                Place {
                                    segment: segment.segment,
                                    time: &time,
                                    open: !cell.point,
                                    state: segment.state,
                                },
                                site,
                                meter,
                            )?;
                            Tri::Unknown
                        }
                    };
                    if let Some(pieces) = atoms[atom].last_mut() {
                        pieces.push(Piece {
                            low: cell.low.copy(meter)?,
                            high: cell.high.copy(meter)?,
                            point: cell.point,
                            value: truth,
                        });
                    }
                }
            }
        }
        signal_of(&self.formula, &atoms, timeline, meter)
    }

    /// Under `model-time`, the `on each` guard is the formula's last atom.
    fn guard_atom(&self) -> Option<usize> {
        (self.claim.clock == HybridClock::ModelTime && self.each.is_none() && self.guard.is_some())
            .then(|| self.atoms.len() - 1)
    }
}

#[implements("FR-356-AC-5")]
pub(super) fn signal_of(
    formula: &Formula,
    atoms: &[Signal],
    timeline: &Timeline,
    meter: &HybridCheck<'_>,
) -> Result<Signal, HybridReplayRefusal> {
    let mut done: Vec<Signal> = Vec::new();
    for node in formula.post_order() {
        let value = match node {
            Formula::Atom(i) => Timeline::copy_signal(&atoms[*i], meter)?,
            Formula::Not(_) => Timeline::map(&done.pop().expect("an operand"), Tri::not, meter)?,
            Formula::Logic(op, ..) => {
                let (b, a) = (done.pop().expect("right"), done.pop().expect("left"));
                timeline.combine(
                    &a,
                    &b,
                    |a, b| match op {
                        LogicOp::And => a.and(b),
                        LogicOp::Or => a.or(b),
                        LogicOp::Implies => a.not().or(b),
                    },
                    meter,
                )?
            }
            Formula::Unary {
                window,
                past,
                universal,
                ..
            } => timeline.unary(
                &done.pop().expect("an operand"),
                window,
                *past,
                *universal,
                meter,
            )?,
            Formula::Binary {
                window, past, dual, ..
            } => {
                let (right, left) = (done.pop().expect("right"), done.pop().expect("left"));
                if *dual {
                    let (left, right) = (
                        Timeline::map(&left, Tri::not, meter)?,
                        Timeline::map(&right, Tri::not, meter)?,
                    );
                    Timeline::map(
                        &timeline.binary(&left, &right, window, *past, meter)?,
                        Tri::not,
                        meter,
                    )?
                } else {
                    timeline.binary(&left, &right, window, *past, meter)?
                }
            }
        };
        done.push(value);
    }
    Ok(done.pop().expect("the root's signal"))
}

/// One transition's enabledness at an instant of a dwell (FSpec FR-193
/// "Resets": the guard holds and some state after the jump satisfies the
/// reset and the target mode's invariant).
enum Enablement {
    /// Every reset determines its variable: the guard and the target
    /// invariant over the reset values.
    Direct(Exp),
    /// A reset leaves variables free.
    Quantified(Quantified),
}

/// A transition whose reset leaves variables free. A free variable `x` is
/// read in the target invariant and the reset's relations as the post-jump
/// `Variable(x)`, and in the reset's values as the pre-jump
/// `Activation(x)`.
struct Quantified {
    guard: Exp,
    /// The conjuncts of the post-jump condition that read no free variable.
    fixed: Vec<Exp>,
    /// Each free variable and the conjuncts that read it.
    free: Vec<(usize, Exp)>,
    /// Each set of free variables some condition couples, with its conditions.
    joint: Vec<Joint>,
}

/// The conjuncts of `exp`, a tree of `and`.
#[implements("FR-356-AC-5")]
fn conjuncts(exp: Exp, out: &mut Vec<Exp>) {
    let mut pending = vec![exp];
    while let Some(mut node) = pending.pop() {
        if let Exp::Logic(LogicOp::And, a, b) = &mut node {
            let take = |child: &mut Box<Exp>| std::mem::replace(&mut **child, Exp::Boolean(false));
            let (a, b) = (take(a), take(b));
            pending.push(b);
            pending.push(a);
        } else {
            out.push(node);
        }
    }
}

impl Replay<'_, '_, '_> {
    /// Transition `transition` of mode `source`, as an enablement.
    fn enablement(
        &mut self,
        source: usize,
        transition: usize,
    ) -> Result<Enablement, HybridReplayRefusal> {
        let model = self.model;
        let declared = &model.modes[source].transitions[transition];
        let guard = self.expander.term(&declared.guard, self.meter)?;
        let target = self
            .expander
            .term(&model.modes[declared.target.get()].invariant, self.meter)?;
        let mut resets = Vec::with_capacity(declared.resets.len());
        for reset in &declared.resets {
            resets.push((
                reset.variable.get(),
                reset.relation,
                self.expander.term(&reset.value, self.meter)?,
            ));
        }
        let free: BTreeSet<usize> = resets
            .iter()
            .filter(|(_, relation, _)| *relation != CompareOp::Eq)
            .map(|(variable, ..)| *variable)
            .collect();
        let meter = self.meter;
        let mut posts: Vec<Option<Exp>> = Vec::new();
        meter.growth(&mut posts, model.variables.len())?;
        posts.resize_with(model.variables.len(), || None);
        let before = |exp: &Exp| {
            exp.map_variables(
                &|i| Ok(free.contains(&i).then(|| Exp::Activation(i))),
                meter,
            )
        };
        let mut relations = Vec::new();
        for (variable, relation, value) in resets {
            if relation == CompareOp::Eq {
                posts[variable] = Some(before(&value)?);
            } else {
                relations.push(Exp::Compare(
                    relation,
                    Box::new(Exp::Variable(variable)),
                    Box::new(before(&value)?),
                ));
            }
        }
        let target = substitute(&target, &posts, meter)?;
        if free.is_empty() {
            return Ok(Enablement::Direct(Exp::Logic(
                LogicOp::And,
                Box::new(guard),
                Box::new(target),
            )));
        }
        let mut all = relations;
        conjuncts(target, &mut all);
        let mut fixed = Vec::new();
        let mut grouped: BTreeMap<usize, Vec<Exp>> = BTreeMap::new();
        // Sets of free variables coupled by a condition, with the conditions.
        let mut coupled: Vec<(BTreeSet<usize>, Vec<Exp>)> = Vec::new();
        for conjunct in all {
            let reads: BTreeSet<usize> = free
                .iter()
                .copied()
                .filter(|&i| conjunct.reads_variable(i))
                .collect();
            match reads.len() {
                0 => fixed.push(conjunct),
                1 => {
                    let only = reads.iter().next().copied().unwrap_or_default();
                    grouped.entry(only).or_default().push(conjunct);
                }
                _ => {
                    let mut set = reads;
                    let mut conditions = vec![conjunct];
                    let mut kept = Vec::new();
                    for (variables, parts) in coupled {
                        if variables.is_disjoint(&set) {
                            kept.push((variables, parts));
                        } else {
                            set.extend(variables);
                            conditions.extend(parts);
                        }
                    }
                    kept.push((set, conditions));
                    coupled = kept;
                }
            }
        }
        // A single-variable condition on a coupled variable joins its set.
        let mut joint = Vec::new();
        for (variables, mut conditions) in coupled {
            for variable in &variables {
                if let Some(parts) = grouped.remove(variable) {
                    conditions.extend(parts);
                }
            }
            joint.push(Joint {
                variables: variables.into_iter().collect(),
                conjuncts: conditions,
            });
        }
        let free = grouped
            .into_iter()
            .filter_map(|(variable, parts)| {
                parts
                    .into_iter()
                    .reduce(|a, b| Exp::Logic(LogicOp::And, Box::new(a), Box::new(b)))
                    .map(|body| (variable, body))
            })
            .collect();
        Ok(Enablement::Quantified(Quantified {
            guard,
            fixed,
            free,
            joint,
        }))
    }
}

/// The enablements of one dwell's transitions, evaluated along it.
struct Enabled<'a> {
    enablements: &'a [Enablement],
    solution: &'a [Poly],
    meter: &'a HybridCheck<'a>,
}

impl Enabled<'_> {
    fn holds(
        exp: &Exp,
        env: &Env<'_>,
        at: &ExactReal,
        decisions: &mut Vec<Poly>,
        meter: &HybridCheck<'_>,
    ) -> Result<bool, HybridReplayRefusal> {
        Ok(matches!(
            eval(exp, env, at, decisions, meter)?,
            Ev::Boolean(true)
        ))
    }

    /// Whether `quantified` is enabled at `at`: its guard and every fixed
    /// conjunct hold and each free variable has a real value satisfying the
    /// conjuncts that read it, decided by quantifier elimination at the
    /// section `t = at` and read at every instant by the roots of the
    /// elimination's projection.
    fn quantified(
        &mut self,
        quantified: &Quantified,
        at: &ExactReal,
        decisions: &mut Vec<Poly>,
    ) -> Result<bool, HybridReplayRefusal> {
        let env = Env {
            variables: self.solution,
            captures: &[],
            activation: self.solution,
        };
        if !Self::holds(&quantified.guard, &env, at, decisions, self.meter)? {
            return Ok(false);
        }
        for fixed in &quantified.fixed {
            if !Self::holds(fixed, &env, at, decisions, self.meter)? {
                return Ok(false);
            }
        }
        let meter = self.meter;
        let mut before: Vec<Poly2> = Vec::new();
        meter.growth(&mut before, self.solution.len())?;
        for poly in self.solution {
            before.push(Poly2::constant(poly.copy(meter)?));
        }
        let section = Section::new(at, self.meter)?;
        for (free, body) in &quantified.free {
            let mut after = Vec::new();
            meter.growth(&mut after, before.len())?;
            for poly in &before {
                after.push(poly.copy(meter)?);
            }
            after[*free] = Poly2::variable();
            let env = Env::<Bi> {
                variables: &after,
                captures: &[],
                activation: &before,
            };
            let (satisfied, read) = section.has_witness(body, &env)?;
            decisions.extend(projection(&read, self.meter)?);
            if !satisfied {
                return Ok(false);
            }
        }
        for joint in &quantified.joint {
            if !joint.has_witness(&env, at, decisions, self.meter)? {
                return Ok(false);
            }
        }
        Ok(true)
    }
}

impl Evaluate for Enabled<'_> {
    fn at(&mut self, at: &ExactReal) -> Result<(Vec<Ev>, Vec<Poly>), HybridReplayRefusal> {
        let mut decisions = Vec::new();
        let mut values = Vec::with_capacity(self.enablements.len());
        for enablement in self.enablements {
            let enabled = match enablement {
                Enablement::Direct(exp) => {
                    let env = Env {
                        variables: self.solution,
                        captures: &[],
                        activation: &[],
                    };
                    Self::holds(exp, &env, at, &mut decisions, self.meter)?
                }
                Enablement::Quantified(quantified) => {
                    self.meter.visit()?;
                    self.quantified(quantified, at, &mut decisions)?
                }
            };
            values.push(Ev::Boolean(enabled));
        }
        Ok((values, decisions))
    }
}

/// Whether a lasso's periodic behaviour satisfies the claim's fairness set
/// (FSpec FR-193 "Fairness").
fn fair(
    replay: &mut Replay<'_, '_, '_>,
    claim: &CheckedHybridClaim,
    loop_to: usize,
) -> Result<bool, HybridReplayRefusal> {
    let n = replay.points.befores.len();
    let taken: Vec<(usize, usize)> = (loop_to..n)
        .map(|j| (replay.state(j).0, replay.points.transitions[j]))
        .collect();
    for constraint in &claim.fairness {
        let groups: Vec<Vec<(usize, usize)>> = match constraint.granularity {
            filament_semantic_value::fairness::FairnessGranularity::Whole => vec![constraint
                .transitions
                .iter()
                .map(|(m, t)| (m.get(), t.get()))
                .collect()],
            filament_semantic_value::fairness::FairnessGranularity::Each => constraint
                .transitions
                .iter()
                .map(|(m, t)| vec![(m.get(), t.get())])
                .collect(),
        };
        let strong = matches!(
            constraint.kind,
            filament_semantic_value::fairness::FairnessKind::Strong
        );
        for group in groups {
            if group.iter().any(|named| taken.contains(named)) {
                continue;
            }
            let mut enabled_somewhere = false;
            let mut disabled_somewhere = false;
            for k in loop_to..n {
                let mode = replay.state(k).0;
                let mut enablements = Vec::new();
                for &(source, t) in group.iter().filter(|(source, _)| *source == mode) {
                    enablements.push(replay.enablement(source, t)?);
                }
                if enablements.is_empty() {
                    disabled_somewhere = true;
                    continue;
                }
                let (low, high, solution) = replay.dwell(k)?;
                let mut enabled = Enabled {
                    enablements: &enablements,
                    solution: &solution,
                    meter: replay.meter,
                };
                let (low, high) = (ExactReal::Rational(low), ExactReal::Rational(high));
                for cell in cells_of(&mut enabled, &low, &high, true, replay.meter)? {
                    let any = cell.values.iter().any(|v| matches!(v, Ev::Boolean(true)));
                    enabled_somewhere |= any;
                    disabled_somewhere |= !any;
                }
            }
            let violated = if strong {
                enabled_somewhere
            } else {
                !disabled_somewhere
            };
            if violated {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// FR-450 "Exact replay" of an admitted trace.
pub(super) fn replay(
    model: &CheckedHybridModel,
    claim: &CheckedHybridClaim,
    expander: &mut Expander<'_>,
    trace: &HybridTrace,
    meter: &HybridCheck<'_>,
) -> Result<ExactReplay, HybridReplayRefusal> {
    let Some(points) = PointTrace::of(trace, meter)? else {
        return Ok(ExactReplay::NotExact);
    };
    meter.visit()?;
    let n = points.befores.len();
    let lasso = trace.loop_to.and_then(|l| usize::try_from(l).ok());
    // Every mode the trace visits has a polynomial flow: the last state of a
    // trace without `end` is still dwelled in (FSpec FR-193 "Exact replay").
    let mut flows = BTreeMap::new();
    for (mode, _) in &points.states[..=n] {
        meter.visit()?;
        let mode = *mode;
        if flows.contains_key(&mode) {
            continue;
        }
        let rates = model.modes[mode]
            .rates
            .iter()
            .map(|rate| expander.term(rate, meter))
            .collect::<Result<Vec<_>, _>>()?;
        let Some(flow) = Flow::of(rates, meter)? else {
            return Ok(ExactReplay::NotExact);
        };
        flows.insert(mode, flow);
    }
    // No expression the replay evaluates calls a recursive function.
    let mut evaluated: Vec<Exp> = Vec::new();
    let mut invariants = BTreeMap::new();
    for (mode, _) in &points.states {
        if !invariants.contains_key(mode) {
            invariants.insert(*mode, expander.term(&model.modes[*mode].invariant, meter)?);
        }
    }
    for initial in model
        .initial
        .iter()
        .filter(|e| e.mode.get() == points.states[0].0)
    {
        evaluated.push(expander.term(&initial.condition, meter)?);
    }
    for k in 0..n {
        meter.visit()?;
        let transition = &model.modes[points.states[k].0].transitions[points.transitions[k]];
        evaluated.push(expander.term(&transition.guard, meter)?);
        for reset in &transition.resets {
            evaluated.push(expander.term(&reset.value, meter)?);
        }
    }
    let captures = claim
        .captures
        .iter()
        .map(|capture| expander.term(&capture.value, meter))
        .collect::<Result<Vec<_>, _>>()?;
    let guard = match &claim.activation {
        HybridActivation::Each {
            guard: Some(guard), ..
        } => Some(expander.term(guard, meter)?),
        HybridActivation::Each { guard: None, .. } | HybridActivation::Origin => None,
    };
    let period = match lasso {
        None => None,
        Some(loop_to) if claim.clock == HybridClock::ModelSteps => Some(Period {
            onset: meter.rational_usize(loop_to)?,
            period: meter.rational_usize(n - loop_to)?,
        }),
        Some(loop_to) => Some(Period {
            onset: meter.copy(&points.states[loop_to].1.time)?,
            period: meter.sub(&points.states[n].1.time, &points.states[loop_to].1.time)?,
        }),
    };
    let mut converter = Converter {
        expander,
        meter,
        atoms: Vec::new(),
        period: match &period {
            Some(period) => Some(Period {
                onset: meter.copy(&period.onset)?,
                period: meter.copy(&period.period)?,
            }),
            None => None,
        },
    };
    let (mut formula, _) = converter.convert(&claim.formula)?;
    let mut atoms = converter.atoms;
    let time_each = matches!(claim.activation, HybridActivation::Each { .. })
        && claim.clock == HybridClock::ModelTime;
    // One obligation at every instant, each with its own captured values
    // when it reads its activation position's state.
    let by_state = time_each && (!captures.is_empty() || atoms.iter().any(Exp::reads_activation));
    if time_each && !by_state {
        // Under `model-time`, one obligation at every instant: the claim is
        // `always (g implies body)` when no obligation reads its own
        // activation state.
        let body_formula = formula.copy(meter)?;
        let body = match &guard {
            Some(guard) => {
                atoms.push(guard.activation_as_current(meter)?);
                Formula::Logic(
                    LogicOp::Implies,
                    Box::new(Formula::Atom(atoms.len() - 1)),
                    Box::new(formula),
                )
            }
            None => formula,
        };
        let mut always = window(None, meter)?;
        if let Some(period) = &period {
            // The prefix and `1 + ceil(R / P)` periods, `R` the formula's
            // past reach: later obligations agree with earlier ones.
            always.upper = Some(activation::decided_until(&body_formula, period, meter)?);
        }
        formula = Formula::Unary {
            window: always,
            past: false,
            universal: true,
            operand: Box::new(body),
        };
    }
    if evaluated
        .iter()
        .chain(invariants.values())
        .chain(&captures)
        .chain(guard.iter())
        .chain(&atoms)
        .any(Exp::calls_recursive)
    {
        return Ok(ExactReplay::NotExact);
    }

    let mut replay = Replay {
        model,
        expander,
        meter,
        points,
        flows,
        invariants,
        records: Records::default(),
    };
    let not_reproduced =
        |at: JsonPointer, check: ExactCheck| Ok(ExactReplay::NotReproduced { at, check });
    // Checks 1 to 3, in trace order.
    if !replay.initial()? {
        return not_reproduced(state_pointer(0), ExactCheck::Initial);
    }
    for k in 0..n {
        replay.meter.visit()?;
        if !replay.dwell_holds(k)? {
            return not_reproduced(before_pointer(k), ExactCheck::Dwell);
        }
        if !replay.jump_holds(k)? {
            return not_reproduced(jump_pointer(k), ExactCheck::Jump);
        }
    }
    if replay.points.end.is_some() {
        replay.meter.visit()?;
        if !replay.dwell_holds(n)? {
            return not_reproduced(JsonPointer::root().key("end"), ExactCheck::Loop);
        }
    }
    // Check 4.
    if let Some(loop_to) = lasso {
        let (last_mode, last) = replay.state(n);
        let (mode, target) = replay.state(loop_to);
        if last_mode != mode
            || last.values != target.values
            || replay.meter.compare(&last.time, &target.time)? != Ordering::Greater
        {
            return not_reproduced(loop_pointer(), ExactCheck::Loop);
        }
        if !fair(&mut replay, claim, loop_to)? {
            return not_reproduced(JsonPointer::root(), ExactCheck::Claim);
        }
    }
    // Check 5 and the decisive instant.
    let each = if by_state {
        Some(Obligations {
            until: match &period {
                Some(period) => Some(activation::decided_until(&formula, period, replay.meter)?),
                None => None,
            },
        })
    } else {
        None
    };
    let horizon_clock = match (&claim.activation, claim.clock) {
        (HybridActivation::Each { .. }, HybridClock::ModelSteps) => meter.rational_usize(n)?,
        (HybridActivation::Each { .. }, HybridClock::ModelTime) => {
            match each.as_ref().and_then(|each| each.until.as_ref()) {
                Some(until) => meter.copy(until)?,
                None => zero(),
            }
        }
        _ => zero(),
    };
    let horizon = meter.add(&horizon_clock, &reach(&formula, meter)?)?;
    let (segments, tail) = replay.claim_segments(claim.clock, lasso, &horizon)?;
    let claim_reading = Claim {
        claim,
        formula,
        atoms,
        guard,
        captures,
        each,
    };
    let mut records = std::mem::take(&mut replay.records);
    let value = claim_reading.value(&segments, tail, replay.meter, &mut records)?;
    let reproduced = |kind| {
        Ok(ExactReplay::Reproduced(Box::new(HybridCounterexample {
            kind,
            trace: meter.kernel(|bounds, storage| trace.checked_copy(bounds, storage))?,
        })))
    };
    let undefined = |record: Record| HybridCounterexampleKind::UndefinedEvaluation {
        at: Box::new(UndefinedInstant {
            state: record.state,
            time: record.time,
            time_interval: None,
            locus: record.locus,
        }),
        cause: record.cause,
    };
    if lasso.is_some() {
        if let Some(record) = records.0 {
            return reproduced(undefined(record));
        }
        if value == Tri::False {
            return reproduced(HybridCounterexampleKind::Formula);
        }
        return not_reproduced(JsonPointer::root(), ExactCheck::Claim);
    }
    match records.0 {
        Some(record) => {
            let cut = Cut {
                segment: record.segment,
                time: record.time.copy(replay.meter)?,
                inclusive: record.open,
            };
            let (kept, tail) = cut_segments(
                &segments,
                &cut,
                claim.clock == HybridClock::ModelSteps,
                replay.meter,
            )?;
            let before = claim_reading.value(&kept, tail, replay.meter, &mut Records::default())?;
            if before == Tri::False {
                reproduced(HybridCounterexampleKind::Formula)
            } else {
                reproduced(undefined(record))
            }
        }
        None if value == Tri::False => reproduced(HybridCounterexampleKind::Formula),
        None => not_reproduced(JsonPointer::root(), ExactCheck::Claim),
    }
}

#[cfg(test)]
pub(super) mod probe {
    //! Crate-internal views the tests read: a dwell's solution, and the
    //! claim's value over a prefix cut at an instant.

    use super::*;

    /// The solution of `mode`'s flow from `start`, in local time, or `None`
    /// when the flow is not polynomial.
    pub(in crate::hybrid_replay) fn solution(
        model: &CheckedHybridModel,
        expander: &mut Expander<'_>,
        mode: usize,
        start: &[Rational],
    ) -> Option<Vec<Poly>> {
        let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
        let meter = HybridCheck::replay(&meter_bounds);
        let rates = model.modes[mode]
            .rates
            .iter()
            .map(|rate| expander.term(rate, &meter))
            .collect::<Result<Vec<_>, _>>()
            .ok()?;
        Flow::of(rates, &meter).ok()??.solve(start, &meter).ok()
    }
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::deep::{and_chain, not_chain, on_small_stack, unary_chain, DEPTH};
    use super::*;

    /// TC-902: the reach, the signal, the conjuncts and the drop of 100,000
    /// nested operators are read on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn reach_signal_and_conjuncts_of_deep_input_finish_on_a_small_stack() {
        on_small_stack(|| {
            let depth = i64::try_from(DEPTH).expect("the depth fits");
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let meter = HybridCheck::replay(&meter_bounds);
            assert_eq!(reach(&not_chain(DEPTH), &meter), Ok(zero()));
            assert_eq!(
                reach(&unary_chain(DEPTH, false), &meter),
                Ok(crate::hybrid_replay::check::q(depth))
            );
            let timeline = Timeline {
                spans: Vec::new(),
                tail: None,
            };
            let atoms = vec![Signal::new()];
            assert!(signal_of(&not_chain(DEPTH), &atoms, &timeline, &meter)
                .expect("a signal")
                .is_empty());
            let mut out = Vec::new();
            conjuncts(and_chain(DEPTH), &mut out);
            assert_eq!(out.len(), DEPTH + 1);
        });
    }

    /// TC-902: a 100,000-deep claim formula converts, in atom order, on a
    /// 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn converting_a_deep_claim_formula_finishes_on_a_small_stack() {
        on_small_stack(|| {
            let graph = super::super::tests::graph_for_class_walk();
            let mut expander = Expander::new(&graph);
            let meter_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let mut meter = HybridCheck::replay(&meter_bounds);
            let mut formula = HybridFormula::Holds(fsl_semantics::check::HybridTerm::Boolean(true));
            for _ in 0..DEPTH {
                formula = HybridFormula::Not(Box::new(formula));
            }
            let mut converter = Converter::new(&mut expander, &mut meter);
            let (converted, onset) = converter.convert(&formula).expect("the formula converts");
            assert_eq!(onset, zero());
            assert_eq!(converter.into_atoms().len(), 1);
            assert_eq!(
                reach(&converted, &meter).expect("the formula reach fits"),
                zero()
            );
        });
    }
}
