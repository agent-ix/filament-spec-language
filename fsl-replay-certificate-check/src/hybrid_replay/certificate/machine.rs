// SPDX-License-Identifier: AGPL-3.0-or-later
//! The interval reading of FSpec FR-652 "Interval reading": exact rational
//! evaluation over a box, definedness, the contractor, guarded parts and
//! post images, tubes and advances, boundary faces and strictly decided
//! conditionals. Each evaluation of one expression over one box is one visit
//! counted against `hybrid.max_constraints`.

use filament_checked::model::function::CheckedFunctions;
use std::cmp::Ordering;

use filament_exact::Rational;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::check::{CheckedHybridModel, CompareOp, HybridTerm, LogicOp};
use ix_trace_rs::implements;

use super::super::counterexample::TermLocus;
use super::super::expand::{Exp, Expander, RangeRole};
use super::super::interval::{IValue, Interval, IntervalEvaluator, Tri};
use super::super::trace::zero;
use super::super::{HybridCheck, HybridReplayRefusal, UndefinedCause};

pub(super) type Bx = Vec<Interval>;

/// Why a read stopped before it decided.
#[derive(Debug)]
pub(super) enum Stop {
    /// A bound, the deadline, a cancellation or a fault of the checked model.
    Fault(HybridReplayRefusal),
}

impl From<HybridReplayRefusal> for Stop {
    fn from(refusal: HybridReplayRefusal) -> Self {
        Self::Fault(refusal)
    }
}

/// Why an expression has no value over a whole box.
#[derive(Clone, Debug)]
pub(super) struct Undefined {
    pub(super) locus: TermLocus,
    pub(super) cause: UndefinedCause,
}

/// An expression's definedness over a box.
#[derive(Clone, Debug)]
pub(super) enum Def {
    Yes,
    /// Definitely without value.
    No(Undefined),
    Maybe,
}

impl Def {
    pub(super) const fn is_yes(&self) -> bool {
        matches!(self, Self::Yes)
    }
}

/// One mode's expanded expressions.
pub(super) struct ModeX {
    pub(super) invariant: Exp,
    pub(super) rates: Vec<Exp>,
    pub(super) transitions: Vec<TransX>,
    /// Whether the mode is contraction-admitted (FSpec FR-652 "Why
    /// contraction is sound").
    pub(super) admitted: bool,
}

pub(super) struct TransX {
    pub(super) target: usize,
    pub(super) guard: Exp,
    pub(super) resets: Vec<(usize, CompareOp, Exp)>,
}

/// The checked model with every expression expanded.
pub(super) struct ModelX {
    pub(super) n: usize,
    pub(super) initial: Vec<(usize, Exp)>,
    pub(super) modes: Vec<ModeX>,
}

#[implements("FR-356-AC-5")]
pub(super) fn conjuncts<'a>(exp: &'a Exp, out: &mut Vec<&'a Exp>) {
    let mut pending = vec![exp];
    while let Some(node) = pending.pop() {
        match node {
            Exp::Logic(LogicOp::And, a, b) => pending.extend([&**b, &**a]),
            other => out.push(other),
        }
    }
}

pub(super) const fn flip(op: CompareOp) -> CompareOp {
    match op {
        CompareOp::Lt => CompareOp::Gt,
        CompareOp::Gt => CompareOp::Lt,
        CompareOp::Le => CompareOp::Ge,
        CompareOp::Ge => CompareOp::Le,
        CompareOp::Eq => CompareOp::Eq,
        CompareOp::Ne => CompareOp::Ne,
    }
}

/// `x ~ e` or `e ~ x` with a bare variable on one side: the variable, the
/// other side and the relation read as `x ~ e`.
pub(super) fn bound_form(exp: &Exp) -> Option<(usize, &Exp, CompareOp)> {
    let Exp::Compare(op, a, b) = exp else {
        return None;
    };
    match (&**a, &**b) {
        (Exp::Variable(i), _) => Some((*i, &**b, *op)),
        (_, Exp::Variable(i)) => Some((*i, &**a, flip(*op))),
        _ => None,
    }
}

pub(super) fn is_empty(
    interval: &Interval,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    Ok(match (&interval.lower, &interval.upper) {
        (Some(l), Some(u)) => meter.compare(l, u)? == Ordering::Greater,
        _ => false,
    })
}

/// `a` lies in `b`: every interval of `a` in the interval of `b`.
pub(super) fn within(
    a: &[Interval],
    b: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    for (x, y) in a.iter().zip(b) {
        let low = match (&y.lower, &x.lower) {
            (None, _) => true,
            (Some(bound), Some(value)) => meter.compare(value, bound)? != Ordering::Less,
            (Some(_), None) => false,
        };
        let high = match (&y.upper, &x.upper) {
            (None, _) => true,
            (Some(bound), Some(value)) => meter.compare(value, bound)? != Ordering::Greater,
            (Some(_), None) => false,
        };
        if !(low && high) {
            return Ok(false);
        }
    }
    Ok(true)
}

pub(super) fn hull_boxes(
    a: &[Interval],
    b: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<Bx, HybridReplayRefusal> {
    let mut hull = Vec::new();
    meter.growth(&mut hull, a.len().min(b.len()))?;
    for (x, y) in a.iter().zip(b) {
        hull.push(x.hull(y, meter)?);
    }
    Ok(hull)
}

/// A copy of a box under the check's bounds and storage.
pub(super) fn copy_box(
    bx: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<Bx, HybridReplayRefusal> {
    let mut copied = Vec::new();
    meter.growth(&mut copied, bx.len())?;
    for interval in bx {
        copied.push(interval.copy(meter)?);
    }
    Ok(copied)
}

/// A box of `n` whole lines.
pub(super) fn whole_box(n: usize, meter: &HybridCheck<'_>) -> Result<Bx, HybridReplayRefusal> {
    let mut whole = Vec::new();
    meter.growth(&mut whole, n)?;
    whole.resize_with(n, Interval::whole);
    Ok(whole)
}

fn excludes_zero(interval: &Interval) -> bool {
    !interval.contains_zero()
}

/// The reading machine over one checked graph.
pub(super) struct Machine<'g, 'w> {
    pub(super) expander: Expander<'g>,
    work: &'w HybridCheck<'w>,
}

impl<'g, 'w> Machine<'g, 'w> {
    pub(super) fn new(graph: &'g SourceCheckedGraph, work: &'w HybridCheck<'w>) -> Self {
        Self::with_functions(Some(graph.checked().functions()), work)
    }

    pub(super) fn with_functions(
        functions: Option<&'g CheckedFunctions>,
        work: &'w HybridCheck<'w>,
    ) -> Self {
        Self {
            expander: Expander::with_functions(functions),
            work,
        }
    }

    /// The context the machine counts and does arithmetic in.
    pub(super) const fn meter(&self) -> &'w HybridCheck<'w> {
        self.work
    }

    /// Count one certificate box against `hybrid.max_boxes`.
    pub(super) fn visit_box(&mut self) -> Result<(), Stop> {
        self.work.visit_box().map_err(Stop::from)
    }

    /// Count one witness evaluation against `hybrid.max_witnesses`.
    pub(super) fn visit_witness(&mut self) -> Result<(), Stop> {
        self.work.visit_witness().map_err(Stop::from)
    }

    /// Count one evaluation of an expression over a box against
    /// `hybrid.max_constraints`.
    pub(super) fn unit(&mut self) -> Result<(), Stop> {
        self.work.visit_constraint().map_err(Stop::from)
    }

    pub(super) fn expand(&mut self, term: &HybridTerm) -> Result<Exp, Stop> {
        Ok(self.expander.term(term, self.work)?)
    }

    pub(super) fn expand_model(&mut self, model: &CheckedHybridModel) -> Result<ModelX, Stop> {
        let n = model.variables.len();
        let mut initial = Vec::new();
        for entry in &model.initial {
            initial.push((entry.mode.get(), self.expand(&entry.condition)?));
        }
        let mut modes = Vec::new();
        for mode in &model.modes {
            let invariant = self.expand(&mode.invariant)?;
            let mut rates = Vec::new();
            for rate in &mode.rates {
                rates.push(self.expand(rate)?);
            }
            let mut transitions = Vec::new();
            for transition in &mode.transitions {
                let guard = self.expand(&transition.guard)?;
                let mut resets = Vec::new();
                for reset in &transition.resets {
                    resets.push((
                        reset.variable.get(),
                        reset.relation,
                        self.expand(&reset.value)?,
                    ));
                }
                transitions.push(TransX {
                    target: transition.target.get(),
                    guard,
                    resets,
                });
            }
            let plain = |exp: &Exp| {
                !exp.any_node(|node| matches!(node, Exp::Conditional(..) | Exp::Recursive(_)))
            };
            let mut conjunct_list = Vec::new();
            conjuncts(&invariant, &mut conjunct_list);
            let admitted = rates.iter().all(plain)
                && conjunct_list.iter().all(|conjunct| {
                    bound_form(conjunct)
                        .is_none_or(|(_, bound, op)| matches!(op, CompareOp::Ne) || plain(bound))
                });
            modes.push(ModeX {
                invariant,
                rates,
                transitions,
                admitted,
            });
        }
        Ok(ModelX { n, initial, modes })
    }

    #[implements("FR-356-AC-5")]
    fn raw_value(&mut self, exp: &Exp, bx: &[Interval]) -> Result<IValue, Stop> {
        Ok(
            IntervalEvaluator::new(&mut self.expander, zero(), self.work)
                .evaluate(exp.copy(self.work)?, bx)?,
        )
    }

    fn raw_num(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Interval, Stop> {
        Ok(match self.raw_value(exp, bx)? {
            IValue::Number(interval) => *interval,
            IValue::Boolean(_) => Interval::whole(),
        })
    }

    fn raw_tri(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Tri, Stop> {
        Ok(match self.raw_value(exp, bx)? {
            IValue::Boolean(tri) => tri,
            IValue::Number(_) => Tri::Unknown,
        })
    }

    /// The interval value of `exp` over `bx`: one unit.
    pub(super) fn num(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Interval, Stop> {
        self.unit()?;
        self.raw_num(exp, bx)
    }

    /// The three-valued truth of `exp` over `bx`: one unit.
    pub(super) fn tri(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Tri, Stop> {
        self.unit()?;
        self.raw_tri(exp, bx)
    }

    /// The truth of `exp` over `bx`, `Unknown` unless it is definitely
    /// defined there, and its definedness: one unit.
    pub(super) fn reading(&mut self, exp: &Exp, bx: &[Interval]) -> Result<(Tri, Def), Stop> {
        self.unit()?;
        let def = self.defined_in(exp, bx)?;
        let tri = if def.is_yes() {
            self.raw_tri(exp, bx)?
        } else {
            Tri::Unknown
        };
        Ok((tri, def))
    }

    /// Whether `exp` is definitely defined over `bx` (FSpec FR-652
    /// "Definedness"): one unit.
    pub(super) fn defined(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Def, Stop> {
        self.unit()?;
        self.defined_in(exp, bx)
    }

    #[implements("FR-356-AC-5")]
    fn defined_in(&mut self, exp: &Exp, bx: &[Interval]) -> Result<Def, Stop> {
        /// The explicit work stack: enter a term, or finish one once the
        /// definedness of its operands is on the result stack.
        enum Task<'e> {
            Enter(&'e Exp),
            Arithmetic(&'e Exp),
            Compare,
            LogicAfterLeft(&'e Exp),
            YesOrMaybe,
            ConditionalAfterCondition(&'e Exp),
            ConditionalBoth,
            Ranged(&'e Exp),
        }
        let both = |a: Def, b: Def| match (&a, &b) {
            (Def::No(_), _) => a,
            (_, Def::No(_)) => b,
            (Def::Yes, Def::Yes) => Def::Yes,
            _ => Def::Maybe,
        };
        let mut work = vec![Task::Enter(exp)];
        let mut done: Vec<Def> = Vec::new();
        while let Some(task) = work.pop() {
            match task {
                Task::Enter(exp) => match exp {
                    Exp::Variable(_)
                    | Exp::Activation(_)
                    | Exp::Capture(_)
                    | Exp::Parameter(_)
                    | Exp::Number(_)
                    | Exp::Boolean(_) => done.push(Def::Yes),
                    Exp::Recursive(_) => done.push(Def::Maybe),
                    Exp::Negate(a) | Exp::Not(a) => work.push(Task::Enter(a)),
                    Exp::Arithmetic(_, a, b, _) => {
                        work.push(Task::Arithmetic(exp));
                        work.push(Task::Enter(b));
                        work.push(Task::Enter(a));
                    }
                    Exp::Compare(_, a, b) => {
                        work.push(Task::Compare);
                        work.push(Task::Enter(b));
                        work.push(Task::Enter(a));
                    }
                    Exp::Logic(_, a, _) => {
                        work.push(Task::LogicAfterLeft(exp));
                        work.push(Task::Enter(a));
                    }
                    Exp::Conditional(c, ..) => {
                        work.push(Task::ConditionalAfterCondition(exp));
                        work.push(Task::Enter(c));
                    }
                    Exp::Ranged { value, .. } => {
                        work.push(Task::Ranged(exp));
                        work.push(Task::Enter(value));
                    }
                },
                Task::Arithmetic(exp) => {
                    let Exp::Arithmetic(op, _, b, locus) = exp else {
                        unreachable!("an arithmetic task")
                    };
                    let db = done.pop().expect("a right definedness");
                    let da = done.pop().expect("a left definedness");
                    let joined = both(da, db);
                    if let Def::No(_) = joined {
                        done.push(joined);
                        continue;
                    }
                    if matches!(op, fsl_semantics::check::ArithmeticOp::Div) {
                        let divisor = self.raw_num(b, bx)?;
                        let zero_point = divisor.lower.as_ref().is_some_and(Rational::is_zero)
                            && divisor.upper.as_ref().is_some_and(Rational::is_zero);
                        if zero_point {
                            done.push(Def::No(Undefined {
                                locus: locus.clone(),
                                cause: UndefinedCause::DivisionByZero,
                            }));
                            continue;
                        }
                        if divisor.contains_zero() {
                            done.push(Def::Maybe);
                            continue;
                        }
                    }
                    done.push(joined);
                }
                Task::Compare => {
                    let db = done.pop().expect("a right definedness");
                    let da = done.pop().expect("a left definedness");
                    done.push(both(da, db));
                }
                Task::LogicAfterLeft(exp) => {
                    let Exp::Logic(op, a, b) = exp else {
                        unreachable!("a logic task")
                    };
                    let da = done.pop().expect("a left definedness");
                    match da {
                        Def::No(_) => {
                            done.push(da);
                            continue;
                        }
                        Def::Maybe => {
                            done.push(Def::Maybe);
                            continue;
                        }
                        Def::Yes => {}
                    }
                    let ta = self.raw_tri(a, bx)?;
                    let short = matches!(
                        (op, ta),
                        (LogicOp::And, Tri::False)
                            | (LogicOp::Or, Tri::True)
                            | (LogicOp::Implies, Tri::False)
                    );
                    if short {
                        done.push(Def::Yes);
                    } else {
                        if ta == Tri::Unknown {
                            work.push(Task::YesOrMaybe);
                        }
                        work.push(Task::Enter(b));
                    }
                }
                Task::YesOrMaybe => {
                    let db = done.pop().expect("a right definedness");
                    done.push(if db.is_yes() { Def::Yes } else { Def::Maybe });
                }
                Task::ConditionalAfterCondition(exp) => {
                    let Exp::Conditional(c, a, b, _) = exp else {
                        unreachable!("a conditional task")
                    };
                    let dc = done.pop().expect("a condition definedness");
                    match dc {
                        Def::No(_) => {
                            done.push(dc);
                            continue;
                        }
                        Def::Maybe => {
                            done.push(Def::Maybe);
                            continue;
                        }
                        Def::Yes => {}
                    }
                    match self.raw_tri(c, bx)? {
                        Tri::True => work.push(Task::Enter(a)),
                        Tri::False => work.push(Task::Enter(b)),
                        Tri::Unknown => {
                            work.push(Task::ConditionalBoth);
                            work.push(Task::Enter(b));
                            work.push(Task::Enter(a));
                        }
                    }
                }
                Task::ConditionalBoth => {
                    let db = done.pop().expect("an else definedness");
                    let da = done.pop().expect("a then definedness");
                    done.push(match (&da, &db) {
                        (Def::Yes, Def::Yes) => Def::Yes,
                        (Def::No(_), Def::No(_)) => da,
                        _ => Def::Maybe,
                    });
                }
                Task::Ranged(exp) => {
                    let Exp::Ranged {
                        value,
                        range,
                        role,
                        locus,
                    } = exp
                    else {
                        unreachable!("a ranged task")
                    };
                    let dv = done.pop().expect("an operand definedness");
                    if let Def::No(_) = dv {
                        done.push(dv);
                        continue;
                    }
                    let found = self.raw_num(value, bx)?;
                    let meter = self.work;
                    let below = match (&range.lower, &found.upper) {
                        (Some(l), Some(u)) => meter.compare(u, l)? == Ordering::Less,
                        _ => false,
                    };
                    let above = match (&range.upper, &found.lower) {
                        (Some(u), Some(l)) => meter.compare(l, u)? == Ordering::Greater,
                        _ => false,
                    };
                    if below || above {
                        done.push(Def::No(Undefined {
                            locus: locus.clone(),
                            cause: match role {
                                RangeRole::Parameter {
                                    function,
                                    parameter,
                                } => UndefinedCause::OutsideParameterRange {
                                    function: *function,
                                    parameter: *parameter,
                                },
                                RangeRole::Result { function } => {
                                    UndefinedCause::OutsideResultRange {
                                        function: *function,
                                    }
                                }
                            },
                        }));
                        continue;
                    }
                    let low_inside = match (&range.lower, &found.lower) {
                        (None, _) => true,
                        (Some(l), Some(v)) => meter.compare(v, l)? != Ordering::Less,
                        (Some(_), None) => false,
                    };
                    let high_inside = match (&range.upper, &found.upper) {
                        (None, _) => true,
                        (Some(u), Some(v)) => meter.compare(v, u)? != Ordering::Greater,
                        (Some(_), None) => false,
                    };
                    let inside = low_inside && high_inside;
                    done.push(if inside { dv } else { Def::Maybe });
                }
            }
        }
        Ok(done.pop().expect("the root's definedness"))
    }

    /// `Contract(c, X)` (FSpec FR-652 "Contractor"): `None` when the result
    /// is empty. One unit per narrowing conjunct.
    pub(super) fn contract(&mut self, conditions: &[&Exp], mut bx: Bx) -> Result<Option<Bx>, Stop> {
        let mut list = Vec::new();
        for condition in conditions {
            conjuncts(condition, &mut list);
        }
        for conjunct in list {
            let Some((i, bound, op)) = bound_form(conjunct) else {
                continue;
            };
            if i >= bx.len() || op == CompareOp::Ne {
                continue;
            }
            let value = self.num(bound, &bx)?;
            let narrowed = &mut bx[i];
            match op {
                CompareOp::Eq => match narrowed.intersect(&value, self.work)? {
                    Some(meet) => *narrowed = meet,
                    None => return Ok(None),
                },
                CompareOp::Lt | CompareOp::Le => {
                    if let Some(upper) = value.upper {
                        let tighter = match &narrowed.upper {
                            None => true,
                            Some(current) => self.work.compare(&upper, current)? == Ordering::Less,
                        };
                        if tighter {
                            narrowed.upper = Some(upper);
                        }
                    }
                }
                CompareOp::Gt | CompareOp::Ge => {
                    if let Some(lower) = value.lower {
                        let tighter = match &narrowed.lower {
                            None => true,
                            Some(current) => {
                                self.work.compare(&lower, current)? == Ordering::Greater
                            }
                        };
                        if tighter {
                            narrowed.lower = Some(lower);
                        }
                    }
                }
                CompareOp::Ne => {}
            }
            if is_empty(narrowed, self.work)? {
                return Ok(None);
            }
        }
        Ok(Some(bx))
    }

    /// `Hull(c)`: the contraction of the unbounded box.
    pub(super) fn hull(&mut self, conditions: &[&Exp], n: usize) -> Result<Option<Bx>, Stop> {
        let whole = whole_box(n, self.work)?;
        self.contract(conditions, whole)
    }

    /// The post image `Post(G)` of the guarded part `g` by the resets
    /// `transition`, contracted by the target invariant.
    #[implements("FSpec-FR-652-AC-5")]
    pub(super) fn post(
        &mut self,
        transition: &TransX,
        g: &Bx,
        target_invariant: &Exp,
    ) -> Result<Option<Bx>, Stop> {
        let Some(image) = self.reset_image(transition, g)? else {
            return Ok(None);
        };
        self.contract(&[target_invariant], image)
    }

    /// The uncontracted interval reset image. It encloses every post-state
    /// admitted by the reset relation for some pre-state in `g`.
    #[implements("FSpec-FR-652-AC-5")]
    pub(super) fn reset_image(&mut self, transition: &TransX, g: &Bx) -> Result<Option<Bx>, Stop> {
        let mut image = copy_box(g, self.work)?;
        for (i, slot) in image.iter_mut().enumerate() {
            let mut value: Option<Interval> = None;
            for (variable, op, bound) in &transition.resets {
                if *variable != i {
                    continue;
                }
                let found = self.num(bound, g)?;
                let part = match op {
                    CompareOp::Eq => found,
                    CompareOp::Lt | CompareOp::Le => Interval {
                        lower: None,
                        upper: found.upper,
                    },
                    CompareOp::Gt | CompareOp::Ge => Interval {
                        lower: found.lower,
                        upper: None,
                    },
                    CompareOp::Ne => Interval::whole(),
                };
                value = Some(match value {
                    None => part,
                    Some(previous) => match previous.intersect(&part, self.work)? {
                        Some(meet) => meet,
                        None => return Ok(None),
                    },
                });
            }
            if let Some(value) = value {
                *slot = value;
            }
        }
        Ok(Some(image))
    }

    /// Whether every state in `x` is definitely able to take this transition
    /// into a target-invariant state. This is deliberately stronger than
    /// `fire`, which only proves that some part of `x` can jump.
    #[implements("FSpec-FR-652-AC-5", "FSpec-FR-819-AC-1")]
    pub(super) fn definitely_enabled(
        &mut self,
        transition: &TransX,
        x: &Bx,
        target_invariant: &Exp,
    ) -> Result<bool, Stop> {
        if self.tri(&transition.guard, x)? != Tri::True {
            return Ok(false);
        }
        for (_, _, reset) in &transition.resets {
            if !self.defined(reset, x)?.is_yes() {
                return Ok(false);
            }
        }
        let Some(image) = self.reset_image(transition, x)? else {
            return Ok(false);
        };
        Ok(self.tri(target_invariant, &image)? == Tri::True)
    }

    /// The guarded part and post image of `transition` from `x`, when it can
    /// fire from `x`: `G` not empty, the guard not definitely false over
    /// `G`, and `Post(G)` not empty.
    pub(super) fn fire(
        &mut self,
        transition: &TransX,
        x: &Bx,
        target_invariant: &Exp,
    ) -> Result<Option<(Bx, Bx)>, Stop> {
        let Some(g) = self.contract(&[&transition.guard], copy_box(x, self.work)?)? else {
            return Ok(None);
        };
        if self.tri(&transition.guard, &g)? == Tri::False {
            return Ok(None);
        }
        let Some(post) = self.post(transition, &g, target_invariant)? else {
            return Ok(None);
        };
        Ok(Some((g, post)))
    }

    /// FSpec FR-652 rule `picard` for one step: every rate and the invariant
    /// definitely defined over `ap`, and the (contracted, for an admitted
    /// mode) tube of `bx` over `h` inside `ap`.
    pub(super) fn picard_holds(
        &mut self,
        mode: &ModeX,
        bx: &Bx,
        ap: &Bx,
        h: &Rational,
    ) -> Result<bool, Stop> {
        for exp in mode.rates.iter().chain(std::iter::once(&mode.invariant)) {
            if !self.defined(exp, ap)?.is_yes() {
                return Ok(false);
            }
        }
        let rates = self.rates(mode, ap)?;
        let region = tube(bx, h, &rates, self.work)?;
        if mode.admitted {
            return Ok(match self.contract(&[&mode.invariant], region)? {
                None => true,
                Some(contracted) => within(&contracted, ap, self.work)?,
            });
        }
        for rate in &mode.rates {
            if !self.strictly_decided(rate, ap, false)? {
                return Ok(false);
            }
        }
        Ok(within(&region, ap, self.work)?)
    }

    /// The rates of `mode` over `bx`.
    pub(super) fn rates(&mut self, mode: &ModeX, bx: &Bx) -> Result<Vec<Interval>, Stop> {
        mode.rates.iter().map(|rate| self.num(rate, bx)).collect()
    }

    /// Whether the upper (`upper`) or lower face of variable `i` of `bx` is
    /// a boundary face of `mode`'s invariant (FSpec FR-652 "Boundary face").
    pub(super) fn boundary_face(
        &mut self,
        mode: &ModeX,
        i: usize,
        upper: bool,
        bx: &Bx,
    ) -> Result<bool, Stop> {
        let mut list = Vec::new();
        conjuncts(&mode.invariant, &mut list);
        for conjunct in list {
            let Some((variable, bound, op)) = bound_form(conjunct) else {
                continue;
            };
            let direction = if upper {
                matches!(op, CompareOp::Le | CompareOp::Lt | CompareOp::Eq)
            } else {
                matches!(op, CompareOp::Ge | CompareOp::Gt | CompareOp::Eq)
            };
            if variable != i || !direction {
                continue;
            }
            if bound.any_node(|node| matches!(node, Exp::Conditional(..) | Exp::Recursive(_))) {
                continue;
            }
            let moving = (0..bx.len()).any(|j| {
                bound.reads_variable(j)
                    && !matches!(&mode.rates[j], Exp::Number(rate) if rate.is_zero())
            });
            if moving {
                continue;
            }
            let value = self.num(bound, bx)?;
            let covered = match (
                upper,
                &bx[i].upper,
                &value.upper,
                &bx[i].lower,
                &value.lower,
            ) {
                (true, Some(face), Some(limit), _, _) => {
                    self.work.compare(face, limit)? != Ordering::Less
                }
                (false, _, _, Some(face), Some(limit)) => {
                    self.work.compare(face, limit)? != Ordering::Greater
                }
                _ => false,
            };
            if covered {
                return Ok(true);
            }
        }
        Ok(false)
    }

    /// Whether every conditional of `exp` has its condition strictly decided
    /// over `bx` (each comparison it reads has a difference excluding 0),
    /// every conditional anywhere in `exp` when `taken_only` is false and
    /// only those in the branch taken when it is true. A recursive call is
    /// never strictly decided. One unit.
    pub(super) fn strictly_decided(
        &mut self,
        exp: &Exp,
        bx: &Bx,
        taken_only: bool,
    ) -> Result<bool, Stop> {
        self.unit()?;
        let mut pending = vec![exp];
        while let Some(node) = pending.pop() {
            match node {
                Exp::Recursive(_) | Exp::Parameter(_) => return Ok(false),
                Exp::Conditional(condition, yes, no, _) => {
                    if !self.condition_strict(condition, bx)? {
                        return Ok(false);
                    }
                    if taken_only {
                        match self.raw_tri(condition, bx)? {
                            Tri::True => pending.push(yes),
                            Tri::False => pending.push(no),
                            Tri::Unknown => return Ok(false),
                        }
                    } else {
                        pending.extend([&**yes, &**no]);
                    }
                }
                Exp::Negate(a) | Exp::Not(a) | Exp::Ranged { value: a, .. } => pending.push(a),
                Exp::Arithmetic(_, a, b, _) | Exp::Compare(_, a, b) | Exp::Logic(_, a, b) => {
                    pending.extend([&**a, &**b]);
                }
                Exp::Variable(_)
                | Exp::Activation(_)
                | Exp::Capture(_)
                | Exp::Number(_)
                | Exp::Boolean(_) => {}
            }
        }
        Ok(true)
    }

    fn condition_strict(&mut self, condition: &Exp, bx: &Bx) -> Result<bool, Stop> {
        let mut pending = vec![condition];
        while let Some(node) = pending.pop() {
            match node {
                Exp::Recursive(_) | Exp::Parameter(_) => return Ok(false),
                Exp::Compare(_, a, b) => {
                    let left = self.raw_num(a, bx)?;
                    let right = self.raw_num(b, bx)?;
                    if !excludes_zero(&left.add(&right.neg(self.work)?, self.work)?) {
                        return Ok(false);
                    }
                    pending.extend([&**a, &**b]);
                }
                Exp::Conditional(c, a, b, _) => pending.extend([&**c, &**a, &**b]),
                Exp::Negate(a) | Exp::Not(a) | Exp::Ranged { value: a, .. } => pending.push(a),
                Exp::Arithmetic(_, a, b, _) | Exp::Logic(_, a, b) => {
                    pending.extend([&**a, &**b]);
                }
                Exp::Variable(_)
                | Exp::Activation(_)
                | Exp::Capture(_)
                | Exp::Number(_)
                | Exp::Boolean(_) => {}
            }
        }
        Ok(true)
    }
}

/// `box + [0, h] * rates`, per variable.
pub(super) fn tube(
    bx: &Bx,
    h: &Rational,
    rates: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<Bx, HybridReplayRefusal> {
    let span = Interval {
        lower: Some(zero()),
        upper: Some(meter.copy(h)?),
    };
    let mut moved = Vec::new();
    meter.growth(&mut moved, bx.len().min(rates.len()))?;
    for (x, rate) in bx.iter().zip(rates) {
        moved.push(x.add(&span.mul(rate, meter)?, meter)?);
    }
    Ok(moved)
}

/// `box + h * rates`, per variable.
pub(super) fn advance(
    bx: &Bx,
    h: &Rational,
    rates: &[Interval],
    meter: &HybridCheck<'_>,
) -> Result<Bx, HybridReplayRefusal> {
    let point = Interval::point(meter.copy(h)?, meter)?;
    let mut moved = Vec::new();
    meter.growth(&mut moved, bx.len().min(rates.len()))?;
    for (x, rate) in bx.iter().zip(rates) {
        moved.push(x.add(&point.mul(rate, meter)?, meter)?);
    }
    Ok(moved)
}

#[cfg(test)]
mod deep_tests {
    use ix_trace_rs::trace;

    use super::super::super::deep::{and_chain, negate_chain, on_small_stack, sum_chain, DEPTH};
    use super::*;

    /// TC-902: the conjuncts and the definedness of 100,000-deep terms are
    /// read on a 512 KiB stack.
    #[trace("TC-902", "FR-356-AC-5")]
    #[test]
    fn deep_terms_are_read_on_a_small_stack() {
        on_small_stack(|| {
            let graph = super::super::super::tests::graph_for_class_walk();
            let work_bounds = crate::hybrid_replay::HybridReplayBounds::unlimited();
            let work = HybridCheck::replay(&work_bounds);
            let mut machine = Machine::new(&graph, &work);
            let conjunction = and_chain(DEPTH);
            let mut out = Vec::new();
            conjuncts(&conjunction, &mut out);
            assert_eq!(out.len(), DEPTH + 1);
            for exp in [negate_chain(DEPTH), sum_chain(DEPTH)] {
                let def = machine.defined(&exp, &[]).expect("a definedness");
                assert!(def.is_yes());
            }
        });
    }
}
