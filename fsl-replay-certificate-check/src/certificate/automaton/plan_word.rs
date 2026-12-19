// SPDX-License-Identifier: AGPL-3.0-or-later
//! Independent window judgments for counted and tick plan words.

mod counted;

use filament_checked::model::temporal::{
    Activation, CheckedInterval, CheckedTemporalClause, FormulaNode, TemporalProfile,
};
use filament_exact::{NonZeroInteger, Rational};
use filament_semantic_value::bound::TemporalUpper;
use fsl_eval::automaton::{
    fund_plan_matrix, grow_policy_storage, policy_number, Atom,
};
use fsl_eval::model_subject::{AtomStop, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    ClauseLetters, ModelSimState, PreparedClauseLetters,
};
use fsl_eval::temporal::{
    AtomReading, CaptureReading, TemporalOutcome, TemporalPosition, TemporalRefusal,
    UndefinedCause,
};
use fsl_eval::value::TemporalUseFailure;
use fsl_foundation::exec::Exec;
use ix_trace_rs::implements;

use super::formula::{invariant, lower_plan, AutomatonNodeId, FutureKind, Ir, LoweredPlan, Node};
use crate::certificate::plan::{undefined_outcome, RuleStop};

#[derive(Clone, Copy)]
pub(crate) enum PlanClock<'a> {
    Positions,
    Ticks {
        counts: &'a [u64],
        period: &'a Rational,
    },
}

impl PlanClock<'_> {
    fn counted(self) -> bool {
        matches!(self, Self::Positions)
    }

    fn coordinate(self, position: i128) -> i128 {
        match self {
            Self::Positions => position,
            Self::Ticks { counts, .. } => {
                if let Some(&count) = usize::try_from(position).ok().and_then(|i| counts.get(i)) {
                    return i128::from(count);
                }
                i128::from(counts.last().copied().unwrap_or_default()) + position
                    - (counts.len() as i128 - 1)
            }
        }
    }
}

#[derive(Clone, Copy, Default)]
struct Bounds {
    lower: u64,
    upper: Option<u64>,
}

impl Bounds {
    fn contains(self, offset: i128) -> bool {
        offset >= i128::from(self.lower) && self.reaches(offset)
    }

    fn reaches(self, offset: i128) -> bool {
        self.upper.is_none_or(|upper| offset <= i128::from(upper))
    }

    fn endpoint(self) -> i128 {
        i128::from(self.upper.unwrap_or(self.lower))
    }
}

#[implements("FR-1011-AC-2", "FR-1012-AC-23")]
pub(in crate::certificate) fn tick_endpoint(
    value: &Rational,
    period: &Rational,
    ceil: bool,
    exec: &Exec<'_>,
) -> Result<i128, RuleStop> {
    exec.poll().map_err(RuleStop::from)?;
    let ratio = policy_number(exec, |mut budget| {
        value.div_with_funding(period, &mut budget)
    })?
    .ok_or_else(|| invariant("positive-tick-period"))?;
    let denominator = NonZeroInteger::try_from(ratio.denominator())
        .map_err(|_| invariant("valid-tick-window-ratio"))?;
    let (whole, remainder) = fund_plan_matrix(exec, |budget, _| {
        budget.integer(ratio.numerator())?;
        budget.integer(ratio.denominator())?;
        ratio.numerator().div_mod_floor_reserved(denominator, budget)
    })?
    .map_err(super::super::plan::timed_regions::dense_number_stop)?;
    let whole = whole.to_u64().ok_or(TemporalRefusal::TraceTooLong)?;
    Ok(i128::from(whole) + i128::from(ceil && !remainder.is_zero()))
}

fn window(
    interval: Option<&CheckedInterval>,
    clock: PlanClock<'_>,
    exec: &Exec<'_>,
) -> Result<Bounds, RuleStop> {
    match (interval, clock) {
        (None, _) => Ok(Bounds::default()),
        (Some(CheckedInterval::Steps(steps)), PlanClock::Positions) => Ok(Bounds {
            lower: steps.lower(),
            upper: match steps.upper() {
                TemporalUpper::Finite(upper) => Some(upper),
                TemporalUpper::Open => None,
            },
        }),
        (Some(CheckedInterval::Timed(timed)), PlanClock::Ticks { period, .. }) => {
            // Only multiples of the period occur. Round both exact endpoints
            // inward, excluding an integral endpoint when it is open.
            let lower = tick_endpoint(timed.lower(), period, timed.lower_closed(), exec)?
                + i128::from(!timed.lower_closed());
            let upper = timed
                .upper()
                .map(|upper| {
                    tick_endpoint(upper, period, !timed.upper_closed(), exec)
                        .map(|end| end - i128::from(!timed.upper_closed()))
                })
                .transpose()?;
            Ok(Bounds {
                lower: u64::try_from(lower).map_err(|_| TemporalRefusal::TraceTooLong)?,
                upper: upper
                    .map(u64::try_from)
                    .transpose()
                    .map_err(|_| TemporalRefusal::TraceTooLong)?,
            })
        }
        _ => Err(invariant("window-matches-plan-clock").into()),
    }
}

pub(crate) fn admits(clause: &CheckedTemporalClause, timed: bool) -> bool {
    matches!(
        (clause.profile(), timed),
        (TemporalProfile::Timed, true) | (TemporalProfile::EventPositionFalseExtension, false)
    ) && clause.fairness().is_empty()
        && clause.formula().nodes().iter().all(|node| match node {
            FormulaNode::Aggregate => false,
            FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                match interval {
                    Some(CheckedInterval::Steps(steps)) => {
                        !timed && matches!(steps.upper(), TemporalUpper::Finite(_))
                    }
                    Some(CheckedInterval::Timed(_)) | None => timed,
                }
            }
            _ => true,
        })
}

/// Check the tick fragment before any initial state reaches a policy word.
#[implements("FR-1012-AC-21", "FR-1012-AC-23")]
pub(in crate::certificate) fn validate_ticks(
    clause: &CheckedTemporalClause,
    exec: &Exec<'_>,
) -> Result<(), RuleStop> {
    lower_plan(clause.formula(), false, exec)?;
    Ok(())
}

#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Truth {
    False,
    Open,
    True,
}

impl Truth {
    fn negated(self) -> Self {
        match self {
            Self::False => Self::True,
            Self::Open => Self::Open,
            Self::True => Self::False,
        }
    }

    fn under_dual(self, dual: bool) -> Self {
        if dual {
            self.negated()
        } else {
            self
        }
    }
}

#[derive(Clone, Copy, Default)]
struct LetterTruth {
    true_bits: u64,
    open_bits: u64,
}

impl LetterTruth {
    fn read(self, atom: Atom) -> Truth {
        let bit = 1u64 << atom.index();
        if self.true_bits & bit != 0 {
            Truth::True
        } else if self.open_bits & bit != 0 {
            Truth::Open
        } else {
            Truth::False
        }
    }
}

struct PlanFormula {
    lowered: LoweredPlan<usize>,
    bounds: Vec<Bounds>,
    stable: Vec<i128>,
    earliest: i128,
}

/// Observe cancellation and the deadline at each position the window walk visits.
fn visit(exec: &Exec<'_>) -> Result<(), RuleStop> {
    exec.poll().map_err(RuleStop::from)
}

impl PlanFormula {
    fn prepare(
        clause: &CheckedTemporalClause,
        clock: PlanClock<'_>,
        last: i128,
        exec: &Exec<'_>,
    ) -> Result<Self, RuleStop> {
        let nodes = clause.formula().nodes();
        let mut bounds = Vec::new();
        grow_policy_storage(&mut bounds, nodes.len(), exec)?;
        for node in nodes {
            visit(exec)?;
            let reading = match node {
                FormulaNode::Unary { interval, .. } | FormulaNode::Binary { interval, .. } => {
                    window(interval.as_ref(), clock, exec)?
                }
                _ => Bounds::default(),
            };
            bounds.push(reading);
        }
        let lowered = lower_plan(clause.formula(), clock.counted(), exec)?;
        let mut stable: Vec<i128> = Vec::new();
        grow_policy_storage(&mut stable, lowered.ir.len(), exec)?;
        let mut earliest = 0_i128;
        for index in 0..lowered.ir.len() {
            visit(exec)?;
            let node = lowered.ir.node(AutomatonNodeId::at(index))?;
            let shift = match node {
                Node::Past { window, .. } => bounds[window].endpoint() + 1,
                _ => 0,
            };
            if clock.counted() {
                earliest = earliest
                    .checked_sub(shift)
                    .ok_or(TemporalRefusal::TraceTooLong)?;
            }
            let child = Ir::operands(node)
                .into_iter()
                .flatten()
                .filter_map(|child| stable.get(child.index()).copied())
                .max()
                .unwrap_or(last);
            stable.push(
                child
                    .checked_add(shift)
                    .ok_or(TemporalRefusal::TraceTooLong)?,
            );
        }
        Ok(Self {
            lowered,
            bounds,
            stable,
            earliest,
        })
    }
}

struct Values<'a, 'b> {
    formula: &'a PlanFormula,
    clock: PlanClock<'a>,
    last: i128,
    closed: bool,
    letters: &'a [LetterTruth],
    rows: Vec<Vec<Truth>>,
    exec: &'b Exec<'b>,
}

impl Values<'_, '_> {
    fn read(&self, id: AutomatonNodeId, pos: i128) -> Truth {
        let end = if self.closed {
            self.formula.stable[id.index()]
        } else {
            self.last
        };
        if !self.closed && pos > end {
            return Truth::Open;
        }
        usize::try_from(pos.min(end) - self.formula.earliest)
            .ok()
            .and_then(|index| self.rows[id.index()].get(index).copied())
            .unwrap_or(Truth::Open)
    }

    fn solve(&mut self, at: i128) -> Result<Truth, RuleStop> {
        grow_policy_storage(&mut self.rows, self.formula.lowered.ir.len(), self.exec)?;
        for index in 0..self.formula.lowered.ir.len() {
            let node = self.formula.lowered.ir.node(AutomatonNodeId::at(index))?;
            let end = if self.closed {
                self.formula.stable[index]
            } else {
                self.last
            };
            let size = usize::try_from(end - self.formula.earliest + 1)
                .map_err(|_| TemporalRefusal::TraceTooLong)?;
            let mut values = Vec::new();
            grow_policy_storage(&mut values, size, self.exec)?;
            for pos in self.formula.earliest..=end {
                visit(self.exec)?;
                values.push(self.value(node, pos)?);
            }
            self.rows.push(values);
        }
        Ok(self.read(self.formula.lowered.negative, at))
    }

    fn value(&mut self, node: Node<usize>, pos: i128) -> Result<Truth, RuleStop> {
        Ok(match node {
            Node::Constant(false) => Truth::False,
            Node::Constant(true) => Truth::True,
            Node::Atom(atom) if pos >= 0 => self
                .letters
                .get(usize::try_from(pos.min(self.last)).map_err(|_| TemporalRefusal::TraceTooLong)?)
                .map_or(Truth::Open, |letter| letter.read(atom)),
            Node::Atom(_) => Truth::False,
            Node::Not(inner) => self.read(inner, pos).negated(),
            Node::And(left, right) => self.read(left, pos).min(self.read(right, pos)),
            Node::Or(left, right) => self.read(left, pos).max(self.read(right, pos)),
            Node::Past {
                window,
                left,
                right,
                ..
            } => self.witness(pos, self.formula.bounds[window], left, right, false, false)?,
            Node::Future {
                kind,
                window,
                left,
                right,
            } => {
                let dual = matches!(kind, FutureKind::Always | FutureKind::Release);
                self.witness(pos, self.formula.bounds[window], left, right, true, dual)?
            }
        })
    }

    fn witness(
        &mut self,
        at: i128,
        bounds: Bounds,
        left: Option<AutomatonNodeId>,
        right: AutomatonNodeId,
        future: bool,
        dual: bool,
    ) -> Result<Truth, RuleStop> {
        let end = if future && self.closed {
            let stable = left
                .into_iter()
                .chain([right])
                .map(|id| self.formula.stable[id.index()])
                .max()
                .unwrap_or(self.last);
            at.max(stable) + bounds.endpoint() + 1
        } else if future {
            self.last
        } else if self.clock.counted() {
            at - bounds.endpoint()
        } else {
            0
        };
        let origin = self.clock.coordinate(at);
        let mut held = Truth::True;
        let mut found = Truth::False;
        let mut pos = at;
        while if future { pos <= end } else { pos >= end } {
            visit(self.exec)?;
            let stamp = self.clock.coordinate(pos);
            let offset = if future {
                stamp - origin
            } else {
                origin - stamp
            };
            if !bounds.reaches(offset) {
                break;
            }
            if bounds.contains(offset) {
                found = found.max(held.min(self.read(right, pos).under_dual(dual)));
            }
            if let Some(left) = left.filter(|_| !self.clock.counted() || bounds.contains(offset)) {
                held = held.min(self.read(left, pos).under_dual(dual));
            }
            if found == Truth::True || held == Truth::False {
                break;
            }
            pos += if future { 1 } else { -1 };
        }
        if future && !self.closed && pos > self.last {
            let next = if self.clock.counted() {
                self.last + 1
            } else {
                self.clock.coordinate(self.last)
            };
            if bounds.reaches(next - origin) {
                found = found.max(held.min(Truth::Open));
            }
        }
        Ok(found.under_dual(dual))
    }
}

pub(super) fn native<T>(letters: &ClauseLetters<'_, '_>, result: Result<T, AtomStop>) -> Result<T, RuleStop> {
    if let Some(original) = letters.take_use_failure() {
        return Err(TemporalUseFailure::Use(original).into());
    }
    if let Some(original) = letters.take_call_failure() {
        return Err(TemporalUseFailure::Call(original).into());
    }
    result.map_err(RuleStop::from)
}

pub(super) fn undefined(position: i128, cause: UndefinedCause) -> Result<TemporalOutcome, RuleStop> {
    let position = u64::try_from(position).map_err(|_| TemporalRefusal::TraceTooLong)?;
    Ok(undefined_outcome(TemporalPosition::new(position), cause))
}

#[implements("FR-1012-AC-22", "FR-1012-AC-23")]
pub(crate) fn read(
    prepared: &PreparedClauseLetters<'_, '_>,
    instances: &[ModelInstance],
    states: &[ModelSimState],
    clock: PlanClock<'_>,
    closed: bool,
    exec: &Exec<'_>,
) -> Result<TemporalOutcome, RuleStop> {
    let Some(final_state) = states.last() else {
        return Err(TemporalRefusal::EmptyTrace.into());
    };
    if matches!(clock, PlanClock::Ticks { counts, .. } if counts.len() != states.len()) {
        return Err(invariant("tick-count-per-plan-position").into());
    }
    let clause = prepared.clause();
    if !admits(clause, !clock.counted()) {
        return Err(super::AutomatonError::ProfileNotTranslated {
            profile: clause.profile(),
        }
        .into());
    }
    let last = states.len() as i128 - 1;
    let formula = PlanFormula::prepare(clause, clock, last, exec)?;
    if clock.counted() {
        return counted::read(prepared, instances, states, &formula, closed, exec);
    }
    let mut undecided = None;
    for instance in instances {
        let letters = prepared.reader();
        let end = match clause.activation() {
            Activation::Origin => 0,
            Activation::Each { .. } if !closed => last,
            Activation::Each { .. } => formula.stable[formula.lowered.negative.index()],
        };
        for at in 0..=end {
            visit(exec)?;
            let state = usize::try_from(at)
                .ok()
                .and_then(|i| states.get(i))
                .unwrap_or(final_state);
            native(&letters, letters.begin_position(state))?;
            if matches!(clause.activation(), Activation::Each { guarded: true }) {
                match native(&letters, letters.activation(instance, state, exec))? {
                    AtomReading::True => {}
                    AtomReading::False => continue,
                    AtomReading::Undefined(cause) => {
                        undecided.get_or_insert(undefined(at, cause)?);
                        break;
                    }
                }
            }
            let captures = if clause.captures().is_empty() {
                Vec::new()
            } else {
                let (reading, values) =
                    native(&letters, letters.capture_values(instance, state, exec))?;
                if let CaptureReading::Undefined { cause, .. } = reading {
                    undecided.get_or_insert(undefined(at, cause)?);
                    break;
                }
                values
            };
            let mut word = Vec::new();
            grow_policy_storage(&mut word, states.len(), exec)?;
            let mut undefined_atom = None;
            for (position, original) in states.iter().enumerate() {
                native(&letters, letters.begin_position(original))?;
                let mut truth = LetterTruth::default();
                for (index, &atom) in formula.lowered.atoms.iter().enumerate() {
                    visit(exec)?;
                    match native(
                        &letters,
                        letters.atom_under(atom, instance, original, &captures, exec),
                    )? {
                        AtomReading::True => truth.true_bits |= 1u64 << index,
                        AtomReading::False => {}
                        AtomReading::Undefined(cause) => {
                            truth.open_bits |= 1u64 << index;
                            if undefined_atom.is_none() {
                                undefined_atom = Some(undefined(position as i128, cause)?);
                            }
                        }
                    }
                }
                word.push(truth);
            }
            let result = Values {
                formula: &formula,
                clock,
                last,
                closed,
                letters: &word,
                rows: Vec::new(),
                exec,
            }
            .solve(at)?;
            if let Some(original) = undefined_atom {
                undecided.get_or_insert(original);
                break;
            }
            match result {
                Truth::True => {
                    let at = u64::try_from(at).map_err(|_| TemporalRefusal::TraceTooLong)?;
                    return Ok(TemporalOutcome::Violated {
                        at: TemporalPosition::new(at),
                    });
                }
                Truth::False => {}
                Truth::Open => {
                    undecided.get_or_insert(TemporalOutcome::Pending);
                }
            }
        }
    }
    Ok(undecided.unwrap_or(TemporalOutcome::Holds))
}
