// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-450 "Static replay": FSpec FR-193 "Trace replay" static checks 1 to 5
//! over a trace's intervals, in exact rational interval arithmetic widened
//! by the trace's `delta`. A check fails only when its value is definitely
//! false, and the outcome names the first failing check in trace order.

use filament_exact::Rational;
use fsl_foundation::diagnostic::JsonPointer;
use fsl_replay_base::hybrid_replay::trace::HybridTraceExt as _;
use fsl_semantics::check::{CheckedHybridModel, CompareOp, HybridTerm};

use super::expand::Expander;
use super::interval::{compare, Interval, IntervalEvaluator, Tri};
use super::trace::{before_pointer, jump_pointer, loop_pointer, state_pointer, ExactInterval};
use super::{HybridCheck, HybridReplayRefusal, HybridTrace, StaticCheck, StaticReplay};

fn intervals(
    enclosure: &[ExactInterval],
    meter: &HybridCheck<'_>,
) -> Result<Vec<Interval>, HybridReplayRefusal> {
    let mut copied = Vec::new();
    meter.growth(&mut copied, enclosure.len())?;
    for time in enclosure {
        copied.push(interval(time, meter)?);
    }
    Ok(copied)
}

fn interval(
    time: &ExactInterval,
    meter: &HybridCheck<'_>,
) -> Result<Interval, HybridReplayRefusal> {
    Ok(Interval {
        lower: Some(meter.copy(&time.lower)?),
        upper: Some(meter.copy(&time.upper)?),
    })
}

fn point(value: &Rational, meter: &HybridCheck<'_>) -> Result<Interval, HybridReplayRefusal> {
    Interval::point(meter.copy(value)?, meter)
}

/// Whether `a op b`, widened by `delta`, is at least possibly true.
fn possibly(
    op: CompareOp,
    a: &Interval,
    b: &Interval,
    delta: &Rational,
    meter: &HybridCheck<'_>,
) -> Result<bool, HybridReplayRefusal> {
    Ok(compare(op, a, b, delta, meter)? != Tri::False)
}

struct Checker<'m, 'e, 'g, 'b> {
    model: &'m CheckedHybridModel,
    evaluator: IntervalEvaluator<'e, 'g, 'b>,
}

impl Checker<'_, '_, '_, '_> {
    /// Whether `term` is at least possibly true over `variables`.
    fn possible(
        &mut self,
        term: &HybridTerm,
        variables: &[Interval],
    ) -> Result<bool, HybridReplayRefusal> {
        let exp = self.evaluator.expand(term)?;
        Ok(self.evaluator.truth(exp, variables)? != Tri::False)
    }

    fn invariant(
        &mut self,
        mode: usize,
        variables: &[Interval],
    ) -> Result<bool, HybridReplayRefusal> {
        let model = self.model;
        self.possible(&model.modes[mode].invariant, variables)
    }
}

/// Static replay of an admitted `trace` over `model`.
pub(super) fn replay(
    model: &CheckedHybridModel,
    expander: &mut Expander<'_>,
    trace: &HybridTrace,
    meter: &HybridCheck<'_>,
) -> Result<StaticReplay, HybridReplayRefusal> {
    let delta = meter.kernel(|bounds, storage| trace.tolerance(bounds, storage))?;
    let mut checker = Checker {
        model,
        evaluator: IntervalEvaluator::new(expander, meter.copy(&delta)?, meter),
    };
    let inconsistent =
        |at: JsonPointer, check: StaticCheck| Ok(StaticReplay::Inconsistent { at, check });
    let zero = Interval::point(super::trace::zero(), meter)?;

    // Check 1: `start` meets an initial entry of its mode, and its time
    // contains 0.
    let start = &trace.start;
    let start_variables = intervals(&start.enclosure, meter)?;
    let mut meets_initial = possibly(
        CompareOp::Eq,
        &interval(&start.time, meter)?,
        &zero,
        &delta,
        meter,
    )?;
    if meets_initial {
        meets_initial = false;
        for entry in model
            .initial
            .iter()
            .filter(|entry| entry.mode == start.mode)
        {
            if checker.possible(&entry.condition, &start_variables)?
                && checker.invariant(start.mode.get(), &start_variables)?
            {
                meets_initial = true;
                break;
            }
        }
    }
    if !meets_initial {
        return inconsistent(state_pointer(0), StaticCheck::Initial);
    }
    // Check 2 at `start`.
    if !checker.invariant(start.mode.get(), &start_variables)? {
        return inconsistent(state_pointer(0), StaticCheck::Invariant);
    }
    let mut previous = start;
    for (j, jump) in trace.jumps.iter().enumerate() {
        let previous_lower = point(&previous.time.lower, meter)?;
        let reached = &jump.state;
        let reached_time = interval(&reached.time, meter)?;
        // Check 3: no time runs backwards, and a jump takes no time.
        if let Some(before) = &jump.before {
            let before_time = interval(&before.time, meter)?;
            if !possibly(
                CompareOp::Ge,
                &point(&before.time.upper, meter)?,
                &previous_lower,
                &delta,
                meter,
            )? || !possibly(CompareOp::Eq, &before_time, &reached_time, &delta, meter)?
            {
                return inconsistent(before_pointer(j).key("time"), StaticCheck::Time);
            }
        }
        if !possibly(
            CompareOp::Ge,
            &point(&reached.time.upper, meter)?,
            &previous_lower,
            &delta,
            meter,
        )? {
            return inconsistent(jump_pointer(j).key("state").key("time"), StaticCheck::Time);
        }
        // Check 4: the source invariant and the guard before the jump, and
        // the reset between the two states.
        if let Some(before) = &jump.before {
            let before_variables = intervals(&before.enclosure, meter)?;
            let reached_variables = intervals(&reached.enclosure, meter)?;
            let source = previous.mode.get();
            let transition = usize::try_from(jump.transition)
                .ok()
                .and_then(|t| model.modes[source].transitions.get(t))
                .unwrap_or_else(|| unreachable!("an admitted trace names a transition"));
            let mut holds = checker.invariant(source, &before_variables)?
                && checker.possible(&transition.guard, &before_variables)?;
            let mut constrained = vec![false; model.variables.len()];
            for reset in &transition.resets {
                if !holds {
                    break;
                }
                let variable = reset.variable.get();
                constrained[variable] = true;
                let exp = checker.evaluator.expand(&reset.value)?;
                let value = match checker.evaluator.evaluate(exp, &before_variables)? {
                    super::interval::IValue::Number(value) => *value,
                    super::interval::IValue::Boolean(_) => Interval::whole(),
                };
                holds = possibly(
                    reset.relation,
                    &reached_variables[variable],
                    &value,
                    &delta,
                    meter,
                )?;
            }
            for (variable, constrained) in constrained.iter().enumerate() {
                if holds && !constrained {
                    holds = possibly(
                        CompareOp::Eq,
                        &reached_variables[variable],
                        &before_variables[variable],
                        &delta,
                        meter,
                    )?;
                }
            }
            if !holds {
                return inconsistent(jump_pointer(j), StaticCheck::Jump);
            }
        }
        // Check 2 at the reached state.
        if !checker.invariant(reached.mode.get(), &intervals(&reached.enclosure, meter)?)? {
            return inconsistent(jump_pointer(j).key("state"), StaticCheck::Invariant);
        }
        previous = reached;
    }
    if let Some(end) = &trace.end {
        if !possibly(
            CompareOp::Ge,
            &point(&end.time.upper, meter)?,
            &point(&previous.time.lower, meter)?,
            &delta,
            meter,
        )? || !checker.invariant(previous.mode.get(), &intervals(&end.enclosure, meter)?)?
        {
            return inconsistent(JsonPointer::root().key("end"), StaticCheck::End);
        }
    }
    // Check 5: a lasso's last state meets the state it returns to.
    if let Some(loop_to) = trace.loop_to {
        let target = usize::try_from(loop_to)
            .ok()
            .and_then(|k| trace.state(k))
            .unwrap_or_else(|| unreachable!("an admitted loop names a state"));
        let last = previous;
        let mut meets = last.mode == target.mode;
        if meets {
            let (last_variables, target_variables) = (
                intervals(&last.enclosure, meter)?,
                intervals(&target.enclosure, meter)?,
            );
            for (a, b) in last_variables.iter().zip(&target_variables) {
                if !possibly(CompareOp::Eq, a, b, &delta, meter)? {
                    meets = false;
                    break;
                }
            }
        }
        if !meets {
            return inconsistent(loop_pointer(), StaticCheck::Loop);
        }
    }
    Ok(StaticReplay::Consistent)
}
