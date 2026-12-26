// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-241 for a finite symbolic path: exact rational delays.
//!
//! The times of a path's steps `T_1 <= ... <= T_n` (with `T_0 = 0`) obey
//! difference constraints only: a clock last reset at step `r` to `c` reads
//! `T_k - T_r + c` at step `k`, so every guard, time invariant and urgency
//! of the path is a bound on `T_k - T_r`. Those constraints form a zone over
//! the step times, kept in the engine's [`Dbm`]. Each delay is then fixed in
//! order, the least admissible one when the delay set has a least element,
//! otherwise the midpoint of a bounded set, otherwise its lower end plus one
//! unit; a closed zone guarantees that every earlier choice extends.

use filament_checked::model::task::ClockOp;
use crate::numbers::Numbers;
use filament_exact::{Rational, Stop};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    ClockValuation, GuardedStep, PlaceConstraint, TimedState, TimedSystem,
};
use fsl_replay_base::model_check::counterexample::ModelStep;
use num_bigint::BigInt;
use num_integer::Integer as _;

use super::search::{copy_constraints, scaled};
use super::{Bound, Dbm, DbmError};

/// One position of a symbolic path, with the members its delay obeys.
pub(super) struct Stage {
    /// The time invariants applying before the position.
    pub invariants: Vec<PlaceConstraint>,
    /// Whether time may elapse before the position.
    pub elapses: bool,
    /// The time invariants applying after it.
    pub target: Vec<PlaceConstraint>,
    /// The step and the convex part of its guard taken; `None` for an
    /// idle-tail stutter position, which comes after a positive delay.
    pub step: Option<(GuardedStep, usize)>,
    /// What a claim automaton requires of its own clocks at the position
    /// (FR-242), read after the step's resets.
    pub position: Vec<PlaceConstraint>,
    /// The claim automaton's clocks reset at the position, after its
    /// guard is read: indices past the clock places.
    pub position_resets: Vec<usize>,
    /// The zone over clock places, in units of the concretisation's scale,
    /// the valuation before the position's step, after its delay, lies in:
    /// the cell of the liveness product's symbolic state the step leaves
    /// (FR-240).
    pub before: Option<Dbm>,
    /// The zone over clock places after the position's discrete resets.
    /// Timed auxiliary systems can reject a concrete edge at its mapped
    /// target, after the concrete step has already updated its clocks.
    pub after: Option<Dbm>,
    /// Auxiliary timed-system carries at this same post-discrete boundary,
    /// over the combined concrete-then-auxiliary clock-place vector.
    pub auxiliary_carries: Vec<(usize, usize)>,
    /// Auxiliary timed-system resets at this same post-discrete boundary,
    /// over the combined concrete-then-auxiliary clock-place vector.
    pub auxiliary_resets: Vec<(usize, Rational)>,
    /// Abstract clock places advanced by an abstract tick, and their
    /// periods, applied before this step's clock carries and resets.
    pub auxiliary_advances: Vec<(usize, Rational)>,
    /// The zone over clock places, in units of the concretisation's scale,
    /// the valuation after the position lies in: the cell of the symbolic
    /// state a liveness product enters there (FR-240).
    pub piece: Option<Dbm>,
    /// Whether the stage is no position but an instant a delay passes
    /// through, from one cell of a liveness product into the next: it has
    /// no step, and its delay is part of the next step's.
    pub silent: bool,
    /// The delay before the position, when it is fixed: a lasso's loop
    /// copies repeat the loop's solved delays (FR-241), in units of the
    /// concretisation's scale.
    pub fixed: Option<BigInt>,
}

impl Stage {
    /// A copy of the stage, its constraints and rationals copied under `num`.
    pub(super) fn copied(&self, num: &Numbers<'_>) -> Result<Self, Stop> {
        Ok(Self {
            invariants: copy_constraints(num, &self.invariants)?,
            elapses: self.elapses,
            target: copy_constraints(num, &self.target)?,
            step: self.step.clone(),
            position: copy_constraints(num, &self.position)?,
            position_resets: self.position_resets.clone(),
            before: self.before.clone(),
            after: self.after.clone(),
            auxiliary_carries: self.auxiliary_carries.clone(),
            auxiliary_resets: num.copy_indexed(&self.auxiliary_resets)?,
            auxiliary_advances: num.copy_indexed(&self.auxiliary_advances)?,
            piece: self.piece.clone(),
            silent: self.silent,
            fixed: self.fixed.clone(),
        })
    }
}

/// The clock-place operation of a mapped auxiliary timed step.
#[derive(Debug, Default)]
pub(super) struct ClockTransform {
    /// Carried target and source indices in the combined place vector.
    pub carries: Vec<(usize, usize)>,
    /// Reset place and value in the combined place vector.
    pub resets: Vec<(usize, Rational)>,
    /// Abstract tick shifts by place and period.
    pub advances: Vec<(usize, Rational)>,
}

/// Where the path's last valuation must lie.
pub(super) enum Target {
    /// Anywhere the path reaches.
    Any,
    /// Within this zone over clock places, in scaled units.
    Within(Dbm),
}

/// A concretised path.
pub(super) struct Concrete {
    /// Its steps, each with its delay and post-state key; a stutter
    /// position adds none.
    pub prefix: Vec<ModelStep>,
    /// Its last clock valuation, every place in order.
    pub last_clocks: Vec<Rational>,
    /// The time stamp of its last position.
    pub last_stamp: Rational,
}

/// Why a path has no concretisation.
#[derive(Debug)]
pub(super) enum NotConcretised {
    /// Its constraints have no solution.
    Infeasible,
    /// A part index names no part of its step.
    Part,
    /// A matrix operation failed.
    Dbm,
    /// A timed state did not encode.
    Digest,
    /// A lasso's loop needed more constraints than the run's budget allows
    /// (FR-241's elimination, charged to `max_symbolic_transitions`).
    Exhausted,
    /// The kernel stopped an exact operation: a bound, the storage budget
    /// or a cancellation. No verdict follows from it.
    Stopped(Stop),
}

impl From<DbmError> for NotConcretised {
    fn from(_: DbmError) -> Self {
        Self::Dbm
    }
}

impl From<Stop> for NotConcretised {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The last reset of each place: the step that reset it and the value.
struct Resets(Vec<(usize, Rational)>);

impl Resets {
    /// A copy of the resets.
    fn copied(&self, num: &Numbers<'_>) -> Result<Vec<(usize, Rational)>, Stop> {
        self.0
            .iter()
            .map(|(since, value)| Ok((*since, num.copy(value)?)))
            .collect()
    }

    /// The bound on `T_at - T_r` that `place op bound` gives at step `at`.
    fn constrain(
        &self,
        num: &Numbers<'_>,
        times: &mut Dbm,
        at: usize,
        constraint: &PlaceConstraint,
        scale: &BigInt,
    ) -> Result<(), NotConcretised> {
        let (since, value) = self
            .0
            .get(constraint.place())
            .ok_or(NotConcretised::Infeasible)?;
        let edge = scaled(num, constraint.bound(), scale)? - scaled(num, value, scale)?;
        apply(times, at, *since, constraint.op(), edge)
    }
}

impl Resets {
    /// The bounds of `zone`, over clock places, on the valuation at step
    /// `at`, where clock `k >= 1` reads `T_at - T_r + c`.
    fn within(
        &self,
        num: &Numbers<'_>,
        times: &mut Dbm,
        at: usize,
        zone: &Dbm,
        scale: &BigInt,
    ) -> Result<(), NotConcretised> {
        for i in 0..zone.dim() {
            for j in (0..zone.dim()).filter(|&j| j != i) {
                let Bound::Finite { value, strict } = zone.bound(i, j)? else {
                    continue;
                };
                let op = if *strict {
                    ClockOp::Less
                } else {
                    ClockOp::LessOrEqual
                };
                let read = |k: usize| -> Result<(usize, BigInt), NotConcretised> {
                    if k == 0 {
                        Ok((at, BigInt::from(0)))
                    } else {
                        let (since, value) = self.0.get(k - 1).ok_or(NotConcretised::Infeasible)?;
                        Ok((*since, scaled(num, value, scale)?))
                    }
                };
                let ((since_i, c_i), (since_j, c_j)) = (read(i)?, read(j)?);
                // (T_at - T_si + c_i) - (T_at - T_sj + c_j) = T_sj - T_si + c_i - c_j,
                // with the reference clock read as `T_at - T_at`.
                let (plus, minus) = match (i, j) {
                    (0, _) => (since_j, at),
                    (_, 0) => (at, since_i),
                    _ => (since_j, since_i),
                };
                apply(times, plus, minus, op, value - c_i + c_j)?;
            }
        }
        Ok(())
    }
}

/// `T_at - T_since op edge`.
fn apply(
    times: &mut Dbm,
    at: usize,
    since: usize,
    op: ClockOp,
    edge: BigInt,
) -> Result<(), NotConcretised> {
    match op {
        ClockOp::Less => times.constrain(at, since, Bound::lt(edge))?,
        ClockOp::LessOrEqual => times.constrain(at, since, Bound::le(edge))?,
        ClockOp::Equal => {
            times.constrain(at, since, Bound::le(edge.clone()))?;
            times.constrain(since, at, Bound::le(-edge))?;
        }
        ClockOp::GreaterOrEqual => times.constrain(since, at, Bound::le(-edge))?,
        ClockOp::Greater => times.constrain(since, at, Bound::lt(-edge))?,
    }
    Ok(())
}

/// FR-241: the path from the initial zero valuation through `stages`, its
/// last valuation in `target`, with exact delays; `scale` is the zone's
/// scale factor and `clocks` its number of clocks: the clock places, then
/// any clock a claim automaton adds, which no step resets.
pub(super) fn concretise(
    timed: &TimedSystem<'_, '_>,
    clocks: usize,
    stages: &[Stage],
    target: &Target,
    scale: &BigInt,
    ctx: &EvalContext<'_>,
) -> Result<Concrete, NotConcretised> {
    let num = Numbers::under(ctx.bounds(), ctx.builder());
    let start = (0..clocks)
        .map(|_| num.zero())
        .collect::<Result<Vec<_>, _>>()?;
    concretise_from(timed, &start, stages, target, scale, ctx)
}

/// [`concretise`] from the clock values `start`, one per clock, each exact
/// at `scale`.
pub(super) fn concretise_from(
    timed: &TimedSystem<'_, '_>,
    start: &[Rational],
    stages: &[Stage],
    target: &Target,
    scale: &BigInt,
    ctx: &EvalContext<'_>,
) -> Result<Concrete, NotConcretised> {
    let num = Numbers::under(ctx.bounds(), ctx.builder());
    let places = start.len();
    let zero = num.zero()?;
    let mut resets = Resets(
        start
            .iter()
            .map(|value| Ok((0, num.copy(value)?)))
            .collect::<Result<Vec<_>, Stop>>()?,
    );
    let mut times = Dbm::universe(stages.len() + 1);
    for (index, stage) in stages.iter().enumerate() {
        let at = index + 1;
        times.constrain(at - 1, at, Bound::le(BigInt::from(0)))?;
        if !stage.elapses {
            times.constrain(at, at - 1, Bound::le(BigInt::from(0)))?;
        }
        let part: &[PlaceConstraint] = match &stage.step {
            Some((step, part)) => step.parts().get(*part).ok_or(NotConcretised::Part)?,
            // A stutter position reads the state again. One at zero delay
            // re-reads the same state at the same stamp, so it only marks
            // the idle tail and is taken as is: no positive delay is
            // required of it (SR-1631001 FND-004).
            None => &[],
        };
        for constraint in stage.invariants.iter().chain(part) {
            resets.constrain(&num, &mut times, at, constraint, scale)?;
        }
        if let Some(before) = &stage.before {
            resets.within(&num, &mut times, at, before, scale)?;
        }
        if let Some((step, _)) = &stage.step {
            for (place, amount) in &stage.auxiliary_advances {
                if let Some(slot) = resets.0.get_mut(*place) {
                    slot.1 = num.add(&slot.1, amount)?;
                }
            }
            let before = resets.copied(&num)?;
            for &(target, source) in step.carries() {
                if let (Some(slot), Some((since, value))) =
                    (resets.0.get_mut(target), before.get(source))
                {
                    *slot = (*since, num.copy(value)?);
                }
            }
            for (place, value) in step.resets() {
                if let Some(slot) = resets.0.get_mut(*place) {
                    *slot = (at, num.copy(value)?);
                }
            }
        }
        let before = resets.copied(&num)?;
        for &(target, source) in &stage.auxiliary_carries {
            if let (Some(slot), Some((since, value))) =
                (resets.0.get_mut(target), before.get(source))
            {
                *slot = (*since, num.copy(value)?);
            }
        }
        for (place, value) in &stage.auxiliary_resets {
            if let Some(slot) = resets.0.get_mut(*place) {
                *slot = (at, num.copy(value)?);
            }
        }
        if let Some(after) = &stage.after {
            resets.within(&num, &mut times, at, after, scale)?;
        }
        for constraint in stage.target.iter().chain(&stage.position) {
            resets.constrain(&num, &mut times, at, constraint, scale)?;
        }
        for &clock in &stage.position_resets {
            if let Some(slot) = resets.0.get_mut(clock) {
                *slot = (at, num.copy(&zero)?);
            }
        }
        if let Some(piece) = &stage.piece {
            resets.within(&num, &mut times, at, piece, scale)?;
        }
        if let Some(delay) = &stage.fixed {
            times.constrain(at, at - 1, Bound::le(delay.clone()))?;
            times.constrain(at - 1, at, Bound::le(-delay.clone()))?;
        }
    }
    if let Target::Within(zone) = target {
        resets.within(&num, &mut times, stages.len(), zone, scale)?;
    }
    if times.is_empty() {
        return Err(NotConcretised::Infeasible);
    }
    let mut unit = scale.clone();
    let mut stamps = vec![num.copy(&zero)?];
    let mut prefix = Vec::with_capacity(stages.len());
    let mut values = num.copy_all(start)?;
    let mut reset_values = num.copy_all(start)?;
    let mut last_reset = vec![0_usize; places];
    // The delays of the silent stages since the last step.
    let mut waited = num.copy(&zero)?;
    for (index, stage) in stages.iter().enumerate() {
        let at = index + 1;
        let delay = loop {
            let Bound::Finite {
                value: low,
                strict: open,
            } = times.bound(at - 1, at)?.clone()
            else {
                return Err(NotConcretised::Infeasible);
            };
            let low = -low;
            if !open {
                break low;
            }
            match times.bound(at, at - 1)?.clone() {
                Bound::Infinite => break low + &unit,
                Bound::Finite { value: high, .. } => {
                    let sum = low + high;
                    if sum.is_even() {
                        break sum / 2;
                    }
                    times.scale_by(&BigInt::from(2));
                    unit *= 2;
                }
            }
        };
        times.constrain(at, at - 1, Bound::le(delay.clone()))?;
        times.constrain(at - 1, at, Bound::le(-delay.clone()))?;
        if times.is_empty() {
            return Err(NotConcretised::Infeasible);
        }
        let delay = num.ratio(&num.integer_of_big(&delay)?, &num.integer_of_big(&unit)?)?;
        let stamp = num.add(&stamps[index], &delay)?;
        for (place, value) in values.iter_mut().enumerate() {
            let since = last_reset[place];
            *value = num.add(&num.sub(&stamp, &stamps[since])?, &reset_values[place])?;
        }
        stamps.push(stamp);
        for &clock in &stage.position_resets {
            if let Some(slot) = values.get_mut(clock) {
                *slot = num.copy(&zero)?;
                last_reset[clock] = at;
            }
        }
        let Some((step, _)) = &stage.step else {
            if stage.silent {
                waited = num.add(&waited, &delay)?;
            }
            continue;
        };
        let delay = num.add(&std::mem::replace(&mut waited, num.copy(&zero)?), &delay)?;
        for (place, amount) in &stage.auxiliary_advances {
            if let Some(value) = values.get_mut(*place) {
                *value = num.add(value, amount)?;
            }
            if let Some(value) = reset_values.get_mut(*place) {
                *value = num.add(value, amount)?;
            }
        }
        let before = num.copy_all(&values)?;
        for &(target, source) in step.carries() {
            if let (Some(value), Some(source_value)) = (values.get_mut(target), before.get(source))
            {
                *value = num.copy(source_value)?;
                if let Some(slot) = reset_values.get_mut(target) {
                    *slot = num.copy(source_value)?;
                }
                if let Some(slot) = last_reset.get_mut(target) {
                    *slot = at;
                }
            }
        }
        for (place, reset) in step.resets() {
            if let Some(slot) = values.get_mut(*place) {
                *slot = num.copy(reset)?;
                if let Some(reset_value) = reset_values.get_mut(*place) {
                    *reset_value = num.copy(reset)?;
                }
                last_reset[*place] = at;
            }
            let before = num.copy_all(&values)?;
            for &(target, source) in &stage.auxiliary_carries {
                if let (Some(value), Some(source_value)) =
                    (values.get_mut(target), before.get(source))
                {
                    *value = num.copy(source_value)?;
                    if let Some(slot) = reset_values.get_mut(target) {
                        *slot = num.copy(source_value)?;
                    }
                    if let Some(slot) = last_reset.get_mut(target) {
                        *slot = at;
                    }
                }
            }
            for (place, reset) in &stage.auxiliary_resets {
                if let Some(slot) = values.get_mut(*place) {
                    *slot = num.copy(reset)?;
                    if let Some(reset_value) = reset_values.get_mut(*place) {
                        *reset_value = num.copy(reset)?;
                    }
                    if let Some(slot) = last_reset.get_mut(*place) {
                        *slot = at;
                    }
                }
            }
        }
        // The post-state key names the model's clock places only.
        let model_clocks = values.get(..timed.places().len()).unwrap_or(&values);
        let state = TimedState::new(
            step.post().clone(),
            ClockValuation::new(num.copy_all(model_clocks)?, ctx.bounds(), ctx.builder())?,
        );
        let post_state = timed
            .state_key(&state, ctx)
            .map_err(|_| NotConcretised::Digest)?;
        prefix.push(ModelStep {
            transition: step.transition().clone(),
            post_state,
            delay: Some(delay),
        });
    }
    let last_stamp = match stamps.pop() {
        Some(stamp) => stamp,
        None => zero,
    };
    Ok(Concrete {
        prefix,
        last_clocks: values,
        last_stamp,
    })
}
