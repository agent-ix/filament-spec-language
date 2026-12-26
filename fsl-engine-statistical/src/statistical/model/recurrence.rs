// SPDX-License-Identifier: AGPL-3.0-or-later
//! Whether the regenerative method's start state is recurrent (FR-190,
//! ADR-024 ST-7): the cycles cut at each return estimate the long-run
//! fraction only of a chain that keeps returning.

use std::collections::BTreeMap;

use filament_checked::model::task::Workload;
use filament_exact::{Rational, Stop, StorageBudget, StorageLease};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    timed_race_outcomes, ClockValuation, ModelSimState, ModelSystem, TimedRaceStop,
    TimedSampleStop, TimedState, TimedStop, TimedSystem,
};

use super::super::numbers::Numbers;
use super::{broken, model_key_halt, state_key_halt, timed_halt, Ended, SampleHalt};

/// What one state costs to hold beside its key: its entry, its edges and the
/// state while it waits to be expanded.
const STATE_BYTES: u64 = 256;

/// [`recurs`] over the steps the workload takes: those of positive
/// probability (FR-187).
pub(super) fn untimed_recurs(
    system: &ModelSystem<'_>,
    workload: &Workload,
    start: ModelSimState,
    max_states: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, SampleHalt> {
    let identity = filament_semantic_value::identity_limits::IdentityLimits::default();
    recurs(
        start,
        max_states,
        ctx,
        |state, ctx| {
            let (key, _) = system
                .state_key(state, identity, ctx)
                .map_err(state_key_halt)?;
            Ok(key.to_vec())
        },
        |state, ctx| {
            let Ok(steps) = system
                .weighted_steps(state, workload, ctx)
                .map_err(SampleHalt::from)?
            else {
                return Ok(None);
            };
            let numbers = Numbers::under(ctx.bounds(), ctx.builder());
            let zero = numbers.int(0).map_err(SampleHalt::from)?;
            let mut posts = Vec::with_capacity(steps.len());
            for step in steps {
                if numbers
                    .gt(&step.probability, &zero)
                    .map_err(SampleHalt::from)?
                {
                    posts.push(step.post);
                }
            }
            Ok(Some(posts))
        },
    )
}

/// [`recurs`] over the races a timed run can take, delays and clocks
/// included. A clock above every constant of the model reads alike whatever
/// its value, and only the value 0 of the start matters to a return, so each
/// such clock is held at one value above them: the states are finitely many
/// where a clock is not reset on every path.
pub(super) fn timed_recurs(
    system: &TimedSystem<'_, '_>,
    workload: &Workload,
    start: TimedState,
    max_states: u64,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, SampleHalt> {
    let max = system.max_constant(ctx).map_err(stopped)?;
    let numbers = Numbers::under(ctx.bounds(), ctx.builder());
    let one = numbers.int(1).map_err(SampleHalt::from)?;
    let above = numbers.add(&max, &one).map_err(SampleHalt::from)?;
    recurs(
        start,
        max_states,
        ctx,
        |state, ctx| {
            let key = system.state_key(state, ctx).map_err(model_key_halt)?;
            Ok(key.as_bytes().to_vec())
        },
        |state, ctx| {
            let outcomes = match timed_race_outcomes(system, state, workload, ctx) {
                Ok(Some(outcomes)) => outcomes,
                Ok(None) => return Ok(None),
                Err(TimedRaceStop::Timed(stop)) => {
                    return match halted(stop) {
                        Ended::Halt(halt) => Err(halt),
                        Ended::Undecided | Ended::Contract(_) => Ok(None),
                    }
                }
                Err(TimedRaceStop::Internal(_)) => return Err(broken()),
                Err(_) => return Ok(None),
            };
            outcomes
                .into_iter()
                .map(|state| held_above(&state, &max, &above, ctx))
                .collect::<Result<Vec<_>, _>>()
                .map(Some)
        },
    )
}

/// How a sample ends on a timed model's stop.
fn halted(stop: TimedStop) -> Ended {
    timed_halt(TimedSampleStop::Race(TimedRaceStop::Timed(stop)))
}

/// The halt of a timed model's stop while its constants are read.
fn stopped(stop: TimedStop) -> SampleHalt {
    match halted(stop) {
        Ended::Halt(halt) => halt,
        Ended::Undecided | Ended::Contract(_) => broken(),
    }
}

/// `state` with each clock above `max` held at `above`.
fn held_above(
    state: &TimedState,
    max: &Rational,
    above: &Rational,
    ctx: &EvalContext<'_>,
) -> Result<TimedState, SampleHalt> {
    let numbers = Numbers::under(ctx.bounds(), ctx.builder());
    let values = state.clocks().values();
    let mut held = Vec::with_capacity(values.len());
    for value in values {
        let read = if numbers.gt(value, max)? {
            above
        } else {
            value
        };
        held.push(numbers.copy(read)?);
    }
    let clocks = ClockValuation::new(held, ctx.bounds(), ctx.builder())?;
    Ok(TimedState::new(state.discrete().clone(), clocks))
}

/// Whether every state reachable from `start` can reach `start` again, over
/// at most `max_states` states held within the run's storage budget. A larger
/// state space, and a state whose successors `next` cannot list, are not shown
/// to be recurrent.
fn recurs<S>(
    start: S,
    max_states: u64,
    ctx: &mut EvalContext<'_>,
    mut key: impl FnMut(&S, &mut EvalContext<'_>) -> Result<Vec<u8>, SampleHalt>,
    mut next: impl FnMut(&S, &mut EvalContext<'_>) -> Result<Option<Vec<S>>, SampleHalt>,
) -> Result<bool, SampleHalt> {
    let mut held = Held::open(ctx.builder())?;
    let first = key(&start, ctx)?;
    held.add(&first)?;
    let mut seen = BTreeMap::from([(first, 0_usize)]);
    // The states that step into each state, by discovery index.
    let mut into: Vec<Vec<usize>> = vec![Vec::new()];
    let mut frontier = vec![(0_usize, start)];
    while let Some((at, state)) = frontier.pop() {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(SampleHalt::Cancelled(cause));
        }
        let Some(posts) = next(&state, ctx)? else {
            return Ok(false);
        };
        for post in posts {
            let key = key(&post, ctx)?;
            let found = into.len();
            let index = match seen.get(&key) {
                Some(&index) => index,
                None => {
                    if u64::try_from(found).map_err(|_| broken())? >= max_states {
                        return Ok(false);
                    }
                    held.add(&key)?;
                    seen.insert(key, found);
                    into.push(Vec::new());
                    frontier.push((found, post));
                    found
                }
            };
            into.get_mut(index).ok_or_else(broken)?.push(at);
        }
    }
    let mut returns = vec![false; into.len()];
    let mut back = vec![0_usize];
    let mut count = 0_usize;
    while let Some(at) = back.pop() {
        for &from in into.get(at).ok_or_else(broken)? {
            let reached = returns.get_mut(from).ok_or_else(broken)?;
            if !*reached {
                *reached = true;
                count += 1;
                back.push(from);
            }
        }
    }
    // A start state with no step at all never leaves itself.
    Ok(into.len() == 1 || count == into.len())
}

/// The storage the walk holds, released when it ends.
struct Held {
    lease: StorageLease,
    bytes: u64,
}

impl Held {
    fn open(budget: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            lease: budget.reserve(0)?,
            bytes: 0,
        })
    }

    /// Charge one more state of key `key`: the key held twice over, for the
    /// entry and the state itself.
    fn add(&mut self, key: &[u8]) -> Result<(), Stop> {
        let key = u64::try_from(key.len()).unwrap_or(u64::MAX);
        self.bytes = self
            .bytes
            .saturating_add(key.saturating_mul(2))
            .saturating_add(STATE_BYTES);
        self.lease.resize(self.bytes)
    }
}
