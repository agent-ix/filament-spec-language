// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact native timing constraints over the timestamps of one plan prefix.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;

use super::{GuardedStep, ModelSimState, PlaceConstraint, TimedState, TimedStop, TimedSystem};
use crate::automaton::joint_clock::{restrict_clock, JointClockZone};
use crate::automaton::{subtract_policy_times, AutomatonError, PolicyStateError};

type Reset<'a> = (usize, &'a Rational);

/// An original stop while constructing or reading a native plan region.
#[derive(Debug, thiserror::Error)]
pub enum PlanRegionFailure {
    /// The original time-profile translation or automaton stop.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// The original native relation refused a reading.
    #[error("native timed relation stopped: {0:?}")]
    Native(TimedStop),
    /// Original accounting or storage refusal of the plan session.
    #[error(transparent)]
    Accounting(#[from] PolicyStateError),
}

impl From<TimedStop> for PlanRegionFailure {
    fn from(original: TimedStop) -> Self {
        Self::Native(original)
    }
}

/// Apply the original dense native delay and move relation to one discrete
/// word. The matrix coordinates are its absolute timestamps, starting at 0.
/// All convex native guard parts are retained, including parts admitting an
/// earlier operation at several distinct delays. Clock values are aliases
/// of those timestamps, with the actual native carries and reset offsets.
///
/// # Errors
///
/// Original model, scalar, matrix or local-storage refusal.
pub fn native_plan_regions<'a, Z>(
    timed: &TimedSystem<'_, '_>,
    initial: &TimedState,
    states: &[ModelSimState],
    invocations: impl ExactSizeIterator<Item = (&'a ModelTransition, &'a ObjectReference, &'a [Value])>,
    owner: &mut Z,
    zone: Z::Zone,
    mut emit: impl FnMut(&mut Z, Z::Zone) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<TimedStop> + From<PolicyStateError>,
{
    if timed.tick_period().is_some() || states.len().checked_sub(1) != Some(invocations.len()) {
        return Err(AutomatonError::Invariant {
            invariant: "native-dense-word-retains-all-original-invocations-and-states",
        }
        .into());
    }
    let mut stages = Vec::new();
    owner.reserve(&mut stages, invocations.len())?;
    // Derive native guards and layout effects exactly once per original move
    // in the word, before using any of its alternative clock constraints.
    for (index, (call, receiver, arguments)) in invocations.enumerate() {
        owner.visit()?;
        let before = &states[index];
        let post = &states[index + 1];
        let moves = timed.guarded_steps_for_candidate(before, call, receiver, arguments, post)?;
        let invariants = timed.invariants(before)?;
        let urgent = timed.is_urgent(before)?;
        let following = timed.invariants(post)?;
        stages.push((moves, invariants, urgent, following));
    }

    let mut roots = Vec::new();
    owner.reserve(&mut roots, initial.clocks().values().len())?;
    roots.extend(initial.clocks().values().iter().map(|offset| (0, offset)));
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((zone, roots));
    let zero = Rational::from_integer(Integer::zero());
    for (index, (moves, invariants, urgent, following)) in stages.iter().enumerate() {
        let mut next = Vec::new();
        let position = index + 1;
        for (zone, resets) in cells {
            owner.visit()?;
            let comparison = if *urgent {
                ClockOp::Equal
            } else {
                ClockOp::GreaterOrEqual
            };
            let Some(domain) = restrict_clock(owner, &zone, position, index, comparison, &zero)?
            else {
                continue;
            };
            let Some(domain) =
                restrict_native(timed, owner, domain, position, &resets, invariants)?
            else {
                continue;
            };
            for step in moves {
                for part in step.parts() {
                    let domain = owner.copy_zone(&domain)?;
                    let Some(before) =
                        restrict_native(timed, owner, domain, position, &resets, part)?
                    else {
                        continue;
                    };
                    let post = reset(owner, &resets, step, position)?;
                    let Some(after) =
                        restrict_native(timed, owner, before, position, &post, following)?
                    else {
                        continue;
                    };
                    owner.reserve(&mut next, 1)?;
                    next.push((after, post));
                }
            }
        }
        cells = next;
    }
    for (zone, _) in cells {
        emit(owner, zone)?;
    }
    Ok(())
}

fn restrict_native<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    mut zone: Z::Zone,
    position: usize,
    resets: &[Reset<'_>],
    constraints: &[PlaceConstraint],
) -> Result<Option<Z::Zone>, Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<PolicyStateError>,
{
    for constraint in constraints {
        owner.visit()?;
        let &(since, offset) = resets
            .get(constraint.place())
            .ok_or(AutomatonError::Invariant {
                invariant: "original-timed-constraint-has-a-live-clock",
            })?;
        let bound = subtract_policy_times(timed.system(), constraint.bound(), offset)?;
        let Some(next) = restrict_clock(owner, &zone, position, since, constraint.op(), &bound)?
        else {
            return Ok(None);
        };
        zone = next;
    }
    Ok(Some(zone))
}

fn reset<'a, Z: JointClockZone>(
    owner: &mut Z,
    before: &[Reset<'a>],
    move_: &'a GuardedStep,
    position: usize,
) -> Result<Vec<Reset<'a>>, Z::Stop> {
    let mut after = Vec::new();
    owner.reserve(&mut after, before.len())?;
    after.extend_from_slice(before);
    let bad = || AutomatonError::Invariant {
        invariant: "original-timed-reset-has-a-live-clock",
    };
    for &(to, from) in move_.carries() {
        owner.visit()?;
        *after.get_mut(to).ok_or_else(bad)? = *before.get(from).ok_or_else(bad)?;
    }
    for (index, offset) in move_.resets() {
        owner.visit()?;
        *after.get_mut(*index).ok_or_else(bad)? = (position, offset);
    }
    Ok(after)
}
