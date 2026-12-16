// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact native timing constraints over the timestamps of one plan prefix.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::{GuardedStep, ModelSimState, PlaceConstraint, TimedState, TimedStop, TimedSystem};
use crate::automaton::joint_clock::{restrict_clock, JointClockZone};
use crate::automaton::{subtract_policy_times, AutomatonError, PolicyStateError};

#[derive(Clone, Copy)]
enum Offset {
    Initial(usize),
    Reset { part: usize, offset: usize },
}

type Reset = (usize, Offset);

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
    let mut roots = Vec::new();
    owner.reserve(&mut roots, initial.clocks().values().len())?;
    roots.extend((0..initial.clocks().values().len()).map(|index| (0, Offset::Initial(index))));
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((zone, roots));
    let zero = Rational::from_integer(Integer::zero());
    for (index, (call, receiver, arguments)) in invocations.enumerate() {
        if cells.is_empty() {
            return Ok(());
        }
        owner.visit()?;
        let before = &states[index];
        let post = &states[index + 1];
        let moves = timed.guarded_steps_for_candidate(before, call, receiver, arguments, post)?;
        if moves.is_empty() {
            return Ok(());
        }
        let invariants = timed.invariants(before)?;
        let urgent = timed.is_urgent(before)?;
        let following = timed.invariants(post)?;
        stages.push(moves);
        let mut next = Vec::new();
        let position = index + 1;
        for (zone, resets) in cells {
            owner.visit()?;
            let comparison = if urgent {
                ClockOp::Equal
            } else {
                ClockOp::GreaterOrEqual
            };
            let Some(domain) = restrict_clock(owner, &zone, position, index, comparison, &zero)?
            else {
                continue;
            };
            let Some(domain) =
                restrict_native(timed, owner, domain, position, &resets, &invariants, initial, &stages)?
            else {
                continue;
            };
            for (alternative, step) in stages[index].iter().enumerate() {
                for part in step.parts() {
                    let domain = owner.copy_zone(&domain)?;
                    let Some(before) =
                        restrict_native(timed, owner, domain, position, &resets, part, initial, &stages)?
                    else {
                        continue;
                    };
                    let post = reset(owner, &resets, step, position, alternative)?;
                    let Some(after) =
                        restrict_native(timed, owner, before, position, &post, &following, initial, &stages)?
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

/// Advance all native clock valuations at the recorded delay. A valid
/// invocation can retain several reset assignments for the same discrete
/// post-state. The next operation may distinguish them.
#[implements("FR-755-AC-4", "FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-2")]
pub fn advance_native_plan_frontier(
    timed: &TimedSystem<'_, '_>,
    current: &[TimedState],
    invocation: &ModelTransition,
    receiver: &ObjectReference,
    arguments: &[Value],
    post: &ModelSimState,
    delay: &Rational,
) -> Result<Vec<TimedState>, PlanRegionFailure> {
    use crate::automaton::{fund_plan_matrix, grow_policy_storage, policy_states_equal};

    let system = timed.system();
    let mut retained: Vec<TimedState> = Vec::new();
    for valuation in current {
        fund_plan_matrix(system, |admission, _| admission.work(1))?
            .map_err(|_| PolicyStateError::Invalid)?;
        let Some(delayed) = timed.delay(valuation, delay)? else {
            continue;
        };
        for (step, reached) in timed.steps_for_candidate(
            &delayed, invocation, receiver, arguments, post,
        )? {
            if !policy_states_equal(
                system, step.post(), post, &mut system.evaluation_meter(),
            )? || !policy_states_equal(
                system, reached.discrete(), post, &mut system.evaluation_meter(),
            )? {
                continue;
            }
            let mut duplicate = false;
            for existing in &retained {
                if clocks_equal(system, existing, &reached)? {
                    duplicate = true;
                    break;
                }
            }
            if !duplicate {
                grow_policy_storage(&mut retained, 1, &mut system.evaluation_meter())?;
                retained.push(reached);
            }
        }
    }
    Ok(retained)
}

#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn clocks_equal(
    system: &super::ModelSystem<'_>,
    left: &TimedState,
    right: &TimedState,
) -> Result<bool, PolicyStateError> {
    use crate::automaton::policy_number;
    let (left, right) = (left.clocks().values(), right.clocks().values());
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        if !policy_number(system, |mut fund| left.same_with_funding(right, &mut fund))? {
            return Ok(false);
        }
    }
    Ok(true)
}

fn restrict_native<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    mut zone: Z::Zone,
    position: usize,
    resets: &[Reset],
    constraints: &[PlaceConstraint],
    initial: &TimedState,
    stages: &[Vec<GuardedStep>],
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
        let offset = match offset {
            Offset::Initial(index) => initial.clocks().values().get(index),
            Offset::Reset { part, offset } => stages.get(since - 1)
                .and_then(|moves| moves.get(part))
                .and_then(|move_| move_.resets().get(offset))
                .map(|(_, value)| value),
        }.ok_or(AutomatonError::Invariant {
            invariant: "original-timed-constraint-retains-its-clock-offset",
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

fn reset<Z: JointClockZone>(
    owner: &mut Z,
    before: &[Reset],
    move_: &GuardedStep,
    position: usize,
    part: usize,
) -> Result<Vec<Reset>, Z::Stop> {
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
    for (offset, (index, _)) in move_.resets().iter().enumerate() {
        owner.visit()?;
        *after.get_mut(*index).ok_or_else(bad)? = (position, Offset::Reset { part, offset });
    }
    Ok(after)
}
