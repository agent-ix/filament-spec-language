// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact native timing constraints over the timestamps of one plan prefix.

use filament_checked::model::task::ClockOp;
use filament_exact::{Integer, ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use ix_trace_rs::implements;

use super::{GuardedStep, ModelSimState, PlaceConstraint, TimedState, TimedStop, TimedSystem};
use crate::automaton::{
    copy_policy_delay, subtract_policy_times, AutomatonError, PolicyStateError,
};
use crate::simulation::model::plan_zone::{restrict_clock, JointClockZone};

#[derive(Clone, Copy)]
enum Offset {
    Root(usize),
    Reset {
        stage: usize,
        alternative: usize,
        index: usize,
    },
}

type Reset = (usize, Offset);
type ClockLineage = Vec<(usize, Rational)>;
type ParentLineage<'a> = (usize, &'a [(usize, Rational)]);
type OffsetSources<'a> = (
    &'a TimedState,
    Option<ParentLineage<'a>>,
    &'a [Vec<GuardedStep>],
);

/// An original stop while constructing or reading a native plan region.
#[derive(Debug, thiserror::Error)]
pub enum PlanRegionFailure {
    /// The original time-profile translation or automaton stop.
    #[error(transparent)]
    Automaton(#[from] AutomatonError),
    /// The original native relation refused a reading.
    #[error("native timed relation stopped")]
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

/// Apply the original dense native delay and move relation to a discrete
/// suffix. Matrix coordinates are the common absolute timestamps. With no
/// parent, clock offsets come from the original initial timed state at
/// position zero. An empty suffix lends these initial aliases to `emit`.
///
/// A parent consists of its current timestamp position and the clock aliases
/// previously retained for the same timed system and original prefix cell.
/// For a single invocation, pass its actual pre/post states and one native
/// invocation. Every nonempty guard alternative is emitted separately,
/// including when several share a zone or a discrete post-state.
///
/// The callback may copy a cell's post lineage by calling its last argument
/// with the same owner. Each physical place in the retained lineage holds the
/// timestamp position of its last reset and the exact value at that reset.
/// Callers that only need a zone can leave its lineage borrowed.
///
/// # Errors
///
/// Original model, scalar, matrix or local-storage refusal.
#[allow(clippy::too_many_arguments, clippy::type_complexity)]
#[implements("FR-1012-AC-18", "FR-1012-AC-19", "FSpec-FR-809-AC-1")]
pub fn native_plan_regions<'a, 'state, Z>(
    timed: &TimedSystem<'_, '_>,
    initial: &TimedState,
    parent: Option<ParentLineage<'_>>,
    mut states: impl ExactSizeIterator<Item = &'state ModelSimState>,
    invocations: impl ExactSizeIterator<Item = (&'a ModelTransition, &'a ObjectReference, &'a [Value])>,
    owner: &mut Z,
    zone: Z::Zone,
    mut emit: impl FnMut(
        &mut Z,
        Z::Zone,
        &dyn Fn(&mut Z) -> Result<ClockLineage, Z::Stop>,
    ) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<TimedStop> + From<PolicyStateError>,
{
    let malformed = || AutomatonError::Invariant {
        invariant: "native-dense-word-retains-all-original-invocations-and-states",
    };
    let (start, clocks) = match parent {
        Some((start, clocks)) => (start, clocks.len()),
        None => (0, initial.clocks().values().len()),
    };
    if timed.tick_period().is_some()
        || states.len().checked_sub(1) != Some(invocations.len())
        || start.checked_add(invocations.len()).is_none()
        || clocks != timed.places().len()
    {
        return Err(malformed().into());
    }
    let mut stages = Vec::new();
    owner.reserve(&mut stages, invocations.len())?;
    let mut roots = Vec::new();
    owner.reserve(&mut roots, clocks)?;
    match parent {
        Some((_, lineage)) => {
            for (index, &(since, _)) in lineage.iter().enumerate() {
                owner.visit()?;
                if since > start {
                    return Err(malformed().into());
                }
                roots.push((since, Offset::Root(index)));
            }
        }
        None => roots.extend((0..clocks).map(|index| (0, Offset::Root(index)))),
    }
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((zone, roots));
    let zero = Rational::from_integer(Integer::zero());
    let mut previous = states.next().ok_or_else(malformed)?;
    for (index, ((call, receiver, arguments), post)) in invocations.zip(states).enumerate() {
        if cells.is_empty() {
            return Ok(());
        }
        owner.visit()?;
        let before = previous;
        previous = post;
        let moves = timed.guarded_steps_for_candidate(before, call, receiver, arguments, post)?;
        if moves.is_empty() {
            return Ok(());
        }
        let invariants = timed.invariants(before)?;
        let urgent = timed.is_urgent(before)?;
        let following = timed.invariants(post)?;
        stages.push(moves);
        let sources = (initial, parent, stages.as_slice());
        let mut next = Vec::new();
        let position = start + index + 1;
        for (zone, resets) in cells {
            owner.visit()?;
            let comparison = if urgent {
                ClockOp::Equal
            } else {
                ClockOp::GreaterOrEqual
            };
            let Some(domain) =
                restrict_clock(owner, &zone, position, position - 1, comparison, &zero)?
            else {
                continue;
            };
            let Some(domain) = restrict_native(
                timed,
                owner,
                domain,
                position,
                &resets,
                &invariants,
                sources,
            )?
            else {
                continue;
            };
            for (alternative, step) in stages[index].iter().enumerate() {
                for part in step.parts() {
                    let domain = owner.copy_zone(&domain)?;
                    let Some(before) =
                        restrict_native(timed, owner, domain, position, &resets, part, sources)?
                    else {
                        continue;
                    };
                    let post = reset(owner, &resets, step, position, index, alternative)?;
                    let Some(after) = restrict_native(
                        timed, owner, before, position, &post, &following, sources,
                    )?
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
    let sources = (initial, parent, stages.as_slice());
    for (zone, lineage) in cells {
        emit(owner, zone, &|owner| {
            copy_lineage(timed, owner, &lineage, sources)
        })?;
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
            .map_err(PolicyStateError::from)?;
        let Some(delayed) = timed.delay(valuation, delay)? else {
            continue;
        };
        for (step, reached) in
            timed.steps_for_candidate(&delayed, invocation, receiver, arguments, post)?
        {
            if !policy_states_equal(system, step.post(), post, &mut system.evaluation_meter())?
                || !policy_states_equal(
                    system,
                    reached.discrete(),
                    post,
                    &mut system.evaluation_meter(),
                )?
            {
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

#[implements("FR-1012-AC-19", "FSpec-FR-809-AC-1")]
fn offset_value<'a>(
    offset: Offset,
    sources: OffsetSources<'a>,
) -> Result<&'a Rational, AutomatonError> {
    let (initial, parent, stages) = sources;
    let value = match offset {
        Offset::Root(index) => match parent {
            Some((_, lineage)) => lineage.get(index).map(|(_, value)| value),
            None => initial.clocks().values().get(index),
        },
        Offset::Reset {
            stage,
            alternative,
            index,
        } => stages
            .get(stage)
            .and_then(|moves| moves.get(alternative))
            .and_then(|step| step.resets().get(index))
            .map(|(_, value)| value),
    };
    value.ok_or(AutomatonError::Invariant {
        invariant: "original-timed-constraint-retains-its-clock-offset",
    })
}

#[implements("FR-1012-AC-19", "FSpec-FR-809-AC-1")]
fn copy_lineage<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    aliases: &[Reset],
    sources: OffsetSources<'_>,
) -> Result<ClockLineage, Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<PolicyStateError>,
{
    owner.visit()?;
    let mut retained = Vec::new();
    owner.reserve(&mut retained, aliases.len())?;
    for &(since, offset) in aliases {
        owner.visit()?;
        let system = timed.system();
        let value = offset_value(offset, sources)?;
        let copy = copy_policy_delay(system, value, &mut system.evaluation_meter())?;
        retained.push((since, copy));
    }
    Ok(retained)
}

fn restrict_native<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    mut zone: Z::Zone,
    position: usize,
    resets: &[Reset],
    constraints: &[PlaceConstraint],
    sources: OffsetSources<'_>,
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
        let bound = subtract_policy_times(
            timed.system(),
            constraint.bound(),
            offset_value(offset, sources)?,
        )?;
        let Some(next) = restrict_clock(owner, &zone, position, since, constraint.op(), &bound)?
        else {
            return Ok(None);
        };
        zone = next;
    }
    Ok(Some(zone))
}

#[implements("FR-1012-AC-19", "FSpec-FR-809-AC-1")]
fn reset<Z: JointClockZone>(
    owner: &mut Z,
    before: &[Reset],
    move_: &GuardedStep,
    position: usize,
    stage: usize,
    alternative: usize,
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
    for (index, (place, _)) in move_.resets().iter().enumerate() {
        owner.visit()?;
        *after.get_mut(*place).ok_or_else(bad)? = (
            position,
            Offset::Reset {
                stage,
                alternative,
                index,
            },
        );
    }
    Ok(after)
}
