// SPDX-License-Identifier: AGPL-3.0-or-later
//! Common-delay partition over the native positive histories of one plan action.

use std::sync::Arc;

use filament_exact::{Rational, Value};
use ix_trace_rs::implements;

use crate::automaton::{
    fund_plan_matrix, grow_policy_storage, policy_number, AutomatonError, PolicyStateError,
};
use crate::simulation::model::plan_zone::{partition_native_histories, JointClockZone};
use crate::simulation::model::{Action, Draw, ModelSimState, ScheduledIdentity};

use super::{native_plan_regions, TimedState, TimedStop, TimedSystem};

/// The actual state word and native reset origins of one positive draw history.
#[derive(Clone, Debug)]
pub struct NativeWeightedPlanHistory {
    /// Actual states in predecessor order, starting with the original initial.
    pub states: Vec<Arc<ModelSimState>>,
    /// The native last-reset timestamp and exact offset of each live place.
    offsets: Vec<(usize, Rational)>,
    /// Exact probability of this history in its adversarial scenario.
    pub probability: Arc<Rational>,
    /// The original parent scenario and history from which this draw was read.
    pub predecessor: Option<(usize, usize)>,
}

impl NativeWeightedPlanHistory {
    /// Own the actual initial state after its native clock aliases admit.
    ///
    /// # Errors
    /// Original storage, admission or cancellation denial.
    #[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
    pub fn initial(
        timed: &TimedSystem<'_, '_>,
        start: &TimedState,
        offsets: Vec<(usize, Rational)>,
    ) -> Result<Arc<Self>, PolicyStateError> {
        let system = timed.system();
        let mut states = Vec::new();
        grow_policy_storage(&mut states, 1, &mut system.evaluation_meter())?;
        let state = copy_state(timed, start.discrete())?;
        states.push(retain(timed, state)?);
        let probability = retain(
            timed,
            Rational::from_integer(filament_exact::Integer::one()),
        )?;
        retain(
            timed,
            Self {
                states,
                offsets,
                probability,
                predecessor: None,
            },
        )
    }
}

/// One original adversarial scenario's complete positive support.
pub type NativeWeightedPlanScenario = Vec<Arc<NativeWeightedPlanHistory>>;

struct Alternative {
    obligation: usize,
    history: Arc<NativeWeightedPlanHistory>,
}

/// Extend a common timestamp domain by an action's complete positive support.
/// The original caller derives one selected action at each actual history.
/// The follow-on cases of each mandatory draw remain disjunctive until common
/// time cells are known. Every enabled adversarial combination is then kept.
///
/// # Errors
/// Original native move, numeric, matrix, storage or cancellation denial.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-19")]
pub fn weighted_plan_regions<Z>(
    timed: &TimedSystem<'_, '_>,
    initial: &TimedState,
    parent: &[NativeWeightedPlanScenario],
    actions: &[&Action],
    position: usize,
    owner: &mut Z,
    domain: Z::Zone,
    bound: impl FnMut(&mut Z, &Z::Zone, usize, usize) -> Result<Option<(Rational, bool)>, Z::Stop>,
    mut emit: impl FnMut(&mut Z, Z::Zone, Vec<NativeWeightedPlanScenario>) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<TimedStop> + From<PolicyStateError>,
{
    let previous = position.checked_sub(1).ok_or_else(inconsistent_actions)?;
    let mut alternatives = Vec::new();
    let mut parts = Vec::new();
    let mut obligations = Vec::new();
    let mut actions = actions.iter().copied();
    for (scenario, support) in parent.iter().enumerate() {
        let start = obligations.len();
        for (history, prior) in support.iter().enumerate() {
            let action = actions.next().ok_or_else(inconsistent_actions)?;
            for draw in &action.draws {
                if draw.probability.is_zero() {
                    continue;
                }
                owner.visit()?;
                let obligation = obligations.len();
                owner.reserve(&mut obligations, 1)?;
                obligations.push(scenario);
                let first = alternatives.len();
                native_weighted_draw_regions(
                    timed,
                    initial,
                    prior,
                    &action.identity,
                    draw,
                    previous,
                    (scenario, history),
                    owner,
                    &domain,
                    |owner, zone, ordinal, history| {
                        let branch = first
                            .checked_add(ordinal)
                            .ok_or_else(inconsistent_actions)?;
                        if branch == alternatives.len() {
                            owner.reserve(&mut alternatives, 1)?;
                            alternatives.push(Alternative {
                                obligation,
                                history: Arc::clone(history),
                            });
                        }
                        owner.reserve(&mut parts, 1)?;
                        parts.push((branch, zone));
                        Ok(())
                    },
                )?;
            }
        }
        if obligations.len() == start {
            return Ok(());
        }
    }
    if actions.next().is_some() {
        return Err(inconsistent_actions().into());
    }
    let dim = position.checked_add(1).ok_or_else(inconsistent_actions)?;
    partition_native_histories(owner, domain, parts, dim, bound, |owner, cell, active| {
        let selected = collect_supports(owner, parent.len(), &obligations, &alternatives, active)?;
        if let Some(supports) = selected {
            emit(owner, cell, supports)?;
        }
        Ok(())
    })
}

/// Read the native convex regions for one original draw from one history.
///
/// The draw and scheduled identity come from the same original action. The
/// caller supplies the timestamp of the prior state and its scenario/history
/// indices. Parts of the same native successor with the same clock lineage
/// carry the same draw-local ordinal, allocated in order of first emission.
/// The caller decides which draws are required and how to combine their parts.
///
/// # Errors
/// Original model, exact arithmetic, matrix, storage or cancellation refusal.
#[allow(clippy::too_many_arguments)]
#[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
pub fn native_weighted_draw_regions<Z>(
    timed: &TimedSystem<'_, '_>,
    initial: &TimedState,
    prior: &NativeWeightedPlanHistory,
    identity: &ScheduledIdentity,
    draw: &Draw,
    previous: usize,
    predecessor: (usize, usize),
    owner: &mut Z,
    domain: &Z::Zone,
    mut emit: impl FnMut(&mut Z, Z::Zone, usize, &Arc<NativeWeightedPlanHistory>) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<TimedStop> + From<PolicyStateError>,
{
    let before = prior.states.last().ok_or_else(inconsistent_actions)?;
    let probability = policy_number(timed.system(), |mut fund| {
        prior
            .probability
            .mul_with_funding(&draw.probability, &mut fund)
    })?;
    let probability = retain(timed, probability)?;
    let arguments = action_arguments(timed, owner, identity, draw)?;
    let mut first = 0_usize;
    for (_, post) in &draw.successors {
        let post = retain(timed, copy_state(timed, post)?)?;
        let mut lineages = Vec::new();
        let input = owner.copy_zone(domain)?;
        native_plan_regions(
            timed,
            initial,
            Some((previous, &prior.offsets)),
            [before.as_ref(), post.as_ref()].into_iter(),
            std::iter::once((&draw.transition, &identity.receiver, arguments.as_slice())),
            owner,
            input,
            |owner, zone, retain_lineage| {
                let offsets = retain_lineage(owner)?;
                let index = match matching_offsets(timed, owner, &offsets, &lineages)? {
                    Some(index) => index,
                    None => {
                        let mut states = Vec::new();
                        let len = prior
                            .states
                            .len()
                            .checked_add(1)
                            .ok_or_else(inconsistent_actions)?;
                        owner.reserve(&mut states, len)?;
                        states.extend(prior.states.iter().cloned());
                        states.push(Arc::clone(&post));
                        let index = lineages.len();
                        owner.reserve(&mut lineages, 1)?;
                        lineages.push(retain(
                            timed,
                            NativeWeightedPlanHistory {
                                states,
                                offsets,
                                probability: Arc::clone(&probability),
                                predecessor: Some(predecessor),
                            },
                        )?);
                        index
                    }
                };
                let ordinal = first.checked_add(index).ok_or_else(inconsistent_actions)?;
                let history = lineages.get(index).ok_or_else(inconsistent_actions)?;
                emit(owner, zone, ordinal, history)
            },
        )?;
        first = first
            .checked_add(lineages.len())
            .ok_or_else(inconsistent_actions)?;
    }
    Ok(())
}

fn inconsistent_actions() -> AutomatonError {
    AutomatonError::Invariant {
        invariant: "weighted-plan-retains-the-same-scheduled-action-on-every-positive-history",
    }
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn matching_offsets<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    offsets: &[(usize, Rational)],
    lineages: &[Arc<NativeWeightedPlanHistory>],
) -> Result<Option<usize>, Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<PolicyStateError>,
{
    for (index, lineage) in lineages.iter().enumerate() {
        let candidate = &lineage.offsets;
        owner.visit()?;
        if offsets.len() != candidate.len() {
            continue;
        }
        let mut matching = true;
        for ((time, value), (prior_time, prior_value)) in offsets.iter().zip(candidate) {
            owner.visit()?;
            if time != prior_time
                || !policy_number(timed.system(), |mut fund| {
                    value.same_with_funding(prior_value, &mut fund)
                })?
            {
                matching = false;
                break;
            }
        }
        if matching {
            return Ok(Some(index));
        }
    }
    Ok(None)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn collect_supports<Z: JointClockZone>(
    owner: &mut Z,
    count: usize,
    obligations: &[usize],
    alternatives: &[Alternative],
    active: Vec<usize>,
) -> Result<Option<Vec<NativeWeightedPlanScenario>>, Z::Stop> {
    let mut draws: Vec<Vec<usize>> = Vec::new();
    owner.reserve(&mut draws, obligations.len())?;
    draws.resize_with(obligations.len(), Vec::new);
    for branch in active {
        owner.visit()?;
        let alternative = alternatives.get(branch).ok_or_else(inconsistent_actions)?;
        let matched = draws
            .get_mut(alternative.obligation)
            .ok_or_else(inconsistent_actions)?;
        owner.reserve(matched, 1)?;
        matched.push(branch);
    }
    if draws.iter().any(Vec::is_empty) {
        return Ok(None);
    }
    let mut complete = Vec::new();
    for scenario in 0..count {
        let mut supports = Vec::new();
        owner.reserve(&mut supports, 1)?;
        supports.push(NativeWeightedPlanScenario::new());
        for (obligation, enabled) in obligations.iter().zip(&draws) {
            owner.visit()?;
            if *obligation != scenario {
                continue;
            }
            let mut extended = Vec::new();
            for support in supports {
                for &branch in enabled {
                    owner.visit()?;
                    let alternative = &alternatives[branch];
                    let mut next = Vec::new();
                    let requested = support
                        .len()
                        .checked_add(1)
                        .ok_or_else(inconsistent_actions)?;
                    owner.reserve(&mut next, requested)?;
                    next.extend(support.iter().cloned());
                    next.push(Arc::clone(&alternative.history));
                    owner.reserve(&mut extended, 1)?;
                    extended.push(next);
                }
            }
            supports = extended;
        }
        owner.reserve(&mut complete, supports.len())?;
        complete.extend(supports);
    }
    Ok(Some(complete))
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn action_arguments<Z>(
    timed: &TimedSystem<'_, '_>,
    owner: &mut Z,
    identity: &ScheduledIdentity,
    draw: &Draw,
) -> Result<Vec<Value>, Z::Stop>
where
    Z: JointClockZone,
    Z::Stop: From<PolicyStateError>,
{
    let system = timed.system();
    let mut parameters = system
        .random_parameter_positions(&identity.operation)
        .peekable();
    let mut random = draw.random.iter();
    let mut scheduled = identity.arguments.iter();
    let mut arguments = Vec::new();
    owner.reserve(&mut arguments, draw.transition.arguments().len())?;
    for position in 0..draw.transition.arguments().len() {
        owner.visit()?;
        let original = if parameters.next_if_eq(&position).is_some() {
            random.next()
        } else {
            scheduled.next()
        }
        .ok_or_else(inconsistent_actions)?;
        let copied = fund_plan_matrix(system, |admission, cancel| {
            system.clone_value_with_budget(original, system.identity_limits(), admission, cancel)
        })?
        .map_err(PolicyStateError::NativeKey)?;
        arguments.push(copied);
    }
    if random.next().is_some() || scheduled.next().is_some() || parameters.next().is_some() {
        return Err(inconsistent_actions().into());
    }
    Ok(arguments)
}

#[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
fn retain<T>(timed: &TimedSystem<'_, '_>, value: T) -> Result<Arc<T>, PolicyStateError> {
    // Pay for the owning handle before crossing the same Arc allocation
    // boundary used by original model states. The charge is authorization to
    // construct, rather than a system allocator receipt.
    let bytes = std::alloc::Layout::new::<(usize, usize, T)>().size();
    crate::automaton::fund_plan_matrix(timed.system(), |admission, _| admission.reserve(bytes))??;
    Ok(Arc::new(value))
}

#[implements("FSpec-FR-809-AC-1", "FR-1012-AC-19")]
fn copy_state(
    timed: &TimedSystem<'_, '_>,
    original: &ModelSimState,
) -> Result<ModelSimState, PolicyStateError> {
    let system = timed.system();
    fund_plan_matrix(system, |admission, cancel| {
        system.clone_state_with_budget(original, system.identity_limits(), admission, cancel)
    })?
    .map_err(PolicyStateError::NativeKey)
}
