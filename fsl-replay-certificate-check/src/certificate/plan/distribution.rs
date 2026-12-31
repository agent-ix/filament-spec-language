// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-809 exact stochastic supports and adversarial successor scenarios.

use filament_exact::{Integer, Rational, RationalArithmetic, Stop};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, ClauseOutcome, Draw, ModelKeyError, ModelSimState, ModelSystem, ScheduledIdentity,
    SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionFailure, StateKeyError};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::types::{copy_monitors, PlanOutcome, PlanScenario, RetainedPlanSemanticIncomplete};
use crate::certificate::exact_ops::{self, Route, RouteParts};

#[derive(Debug)]
pub(crate) enum DistributionKeyError {
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    Limit,
    /// A kernel stop while encoding a key, carried unchanged.
    Stopped(Box<StopRecord>),
    Failure(ExpansionFailure),
}

impl From<StateKeyError> for DistributionKeyError {
    fn from(original: StateKeyError) -> Self {
        match original {
            StateKeyError::Encoding(original) => Self::Encoding(original),
            StateKeyError::Stopped(stop) => Self::Stopped(Box::new(stop)),
            StateKeyError::NotAStop(failure) => Self::Failure(crate::state_key_failure(failure)),
        }
    }
}

impl From<Stop> for DistributionKeyError {
    fn from(stop: Stop) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(record) => Self::Stopped(Box::new(record)),
            failure @ (ExpansionFailure::Allocation { .. } | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Failure(failure)
            }
        }
    }
}

#[derive(Debug)]
pub(crate) enum AdvanceError {
    Expansion(ExpansionFailure),
    Invocation(PolicyStateError),
    Preparation(fsl_eval::simulation::model::PendingPackageForm),
    RetainedNativeEvaluation(SharedClauseOutcome),
    RetainedFamilyIncomplete(RetainedPlanSemanticIncomplete),
    Undecided {
        state: Vec<u8>,
        clause: Option<String>,
    },
    StateKey(fsl_foundation::diagnostic::EncodingRefusal),
}

impl From<Stop> for AdvanceError {
    fn from(stop: Stop) -> Self {
        match ExpansionFailure::from_stop(stop) {
            ExpansionFailure::Stopped(record) => {
                Self::Invocation(PolicyStateError::Stopped(record))
            }
            failure @ (ExpansionFailure::Allocation { .. } | ExpansionFailure::Fault(_)
            | ExpansionFailure::NativePredicateProvider(_)) => {
                Self::Expansion(failure)
            }
        }
    }
}

impl From<PolicyStateError> for AdvanceError {
    fn from(original: PolicyStateError) -> Self {
        Self::Invocation(original)
    }
}

impl From<ModelKeyError> for AdvanceError {
    fn from(original: ModelKeyError) -> Self {
        Self::Invocation(PolicyStateError::NativeKey(original))
    }
}

impl From<StateKeyError> for AdvanceError {
    fn from(original: StateKeyError) -> Self {
        match original {
            StateKeyError::Encoding(original) => Self::StateKey(original),
            StateKeyError::Stopped(stop) => Self::Invocation(PolicyStateError::from(stop)),
            StateKeyError::NotAStop(failure) => Self::Expansion(crate::state_key_failure(failure)),
        }
    }
}

/// Derive a grouped random action from one completed native candidate; `None`
/// when a random argument has no checked mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn derive_action(
    system: &ModelSystem<'_>,
    transition: &ModelTransition,
    receiver: &filament_exact::ObjectReference,
    arguments: &[filament_exact::Value],
    state: &ModelSimState,
    route: &(impl Route + ?Sized),
) -> Result<Option<Action>, AdvanceError> {
    let mut positions = Vec::new();
    for position in system.random_parameter_positions(transition.operation()) {
        exact_ops::growth(&mut positions, 1, route)?;
        positions.push(position);
    }
    positions.sort_unstable();
    let mut probability = exact_ops::whole(&Integer::one(), route)?;
    let mut random = Vec::new();
    exact_ops::growth(&mut random, positions.len(), route)?;
    let mut scheduled_arguments = Vec::new();
    exact_ops::growth(
        &mut scheduled_arguments,
        arguments.len().saturating_sub(positions.len()),
        route,
    )?;
    for (position, value) in arguments.iter().enumerate() {
        let copy = value.checked_copy(route.bounds())?;
        if positions.binary_search(&position).is_ok() {
            let Some(mass) =
                system.random_value_probability(transition.operation(), position, value)
            else {
                return Ok(None);
            };
            probability =
                exact_ops::rational(RationalArithmetic::Multiply(&probability, mass), route)?;
            exact_ops::growth(&mut random, 1, route)?;
            random.push(copy);
        } else {
            exact_ops::growth(&mut scheduled_arguments, 1, route)?;
            scheduled_arguments.push(copy);
        }
    }
    let identity = ScheduledIdentity {
        operation: transition.operation().to_owned(),
        receiver: receiver.clone(),
        arguments: scheduled_arguments,
    };
    let (bounds, storage, limits) = (route.bounds(), route.storage(), system.identity_limits());
    let mut successors = Vec::new();
    exact_ops::growth(&mut successors, 1, route)?;
    successors.push((
        system.clone_transition_within(transition, limits, bounds, storage)?,
        system.clone_state_within(state, limits, bounds, storage)?,
    ));
    let mut draws = Vec::new();
    exact_ops::growth(&mut draws, 1, route)?;
    draws.push(Draw {
        transition: system.clone_transition_within(transition, limits, bounds, storage)?,
        random,
        probability,
        successors,
        rewards: Vec::new(),
    });
    Ok(Some(Action { identity, draws }))
}

/// Merge one completed candidate into its scheduled action, keeping separate
/// random draws and grouping equal transition identities as successors.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn group_action(
    actions: &mut Vec<Action>,
    mut action: Action,
    route: &(impl Route + ?Sized),
) -> Result<(), Stop> {
    let Some(existing) = actions
        .iter_mut()
        .find(|candidate| candidate.identity == action.identity)
    else {
        exact_ops::growth(actions, 1, route)?;
        actions.push(action);
        return Ok(());
    };
    for draw in action.draws.drain(..) {
        match existing
            .draws
            .iter_mut()
            .find(|candidate| candidate.transition == draw.transition)
        {
            Some(candidate) => {
                exact_ops::growth(&mut candidate.successors, draw.successors.len(), route)?;
                candidate.successors.extend(draw.successors);
            }
            None => {
                exact_ops::growth(&mut existing.draws, 1, route)?;
                existing.draws.push(draw);
            }
        }
    }
    Ok(())
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-259-AC-7")]
fn actions_at(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError> {
    let mut operations = Vec::new();
    for (declaring, name, _) in system.operations() {
        exact_ops::growth(&mut operations, 1, &*exec)?;
        operations.push((declaring, name.to_owned()));
    }
    actions_at_with_guards(system, state, &operations, None, exec)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14", "FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
pub(crate) fn actions_at_with_guards(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    operations: &[(filament_exact::EffectiveId, String)],
    guards: Option<&[(filament_exact::EffectiveId, String, String)]>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError> {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let parts = RouteParts::of(exec);
    let mut actions: Vec<Action> = Vec::new();
    let mut undecided = None;
    let mut failure = None;
    let mut visit = |event: Event<'_>| match event {
        Event::Begin(_) | Event::Disabled(_) => Control::Continue,
        Event::Completed {
            transition,
            receiver,
            arguments,
            state,
            ..
        } => {
            let grouped = derive_action(system, transition, receiver, arguments, state, &parts)
                .and_then(|derived| match derived {
                    Some(action) => Ok(group_action(&mut actions, action, &parts).map(|()| true)?),
                    None => Ok(false),
                });
            match grouped {
                Ok(true) => Control::Continue,
                Ok(false) => {
                    failure = Some(AdvanceError::Expansion(ExpansionFailure::Fault(
                        CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    )));
                    Control::Stop
                }
                Err(error) => {
                    failure = Some(error);
                    Control::Stop
                }
            }
        }
        Event::Undetermined {
            transition: _,
            clause,
            outcome,
        } => {
            failure = match &*outcome {
                ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                    undecided = Some(clause.to_owned());
                    None
                }
                ClauseOutcome::KernelStopped(stop) => Some(AdvanceError::Expansion(
                    ExpansionFailure::Stopped(stop.clone()),
                )),
                ClauseOutcome::Stopped(cause) => {
                    Some(AdvanceError::Expansion(ExpansionFailure::Fault(*cause)))
                }
                ClauseOutcome::FamilyIncomplete(_) => {
                    Some(match RetainedPlanSemanticIncomplete::new(outcome) {
                        Ok(retained) => AdvanceError::RetainedFamilyIncomplete(retained),
                        Err(unexpected) => AdvanceError::RetainedNativeEvaluation(unexpected),
                    })
                }
                ClauseOutcome::Allocation { .. }
                | ClauseOutcome::KernelRefused(_)
                | ClauseOutcome::FamilyRefused(_)
                | ClauseOutcome::NotBoolean => {
                    Some(AdvanceError::RetainedNativeEvaluation(outcome))
                }
            };
            Control::Stop
        }
    };
    let native = match guards {
        Some(guards) => {
            system.visit_timed_plan_candidates(state, operations, guards, &mut visit, exec)
        }
        None => system.visit_plan_candidates(state, operations, &mut visit, exec),
    };
    if let Some(error) = failure {
        return Err(error);
    }
    native.map_err(|original| match original {
        fsl_eval::simulation::model::NativeCandidateError::Expansion(original) => {
            AdvanceError::Expansion(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::Identity(original) => {
            AdvanceError::Invocation(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::ContractStopped(stop) => {
            AdvanceError::Expansion(ExpansionFailure::Stopped(stop))
        }
        fsl_eval::simulation::model::NativeCandidateError::Cancelled(cause) => {
            AdvanceError::Invocation(PolicyStateError::Stopped(
                fsl_foundation::stop_record::StopRecord::interruption(cause),
            ))
        }
        fsl_eval::simulation::model::NativeCandidateError::Preparation(original) => {
            AdvanceError::Preparation(original)
        }
    })?;
    if let Some(clause) = undecided {
        let (state, _) = system.state_key(state, system.identity_limits(), exec)?;
        return Err(AdvanceError::Undecided {
            state,
            clause: Some(clause),
        });
    }
    fsl_eval::automaton::retain_complete_plan_actions(exec, actions)
        .map_err(AdvanceError::Invocation)
}

pub(crate) fn common_actions(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError> {
    let Some(first) = scenarios
        .first()
        .and_then(|scenario| scenario.outcomes.first())
    else {
        return Ok(Vec::new());
    };
    let mut actions = actions_at(system, &first.state, exec)?;
    let mut others = Vec::new();
    for outcome in scenarios
        .iter()
        .flat_map(|scenario| scenario.outcomes.iter())
        .skip(1)
    {
        let enabled = actions_at(system, &outcome.state, exec)?;
        exact_ops::growth(&mut others, 1, &*exec)?;
        others.push(enabled);
    }
    actions.retain(|action| {
        others.iter().all(|actions| {
            actions
                .iter()
                .any(|candidate| candidate.identity == action.identity)
        })
    });
    Ok(actions)
}

/// Advance one scenario by a fixed scheduled identity. Each random draw
/// contributes exact mass; a draw's several post-states create adversarial
/// scenario alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn advance_scenario(
    system: &ModelSystem<'_>,
    scenario: &PlanScenario,
    identity: &ScheduledIdentity,
    exec: &mut EvalContext<'_>,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError> {
    let mut partials = Vec::new();
    exact_ops::growth(&mut partials, 1, &*exec)?;
    partials.push(PlanScenario {
        outcomes: Vec::new(),
    });
    for prior in &scenario.outcomes {
        let actions = actions_at(system, &prior.state, exec)?;
        let Some(action) = actions
            .into_iter()
            .find(|action| action.identity == *identity)
        else {
            return Ok(None);
        };
        let Some(per_prior) = weighted_successors(system, prior, &action.draws, &*exec)? else {
            return Ok(None);
        };
        let count = partials
            .len()
            .checked_mul(per_prior.len())
            .ok_or_else(|| exact_ops::capacity(usize::MAX))?;
        let mut combined = Vec::new();
        exact_ops::growth(&mut combined, count, &*exec)?;
        for partial in &partials {
            for support in &per_prior {
                let mut outcomes = Vec::new();
                exact_ops::growth(
                    &mut outcomes,
                    partial.outcomes.len().saturating_add(support.len()),
                    &*exec,
                )?;
                for outcome in partial.outcomes.iter().chain(support) {
                    outcomes.push(outcome.copy(system, &*exec)?);
                }
                combined.push(PlanScenario { outcomes });
            }
        }
        partials = combined;
    }
    for scenario in &mut partials {
        canonicalize_scenario(system, scenario, exec)?;
    }
    Ok(Some(partials))
}

/// Form one weighted support over mutually exclusive random draws. Multiple
/// successors for one draw produce adversarial alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn weighted_successors(
    system: &ModelSystem<'_>,
    prior: &PlanOutcome,
    draws: &[Draw],
    route: &(impl Route + ?Sized),
) -> Result<Option<Vec<Vec<PlanOutcome>>>, AdvanceError> {
    let mut scenarios: Vec<Vec<PlanOutcome>> = Vec::new();
    exact_ops::growth(&mut scenarios, 1, route)?;
    scenarios.push(Vec::new());
    for draw in draws {
        if draw.successors.is_empty() {
            return Ok(None);
        }
        let probability = exact_ops::rational(
            RationalArithmetic::Multiply(&prior.probability, &draw.probability),
            route,
        )?;
        let count = scenarios
            .len()
            .checked_mul(draw.successors.len())
            .ok_or_else(|| exact_ops::capacity(usize::MAX))?;
        let mut extended = Vec::new();
        exact_ops::growth(&mut extended, count, route)?;
        for scenario in &scenarios {
            for (_, successor) in &draw.successors {
                let mut next = Vec::new();
                exact_ops::growth(&mut next, scenario.len().saturating_add(1), route)?;
                for outcome in scenario {
                    next.push(outcome.copy(system, route)?);
                }
                next.push(PlanOutcome {
                    state: system.clone_state_within(
                        successor,
                        system.identity_limits(),
                        route.bounds(),
                        route.storage(),
                    )?,
                    probability: exact_ops::copy_rational(&probability, route)?,
                    monitors: copy_monitors(&prior.monitors, route)?,
                });
                extended.push(next);
            }
        }
        scenarios = extended;
    }
    Ok(Some(scenarios))
}

pub(crate) fn advance_scenarios(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    identity: &ScheduledIdentity,
    exec: &mut EvalContext<'_>,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError> {
    let mut reached = Vec::new();
    for scenario in scenarios {
        let Some(mut variants) = advance_scenario(system, scenario, identity, exec)? else {
            return Ok(None);
        };
        exact_ops::growth(&mut reached, variants.len(), &*exec)?;
        reached.append(&mut variants);
    }
    Ok(Some(reached))
}

/// Order the outcomes of `scenario` by state key and monitors, adding the
/// exact mass of outcomes equal in both.
#[implements("FR-259-AC-7")]
fn canonicalize_scenario(
    system: &ModelSystem<'_>,
    scenario: &mut PlanScenario,
    exec: &EvalContext<'_>,
) -> Result<(), AdvanceError> {
    let mut keyed = Vec::new();
    exact_ops::growth(&mut keyed, scenario.outcomes.len(), exec)?;
    for outcome in scenario.outcomes.drain(..) {
        let (key, _) = system.state_key(&outcome.state, system.identity_limits(), exec)?;
        keyed.push((key, outcome));
    }
    keyed.sort_by(|(left_key, left), (right_key, right)| {
        left_key
            .cmp(right_key)
            .then_with(|| left.monitors.cmp(&right.monitors))
    });
    let mut previous_key: Option<Vec<u8>> = None;
    for (state_key, outcome) in keyed {
        exec.bounds().poll()?;
        if let (Some(key), Some(previous)) = (&previous_key, scenario.outcomes.last_mut()) {
            if *key == state_key && previous.monitors == outcome.monitors {
                previous.probability = exact_ops::rational(
                    RationalArithmetic::Add(&previous.probability, &outcome.probability),
                    exec,
                )?;
                continue;
            }
        }
        exact_ops::growth(&mut scenario.outcomes, 1, exec)?;
        scenario.outcomes.push(outcome);
        previous_key = Some(state_key);
    }
    Ok(())
}

/// The canonical identity of the support and its adversarial alternatives.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-259-AC-7")]
pub(crate) fn key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    bound: u64,
    exec: &EvalContext<'_>,
) -> Result<Vec<u8>, DistributionKeyError> {
    fn append(
        output: &mut Vec<u8>,
        bytes: &[u8],
        bound: u64,
        exec: &EvalContext<'_>,
    ) -> Result<(), DistributionKeyError> {
        let length = u64::try_from(bytes.len()).map_err(|_| exact_ops::capacity(bytes.len()))?;
        let needed = u64::try_from(output.len())
            .ok()
            .and_then(|used| used.checked_add(8))
            .and_then(|used| used.checked_add(length))
            .ok_or(DistributionKeyError::Limit)?;
        if needed > bound {
            return Err(DistributionKeyError::Limit);
        }
        let additional = bytes
            .len()
            .checked_add(8)
            .ok_or_else(|| exact_ops::capacity(usize::MAX))?;
        exact_ops::growth(output, additional, exec)?;
        output.extend_from_slice(&length.to_be_bytes());
        output.extend_from_slice(bytes);
        Ok(())
    }

    let mut encoded_scenarios = Vec::new();
    exact_ops::growth(&mut encoded_scenarios, scenarios.len(), exec)?;
    for scenario in scenarios {
        let mut encoded_outcomes = Vec::new();
        exact_ops::growth(&mut encoded_outcomes, scenario.outcomes.len(), exec)?;
        for outcome in &scenario.outcomes {
            let (state, _) = system.state_key(&outcome.state, system.identity_limits(), exec)?;
            let probability = rational_text(&outcome.probability, exec)?;
            let mut encoded = Vec::new();
            append(&mut encoded, &state, bound, exec)?;
            append(&mut encoded, &probability, bound, exec)?;
            for monitor in &outcome.monitors {
                append(&mut encoded, monitor, bound, exec)?;
            }
            encoded_outcomes.push(encoded);
        }
        encoded_outcomes.sort_unstable();
        let mut encoded = Vec::new();
        for outcome in encoded_outcomes {
            append(&mut encoded, &outcome, bound, exec)?;
        }
        encoded_scenarios.push(encoded);
    }
    encoded_scenarios.sort_unstable();
    let mut encoded = Vec::new();
    for scenario in encoded_scenarios {
        append(&mut encoded, &scenario, bound, exec)?;
    }
    Ok(encoded)
}

/// The canonical `numerator/denominator` spelling of `value`, rendered under
/// the route's bounds.
fn rational_text(value: &Rational, exec: &EvalContext<'_>) -> Result<Vec<u8>, Stop> {
    let numerator = value
        .numerator()
        .to_decimal_text(exec.bounds(), exec.builder())?;
    let denominator = value
        .denominator()
        .to_decimal_text(exec.bounds(), exec.builder())?;
    let mut text = Vec::new();
    exact_ops::growth(
        &mut text,
        numerator
            .len()
            .saturating_add(1)
            .saturating_add(denominator.len()),
        exec,
    )?;
    text.extend_from_slice(numerator.as_bytes());
    text.push(b'/');
    text.extend_from_slice(denominator.as_bytes());
    Ok(text)
}

/// Construct the initial deterministic support.
pub(crate) fn initial(
    state: ModelSimState,
    monitors: Vec<Vec<u8>>,
    route: &(impl Route + ?Sized),
) -> Result<PlanScenario, Stop> {
    let mut outcomes = Vec::new();
    exact_ops::growth(&mut outcomes, 1, route)?;
    outcomes.push(PlanOutcome {
        state,
        probability: exact_ops::whole(&Integer::one(), route)?,
        monitors,
    });
    Ok(PlanScenario { outcomes })
}
