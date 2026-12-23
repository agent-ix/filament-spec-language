// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-809 exact stochastic supports and adversarial successor scenarios.

use filament_exact::{Rational, RationalArithmetic, Stop};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, ClauseOutcome, Draw, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionFailure, StateKeyError};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;

use super::{PlanOutcome, PlanScenario};
use crate::plan_source::PlanOperations;
use crate::route::{self, RouteParts};

/// The native operations a walk visits and, for a timed system, their guards.
pub(crate) type NativeOperations<'a> = (
    &'a [(filament_exact::EffectiveId, String)],
    Option<&'a [(filament_exact::EffectiveId, String, String)]>,
);

/// Every combination of one successor per draw, each with its probability.
type WeightedSupport<T> = Vec<Vec<(T, Rational)>>;

#[derive(Debug)]
pub(crate) enum DistributionKeyError {
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    Capacity {
        requested: usize,
    },
    Limit,
    /// The kernel stopped the key's construction: a value limit, a storage
    /// bound, cancellation or a physical failure, as it arose.
    Stopped(StopRecord),
    /// An allocation or semantic failure that has no portable stop record.
    Failure(ExpansionFailure),
}

#[derive(Debug)]
pub(crate) enum AdvanceError<T> {
    Expansion(ExpansionFailure),
    Invocation(fsl_eval::automaton::PolicyStateError),
    Preparation(fsl_eval::simulation::model::PendingPackageForm),
    RetainedNativeEvaluation(SharedClauseOutcome),
    RetainedFamilyIncomplete(T),
    Undecided,
    StateKey(fsl_foundation::diagnostic::EncodingRefusal),
}

fn advance_key_error<T>(error: StateKeyError, ctx: &EvalContext<'_>) -> AdvanceError<T> {
    match error {
        StateKeyError::Encoding(refusal) => AdvanceError::StateKey(refusal),
        StateKeyError::Stopped(stop) => AdvanceError::Invocation(PolicyStateError::from(stop)),
        StateKeyError::NotAStop(failure) => match route_failure(failure.0, ctx) {
            DistributionKeyError::Failure(failure) => AdvanceError::Expansion(failure),
            DistributionKeyError::Stopped(record) => {
                AdvanceError::Invocation(PolicyStateError::from(record))
            }
            DistributionKeyError::Capacity { .. }
            | DistributionKeyError::Encoding(_)
            | DistributionKeyError::Limit => unreachable!("NotAStop has no encoding or bound"),
        },
    }
}

fn distribution_key_error(error: StateKeyError, ctx: &EvalContext<'_>) -> DistributionKeyError {
    match error {
        StateKeyError::Encoding(refusal) => DistributionKeyError::Encoding(refusal),
        StateKeyError::Stopped(stop) => DistributionKeyError::Stopped(stop),
        StateKeyError::NotAStop(failure) => route_failure(failure.0, ctx),
    }
}

/// Why a completed native candidate gave no action.
#[derive(Debug)]
pub(crate) enum ActionDerivationError {
    /// The candidate does not carry a random mass the model declares.
    Malformed,
    /// The kernel or the state copy stopped the derivation.
    Stopped(PolicyStateError),
}

/// Derive a grouped random action from one completed native candidate.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn derive_action(
    system: &ModelSystem<'_>,
    transition: &ModelTransition,
    receiver: &filament_exact::ObjectReference,
    arguments: &[filament_exact::Value],
    state: &ModelSimState,
    route: &RouteParts<'_>,
) -> Result<Action, ActionDerivationError> {
    let stopped = |stop: Stop| ActionDerivationError::Stopped(PolicyStateError::from(stop));
    let mut positions = system
        .random_parameter_positions(transition.operation())
        .collect::<Vec<_>>();
    positions.sort_unstable();
    let mut probability = route::one(route).map_err(stopped)?;
    let mut random = Vec::with_capacity(positions.len());
    let mut scheduled_arguments =
        Vec::with_capacity(arguments.len().saturating_sub(positions.len()));
    for (position, value) in arguments.iter().enumerate() {
        if positions.binary_search(&position).is_ok() {
            let Some(mass) =
                system.random_value_probability(transition.operation(), position, value)
            else {
                return Err(ActionDerivationError::Malformed);
            };
            probability = route::rational(RationalArithmetic::Multiply(&probability, mass), route)
                .map_err(stopped)?;
            random.push(crate::copy::value(value, route).map_err(stopped)?);
        } else {
            scheduled_arguments.push(crate::copy::value(value, route).map_err(stopped)?);
        }
    }
    let identity = ScheduledIdentity {
        operation: transition.operation().to_owned(),
        receiver: receiver.clone(),
        arguments: scheduled_arguments,
    };
    let post = system
        .clone_state_within(
            state,
            system.identity_limits(),
            route.bounds(),
            route.storage(),
        )
        .map_err(|error| ActionDerivationError::Stopped(PolicyStateError::NativeKey(error)))?;
    Ok(Action {
        identity,
        draws: vec![Draw {
            transition: transition.clone(),
            random,
            probability,
            successors: vec![(transition.clone(), post)],
            rewards: Vec::new(),
        }],
    })
}

/// Merge one completed candidate into its scheduled action, keeping separate
/// random draws and grouping equal transition identities as successors.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn group_action(actions: &mut Vec<Action>, mut action: Action) {
    let Some(existing) = actions
        .iter_mut()
        .find(|candidate| candidate.identity == action.identity)
    else {
        actions.push(action);
        return;
    };
    for draw in action.draws.drain(..) {
        match existing
            .draws
            .iter_mut()
            .find(|candidate| candidate.transition == draw.transition)
        {
            Some(candidate) => candidate.successors.extend(draw.successors),
            None => existing.draws.push(draw),
        }
    }
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
pub(crate) fn actions_at<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let operations = system
        .operations()
        .into_iter()
        .map(|(declaring, name, _)| (declaring, name.to_owned()))
        .collect::<Vec<_>>();
    actions_at_with_guards(system, ops, state, (&operations, None), ctx)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14", "FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
pub(crate) fn actions_at_with_guards<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    (operations, guards): NativeOperations<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let route = RouteParts::of(ctx);
    let mut actions: Vec<Action> = Vec::new();
    let mut undecided = false;
    let mut denied = None;
    let mut derivation_stop = None;
    let mut family_incomplete = None;
    let mut native_failure = None;
    let mut native_accounting = None;
    let mut visit = |event: Event<'_>| match event {
        Event::Begin(_) | Event::Disabled(_) => Control::Continue,
        Event::Completed {
            transition,
            receiver,
            arguments,
            state,
            ..
        } => match derive_action(system, transition, receiver, arguments, state, &route) {
            Ok(action) => {
                group_action(&mut actions, action);
                Control::Continue
            }
            Err(ActionDerivationError::Malformed) => {
                denied = Some(ExpansionFailure::fault(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )));
                Control::Stop
            }
            Err(ActionDerivationError::Stopped(stop)) => {
                derivation_stop = Some(stop);
                Control::Stop
            }
        },
        Event::Undetermined {
            transition,
            outcome,
            ..
        } => match &*outcome {
            ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                undecided = true;
                let _ = transition;
                Control::Stop
            }
            ClauseOutcome::KernelStopped(stop) => {
                native_accounting = Some(stop.clone());
                Control::Stop
            }
            ClauseOutcome::FamilyIncomplete(_) => {
                family_incomplete = Some(AdvanceError::RetainedFamilyIncomplete(
                    ops.retain_semantic_incomplete(outcome)
                        .expect("the original event was classified as semantic incomplete"),
                ));
                Control::Stop
            }
            ClauseOutcome::Allocation { .. }
            | ClauseOutcome::KernelRefused(_)
            | ClauseOutcome::FamilyRefused(_)
            | ClauseOutcome::NotBoolean
            | ClauseOutcome::Stopped(_) => {
                native_failure = Some(outcome);
                Control::Stop
            }
        },
    };
    let native = match guards {
        Some(guards) => {
            system.visit_timed_plan_candidates(state, operations, guards, &mut visit, ctx)
        }
        None => system.visit_plan_candidates(state, operations, &mut visit, ctx),
    };
    if let Some(original) = native_failure {
        return Err(AdvanceError::RetainedNativeEvaluation(original));
    }
    if let Some(original) = native_accounting {
        return Err(AdvanceError::Invocation(PolicyStateError::from(original)));
    }
    if let Some(original) = derivation_stop {
        return Err(AdvanceError::Invocation(original));
    }
    if let Some(error) = family_incomplete {
        return Err(error);
    }
    if let Some(stop) = denied {
        return Err(AdvanceError::Expansion(stop));
    }
    native.map_err(|original| match original {
        fsl_eval::simulation::model::NativeCandidateError::Expansion(original) => {
            AdvanceError::Expansion(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::Identity(original) => {
            AdvanceError::Invocation(original)
        }
        fsl_eval::simulation::model::NativeCandidateError::ContractStopped(original) => {
            AdvanceError::Invocation(PolicyStateError::from(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Cancelled(cause) => {
            AdvanceError::Invocation(PolicyStateError::Stopped(StopRecord::interruption(cause)))
        }
        fsl_eval::simulation::model::NativeCandidateError::Preparation(original) => {
            AdvanceError::Preparation(original)
        }
    })?;
    if undecided {
        return Err(AdvanceError::Undecided);
    }
    fsl_eval::automaton::retain_complete_plan_actions(ctx, actions)
        .map_err(AdvanceError::Invocation)
}

pub(crate) fn common_actions<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let Some(first) = scenarios
        .first()
        .and_then(|scenario| scenario.outcomes.first())
    else {
        return Ok(Vec::new());
    };
    let actions = actions_at::<R, O>(system, ops, &first.state, ctx)?;
    let mut remaining = scenarios
        .iter()
        .flat_map(|scenario| scenario.outcomes.iter())
        .skip(1);
    let mut others = Vec::new();
    for outcome in &mut remaining {
        others.push(actions_at::<R, O>(system, ops, &outcome.state, ctx)?);
    }
    Ok(actions
        .into_iter()
        .filter(|action| {
            others.iter().all(|actions| {
                actions
                    .iter()
                    .any(|candidate| candidate.identity == action.identity)
            })
        })
        .collect())
}

/// Advance one scenario by a fixed scheduled identity. Each random draw
/// contributes exact mass; a draw's several post-states create adversarial
/// scenario alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn advance_scenario<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenario: &PlanScenario,
    identity: &ScheduledIdentity,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut partials = vec![PlanScenario {
        outcomes: Vec::new(),
    }];
    for prior in &scenario.outcomes {
        let actions = actions_at::<R, O>(system, ops, &prior.state, ctx)?;
        let Some(action) = actions
            .into_iter()
            .find(|action| action.identity == *identity)
        else {
            return Ok(None);
        };
        let invocation = |error: PolicyStateError| AdvanceError::Invocation(error);
        let route = RouteParts::of(ctx);
        let mut draws = Vec::new();
        route::growth(&mut draws, action.draws.len(), &route)
            .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
        for draw in &action.draws {
            let mut states = Vec::new();
            route::growth(&mut states, draw.successors.len(), &route)
                .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
            for (_, state) in &draw.successors {
                states.push(
                    system
                        .clone_state_within(
                            state,
                            system.identity_limits(),
                            route.bounds(),
                            route.storage(),
                        )
                        .map_err(|error| invocation(PolicyStateError::NativeKey(error)))?,
                );
            }
            let probability = draw
                .probability
                .checked_copy(route.bounds(), route.storage())
                .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
            draws.push((probability, states));
        }
        let Some(per_prior) = weighted_successors(&prior.probability, draws, &route)
            .map_err(|stop| invocation(PolicyStateError::from(stop)))?
        else {
            return Ok(None);
        };
        let mut supports = Vec::new();
        route::growth(&mut supports, per_prior.len(), &route)
            .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
        for outcomes in per_prior {
            let mut support = Vec::new();
            route::growth(&mut support, outcomes.len(), &route)
                .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
            for (state, probability) in outcomes {
                support.push(PlanOutcome {
                    state,
                    probability,
                    monitors: fsl_eval::automaton::StepPolicy::copy_states(&prior.monitors, ctx)
                        .map_err(invocation)?,
                });
            }
            supports.push(PlanScenario { outcomes: support });
        }
        let mut combined = Vec::new();
        route::growth(&mut combined, partials.len() * supports.len(), &route)
            .map_err(|stop| invocation(PolicyStateError::from(stop)))?;
        for partial in &partials {
            for support in &supports {
                let mut scenario =
                    crate::copy::scenario(partial, system, ctx).map_err(invocation)?;
                for outcome in &support.outcomes {
                    scenario
                        .outcomes
                        .push(crate::copy::outcome(outcome, system, ctx).map_err(invocation)?);
                }
                combined.push(scenario);
            }
        }
        partials = combined;
    }
    for scenario in &mut partials {
        canonicalize_scenario(system, scenario, ctx)?;
    }
    Ok(Some(partials))
}

/// Form one weighted support over mutually exclusive random draws. Multiple
/// successors for one draw produce adversarial alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn weighted_successors<T: Clone>(
    prior_probability: &Rational,
    draws: impl IntoIterator<Item = (Rational, Vec<T>)>,
    route: &RouteParts<'_>,
) -> Result<Option<WeightedSupport<T>>, Stop> {
    let mut scenarios: WeightedSupport<T> = vec![Vec::new()];
    for (draw_probability, successors) in draws {
        if successors.is_empty() {
            return Ok(None);
        }
        let probability = route::rational(
            RationalArithmetic::Multiply(prior_probability, &draw_probability),
            route,
        )?;
        let mut extended = Vec::new();
        route::growth(&mut extended, scenarios.len() * successors.len(), route)?;
        for scenario in &scenarios {
            for successor in &successors {
                let mut next = Vec::new();
                route::growth(&mut next, scenario.len() + 1, route)?;
                for (kept, mass) in scenario {
                    next.push((
                        kept.clone(),
                        mass.checked_copy(route.bounds(), route.storage())?,
                    ));
                }
                next.push((
                    successor.clone(),
                    probability.checked_copy(route.bounds(), route.storage())?,
                ));
                extended.push(next);
            }
        }
        scenarios = extended;
    }
    Ok(Some(scenarios))
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn merge_equal_probability<K: PartialEq>(
    previous_key: &K,
    next_key: &K,
    previous_monitors: &[Vec<u8>],
    next_monitors: &[Vec<u8>],
    previous: &mut Rational,
    next: &Rational,
    route: &RouteParts<'_>,
) -> Result<bool, Stop> {
    if previous_key != next_key || previous_monitors != next_monitors {
        return Ok(false);
    }
    *previous = route::rational(RationalArithmetic::Add(previous, next), route)?;
    Ok(true)
}

pub(crate) fn advance_scenarios<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    identity: &ScheduledIdentity,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut reached = Vec::new();
    for scenario in scenarios {
        let Some(mut variants) = advance_scenario::<R, O>(system, ops, scenario, identity, ctx)?
        else {
            return Ok(None);
        };
        reached.append(&mut variants);
    }
    Ok(Some(reached))
}

#[implements("FR-259-AC-7")]
pub(crate) fn canonicalize_scenario<T>(
    system: &ModelSystem<'_>,
    scenario: &mut PlanScenario,
    ctx: &EvalContext<'_>,
) -> Result<(), AdvanceError<T>> {
    let route = RouteParts::of(ctx);
    let mut keyed = scenario
        .outcomes
        .drain(..)
        .map(|outcome| {
            system
                .state_key(&outcome.state, system.identity_limits(), ctx)
                .map(|(key, _)| (key, outcome))
                .map_err(|error| advance_key_error(error, ctx))
        })
        .collect::<Result<Vec<_>, _>>()?;
    keyed.sort_by(|(left_key, left), (right_key, right)| {
        left_key
            .cmp(right_key)
            .then_with(|| left.monitors.cmp(&right.monitors))
    });
    for (state_key, outcome) in keyed {
        if let Some(previous) = scenario.outcomes.last_mut() {
            let (previous_key, _) = system
                .state_key(&previous.state, system.identity_limits(), ctx)
                .map_err(|error| advance_key_error(error, ctx))?;
            if merge_equal_probability(
                &previous_key,
                &state_key,
                &previous.monitors,
                &outcome.monitors,
                &mut previous.probability,
                &outcome.probability,
                &route,
            )
            .map_err(|stop| AdvanceError::Invocation(PolicyStateError::from(stop)))?
            {
                continue;
            }
        }
        scenario.outcomes.push(outcome);
    }
    Ok(())
}

/// The canonical identity of the support and its adversarial alternatives.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-259-AC-7")]
pub(crate) fn key(
    system: &ModelSystem<'_>,
    scenarios: &[PlanScenario],
    bound: Option<u64>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<u8>, DistributionKeyError> {
    let route = RouteParts::of(ctx);

    fn append(
        route: &RouteParts<'_>,
        output: &mut Vec<u8>,
        bytes: &[u8],
        bound: Option<u64>,
        ctx: &EvalContext<'_>,
    ) -> Result<(), DistributionKeyError> {
        let length = u64::try_from(bytes.len()).map_err(|_| DistributionKeyError::Capacity {
            requested: bytes.len(),
        })?;
        let needed = output.len() as u128 + 8 + u128::from(length);
        if bound.is_some_and(|bound| needed > u128::from(bound)) {
            return Err(DistributionKeyError::Limit);
        }
        let additional = bytes
            .len()
            .checked_add(8)
            .ok_or(DistributionKeyError::Capacity {
                requested: usize::MAX,
            })?;
        route::growth(output, additional, route).map_err(|stop| route_failure(stop, ctx))?;
        output.extend_from_slice(&length.to_be_bytes());
        output.extend_from_slice(bytes);
        Ok(())
    }

    let mut encoded_scenarios = Vec::new();
    route::growth(&mut encoded_scenarios, scenarios.len(), &route)
        .map_err(|stop| route_failure(stop, ctx))?;
    for scenario in scenarios {
        let mut encoded_outcomes = Vec::new();
        route::growth(&mut encoded_outcomes, scenario.outcomes.len(), &route)
            .map_err(|stop| route_failure(stop, ctx))?;
        for outcome in &scenario.outcomes {
            let (state, _) = system
                .state_key(&outcome.state, system.identity_limits(), ctx)
                .map_err(|error| distribution_key_error(error, ctx))?;
            let probability = route::rational_text(&outcome.probability, &route)
                .map_err(|stop| route_failure(stop, ctx))?;
            let mut encoded = Vec::new();
            append(&route, &mut encoded, &state, bound, ctx)?;
            append(&route, &mut encoded, probability.as_bytes(), bound, ctx)?;
            for monitor in &outcome.monitors {
                append(&route, &mut encoded, monitor, bound, ctx)?;
            }
            encoded_outcomes.push(encoded);
        }
        encoded_outcomes.sort_unstable();
        let mut encoded = Vec::new();
        for outcome in encoded_outcomes {
            append(&route, &mut encoded, &outcome, bound, ctx)?;
        }
        encoded_scenarios.push(encoded);
    }
    encoded_scenarios.sort_unstable();
    let mut encoded = Vec::new();
    for scenario in encoded_scenarios {
        append(&route, &mut encoded, &scenario, bound, ctx)?;
    }
    Ok(encoded)
}

pub(super) fn route_failure(stop: Stop, ctx: &EvalContext<'_>) -> DistributionKeyError {
    match ctx.portable_stop(stop, None) {
        Ok(record) => DistributionKeyError::Stopped(*record),
        Err(fsl_foundation::stop_record::NotAStop(stop)) => {
            let failure = match stop {
                Stop::Physical(filament_exact::PhysicalStop::Allocation { requested_bytes }) => {
                    ExpansionFailure::allocation(requested_bytes)
                }
                Stop::Physical(filament_exact::PhysicalStop::Capacity { .. }) => {
                    ExpansionFailure::fault(CatalogCode::new(
                        "resource_exhausted",
                        "reservation-size-overflow",
                    ))
                }
                Stop::Semantic(_) => ExpansionFailure::fault(CatalogCode::new(
                    "runtime_invariant",
                    "established-invariant-broken",
                )),
                Stop::Cancelled { .. }
                | Stop::ValueLimit { .. }
                | Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { .. }) => {
                    unreachable!("portable kernel stops were retained as StopRecord")
                }
            };
            DistributionKeyError::Failure(failure)
        }
    }
}

/// Construct the initial deterministic support.
///
/// # Errors
/// The kernel stop of building the unit mass under `ctx`.
pub(crate) fn initial(
    state: ModelSimState,
    monitors: Vec<Vec<u8>>,
    ctx: &EvalContext<'_>,
) -> Result<PlanScenario, Stop> {
    Ok(PlanScenario {
        outcomes: vec![PlanOutcome {
            state,
            probability: route::one(&RouteParts::of(ctx))?,
            monitors,
        }],
    })
}

#[cfg(test)]
mod tests {
    use filament_exact::{Rational, RationalArithmetic};
    use ix_trace_rs::trace;

    use super::{merge_equal_probability, weighted_successors};
    use crate::route;
    use crate::route::fixture::{context, fraction, route};

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn random_draws_remain_one_weighted_support() {
        let (bounds, storage) = context();
        let parts = route(&bounds, &storage);
        let support = weighted_successors(
            &fraction(1, 1, &parts),
            [
                (fraction(1, 4, &parts), vec![false]),
                (fraction(3, 4, &parts), vec![true]),
            ],
            &parts,
        )
        .expect("the support is within the fixture bounds")
        .expect("both draws have successors");
        assert_eq!(support.len(), 1);
        assert_eq!(
            support[0],
            vec![
                (false, fraction(1, 4, &parts)),
                (true, fraction(3, 4, &parts))
            ]
        );
        let mut sum = fraction(0, 1, &parts);
        for (_, probability) in &support[0] {
            sum = route::rational(RationalArithmetic::Add(&sum, probability), &parts)
                .expect("the sum is within the fixture bounds");
        }
        assert_eq!(sum, fraction(1, 1, &parts));
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn multiple_successors_of_a_draw_are_adversarial_alternatives() {
        let (bounds, storage) = context();
        let parts = route(&bounds, &storage);
        let support = weighted_successors(
            &fraction(1, 1, &parts),
            [(fraction(1, 4, &parts), vec!["left", "right"])],
            &parts,
        )
        .expect("the support is within the fixture bounds")
        .expect("the draw has successor alternatives");
        assert_eq!(
            support,
            vec![
                vec![("left", fraction(1, 4, &parts))],
                vec![("right", fraction(1, 4, &parts))],
            ]
        );
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn equal_canonical_outcomes_merge_their_exact_mass() {
        let (bounds, storage) = context();
        let parts = route(&bounds, &storage);
        let mut retained: Rational = fraction(1, 4, &parts);
        assert!(merge_equal_probability(
            &b"state".to_vec(),
            &b"state".to_vec(),
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(3, 4, &parts),
            &parts,
        )
        .expect("the merge is within the fixture bounds"));
        assert_eq!(retained, fraction(1, 1, &parts));
        assert!(!merge_equal_probability(
            &b"state".to_vec(),
            &b"other".to_vec(),
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(1, 4, &parts),
            &parts,
        )
        .expect("a distinct state does not reach the sum"));
        assert_eq!(retained, fraction(1, 1, &parts));
    }
}
