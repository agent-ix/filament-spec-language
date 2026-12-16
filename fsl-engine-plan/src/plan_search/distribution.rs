// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-809 exact stochastic supports and adversarial successor scenarios.

use filament_exact::Rational;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{
    Action, ClauseOutcome, Draw, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;

use super::{PlanOutcome, PlanScenario};
use crate::plan_source::PlanOperations;

#[derive(Debug)]
pub(crate) enum DistributionKeyError {
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    Capacity { requested: usize },
    Limit,
}

impl From<filament_exact::IdentityCopyError<std::convert::Infallible>> for DistributionKeyError {
    fn from(original: filament_exact::IdentityCopyError<std::convert::Infallible>) -> Self {
        use filament_exact::IdentityCopyError;
        match original {
            IdentityCopyError::Capacity { requested } => Self::Capacity { requested },
            IdentityCopyError::Allocation { requested } => {
                Self::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                    requested,
                })
            }
            IdentityCopyError::Policy(never) => match never {},
        }
    }
}

#[derive(Debug)]
pub(crate) enum AdvanceError<T> {
    Expansion(ExpansionStop),
    Invocation(fsl_eval::automaton::PolicyStateError),
    Preparation(fsl_eval::simulation::model::PendingPackageForm),
    RetainedNativeEvaluation(SharedClauseOutcome),
    RetainedFamilyIncomplete(T),
    Undecided,
    StateKey(fsl_foundation::diagnostic::EncodingRefusal),
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct ActionDerivationError;

/// Derive a grouped random action from one completed native candidate.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
pub(crate) fn derive_action(
    system: &ModelSystem<'_>,
    transition: &ModelTransition,
    receiver: &filament_exact::ObjectReference,
    arguments: &[filament_exact::Value],
    state: &ModelSimState,
) -> Result<Action, ActionDerivationError> {
    let mut positions = system
        .random_parameter_positions(transition.operation())
        .collect::<Vec<_>>();
    positions.sort_unstable();
    let mut probability = Rational::from_integer(filament_exact::Integer::one());
    let mut random = Vec::with_capacity(positions.len());
    let mut scheduled_arguments =
        Vec::with_capacity(arguments.len().saturating_sub(positions.len()));
    for (position, value) in arguments.iter().enumerate() {
        if positions.binary_search(&position).is_ok() {
            let Some(mass) =
                system.random_value_probability(transition.operation(), position, value)
            else {
                return Err(ActionDerivationError);
            };
            probability = probability.mul(&mass);
            random.push(value.clone());
        } else {
            scheduled_arguments.push(value.clone());
        }
    }
    let identity = ScheduledIdentity {
        operation: transition.operation().to_owned(),
        receiver: receiver.clone(),
        arguments: scheduled_arguments,
    };
    Ok(Action {
        identity,
        draws: vec![Draw {
            transition: transition.clone(),
            random,
            probability,
            successors: vec![(transition.clone(), state.clone())],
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
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let operations = system
        .operations()
        .into_iter()
        .map(|(declaring, name, _)| (declaring, name.to_owned()))
        .collect::<Vec<_>>();
    actions_at_with_guards(system, ops, state, &operations, None, cancel)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14", "FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
pub(crate) fn actions_at_with_guards<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    operations: &[(filament_exact::EffectiveId, String)],
    guards: Option<&[(filament_exact::EffectiveId, String, String)]>,
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let mut actions: Vec<Action> = Vec::new();
    let mut undecided = false;
    let mut denied = None;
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
        } => match derive_action(system, transition, receiver, arguments, state) {
            Ok(action) => {
                group_action(&mut actions, action);
                Control::Continue
            }
            Err(ActionDerivationError) => {
                denied = Some(ExpansionStop {
                    cause: CatalogCode::new("runtime_invariant", "established-invariant-broken"),
                    limit: None,
                    allocation_requested: None,
                });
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
            ClauseOutcome::Incomplete(incomplete) => {
                native_accounting = Some(incomplete.clone());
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
            system.visit_timed_plan_candidates(state, operations, guards, Some(cancel), &mut visit)
        }
        None => system.visit_plan_candidates(state, operations, Some(cancel), &mut visit),
    };
    if let Some(original) = native_failure {
        return Err(AdvanceError::RetainedNativeEvaluation(original));
    }
    if let Some(original) = native_accounting {
        return Err(AdvanceError::Invocation(fsl_eval::automaton::PolicyStateError::Accounting(original)));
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
        fsl_eval::simulation::model::NativeCandidateError::ContractAccounting(original) => {
            AdvanceError::Invocation(fsl_eval::automaton::PolicyStateError::Accounting(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Cancelled(original) => {
            AdvanceError::Invocation(fsl_eval::automaton::PolicyStateError::Cancelled(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Preparation(original) => {
            AdvanceError::Preparation(original)
        }
    })?;
    if undecided {
        return Err(AdvanceError::Undecided);
    }
    fsl_eval::automaton::retain_complete_plan_actions(system, actions)
        .map_err(AdvanceError::Invocation)
}

pub(crate) fn common_actions<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    cancel: &filament_exact::Cancel,
) -> Result<Vec<Action>, AdvanceError<O::Retained>> {
    let Some(first) = scenarios
        .first()
        .and_then(|scenario| scenario.outcomes.first())
    else {
        return Ok(Vec::new());
    };
    let actions = actions_at::<R, O>(system, ops, &first.state, cancel)?;
    let mut remaining = scenarios
        .iter()
        .flat_map(|scenario| scenario.outcomes.iter())
        .skip(1);
    let mut others = Vec::new();
    for outcome in &mut remaining {
        others.push(actions_at::<R, O>(system, ops, &outcome.state, cancel)?);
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
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut partials = vec![PlanScenario {
        outcomes: Vec::new(),
    }];
    for prior in &scenario.outcomes {
        let actions = actions_at::<R, O>(system, ops, &prior.state, cancel)?;
        let Some(action) = actions
            .into_iter()
            .find(|action| action.identity == *identity)
        else {
            return Ok(None);
        };
        let draws = action.draws.iter().map(|draw| {
            (
                draw.probability.clone(),
                draw.successors
                    .iter()
                    .map(|(_, state)| state.clone())
                    .collect(),
            )
        });
        let Some(per_prior) = weighted_successors(&prior.probability, draws) else {
            return Ok(None);
        };
        let per_prior = per_prior
            .into_iter()
            .map(|outcomes| PlanScenario {
                outcomes: outcomes
                    .into_iter()
                    .map(|(state, probability)| PlanOutcome {
                        state,
                        probability,
                        monitors: prior.monitors.clone(),
                    })
                    .collect(),
            })
            .collect::<Vec<_>>();
        let mut combined = Vec::new();
        for partial in &partials {
            for support in &per_prior {
                let mut scenario = partial.clone();
                scenario.outcomes.extend(support.outcomes.iter().cloned());
                combined.push(scenario);
            }
        }
        partials = combined;
    }
    for scenario in &mut partials {
        canonicalize_scenario(system, scenario)?;
    }
    Ok(Some(partials))
}

/// Form one weighted support over mutually exclusive random draws. Multiple
/// successors for one draw produce adversarial alternatives with that same mass.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn weighted_successors<T: Clone>(
    prior_probability: &Rational,
    draws: impl IntoIterator<Item = (Rational, Vec<T>)>,
) -> Option<Vec<Vec<(T, Rational)>>> {
    let mut scenarios: Vec<Vec<(T, Rational)>> = vec![Vec::new()];
    for (draw_probability, successors) in draws {
        if successors.is_empty() {
            return None;
        }
        let probability = prior_probability.mul(&draw_probability);
        let mut extended = Vec::new();
        for scenario in &scenarios {
            for successor in &successors {
                let mut next = scenario.clone();
                next.push((successor.clone(), probability.clone()));
                extended.push(next);
            }
        }
        scenarios = extended;
    }
    Some(scenarios)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn merge_equal_probability<K: PartialEq>(
    previous_key: &K,
    next_key: &K,
    previous_monitors: &[Vec<u8>],
    next_monitors: &[Vec<u8>],
    previous: &mut Rational,
    next: &Rational,
) -> bool {
    if previous_key != next_key || previous_monitors != next_monitors {
        return false;
    }
    *previous = previous.add(next);
    true
}

pub(crate) fn advance_scenarios<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    scenarios: &[PlanScenario],
    identity: &ScheduledIdentity,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<PlanScenario>>, AdvanceError<O::Retained>> {
    let mut reached = Vec::new();
    for scenario in scenarios {
        let Some(mut variants) = advance_scenario::<R, O>(system, ops, scenario, identity, cancel)?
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
) -> Result<(), AdvanceError<T>> {
    let mut keyed = scenario
        .outcomes
        .drain(..)
        .map(|outcome| {
            system
                .state_key(&outcome.state, system.identity_limits())
                .map(|(key, _)| (key, outcome))
                .map_err(AdvanceError::StateKey)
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
                .state_key(&previous.state, system.identity_limits())
                .map_err(AdvanceError::StateKey)?;
            if merge_equal_probability(
                &previous_key,
                &state_key,
                &previous.monitors,
                &outcome.monitors,
                &mut previous.probability,
                &outcome.probability,
            ) {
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
) -> Result<Vec<u8>, DistributionKeyError> {
    use fsl_foundation::native_allocation::try_grow_vec;

    fn append(
        output: &mut Vec<u8>,
        bytes: &[u8],
        bound: Option<u64>,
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
        try_grow_vec(output, additional)?;
        output.extend_from_slice(&length.to_be_bytes());
        output.extend_from_slice(bytes);
        Ok(())
    }

    let mut encoded_scenarios = Vec::new();
    try_grow_vec(&mut encoded_scenarios, scenarios.len())?;
    for scenario in scenarios {
        let mut encoded_outcomes = Vec::new();
        try_grow_vec(&mut encoded_outcomes, scenario.outcomes.len())?;
        for outcome in &scenario.outcomes {
            let (state, _) = system
                .state_key(&outcome.state, system.identity_limits())
                .map_err(DistributionKeyError::Encoding)?;
            let probability = rational_text(&outcome.probability);
            let mut encoded = Vec::new();
            append(&mut encoded, &state, bound)?;
            append(&mut encoded, probability.as_bytes(), bound)?;
            for monitor in &outcome.monitors {
                append(&mut encoded, monitor, bound)?;
            }
            encoded_outcomes.push(encoded);
        }
        encoded_outcomes.sort_unstable();
        let mut encoded = Vec::new();
        for outcome in encoded_outcomes {
            append(&mut encoded, &outcome, bound)?;
        }
        encoded_scenarios.push(encoded);
    }
    encoded_scenarios.sort_unstable();
    let mut encoded = Vec::new();
    for scenario in encoded_scenarios {
        append(&mut encoded, &scenario, bound)?;
    }
    Ok(encoded)
}

fn rational_text(value: &Rational) -> String {
    format!("{}/{}", value.numerator(), value.denominator())
}

/// Construct the initial deterministic support.
pub(crate) fn initial(state: ModelSimState, monitors: Vec<Vec<u8>>) -> PlanScenario {
    PlanScenario {
        outcomes: vec![PlanOutcome {
            state,
            probability: Rational::from_integer(filament_exact::Integer::one()),
            monitors,
        }],
    }
}

#[cfg(test)]
mod tests {
    use filament_exact::{Integer, Rational};
    use ix_trace_rs::trace;

    use super::{merge_equal_probability, weighted_successors};

    fn fraction(numerator: i64, denominator: i64) -> Rational {
        Rational::new(Integer::from(numerator), Integer::from(denominator))
            .expect("the test fraction has a nonzero denominator")
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn random_draws_remain_one_weighted_support() {
        let support = weighted_successors(
            &fraction(1, 1),
            [(fraction(1, 4), vec![false]), (fraction(3, 4), vec![true])],
        )
        .expect("both draws have successors");
        assert_eq!(support.len(), 1);
        assert_eq!(
            support[0],
            vec![(false, fraction(1, 4)), (true, fraction(3, 4))]
        );
        assert_eq!(
            support[0]
                .iter()
                .map(|(_, probability)| probability.clone())
                .fold(fraction(0, 1), |sum, probability| sum.add(&probability)),
            fraction(1, 1)
        );
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn multiple_successors_of_a_draw_are_adversarial_alternatives() {
        let support =
            weighted_successors(&fraction(1, 1), [(fraction(1, 4), vec!["left", "right"])])
                .expect("the draw has successor alternatives");
        assert_eq!(
            support,
            vec![
                vec![("left", fraction(1, 4))],
                vec![("right", fraction(1, 4))],
            ]
        );
    }

    #[test]
    #[trace("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn equal_canonical_outcomes_merge_their_exact_mass() {
        let mut retained = fraction(1, 4);
        assert!(merge_equal_probability(
            &b"state".to_vec(),
            &b"state".to_vec(),
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(3, 4),
        ));
        assert_eq!(retained, fraction(1, 1));
        assert!(!merge_equal_probability(
            &b"state".to_vec(),
            &b"other".to_vec(),
            &[b"monitor".to_vec()],
            &[b"monitor".to_vec()],
            &mut retained,
            &fraction(1, 4),
        ));
        assert_eq!(retained, fraction(1, 1));
    }
}
