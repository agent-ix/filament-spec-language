// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's native replay: every reported plan is re-applied from the
//! bound initial state through [`ModelSystem`], each step enabled, every
//! state's invariants checked, every policy and the goal re-evaluated and
//! the objective recomputed, before it is reported. A plan that fails replay
//! is a method failure naming the first failing step.

use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::{fund_plan_matrix, PolicyStateError};
use fsl_eval::simulation::model::{ModelKeyError, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use ix_trace_rs::implements;

use crate::plan_source::{PlanOperations, PlanPrefix};

use super::{
    zero, MonitorStep, NativeReplayResult, ObjectiveKind, PlanLengths, PlanSearchError, ReportedPlan,
};

type SelectedStep<S, E> = Result<Option<(S, ModelSimState)>, PlanSearchError<E>>;

/// The operation name `step` invokes, read from the system's operations.
pub fn operation_name<'s>(system: &'s ModelSystem<'_>, step: &ModelTransition) -> Option<&'s str> {
    system
        .operations()
        .into_iter()
        .find(|(_, _, text)| *text == step.operation())
        .map(|(_, name, _)| name)
}

/// Replay `plan` natively from the bound initial state and return its
/// objective value, recomputed from `kind`'s rule.
///
/// # Errors
/// [`PlanSearchError::ReplayFailed`] naming the first step that is not an
/// enabled invocation reaching the recorded state,
/// [`PlanSearchError::ReplayRejected`] when an invariant, a policy or the
/// goal fails, the length is not in `lengths` or the objective is undefined,
/// and [`PlanSearchError::RuleStopped`] when an evaluation is stopped.
#[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
#[implements("FR-259-AC-7")]
pub fn replay<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    let limit = super::PlanSearchLimits::default().get(super::PlanLimit::MaxStates);
    replay_with_state_limit(system, ops, rules, plan, lengths, kind, limit)
}

pub(super) fn replay_with_state_limit<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    lengths: PlanLengths,
    kind: ObjectiveKind,
    state_limit: u64,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    if !system.shares_evaluation_meter() {
        system.share_evaluation_meter(system.meter_limits());
    }
    if ops.probabilistic(rules) {
        return replay_probabilistic(system, ops, rules, plan, lengths, kind, state_limit);
    }
    let Some(start) = system
        .try_initial()
        .map_err(PlanSearchError::expansion)?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let key = |state: &ModelSimState| state_key::<O::Stop>(system, state);
    if plan.states.first().map(key).transpose()? != Some(key(&start)?)
        || plan.states.len() != plan.steps.len() + 1
    {
        return Err(PlanSearchError::ReplayRejected(
            "the plan does not start at the initial state",
        ));
    }
    let mut validated_steps = Vec::with_capacity(plan.steps.len());
    for (index, step) in plan.steps.iter().enumerate() {
        let expected = key(&plan.states[index + 1])?;
        let reached = if let Some(operations) = ops.native_operations(rules) {
            let selected = selected_outcome::<R, O>(
                system,
                ops,
                &plan.states[index],
                &operations,
                ops.native_timed_guards(rules).as_deref(),
                |candidate| candidate == ops.invocation(step),
                |ordinal, state| Ok(ordinal == ops.outcome_ordinal(step) && key(state)? == expected),
            )?;
            if let Some((validated, _)) = selected {
                validated_steps.push(validated);
                true
            } else {
                false
            }
        } else {
            if ops.outcome_ordinal(step).is_some() {
                return Err(PlanSearchError::ReplayRejected(
                    "an outcome ordinal is not admitted by this native integration",
                ));
            }
            let expansion = system
                .successors(&plan.states[index])
                .map_err(PlanSearchError::expansion)?;
            let mut reached = false;
            for (candidate, state) in &expansion.successors {
                if candidate == ops.invocation(step) && key(state)? == expected {
                    reached = true;
                    break;
                }
            }
            if reached {
                validated_steps.push(step.clone());
            }
            reached
        };
        if !reached {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, ops.invocation(step))
                    .map(str::to_owned)
                    .unwrap_or_else(|| ops.invocation(step).operation().to_owned()),
            });
        }
        let candidate = validated_steps
            .pop()
            .ok_or(PlanSearchError::ReplayRejected(
                "a replayed step did not retain its native identity",
            ))?;
        let prefix = PlanPrefix {
            states: &plan.states[..=index],
            steps: &validated_steps,
            scenarios: &[],
            probability: None,
        };
        let prepared = ops
            .prepare_replayed_step(rules, prefix, &candidate, &plan.states[index + 1], step)
            .map_err(PlanSearchError::rule_stopped)?;
        let Some(prepared) = prepared else {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, ops.invocation(step))
                    .map(str::to_owned)
                    .unwrap_or_else(|| ops.invocation(step).operation().to_owned()),
            });
        };
        if ops.delay(&prepared) != ops.delay(step) {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, ops.invocation(step))
                    .map(str::to_owned)
                    .unwrap_or_else(|| ops.invocation(step).operation().to_owned()),
            });
        }
        validated_steps.push(prepared);
    }
    for state in &plan.states {
        match super::admission(system, state)
            .map_err(|stop| native_failure::<R, O>(system, ops, stop))?
        {
            super::Admission::Admitted => {}
            super::Admission::Violated => {
                return Err(PlanSearchError::ReplayRejected(
                    "a state of the plan breaks an invariant",
                ));
            }
            // Not admissible evidence: the run stays `incomplete`.
            super::Admission::Undetermined(invariant) => {
                return Err(PlanSearchError::InvariantUndetermined(invariant));
            }
        }
    }
    let validated = ReportedPlan {
        states: plan.states.clone(),
        scenarios: plan.scenarios.clone(),
        steps: validated_steps,
    };
    if (0..ops.policy_count(rules)).any(|index| ops.is_dense_policy(rules, index)) {
        let convert = |original| PlanSearchError::rule_stopped(ops.timed_read_stop(original));
        let cancel = system.plan_cancel_handle().unwrap_or_default();
        let history = super::dense_policies::history(system, validated.states.iter()).map_err(convert)?;
        let stamps = fsl_eval::automaton::plan_stamps(system, validated.steps.iter().map(|step| ops.delay(step)))
            .map_err(|error| convert(error.into()))?;
        if !super::dense_policies::accepts_at(system, &cancel, ops, rules, &[history], &stamps, state_limit)
            .map_err(PlanSearchError::rule_stopped)?
        {
            return Err(rejected());
        }
    }
    check_rules(ops, rules, &validated)?;
    if !u64::try_from(plan.steps.len()).is_ok_and(|length| lengths.contains(length)) {
        return Err(PlanSearchError::ReplayRejected(
            "the plan length is not a value of the domain",
        ));
    }
    objective_value(ops, rules, &validated, kind)
}

/// Re-derive every random draw and adversarial successor for a fixed open-loop
/// action sequence. Random arguments are evidence from `Actions`, never plan
/// choices. The recorded final distribution must match this independent run.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
#[implements("FSpec-FR-808-AC-1")]
#[implements("FR-259-AC-7")]
#[implements("FR-226-AC-13")]
fn replay_probabilistic<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    lengths: PlanLengths,
    kind: ObjectiveKind,
    state_limit: u64,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    use super::distribution;
    let cancel = system.plan_cancel_handle().unwrap_or_default();
    let Some(start) = system
        .try_initial()
        .map_err(|stop| native_failure::<R, O>(system, ops, stop))?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let rejected = || PlanSearchError::ReplayRejected("the probabilistic plan is not admissible");
    let mut initial = distribution::initial(
        start.clone(),
        ops.policy_states(rules)
            .map_err(PlanSearchError::rule_stopped)?,
    );
    match super::admission(system, &start)
        .map_err(|stop| native_failure::<R, O>(system, ops, stop))?
    {
        super::Admission::Admitted => {}
        super::Admission::Violated => return Err(rejected()),
        super::Admission::Undetermined(invariant) => {
            return Err(PlanSearchError::InvariantUndetermined(invariant));
        }
    }
    for policy in 0..ops.policy_count(rules) {
        match ops
            .policy_start(rules, policy, &start)
            .map_err(PlanSearchError::rule_stopped)?
        {
            MonitorStep::Continue(monitor) => initial.outcomes[0].monitors.push(monitor),
            MonitorStep::Reject => return Err(rejected()),
        }
    }
    let translate = |original| PlanSearchError::rule_stopped(ops.timed_read_stop(original));
    let storage = |original: fsl_eval::automaton::PolicyStateError| translate(original.into());
    let mut weighted = if let Some(timed) = ops.dense_timed_system(rules) {
        let goals = ops
            .timed_goal_bounds(rules)
            .map_err(PlanSearchError::rule_stopped)?;
        let delays = plan.steps.iter().map(|step| ops.delay(step));
        let stamps = fsl_eval::automaton::plan_stamps(system, delays.clone()).map_err(storage)?;
        let (timing, cell) = super::weighted_timed::Timing::initial(
            timed,
            &cancel,
            &start,
            goals,
            delays.chain(ops.dense_policy_bounds(rules)),
        )
        .map_err(translate)?;
        Some((timing, cell, stamps))
    } else {
        None
    };
    let mut scenarios = vec![initial];
    let mut states = vec![start];
    let mut steps = Vec::with_capacity(plan.steps.len());
    for (index, recorded) in plan.steps.iter().enumerate() {
        let scheduled = ops.scheduled_identity(recorded).ok_or_else(rejected)?;
        let failed = || PlanSearchError::ReplayFailed {
            step: index,
            operation: operation_name(system, ops.invocation(recorded))
                .unwrap_or(ops.invocation(recorded).operation())
                .to_owned(),
        };
        let map_distribution = |error| distribution_replay_stop(system, ops, error);
        let (mut reached, prepared, symbolic_step) = if let Some((timing, current, stamps)) =
            &mut weighted
        {
            let guards = ops.native_timed_guards(rules);
            let operations = ops.native_operations(rules).ok_or_else(rejected)?;
            let timed = ops.dense_timed_system(rules).ok_or_else(rejected)?;
            let mut action_sets = Vec::new();
            for history in current.support.iter().flatten() {
                let state = history.states.last().ok_or_else(rejected)?;
                let choices = distribution::actions_at_with_guards(
                    system,
                    ops,
                    state,
                    &operations,
                    guards.as_deref(),
                    &cancel,
                )
                .map_err(map_distribution)?;
                let action = choices
                    .into_iter()
                    .find(|action| action.identity == *scheduled)
                    .ok_or_else(failed)?;
                fsl_eval::automaton::grow_policy_storage(
                    &mut action_sets,
                    1,
                    &mut system.evaluation_meter(),
                )
                .map_err(storage)?;
                action_sets.push(action);
            }
            let first = action_sets.first().ok_or_else(failed)?;
            let draw = first.draws.first().ok_or_else(failed)?;
            let candidate = ops
                .retain_action_step(first, draw, system)
                .map_err(PlanSearchError::rule_stopped)?;
            let delay = fsl_eval::automaton::copy_policy_delay(
                system,
                ops.delay(recorded),
                &mut system.evaluation_meter(),
            )
            .map_err(storage)?;
            let prepared = ops.with_delay(&candidate, delay);
            if !ops.same_step(&prepared, recorded) {
                return Err(failed());
            }
            let mut selected = Vec::new();
            fsl_eval::automaton::grow_policy_storage(
                &mut selected,
                action_sets.len(),
                &mut system.evaluation_meter(),
            )
            .map_err(storage)?;
            selected.extend(action_sets.iter());
            let position = index + 1;
            let mut cells = timing
                .advance(
                    timed,
                    &cancel,
                    current,
                    position,
                    &selected,
                    Some(&stamps[position]),
                )
                .map_err(translate)?;
            if cells.len() != 1 {
                return Err(failed());
            }
            let next = cells.pop().ok_or_else(failed)?;
            let reached = super::weighted_timed::project_support(system, &scenarios, &next.support)
                .map_err(translate)?;
            *current = next;
            (reached, prepared, Some(candidate))
        } else {
            let actions = distribution::common_actions(system, ops, &scenarios, &cancel)
                .map_err(map_distribution)?;
            let action = actions
                .into_iter()
                .find(|action| action.identity == *scheduled)
                .ok_or_else(rejected)?;
            let draw = action.draws.first().ok_or_else(rejected)?;
            let candidate = ops
                .retain_action_step(&action, draw, system)
                .map_err(PlanSearchError::rule_stopped)?;
            let reached =
                distribution::advance_scenarios(system, ops, &scenarios, scheduled, &cancel)
                    .map_err(map_distribution)?
                    .ok_or_else(failed)?;
            let representative = reached
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| &outcome.state)
                .ok_or_else(rejected)?;
            let prefix = PlanPrefix {
                states: &states,
                steps: &steps,
                scenarios: &scenarios,
                probability: None,
            };
            let prepared = ops
                .prepare_replayed_step(rules, prefix, &candidate, representative, recorded)
                .map_err(PlanSearchError::rule_stopped)?
                .ok_or_else(failed)?;
            (reached, prepared, None)
        };
        let representative = reached
            .first()
            .and_then(|scenario| scenario.outcomes.first())
            .map(|outcome| outcome.state.clone())
            .ok_or_else(rejected)?;
        for scenario in &mut reached {
            for outcome in &mut scenario.outcomes {
                match super::admission(system, &outcome.state)
                    .map_err(|stop| native_failure::<R, O>(system, ops, stop))?
                {
                    super::Admission::Admitted => {}
                    super::Admission::Violated => return Err(rejected()),
                    super::Admission::Undetermined(invariant) => {
                        return Err(PlanSearchError::InvariantUndetermined(invariant));
                    }
                }
                for policy in 0..ops.policy_count(rules) {
                    let previous = outcome.monitors.get(policy).ok_or_else(rejected)?;
                    match ops
                        .policy_advance(
                            rules,
                            policy,
                            previous,
                            symbolic_step.as_ref().unwrap_or(&prepared),
                            &outcome.state,
                        )
                        .map_err(PlanSearchError::rule_stopped)?
                    {
                        MonitorStep::Continue(next) => outcome.monitors[policy] = next,
                        MonitorStep::Reject => return Err(rejected()),
                    }
                }
            }
        }
        steps.push(prepared);
        states.push(representative);
        scenarios = reached;
    }
    if let Some((_, cell, _)) = &weighted {
        states = super::weighted_timed::representative_states(system, cell).map_err(translate)?;
    }
    let different_support = || {
        PlanSearchError::ReplayRejected(
            "the recorded probabilistic support differs from native replay",
        )
    };
    if states.len() != plan.states.len() {
        return Err(different_support());
    }
    for (actual, recorded) in states.iter().zip(&plan.states) {
        if state_key(system, actual)? != state_key(system, recorded)? {
            return Err(different_support());
        }
    }
    let support_key = |support: &[super::PlanScenario]| {
        distribution::key(system, support, None, &cancel).map_err(distribution_key_error)
    };
    if support_key(&scenarios)? != support_key(&plan.scenarios)? {
        return Err(different_support());
    }
    if !u64::try_from(steps.len()).is_ok_and(|length| lengths.contains(length)) {
        return Err(PlanSearchError::ReplayRejected(
            "the plan length is not a value of the domain",
        ));
    }
    let validated = ReportedPlan {
        states,
        scenarios,
        steps,
    };
    if (0..ops.policy_count(rules)).any(|index| ops.is_dense_policy(rules, index)) {
        let (_, cell, stamps) = weighted.as_ref().ok_or_else(rejected)?;
        let histories = super::dense_policies::weighted_histories(system, &cell.support).map_err(translate)?;
        if !super::dense_policies::accepts_at(system, &cancel, ops, rules, &histories, stamps, state_limit)
            .map_err(PlanSearchError::rule_stopped)?
        {
            return Err(rejected());
        }
    }
    check_rules(ops, rules, &validated)?;
    objective_value(ops, rules, &validated, kind)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn distribution_replay_stop<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    error: super::distribution::AdvanceError<O::Retained>,
) -> PlanSearchError<O::Stop> {
    use super::distribution::AdvanceError;
    match error {
        AdvanceError::Expansion(stop) => native_failure::<R, O>(system, ops, stop),
        AdvanceError::Invocation(original) => PlanSearchError::rule_stopped(original.into()),
        AdvanceError::Preparation(original) => PlanSearchError::PackageInput(Box::new(original)),
        AdvanceError::RetainedNativeEvaluation(original) => {
            PlanSearchError::RetainedNativeEvaluation(original)
        }
        AdvanceError::RetainedFamilyIncomplete(source) => {
            PlanSearchError::rule_stopped(ops.retained_rule_stop(source))
        }
        AdvanceError::Undecided => {
            PlanSearchError::ReplayRejected("the probabilistic plan is not admissible")
        }
        AdvanceError::Key(original) => distribution_key_error(original),
    }
}

fn distribution_key_error<E: std::fmt::Debug + From<PolicyStateError>>(
    error: super::distribution::DistributionKeyError,
) -> PlanSearchError<E> {
    use super::distribution::DistributionKeyError;
    match error {
        DistributionKeyError::Encoding(original) => PlanSearchError::Encoding(original),
        DistributionKeyError::Capacity { requested } => {
            PlanSearchError::NativeKeyStorage(filament_exact::IdentityCopyError::Capacity { requested })
        }
        DistributionKeyError::Limit => PlanSearchError::StateKey,
        DistributionKeyError::Admission(original) => PlanSearchError::rule_stopped(original.into()),
        DistributionKeyError::Native(original) => {
            PlanSearchError::rule_stopped(PolicyStateError::NativeKey(original).into())
        }
    }
}

#[implements("FR-259-AC-7", "FR-1011-AC-2")]
fn state_key<E: std::fmt::Debug + From<PolicyStateError>>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<Vec<u8>, PlanSearchError<E>> {
    let cancel = system.plan_cancel_handle().unwrap_or_default();
    fund_plan_matrix(system, |admission, _| {
        system.state_key_bytes_with_budget(state, system.identity_limits(), admission, &cancel)
    })
    .map_err(|original| PlanSearchError::rule_stopped(original.into()))?
    .map_err(|original| match original {
        ModelKeyError::Encoding(original) => PlanSearchError::Encoding(original),
        other => PlanSearchError::rule_stopped(PolicyStateError::NativeKey(other).into()),
    })
}

/// FR-755's plan substitution seam: build the plan `operations` names, each
/// step the first enabled invocation of that operation in step order, and
/// replay it. Returns the plan and its replayed objective value.
///
/// # Errors
/// [`PlanSearchError::ReplayFailed`] at the first operation with no enabled
/// invocation, and every error [`replay`] gives.
pub fn substitute<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    rules: &mut R,
    operations: &[String],
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> NativeReplayResult<O::Step, O::Stop> {
    let Some(start) = system
        .try_initial()
        .map_err(PlanSearchError::expansion)?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let mut plan = ReportedPlan {
        states: vec![start],
        scenarios: Vec::new(),
        steps: Vec::new(),
    };
    for (index, name) in operations.iter().enumerate() {
        let Some(current) = plan.states.last() else {
            return Err(PlanSearchError::InitialStates(0));
        };
        let selected = if let Some(operations) = ops.native_operations(rules) {
            selected_outcome::<R, O>(
                system,
                ops,
                current,
                &operations,
                ops.native_timed_guards(rules).as_deref(),
                |candidate| operation_name(system, candidate) == Some(name.as_str()),
                |_, _| Ok(true),
            )?
        } else {
            let expansion = system
                .successors(current)
                .map_err(PlanSearchError::expansion)?;
            let mut candidates: Vec<_> = expansion
                .successors
                .into_iter()
                .filter(|(step, _)| operation_name(system, step) == Some(name.as_str()))
                .map(|(step, state)| {
                    let step = ops.wrap_transition(step);
                    Ok((ops.step_key(rules, &step)?, step, state))
                })
                .collect::<Result<_, O::Stop>>()
                .map_err(PlanSearchError::rule_stopped)?;
            candidates.sort_by(|left, right| left.0.cmp(&right.0));
            candidates
                .into_iter()
                .next()
                .map(|(_, step, state)| (step, state))
        };
        let Some((step, state)) = selected else {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: name.clone(),
            });
        };
        plan.steps.push(step);
        plan.states.push(state);
    }
    let value = replay(system, ops, rules, &plan, lengths, kind)?;
    Ok((plan, value))
}

/// Re-derive the selected invocation through the shared ordered native path.
/// The ordinal is checked against the actual number and order of outcomes,
/// including the absence rule for a single outcome.
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
fn selected_outcome<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    state: &ModelSimState,
    operations: &[(filament_exact::EffectiveId, String)],
    timed_guards: Option<&[(filament_exact::EffectiveId, String, String)]>,
    mut invocation: impl FnMut(&ModelTransition) -> bool,
    mut outcome: impl FnMut(Option<u64>, &ModelSimState) -> Result<bool, PlanSearchError<O::Stop>>,
) -> SelectedStep<O::Step, O::Stop> {
    use fsl_eval::simulation::model::{
        ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let mut selected = None;
    let mut failure = None;
    let mut visitor = |event: Event<'_>| match event {
        Event::Begin(step) => {
            if invocation(step) {
                Control::Continue
            } else {
                Control::Skip
            }
        }
        Event::Completed {
            transition,
            receiver,
            arguments,
            state,
            outcome: ordinal,
        } => match outcome(ordinal, state) {
            Ok(true) => {
                match ops.retain_native_step(transition.clone(), ordinal, receiver, arguments, system) {
                    Ok(step) => selected = Some((step, state.clone())),
                    Err(stop) => failure = Some(PlanSearchError::rule_stopped(stop)),
                }
                Control::Stop
            }
            Ok(false) => Control::Continue,
            Err(error) => {
                failure = Some(error);
                Control::Stop
            }
        },
        Event::Disabled(_) => Control::Continue,
        Event::Undetermined { outcome, .. } => match &*outcome {
            ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                Control::Continue
            }
            ClauseOutcome::Incomplete(incomplete) => {
                failure = Some(PlanSearchError::rule_stopped(
                    fsl_eval::automaton::PolicyStateError::Accounting(incomplete.clone()).into(),
                ));
                Control::Stop
            }
            ClauseOutcome::FamilyIncomplete(_) => {
                failure = Some(PlanSearchError::rule_stopped(
                    ops.retained_rule_stop(
                        ops.retain_semantic_incomplete(outcome)
                            .expect("the original event was classified as semantic incomplete"),
                    ),
                ));
                Control::Stop
            }
            ClauseOutcome::Allocation { .. }
            | ClauseOutcome::KernelRefused(_)
            | ClauseOutcome::FamilyRefused(_)
            | ClauseOutcome::NotBoolean
            | ClauseOutcome::Stopped(_) => {
                failure = Some(PlanSearchError::RetainedNativeEvaluation(outcome));
                Control::Stop
            }
        },
    };
    let visited = match timed_guards {
        Some(guards) => {
            system.visit_timed_plan_candidates(state, operations, guards, None, &mut visitor)
        }
        None => system.visit_plan_candidates(state, operations, None, &mut visitor),
    };
    if let Some(error) = failure {
        return Err(error);
    }
    visited.map_err(|original| match original {
        fsl_eval::simulation::model::NativeCandidateError::Preparation(original) => {
            PlanSearchError::PackageInput(Box::new(original))
        }
        fsl_eval::simulation::model::NativeCandidateError::Identity(original) => {
            PlanSearchError::rule_stopped(original.into())
        }
        fsl_eval::simulation::model::NativeCandidateError::ContractAccounting(original) => {
            let stop = fsl_eval::automaton::PolicyStateError::Accounting(original);
            PlanSearchError::rule_stopped(stop.into())
        }
        fsl_eval::simulation::model::NativeCandidateError::Cancelled(original) => {
            let stop = fsl_eval::automaton::PolicyStateError::Cancelled(original);
            PlanSearchError::rule_stopped(stop.into())
        }
        fsl_eval::simulation::model::NativeCandidateError::Expansion(original) => {
            native_failure::<R, O>(system, ops, original)
        }
    })?;
    Ok(selected)
}

fn native_failure<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ops: &O,
    stop: fsl_eval::simulation::ExpansionStop,
) -> PlanSearchError<O::Stop> {
    match stop.limit {
        Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(kind)) => {
            PlanSearchError::rule_stopped(
                ops.accounting_stop(kind.as_str(), super::accounting_limit(system, kind)),
            )
        }
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates) | None => {
            PlanSearchError::expansion(stop)
        }
    }
}

fn rejected<E: std::fmt::Debug>() -> PlanSearchError<E> {
    PlanSearchError::ReplayRejected("a policy or the goal fails on the plan")
}

/// Re-evaluate every policy and the goal on a replayed plan.
#[implements("FR-755-AC-4", "FR-1012-AC-15")]
#[implements("FSpec-FR-808-AC-1")]
fn check_rules<R, O: PlanOperations<R>>(
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
) -> Result<(), PlanSearchError<O::Stop>> {
    let (Some(first), Some(last)) = (plan.states.first(), plan.states.last()) else {
        return Err(rejected());
    };
    let view = PlanPrefix {
        states: &plan.states,
        steps: &plan.steps,
        scenarios: &plan.scenarios,
        probability: None,
    };
    if ops.probabilistic(rules) && !plan.scenarios.is_empty() {
        for scenario in &plan.scenarios {
            for outcome in &scenario.outcomes {
                for policy in 0..ops.policy_count(rules) {
                    if ops.is_dense_policy(rules, policy) {
                        continue;
                    }
                    if !ops
                        .policy_accepts(
                            rules,
                            policy,
                            &outcome.monitors[policy],
                            view,
                            &outcome.state,
                        )
                        .map_err(PlanSearchError::rule_stopped)?
                    {
                        return Err(rejected());
                    }
                }
            }
        }
    } else {
        for policy in 0..ops.policy_count(rules) {
            if ops.is_dense_policy(rules, policy) {
                continue;
            }
            let mut monitor = match ops
                .policy_start(rules, policy, first)
                .map_err(PlanSearchError::rule_stopped)?
            {
                MonitorStep::Continue(monitor) => monitor,
                MonitorStep::Reject => return Err(rejected()),
            };
            for (index, state) in plan.states[1..].iter().enumerate() {
                let step = plan.steps.get(index).ok_or_else(rejected)?;
                monitor = match ops
                    .policy_advance(rules, policy, &monitor, step, state)
                    .map_err(PlanSearchError::rule_stopped)?
                {
                    MonitorStep::Continue(next) => next,
                    MonitorStep::Reject => return Err(rejected()),
                };
            }
            if !ops
                .policy_accepts(rules, policy, &monitor, view, last)
                .map_err(PlanSearchError::rule_stopped)?
            {
                return Err(rejected());
            }
        }
    }
    if !ops
        .goal(rules, view)
        .map_err(PlanSearchError::rule_stopped)?
    {
        return Err(rejected());
    }
    Ok(())
}

/// The plan's objective, recomputed: the sum of its step costs or the
/// objective expression. An undefined value is not admissible (FSpec
/// FR-802).
fn objective_value<R, O: PlanOperations<R>>(
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    let undefined = PlanSearchError::ReplayRejected("the plan's objective is undefined");
    let value = match kind {
        ObjectiveKind::General => ops
            .objective(rules, plan.view())
            .map_err(PlanSearchError::rule_stopped)?,
        ObjectiveKind::StepSum => {
            let mut sum = Some(super::StepTotal::from_rational(zero()));
            for index in 0..plan.steps.len() {
                let view = PlanPrefix {
                    states: &plan.states[..=index + 1],
                    steps: &plan.steps[..=index],
                    scenarios: &[],
                    probability: None,
                };
                let cost = ops
                    .step_cost_typed(rules, view, index)
                    .map_err(PlanSearchError::rule_stopped)?;
                sum = match (sum, cost) {
                    (Some(total), Some(cost)) => ops
                        .extend_step_sum(rules, view, &total, &cost)
                        .map_err(PlanSearchError::rule_stopped)?,
                    _ => None,
                };
            }
            match sum {
                Some(total) => ops
                    .step_sum_objective(rules, plan.view(), &total.value)
                    .map_err(PlanSearchError::rule_stopped)?,
                None => None,
            }
        }
    };
    value.ok_or(undefined)
}
