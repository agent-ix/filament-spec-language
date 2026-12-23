// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's native replay: every reported plan is re-applied from the
//! bound initial state through [`ModelSystem`], each step enabled, every
//! state's invariants checked, every policy and the goal re-evaluated and
//! the objective recomputed, before it is reported. A plan that fails replay
//! is a method failure naming the first failing step.

use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::{StateKeyError, TransitionSystem};
use ix_trace_rs::implements;

use crate::plan_source::{PlanOperations, PlanPrefix};
use crate::{copy, route};

use super::distribution::{self, DistributionKeyError};
use super::{
    zero, MonitorStep, NativeReplayResult, ObjectiveKind, PlanLengths, PlanSearchError,
    ReportedPlan,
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
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    let limit = super::PlanSearchLimits::default().get(super::PlanLimit::MaxStates);
    replay_with_state_limit(system, ctx, ops, rules, plan, (lengths, kind), limit)
}

pub(super) fn replay_with_state_limit<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    (lengths, kind): (PlanLengths, ObjectiveKind),
    state_limit: u64,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    if ops.probabilistic(rules) {
        return replay_probabilistic(system, ctx, ops, rules, plan, (lengths, kind), state_limit);
    }
    let Some(start) = system
        .try_initial(ctx)
        .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let first = match plan.states.first() {
        Some(first) => Some(state_key::<R, O>(system, first, ctx, ops)?),
        None => None,
    };
    if first != Some(state_key::<R, O>(system, &start, ctx, ops)?)
        || plan.states.len() != plan.steps.len() + 1
    {
        return Err(PlanSearchError::ReplayRejected(
            "the plan does not start at the initial state",
        ));
    }
    let mut validated_steps = Vec::with_capacity(plan.steps.len());
    for (index, step) in plan.steps.iter().enumerate() {
        let expected = state_key::<R, O>(system, &plan.states[index + 1], ctx, ops)?;
        let reached = if let Some(operations) = ops.native_operations(rules) {
            let selected = selected_outcome::<R, O>(
                system,
                ctx,
                ops,
                &plan.states[index],
                (&operations, ops.native_timed_guards(rules).as_deref()),
                |candidate| candidate == ops.invocation(step),
                |ordinal, state, ctx| {
                    Ok(ordinal == ops.outcome_ordinal(step)
                        && state_key::<R, O>(system, state, ctx, ops)? == expected)
                },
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
                .successors(&plan.states[index], ctx)
                .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?;
            let mut reached = false;
            for (candidate, state) in &expansion.successors {
                if candidate == ops.invocation(step)
                    && state_key::<R, O>(system, state, ctx, ops)? == expected
                {
                    reached = true;
                    break;
                }
            }
            if reached {
                validated_steps.push(
                    ops.copy_step(ctx, step)
                        .map_err(PlanSearchError::rule_stopped)?,
                );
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
            .prepare_replayed_step(
                rules,
                ctx,
                prefix,
                &candidate,
                &plan.states[index + 1],
                step,
            )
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
        match super::admission(system, state, ctx)
            .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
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
    let mut states = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut states, plan.states.len(), ctx)
        .map_err(|error| PlanSearchError::rule_stopped(error.into()))?;
    for state in &plan.states {
        states.push(
            system
                .clone_state_with_budget(state, system.identity_limits(), ctx)
                .map_err(|error| {
                    PlanSearchError::rule_stopped(PolicyStateError::NativeKey(error).into())
                })?,
        );
    }
    let validated = ReportedPlan {
        states,
        scenarios: copy::scenarios(&plan.scenarios, system, ctx)
            .map_err(|error| PlanSearchError::rule_stopped(error.into()))?,
        steps: validated_steps,
    };
    if (0..ops.policy_count(rules)).any(|index| ops.is_dense_policy(rules, index)) {
        let convert = |original| PlanSearchError::rule_stopped(ops.timed_read_stop(original));
        let history =
            super::dense_policies::history(ctx, validated.states.iter()).map_err(convert)?;
        let stamps = fsl_eval::automaton::plan_stamps(
            ctx,
            validated.steps.iter().map(|step| ops.delay(step)),
        )
        .map_err(|error| convert(error.into()))?;
        if !super::dense_policies::accepts_at(ctx, ops, rules, &[history], &stamps, state_limit)
            .map_err(PlanSearchError::rule_stopped)?
        {
            return Err(rejected());
        }
    }
    check_rules(ops, rules, ctx, &validated)?;
    if !u64::try_from(plan.steps.len()).is_ok_and(|length| lengths.contains(length)) {
        return Err(PlanSearchError::ReplayRejected(
            "the plan length is not a value of the domain",
        ));
    }
    objective_value(ops, rules, ctx, &validated, kind)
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
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    plan: &ReportedPlan<O::Step>,
    (lengths, kind): (PlanLengths, ObjectiveKind),
    state_limit: u64,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    use super::distribution;
    let Some(start) = system
        .try_initial(ctx)
        .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let rejected = || PlanSearchError::ReplayRejected("the probabilistic plan is not admissible");
    let policy_states = ops
        .policy_states(rules, ctx)
        .map_err(PlanSearchError::rule_stopped)?;
    let mut initial = distribution::initial(
        system
            .clone_state_with_budget(&start, system.identity_limits(), ctx)
            .map_err(|error| {
                PlanSearchError::rule_stopped(PolicyStateError::NativeKey(error).into())
            })?,
        policy_states,
        ctx,
    )
    .map_err(|stop| kernel_failure::<R, O>(ops, stop, ctx))?;
    match super::admission(system, &start, ctx)
        .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
    {
        super::Admission::Admitted => {}
        super::Admission::Violated => return Err(rejected()),
        super::Admission::Undetermined(invariant) => {
            return Err(PlanSearchError::InvariantUndetermined(invariant));
        }
    }
    for policy in 0..ops.policy_count(rules) {
        match ops
            .policy_start(rules, ctx, policy, &start)
            .map_err(PlanSearchError::rule_stopped)?
        {
            MonitorStep::Continue(monitor) => initial.outcomes[0].monitors.push(monitor),
            MonitorStep::Reject => return Err(rejected()),
        }
    }
    let translate = |original| PlanSearchError::rule_stopped(ops.timed_read_stop(original));
    let storage = |original: fsl_eval::automaton::PolicyStateError| translate(original.into());
    let mut weighted = if ops.dense_timed_system(rules).is_some() {
        let goals = ops
            .timed_goal_bounds(rules, ctx)
            .map_err(PlanSearchError::rule_stopped)?;
        let timed = ops
            .dense_timed_system(rules)
            .expect("dense timing was checked");
        let delays = plan.steps.iter().map(|step| ops.delay(step));
        let stamps = fsl_eval::automaton::plan_stamps(ctx, delays.clone()).map_err(storage)?;
        let (timing, cell) = super::weighted_timed::Timing::initial(
            timed,
            ctx,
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
                    (&operations, guards.as_deref()),
                    ctx,
                )
                .map_err(|error| distribution_replay_stop::<R, O>(ops, error, ctx))?;
                let action = choices
                    .into_iter()
                    .find(|action| action.identity == *scheduled)
                    .ok_or_else(failed)?;
                fsl_eval::automaton::grow_policy_storage(&mut action_sets, 1, ctx)
                    .map_err(storage)?;
                action_sets.push(action);
            }
            let first = action_sets.first().ok_or_else(failed)?;
            let draw = first.draws.first().ok_or_else(failed)?;
            let candidate = ops
                .retain_action_step(first, draw, system, ctx)
                .map_err(PlanSearchError::rule_stopped)?;
            let delay = fsl_eval::automaton::copy_policy_delay(ops.delay(recorded), ctx)
                .map_err(storage)?;
            let prepared = ops
                .with_delay(ctx, &candidate, delay)
                .map_err(PlanSearchError::rule_stopped)?;
            if !ops.same_step(&prepared, recorded) {
                return Err(failed());
            }
            let mut selected = Vec::new();
            fsl_eval::automaton::grow_policy_storage(&mut selected, action_sets.len(), ctx)
                .map_err(storage)?;
            selected.extend(action_sets.iter());
            let position = index + 1;
            let mut cells = timing
                .advance(
                    timed,
                    ctx,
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
            let reached =
                super::weighted_timed::project_support(system, &scenarios, &next.support, ctx)
                    .map_err(translate)?;
            *current = next;
            (reached, prepared, Some(candidate))
        } else {
            let actions = distribution::common_actions(system, ops, &scenarios, ctx)
                .map_err(|error| distribution_replay_stop::<R, O>(ops, error, ctx))?;
            let action = actions
                .into_iter()
                .find(|action| action.identity == *scheduled)
                .ok_or_else(rejected)?;
            let draw = action.draws.first().ok_or_else(rejected)?;
            let candidate = ops
                .retain_action_step(&action, draw, system, ctx)
                .map_err(PlanSearchError::rule_stopped)?;
            let reached = distribution::advance_scenarios(system, ops, &scenarios, scheduled, ctx)
                .map_err(|error| distribution_replay_stop::<R, O>(ops, error, ctx))?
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
                .prepare_replayed_step(rules, ctx, prefix, &candidate, representative, recorded)
                .map_err(PlanSearchError::rule_stopped)?
                .ok_or_else(failed)?;
            (reached, prepared, None)
        };
        let representative = system
            .clone_state_with_budget(
                &reached
                    .first()
                    .and_then(|scenario| scenario.outcomes.first())
                    .ok_or_else(rejected)?
                    .state,
                system.identity_limits(),
                ctx,
            )
            .map_err(|error| {
                PlanSearchError::rule_stopped(PolicyStateError::NativeKey(error).into())
            })?;
        for scenario in &mut reached {
            for outcome in &mut scenario.outcomes {
                match super::admission(system, &outcome.state, ctx)
                    .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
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
                            ctx,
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
        states =
            super::weighted_timed::representative_states(system, cell, ctx).map_err(translate)?;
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
        if state_key::<R, O>(system, actual, ctx, ops)?
            != state_key::<R, O>(system, recorded, ctx, ops)?
        {
            return Err(different_support());
        }
    }
    let support_key = |support: &[super::PlanScenario]| {
        use distribution::DistributionKeyError;
        distribution::key(system, support, None, ctx).map_err(|error| match error {
            DistributionKeyError::Encoding(original) => PlanSearchError::Encoding(original),
            DistributionKeyError::Capacity { .. } => PlanSearchError::StateKey,
            DistributionKeyError::Limit => unreachable!("replay has no support-key envelope"),
            DistributionKeyError::Stopped(stop) => record_failure::<R, O>(ops, stop),
            DistributionKeyError::Failure(failure) => PlanSearchError::expansion(failure),
        })
    };
    let actual_key = support_key(&scenarios)?;
    if actual_key != support_key(&plan.scenarios)? {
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
        let histories =
            super::dense_policies::weighted_histories(&cell.support, ctx).map_err(translate)?;
        if !super::dense_policies::accepts_at(ctx, ops, rules, &histories, stamps, state_limit)
            .map_err(PlanSearchError::rule_stopped)?
        {
            return Err(rejected());
        }
    }
    check_rules(ops, rules, ctx, &validated)?;
    objective_value(ops, rules, ctx, &validated, kind)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
fn distribution_replay_stop<R, O: PlanOperations<R>>(
    ops: &O,
    error: super::distribution::AdvanceError<O::Retained>,
    ctx: &EvalContext<'_>,
) -> PlanSearchError<O::Stop> {
    use super::distribution::AdvanceError;
    match error {
        AdvanceError::Expansion(stop) => native_failure::<R, O>(ops, stop, ctx),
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
        AdvanceError::StateKey(original) => PlanSearchError::Encoding(original),
    }
}

#[implements("FR-259-AC-7")]
fn state_key<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    ctx: &EvalContext<'_>,
    ops: &O,
) -> Result<Vec<u8>, PlanSearchError<O::Stop>> {
    system
        .state_key(state, system.identity_limits(), ctx)
        .map(|(key, _)| key)
        .map_err(|error| match error {
            StateKeyError::Encoding(refusal) => PlanSearchError::Encoding(refusal),
            StateKeyError::Stopped(stop) => record_failure::<R, O>(ops, stop),
            StateKeyError::NotAStop(failure) => match distribution::route_failure(failure.0, ctx) {
                DistributionKeyError::Failure(failure) => PlanSearchError::expansion(failure),
                DistributionKeyError::Stopped(stop) => record_failure::<R, O>(ops, stop),
                DistributionKeyError::Capacity { .. } => PlanSearchError::StateKey,
                DistributionKeyError::Encoding(_) | DistributionKeyError::Limit => {
                    unreachable!("NotAStop has no encoding or bound")
                }
            },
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
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    operations: &[String],
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> NativeReplayResult<O::Step, O::Stop> {
    let Some(start) = system
        .try_initial(ctx)
        .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?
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
                ctx,
                ops,
                current,
                (&operations, ops.native_timed_guards(rules).as_deref()),
                |candidate| operation_name(system, candidate) == Some(name.as_str()),
                |_, _, _| Ok(true),
            )?
        } else {
            let expansion = system
                .successors(current, ctx)
                .map_err(|stop| native_failure::<R, O>(ops, stop, ctx))?;
            let mut candidates = Vec::new();
            for (step, state) in expansion
                .successors
                .iter()
                .filter(|(step, _)| operation_name(system, step) == Some(name.as_str()))
            {
                let step = ops
                    .wrap_transition(step.clone(), ctx)
                    .map_err(PlanSearchError::rule_stopped)?;
                let key = ops
                    .step_key(rules, ctx, &step)
                    .map_err(PlanSearchError::rule_stopped)?;
                candidates.push((key, step, state));
            }
            for index in 1..candidates.len() {
                let mut cursor = index;
                while cursor > 0 {
                    if !ops
                        .compare_step_keys(
                            rules,
                            ctx,
                            &candidates[cursor].0,
                            &candidates[cursor - 1].0,
                        )
                        .map_err(PlanSearchError::rule_stopped)?
                        .is_lt()
                    {
                        break;
                    }
                    candidates.swap(cursor, cursor - 1);
                    cursor -= 1;
                }
            }
            match candidates.into_iter().next() {
                Some((_, step, state)) => Some((
                    step,
                    system
                        .clone_state_with_budget(state, system.identity_limits(), ctx)
                        .map_err(|error| {
                            PlanSearchError::rule_stopped(PolicyStateError::NativeKey(error).into())
                        })?,
                )),
                None => None,
            }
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
    let value = replay(system, ctx, ops, rules, &plan, lengths, kind)?;
    Ok((plan, value))
}

/// One native candidate event kept past the walk that read it: the walk holds
/// the context, so the selection runs after it.
enum Seen {
    Completed {
        transition: ModelTransition,
        receiver: filament_exact::ObjectReference,
        arguments: Vec<filament_exact::Value>,
        state: Box<ModelSimState>,
        ordinal: Option<u64>,
    },
    Undetermined(fsl_eval::simulation::model::SharedClauseOutcome),
}

/// Re-derive the selected invocation through the shared ordered native path.
/// The ordinal is checked against the actual number and order of outcomes,
/// including the absence rule for a single outcome.
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-1012-AC-19")]
fn selected_outcome<R, O: PlanOperations<R>>(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
    ops: &O,
    state: &ModelSimState,
    (operations, timed_guards): super::distribution::NativeOperations<'_>,
    mut invocation: impl FnMut(&ModelTransition) -> bool,
    mut outcome: impl FnMut(
        Option<u64>,
        &ModelSimState,
        &EvalContext<'_>,
    ) -> Result<bool, PlanSearchError<O::Stop>>,
) -> SelectedStep<O::Step, O::Stop> {
    use fsl_eval::simulation::model::{
        ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let route = route::RouteParts::of(ctx);
    let mut seen = Vec::new();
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
        } => {
            if let Err(stop) = route::growth(&mut seen, 1, &route) {
                failure = Some(PolicyStateError::from(stop));
                return Control::Stop;
            }
            match system.clone_state_within(
                state,
                system.identity_limits(),
                route.bounds(),
                route.storage(),
            ) {
                Ok(copied) => match copy::values(arguments, &route) {
                    Ok(arguments) => {
                        seen.push(Seen::Completed {
                            transition: transition.clone(),
                            receiver: receiver.clone(),
                            arguments,
                            state: Box::new(copied),
                            ordinal,
                        });
                        Control::Continue
                    }
                    Err(stop) => {
                        failure = Some(PolicyStateError::from(stop));
                        Control::Stop
                    }
                },
                Err(error) => {
                    failure = Some(PolicyStateError::NativeKey(error));
                    Control::Stop
                }
            }
        }
        Event::Disabled(_) => Control::Continue,
        Event::Undetermined { outcome, .. } => {
            if let Err(stop) = route::growth(&mut seen, 1, &route) {
                failure = Some(PolicyStateError::from(stop));
                return Control::Stop;
            }
            let undefined = matches!(
                &*outcome,
                ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_)
            );
            seen.push(Seen::Undetermined(outcome));
            if undefined {
                Control::Continue
            } else {
                Control::Stop
            }
        }
    };
    let visited = match timed_guards {
        Some(guards) => {
            system.visit_timed_plan_candidates(state, operations, guards, &mut visitor, ctx)
        }
        None => system.visit_plan_candidates(state, operations, &mut visitor, ctx),
    };
    if let Some(error) = failure {
        return Err(PlanSearchError::rule_stopped(error.into()));
    }
    for item in seen {
        match item {
            Seen::Completed {
                transition,
                receiver,
                arguments,
                state: post,
                ordinal,
            } => {
                if outcome(ordinal, &post, ctx)? {
                    let step = ops
                        .retain_native_step(transition, ordinal, &receiver, &arguments, system, ctx)
                        .map_err(PlanSearchError::rule_stopped)?;
                    return Ok(Some((step, *post)));
                }
            }
            Seen::Undetermined(result) => match &*result {
                ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {}
                ClauseOutcome::KernelStopped(stop) => {
                    return Err(PlanSearchError::rule_stopped(
                        PolicyStateError::Stopped(stop.clone()).into(),
                    ));
                }
                ClauseOutcome::FamilyIncomplete(_) => {
                    return Err(PlanSearchError::rule_stopped(
                        ops.retained_rule_stop(
                            ops.retain_semantic_incomplete(result)
                                .expect("the original event was classified as semantic incomplete"),
                        ),
                    ));
                }
                ClauseOutcome::Allocation { .. }
                | ClauseOutcome::KernelRefused(_)
                | ClauseOutcome::FamilyRefused(_)
                | ClauseOutcome::NotBoolean
                | ClauseOutcome::Stopped(_) => {
                    return Err(PlanSearchError::RetainedNativeEvaluation(result));
                }
            },
        }
    }
    visited.map_err(|original| {
        use fsl_eval::simulation::model::NativeCandidateError;
        match original {
            NativeCandidateError::Preparation(original) => {
                PlanSearchError::PackageInput(Box::new(original))
            }
            NativeCandidateError::Identity(original) => {
                PlanSearchError::rule_stopped(original.into())
            }
            NativeCandidateError::ContractStopped(original) => {
                PlanSearchError::rule_stopped(PolicyStateError::from(original).into())
            }
            NativeCandidateError::Cancelled(cause) => PlanSearchError::rule_stopped(
                PolicyStateError::from(filament_exact::Stop::Cancelled { cause }).into(),
            ),
            NativeCandidateError::Expansion(original) => native_failure::<R, O>(ops, original, ctx),
        }
    })?;
    Ok(None)
}

fn native_failure<R, O: PlanOperations<R>>(
    ops: &O,
    stop: fsl_eval::simulation::ExpansionFailure,
    ctx: &EvalContext<'_>,
) -> PlanSearchError<O::Stop> {
    let _ = (ops, ctx);
    PlanSearchError::expansion(stop)
}

/// A kernel stop as the replay's stop: cancellation and each bound keep their
/// own cause; only a refusal that is not a stop is a failure.
fn kernel_failure<R, O: PlanOperations<R>>(
    ops: &O,
    stop: filament_exact::Stop,
    ctx: &EvalContext<'_>,
) -> PlanSearchError<O::Stop> {
    match stop {
        filament_exact::Stop::Cancelled { .. } => {
            PlanSearchError::rule_stopped(PolicyStateError::from(stop).into())
        }
        other => match ctx.portable_stop(other, None) {
            Ok(record) => PlanSearchError::rule_stopped(ops.accounting_stop(*record)),
            Err(fsl_foundation::stop_record::NotAStop(refused)) => {
                PlanSearchError::Kernel(Box::new(refused))
            }
        },
    }
}

fn record_failure<R, O: PlanOperations<R>>(
    ops: &O,
    record: fsl_foundation::stop_record::StopRecord,
) -> PlanSearchError<O::Stop> {
    PlanSearchError::rule_stopped(ops.accounting_stop(record))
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
    ctx: &mut EvalContext<'_>,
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
                            ctx,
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
                .policy_start(rules, ctx, policy, first)
                .map_err(PlanSearchError::rule_stopped)?
            {
                MonitorStep::Continue(monitor) => monitor,
                MonitorStep::Reject => return Err(rejected()),
            };
            for (index, state) in plan.states[1..].iter().enumerate() {
                let step = plan.steps.get(index).ok_or_else(rejected)?;
                monitor = match ops
                    .policy_advance(rules, ctx, policy, &monitor, step, state)
                    .map_err(PlanSearchError::rule_stopped)?
                {
                    MonitorStep::Continue(next) => next,
                    MonitorStep::Reject => return Err(rejected()),
                };
            }
            if !ops
                .policy_accepts(rules, ctx, policy, &monitor, view, last)
                .map_err(PlanSearchError::rule_stopped)?
            {
                return Err(rejected());
            }
        }
    }
    if !ops
        .goal(rules, ctx, view)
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
    ctx: &mut EvalContext<'_>,
    plan: &ReportedPlan<O::Step>,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError<O::Stop>> {
    let undefined = PlanSearchError::ReplayRejected("the plan's objective is undefined");
    let value = match kind {
        ObjectiveKind::General => ops
            .objective(rules, ctx, plan.view())
            .map_err(PlanSearchError::rule_stopped)?,
        ObjectiveKind::StepSum => {
            let zero = zero(ctx).map_err(|stop| kernel_failure::<R, O>(ops, stop, ctx))?;
            let mut sum = Some(super::StepTotal::from_rational(zero));
            for index in 0..plan.steps.len() {
                let view = PlanPrefix {
                    states: &plan.states[..=index + 1],
                    steps: &plan.steps[..=index],
                    scenarios: &[],
                    probability: None,
                };
                let cost = ops
                    .step_cost_typed(rules, ctx, view, index)
                    .map_err(PlanSearchError::rule_stopped)?;
                sum = match (sum, cost) {
                    (Some(total), Some(cost)) => ops
                        .extend_step_sum(rules, ctx, view, &total, &cost)
                        .map_err(PlanSearchError::rule_stopped)?,
                    _ => None,
                };
            }
            match sum {
                Some(total) => ops
                    .step_sum_objective(rules, ctx, plan.view(), &total.value)
                    .map_err(PlanSearchError::rule_stopped)?,
                None => None,
            }
        }
    };
    value.ok_or(undefined)
}
