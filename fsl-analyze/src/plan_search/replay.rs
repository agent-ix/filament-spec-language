// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650's native replay: every reported plan is re-applied from the
//! bound initial state through [`ModelSystem`], each step enabled, every
//! state's invariants checked, every policy and the goal re-evaluated and
//! the objective recomputed, before it is reported. A plan that fails replay
//! is a method failure naming the first failing step.

use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use ix_trace_rs::implements;

use super::{
    zero, MonitorStep, ObjectiveKind, PlanLengths, PlanRules, PlanSearchError, PlanStep, PlanView,
    ReportedPlan,
};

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
pub fn replay<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    plan: &ReportedPlan,
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError> {
    if rules.probabilistic() {
        return replay_probabilistic(system, rules, plan, lengths, kind);
    }
    let Some(start) = system
        .try_initial()
        .map_err(PlanSearchError::Expansion)?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let key = |state: &ModelSimState| {
        system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map(|(key, _)| key)
            .map_err(|_| PlanSearchError::StateKey)
    };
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
        let reached = if let Some(operations) = rules.native_operations() {
            let selected = selected_outcome(
                system,
                &plan.states[index],
                &operations,
                |candidate| candidate == step.invocation(),
                |ordinal, state| Ok(ordinal == step.outcome_ordinal() && key(state)? == expected),
            )?;
            if let Some((validated, _)) = selected {
                validated_steps.push(validated);
                true
            } else {
                false
            }
        } else {
            if step.outcome_ordinal().is_some() {
                return Err(PlanSearchError::ReplayRejected(
                    "an outcome ordinal is not admitted by this native integration",
                ));
            }
            let expansion = system
                .successors(&plan.states[index])
                .map_err(PlanSearchError::Expansion)?;
            let mut reached = false;
            for (candidate, state) in &expansion.successors {
                if candidate == step.invocation() && key(state)? == expected {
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
                operation: operation_name(system, step)
                    .map(str::to_owned)
                    .unwrap_or_else(|| step.operation().to_owned()),
            });
        }
        let candidate = validated_steps
            .pop()
            .ok_or(PlanSearchError::ReplayRejected(
                "a replayed step did not retain its native identity",
            ))?;
        let prefix = PlanView {
            states: &plan.states[..=index],
            steps: &validated_steps,
            scenarios: &[],
            probability: None,
        };
        let prepared = rules
            .prepare_step(&prefix, &candidate, &plan.states[index + 1])
            .map_err(PlanSearchError::RuleStopped)?;
        let Some(prepared) = prepared else {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, step)
                    .map(str::to_owned)
                    .unwrap_or_else(|| step.operation().to_owned()),
            });
        };
        if prepared.delay() != step.delay() {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, step)
                    .map(str::to_owned)
                    .unwrap_or_else(|| step.operation().to_owned()),
            });
        }
        validated_steps.push(prepared);
    }
    for state in &plan.states {
        match super::admission(system, state).map_err(|stop| native_failure(system, stop))? {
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
    check_rules(rules, &validated)?;
    if !u64::try_from(plan.steps.len()).is_ok_and(|length| lengths.contains(length)) {
        return Err(PlanSearchError::ReplayRejected(
            "the plan length is not a value of the domain",
        ));
    }
    objective_value(rules, &validated, kind)
}

/// Re-derive every random draw and adversarial successor for a fixed open-loop
/// action sequence. Random arguments are evidence from `Actions`, never plan
/// choices. The recorded final distribution must match this independent run.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
#[implements("FR-262-AC-14")]
fn replay_probabilistic<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    plan: &ReportedPlan,
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError> {
    use super::distribution;
    let cancel = filament_exact::Cancel::new();
    let Some(start) = system
        .try_initial()
        .map_err(|stop| native_failure(system, stop))?
        .into_iter()
        .next()
    else {
        return Err(PlanSearchError::InitialStates(0));
    };
    let rejected = || PlanSearchError::ReplayRejected("the probabilistic plan is not admissible");
    let mut initial = distribution::initial(
        start.clone(),
        rules
            .policy_states()
            .map_err(PlanSearchError::RuleStopped)?,
    );
    match super::admission(system, &start).map_err(|stop| native_failure(system, stop))? {
        super::Admission::Admitted => {}
        super::Admission::Violated => return Err(rejected()),
        super::Admission::Undetermined(invariant) => {
            return Err(PlanSearchError::InvariantUndetermined(invariant));
        }
    }
    for policy in 0..rules.policy_count() {
        match rules
            .policy_start(policy, &start)
            .map_err(PlanSearchError::RuleStopped)?
        {
            MonitorStep::Continue(monitor) => initial.outcomes[0].monitors.push(monitor),
            MonitorStep::Reject => return Err(rejected()),
        }
    }
    let mut scenarios = vec![initial];
    let mut states = vec![start];
    let mut steps = Vec::with_capacity(plan.steps.len());
    for (index, recorded) in plan.steps.iter().enumerate() {
        let scheduled = recorded.scheduled_identity().ok_or_else(rejected)?;
        let actions = distribution::common_actions(system, &scenarios, &cancel).map_err(
            |error| match error {
                distribution::AdvanceError::Expansion(stop) => native_failure(system, stop),
                distribution::AdvanceError::NativeEvaluation(original) => {
                    PlanSearchError::NativeEvaluation(original)
                }
                distribution::AdvanceError::RetainedNativeEvaluation(original) => {
                    PlanSearchError::RetainedNativeEvaluation(original)
                }
                distribution::AdvanceError::RetainedFamilyIncomplete(source) => {
                    PlanSearchError::RuleStopped(super::RuleStop::RetainedFamilyIncomplete(source))
                }
                distribution::AdvanceError::FamilyIncomplete(cause) => {
                    PlanSearchError::RuleStopped(super::RuleStop::FamilyIncomplete(cause))
                }
                distribution::AdvanceError::Undecided { .. } => rejected(),
                distribution::AdvanceError::StateKey => PlanSearchError::StateKey,
            },
        )?;
        let action = actions
            .into_iter()
            .find(|action| action.identity == *scheduled)
            .ok_or_else(rejected)?;
        let draw = action.draws.first().ok_or_else(rejected)?;
        let candidate =
            PlanStep::from_action(&action, draw, system).map_err(PlanSearchError::RuleStopped)?;
        let Some(mut reached) = distribution::advance_scenarios(
            system, &scenarios, scheduled, &cancel,
        )
        .map_err(|error| match error {
            distribution::AdvanceError::Expansion(stop) => native_failure(system, stop),
            distribution::AdvanceError::NativeEvaluation(original) => {
                PlanSearchError::NativeEvaluation(original)
            }
            distribution::AdvanceError::RetainedNativeEvaluation(original) => {
                PlanSearchError::RetainedNativeEvaluation(original)
            }
            distribution::AdvanceError::RetainedFamilyIncomplete(source) => {
                PlanSearchError::RuleStopped(super::RuleStop::RetainedFamilyIncomplete(source))
            }
            distribution::AdvanceError::FamilyIncomplete(cause) => {
                PlanSearchError::RuleStopped(super::RuleStop::FamilyIncomplete(cause))
            }
            distribution::AdvanceError::Undecided { .. } => rejected(),
            distribution::AdvanceError::StateKey => PlanSearchError::StateKey,
        })?
        else {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, recorded.invocation())
                    .unwrap_or(recorded.invocation().operation())
                    .to_owned(),
            });
        };
        for scenario in &mut reached {
            for outcome in &mut scenario.outcomes {
                match super::admission(system, &outcome.state)
                    .map_err(|stop| native_failure(system, stop))?
                {
                    super::Admission::Admitted => {}
                    super::Admission::Violated => return Err(rejected()),
                    super::Admission::Undetermined(invariant) => {
                        return Err(PlanSearchError::InvariantUndetermined(invariant));
                    }
                }
                for policy in 0..rules.policy_count() {
                    let previous = outcome.monitors.get(policy).ok_or_else(rejected)?;
                    match rules
                        .policy_advance(policy, previous, &outcome.state)
                        .map_err(PlanSearchError::RuleStopped)?
                    {
                        MonitorStep::Continue(next) => outcome.monitors[policy] = next,
                        MonitorStep::Reject => return Err(rejected()),
                    }
                }
            }
        }
        let representative = reached
            .first()
            .and_then(|scenario| scenario.outcomes.first())
            .map(|outcome| outcome.state.clone())
            .ok_or_else(rejected)?;
        let prefix = PlanView {
            states: &states,
            steps: &steps,
            scenarios: &scenarios,
            probability: None,
        };
        let prepared = rules
            .prepare_step(&prefix, &candidate, &representative)
            .map_err(PlanSearchError::RuleStopped)?
            .ok_or_else(rejected)?;
        if prepared.delay() != recorded.delay() {
            return Err(PlanSearchError::ReplayFailed {
                step: index,
                operation: operation_name(system, recorded.invocation())
                    .unwrap_or(recorded.invocation().operation())
                    .to_owned(),
            });
        }
        steps.push(prepared);
        states.push(representative);
        scenarios = reached;
    }
    if states.len() != plan.states.len()
        || states.iter().zip(&plan.states).any(|(actual, recorded)| {
            state_key(system, actual).ok() != state_key(system, recorded).ok()
        })
        || distribution::key(system, &scenarios, u64::MAX).ok()
            != distribution::key(system, &plan.scenarios, u64::MAX).ok()
    {
        return Err(PlanSearchError::ReplayRejected(
            "the recorded probabilistic support differs from native replay",
        ));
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
    check_rules(rules, &validated)?;
    objective_value(rules, &validated, kind)
}

fn state_key(system: &ModelSystem<'_>, state: &ModelSimState) -> Result<Vec<u8>, PlanSearchError> {
    system
        .state_key(
            state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
        )
        .map(|(key, _)| key)
        .map_err(|_| PlanSearchError::StateKey)
}

/// FR-755's plan substitution seam: build the plan `operations` names, each
/// step the first enabled invocation of that operation in step order, and
/// replay it. Returns the plan and its replayed objective value.
///
/// # Errors
/// [`PlanSearchError::ReplayFailed`] at the first operation with no enabled
/// invocation, and every error [`replay`] gives.
pub fn substitute<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    operations: &[String],
    lengths: PlanLengths,
    kind: ObjectiveKind,
) -> Result<(ReportedPlan, Rational), PlanSearchError> {
    let Some(start) = system
        .try_initial()
        .map_err(PlanSearchError::Expansion)?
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
        let selected = if let Some(operations) = rules.native_operations() {
            selected_outcome(
                system,
                current,
                &operations,
                |candidate| operation_name(system, candidate) == Some(name.as_str()),
                |_, _| Ok(true),
            )?
        } else {
            let expansion = system
                .successors(current)
                .map_err(PlanSearchError::Expansion)?;
            let mut candidates: Vec<_> = expansion
                .successors
                .into_iter()
                .filter(|(step, _)| operation_name(system, step) == Some(name.as_str()))
                .map(|(step, state)| {
                    let step = PlanStep::from(step);
                    Ok((rules.step_key(&step)?, step, state))
                })
                .collect::<Result<_, super::RuleStop>>()
                .map_err(PlanSearchError::RuleStopped)?;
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
    let value = replay(system, rules, &plan, lengths, kind)?;
    Ok((plan, value))
}

/// Re-derive the selected invocation through the shared ordered native path.
/// The ordinal is checked against the actual number and order of outcomes,
/// including the absence rule for a single outcome.
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
fn selected_outcome(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    operations: &[(filament_exact::EffectiveId, String)],
    mut invocation: impl FnMut(&ModelTransition) -> bool,
    mut outcome: impl FnMut(Option<u64>, &ModelSimState) -> Result<bool, PlanSearchError>,
) -> Result<Option<(PlanStep, ModelSimState)>, PlanSearchError> {
    use fsl_eval::simulation::model::{
        ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let mut selected = None;
    let mut failure = None;
    system
        .visit_plan_candidates(state, operations, None, &mut |event| match event {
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
                    match PlanStep::from_native(
                        transition.clone(),
                        ordinal,
                        receiver,
                        arguments,
                        system,
                    ) {
                        Ok(step) => selected = Some((step, state.clone())),
                        Err(stop) => failure = Some(PlanSearchError::RuleStopped(stop)),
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
                    failure = Some(PlanSearchError::RuleStopped(super::RuleStop::Accounting {
                        counter: incomplete.limit_kind.as_str(),
                        value: incomplete.limit,
                    }));
                    Control::Stop
                }
                ClauseOutcome::Allocation { .. } => {
                    failure = Some(PlanSearchError::RetainedNativeEvaluation(outcome));
                    Control::Stop
                }
                ClauseOutcome::FamilyIncomplete(_) => {
                    failure = Some(PlanSearchError::RuleStopped(
                        super::RuleStop::RetainedFamilyIncomplete(
                            super::RetainedPlanSemanticIncomplete::new(outcome)
                                .expect("the original event was classified as semantic incomplete"),
                        ),
                    ));
                    Control::Stop
                }
                ClauseOutcome::KernelRefused(_)
                | ClauseOutcome::FamilyRefused(_)
                | ClauseOutcome::NotBoolean
                | ClauseOutcome::Stopped(_) => {
                    failure = Some(PlanSearchError::ReplayRejected(
                        "a native invocation refused during replay",
                    ));
                    Control::Stop
                }
            },
        })
        .map_err(|stop| native_failure(system, stop))?;
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(selected)
}

fn native_failure(
    system: &ModelSystem<'_>,
    stop: fsl_eval::simulation::ExpansionStop,
) -> PlanSearchError {
    match stop.limit {
        Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(kind)) => {
            PlanSearchError::RuleStopped(super::RuleStop::Accounting {
                counter: kind.as_str(),
                value: super::accounting_limit(system, kind),
            })
        }
        Some(fsl_eval::simulation::ExpansionLimit::MaxCandidates) | None => {
            PlanSearchError::Expansion(stop)
        }
    }
}

fn rejected() -> PlanSearchError {
    PlanSearchError::ReplayRejected("a policy or the goal fails on the plan")
}

/// Re-evaluate every policy and the goal on a replayed plan.
fn check_rules<R: PlanRules>(rules: &mut R, plan: &ReportedPlan) -> Result<(), PlanSearchError> {
    let (Some(first), Some(last)) = (plan.states.first(), plan.states.last()) else {
        return Err(rejected());
    };
    if rules.probabilistic() && !plan.scenarios.is_empty() {
        for scenario in &plan.scenarios {
            for outcome in &scenario.outcomes {
                for policy in 0..rules.policy_count() {
                    if !rules
                        .policy_accepts(policy, &outcome.monitors[policy], &outcome.state)
                        .map_err(PlanSearchError::RuleStopped)?
                    {
                        return Err(rejected());
                    }
                }
            }
        }
    } else {
        for policy in 0..rules.policy_count() {
            let mut monitor = match rules
                .policy_start(policy, first)
                .map_err(PlanSearchError::RuleStopped)?
            {
                MonitorStep::Continue(monitor) => monitor,
                MonitorStep::Reject => return Err(rejected()),
            };
            for state in &plan.states[1..] {
                monitor = match rules
                    .policy_advance(policy, &monitor, state)
                    .map_err(PlanSearchError::RuleStopped)?
                {
                    MonitorStep::Continue(next) => next,
                    MonitorStep::Reject => return Err(rejected()),
                };
            }
            if !rules
                .policy_accepts(policy, &monitor, last)
                .map_err(PlanSearchError::RuleStopped)?
            {
                return Err(rejected());
            }
        }
    }
    let view = PlanView {
        states: &plan.states,
        steps: &plan.steps,
        scenarios: &plan.scenarios,
        probability: None,
    };
    if !rules.goal(&view).map_err(PlanSearchError::RuleStopped)? {
        return Err(rejected());
    }
    Ok(())
}

/// The plan's objective, recomputed: the sum of its step costs or the
/// objective expression. An undefined value is not admissible (FSpec
/// FR-802).
fn objective_value<R: PlanRules>(
    rules: &mut R,
    plan: &ReportedPlan,
    kind: ObjectiveKind,
) -> Result<Rational, PlanSearchError> {
    let undefined = PlanSearchError::ReplayRejected("the plan's objective is undefined");
    let value = match kind {
        ObjectiveKind::General => rules
            .objective(&plan.view())
            .map_err(PlanSearchError::RuleStopped)?,
        ObjectiveKind::StepSum => {
            let mut sum = Some(super::StepTotal::from_rational(zero()));
            for index in 0..plan.steps.len() {
                let view = PlanView {
                    states: &plan.states[..=index + 1],
                    steps: &plan.steps[..=index],
                    scenarios: &[],
                    probability: None,
                };
                let cost = rules
                    .step_cost_typed(&view, index)
                    .map_err(PlanSearchError::RuleStopped)?;
                sum = match (sum, cost) {
                    (Some(total), Some(cost)) => rules
                        .extend_step_sum(&view, &total, &cost)
                        .map_err(PlanSearchError::RuleStopped)?,
                    _ => None,
                };
            }
            match sum {
                Some(total) => rules
                    .step_sum_objective(&plan.view(), &total.value)
                    .map_err(PlanSearchError::RuleStopped)?,
                None => None,
            }
        }
    };
    value.ok_or(undefined)
}
