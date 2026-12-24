// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native reader, step and stop bindings for the plan producer.
use filament_exact::{ObjectReference, Rational, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_plan::plan_search::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanSearchError, PlanStopCause,
    StepTotal,
};
use fsl_engine_plan::plan_source::{PlanOperations, PlanPrefix};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, Draw, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_replay::plan_certificate::{
    CheckedPlanReader, PlanRules, PlanStep, PlanView, RetainedPlanSemanticIncomplete, RuleStop,
};
use fsl_replay::plan_certificate_transport::CertificateStep;
use ix_trace_rs::implements;

pub(crate) struct NativePlanOperations;
fn native_view(prefix: PlanPrefix<'_, PlanStep>) -> PlanView<'_> {
    PlanView {
        states: prefix.states,
        steps: prefix.steps,
        scenarios: prefix.scenarios,
        probability: prefix.probability,
    }
}
impl<'a, T: fsl_eval::value::PlanTerms<'a>> PlanOperations<CheckedPlanReader<'a, T>>
    for NativePlanOperations
{
    type Step = PlanStep;
    type Stop = RuleStop;
    type Retained = RetainedPlanSemanticIncomplete;
    type StepKey = <CheckedPlanReader<'a, T> as PlanRules>::StepKey;
    fn direction(&self, rules: &CheckedPlanReader<'a, T>) -> Direction {
        PlanRules::direction(rules)
    }
    fn objective_kind(&self, rules: &CheckedPlanReader<'a, T>) -> ObjectiveKind {
        PlanRules::objective_kind(rules)
    }
    fn merges_prefixes(&self, rules: &CheckedPlanReader<'a, T>) -> bool {
        PlanRules::merges_prefixes(rules)
    }
    fn step_key(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        step: &Self::Step,
    ) -> Result<Self::StepKey, Self::Stop> {
        PlanRules::step_key(rules, step, exec)
    }
    fn compare_step_keys(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        left: &Self::StepKey,
        right: &Self::StepKey,
    ) -> Result<std::cmp::Ordering, Self::Stop> {
        PlanRules::compare_step_keys(rules, left, right, exec)
    }
    fn copy_step_key(
        &self,
        rules: &CheckedPlanReader<'a, T>,
        exec: &EvalContext<'_>,
        key: &Self::StepKey,
    ) -> Result<Self::StepKey, Self::Stop> {
        PlanRules::copy_step_key(rules, key, exec)
    }
    fn prepare_step(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        step: &Self::Step,
        post: &ModelSimState,
    ) -> Result<Option<Self::Step>, Self::Stop> {
        PlanRules::prepare_step(rules, &native_view(prefix), step, post, exec)
    }
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
    fn prepare_replayed_step(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, PlanStep>,
        step: &PlanStep,
        post: &ModelSimState,
        recorded: &PlanStep,
    ) -> Result<Option<PlanStep>, RuleStop> {
        PlanRules::prepare_replayed_step(
            rules,
            &native_view(prefix),
            step,
            post,
            recorded.delay(),
            exec,
        )
    }
    fn dense_timed_system<'s>(
        &self,
        rules: &'s CheckedPlanReader<'a, T>,
    ) -> Option<&'s fsl_eval::simulation::model::TimedSystem<'s, 's>> {
        rules.dense_timed_system()
    }
    fn timed_goal_bounds(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<(bool, Rational)>, RuleStop> {
        rules.timed_goal_bounds(exec)
    }
    fn dense_policy_bounds<'s>(
        &self,
        rules: &'s CheckedPlanReader<'a, T>,
    ) -> impl Iterator<Item = &'s Rational> {
        rules.dense_policy_bounds()
    }
    fn is_dense_policy(&self, rules: &CheckedPlanReader<'a, T>, policy: usize) -> bool {
        rules.is_dense_policy(policy)
    }
    fn dense_policy_instances(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        policy: usize,
    ) -> Result<usize, RuleStop> {
        rules.dense_policy_instances(policy, exec)
    }
    fn dense_policy_words<'r>(
        &self,
        rules: &'r mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        instance: (usize, usize),
        history: &[&ModelSimState],
        state_limit: u64,
        prefix: bool,
    ) -> Result<
        (
            &'r mut fsl_eval::automaton::TimedClaim,
            Vec<Vec<fsl_eval::automaton::Letter>>,
        ),
        RuleStop,
    > {
        rules.dense_policy_words(instance.0, instance.1, history, state_limit, prefix, exec)
    }
    fn native_values<'s>(&self, step: &'s PlanStep) -> Option<(&'s ObjectReference, &'s [Value])> {
        step.native_values()
    }
    fn copy_step(&self, exec: &EvalContext<'_>, step: &PlanStep) -> Result<PlanStep, RuleStop> {
        step.checked_copy(exec)
    }
    fn set_delay(&self, step: PlanStep, delay: Rational) -> PlanStep {
        step.with_delay(delay)
    }
    fn minimizes_elapsed(&self, rules: &CheckedPlanReader<'a, T>) -> bool {
        rules.minimizes_elapsed()
    }
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, PlanStep>,
        elapsed: &Rational,
    ) -> Result<Rational, RuleStop> {
        rules.objective_at_elapsed(&native_view(prefix), elapsed, exec)
    }
    #[implements("FR-1012-AC-18", "FR-1012-AC-19")]
    fn timed_read_stop(
        &self,
        original: fsl_eval::simulation::model::PlanRegionFailure,
    ) -> Self::Stop {
        original.into()
    }
    fn objective_bound(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<(Rational, bool)>, Self::Stop> {
        PlanRules::objective_bound(rules, &native_view(prefix), exec)
    }
    fn native_operations(
        &self,
        rules: &CheckedPlanReader<'a, T>,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        PlanRules::native_operations(rules)
    }
    fn native_timed_guards(
        &self,
        rules: &CheckedPlanReader<'a, T>,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        PlanRules::native_timed_guards(rules)
    }
    fn probabilistic(&self, rules: &CheckedPlanReader<'a, T>) -> bool {
        PlanRules::probabilistic(rules)
    }
    fn policy_count(&self, rules: &CheckedPlanReader<'a, T>) -> usize {
        PlanRules::policy_count(rules)
    }
    fn has_empty_policy_instance(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Stop> {
        PlanRules::has_empty_policy_instance(rules, exec)
    }
    fn policy_states(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<u8>>, Self::Stop> {
        PlanRules::policy_states(rules, exec)
    }
    fn copy_policy_states(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        monitors: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Self::Stop> {
        PlanRules::copy_policy_states(rules, monitors, exec)
    }
    fn compare_policy_states(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, Self::Stop> {
        PlanRules::compare_policy_states(rules, left, right, exec)
    }
    fn push_policy_index(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        bucket: &mut Vec<usize>,
        node: usize,
    ) -> Result<(), Self::Stop> {
        PlanRules::push_policy_index(rules, bucket, node, exec)
    }
    fn policy_start(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop> {
        PlanRules::policy_start(rules, policy, state, exec)
    }
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-1")]
    fn policy_advance(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        policy: usize,
        monitor: &[u8],
        step: &Self::Step,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop> {
        let elapsed = PlanRules::policy_elapsed(rules, policy, step, exec)?;
        PlanRules::policy_advance(rules, policy, monitor, &*elapsed, state, exec)
    }
    #[implements("FR-1012-AC-15")]
    fn policy_accepts(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        policy: usize,
        monitor: &[u8],
        prefix: PlanPrefix<'_, Self::Step>,
        last: &ModelSimState,
    ) -> Result<bool, Self::Stop> {
        PlanRules::policy_accepts(rules, policy, monitor, &native_view(prefix), last, exec)
    }
    fn goal(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<bool, Self::Stop> {
        PlanRules::goal(rules, &native_view(prefix), exec)
    }
    fn step_cost_typed(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        index: usize,
    ) -> Result<Option<StepTotal>, Self::Stop> {
        PlanRules::step_cost_typed(rules, &native_view(prefix), index, exec)
    }
    fn extend_step_sum(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, Self::Stop> {
        PlanRules::extend_step_sum(rules, &native_view(prefix), total, cost, exec)
    }
    fn add_objective_values(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::add_objective_values(rules, left, right, exec)
    }
    fn objective_offset(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::objective_offset(rules, &native_view(prefix), exec)
    }
    fn step_sum_objective(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &Rational,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::step_sum_objective(rules, &native_view(prefix), total, exec)
    }
    fn objective(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::objective(rules, &native_view(prefix), exec)
    }
    fn objective_evaluation(
        &self,
        rules: &mut CheckedPlanReader<'a, T>,
        exec: &mut EvalContext<'_>,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<ObjectiveEvaluation, Self::Stop> {
        PlanRules::objective_evaluation(rules, &native_view(prefix), exec)
    }
    fn begin_replay(&self, rules: &mut CheckedPlanReader<'a, T>) {
        PlanRules::begin_replay(rules)
    }
    fn wrap_transition(
        &self,
        invocation: ModelTransition,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop> {
        PlanStep::new(invocation, None, exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }
    fn accounting_stop(&self, record: fsl_foundation::stop_record::StopRecord) -> Self::Stop {
        RuleStop::Stopped(Box::new(record))
    }
    fn retain_native_step(
        &self,
        invocation: ModelTransition,
        ordinal: Option<u64>,
        receiver: &ObjectReference,
        arguments: &[Value],
        _system: &ModelSystem<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop> {
        let mut retained = Vec::new();
        fsl_eval::automaton::grow_policy_storage(&mut retained, arguments.len(), exec)?;
        for argument in arguments {
            retained.push(
                argument
                    .checked_copy(exec.bounds(), exec.builder())
                    .map_err(|stop| RuleStop::from_stop(exec, stop))?,
            );
        }
        PlanStep::from_native(invocation, ordinal, receiver, retained, exec)
    }
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn retain_action_step(
        &self,
        action: &Action,
        draw: &Draw,
        system: &ModelSystem<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self::Step, Self::Stop> {
        PlanStep::from_action(action, draw, system, exec)
    }
    fn invocation<'s>(&self, step: &'s Self::Step) -> &'s ModelTransition {
        step.invocation()
    }
    fn outcome_ordinal(&self, step: &Self::Step) -> Option<u64> {
        step.outcome_ordinal()
    }
    fn same_step(&self, left: &Self::Step, right: &Self::Step) -> bool {
        left == right
    }
    fn delay<'s>(&self, step: &'s Self::Step) -> &'s Rational {
        step.delay()
    }
    fn scheduled_identity<'s>(&self, step: &'s Self::Step) -> Option<&'s ScheduledIdentity> {
        step.scheduled_identity()
    }
    fn certificate_step(&self, step: Self::Step) -> CertificateStep {
        step.into_certificate_step()
    }
    fn retained_rule_stop(&self, source: Self::Retained) -> Self::Stop {
        RuleStop::RetainedFamilyIncomplete(source)
    }
    #[implements("FR-090-AC-27")]
    fn retain_semantic_incomplete(
        &self,
        source: SharedClauseOutcome,
    ) -> Result<Self::Retained, SharedClauseOutcome> {
        RetainedPlanSemanticIncomplete::new(source)
    }
    fn stop_cause(
        &self,
        stop: Self::Stop,
        exec: &EvalContext<'_>,
    ) -> PlanStopCause<Self::Stop, Self::Retained> {
        stop_cause(stop, exec)
    }
}

/// The `incomplete` cause of a stopped rule evaluation.
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
#[implements("FR-1011-AC-2", "FR-1012-AC-19")]
pub(crate) fn stop_cause(
    stop: RuleStop,
    exec: &EvalContext<'_>,
) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    use fsl_eval::automaton::{AutomatonError, PolicyStateError};
    match stop {
        RuleStop::Stopped(record) => record_cause(&record),
        RuleStop::Kernel(stop) => kernel_cause(stop, exec),
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::PredicateStopped(stop)) => {
            kernel_cause(stop, exec)
        }
        RuleStop::NativePolicy(PolicyStateError::Stopped(record)) => record_cause(&record),
        RuleStop::NativePolicy(PolicyStateError::Automaton(AutomatonError::Cancelled(cause))) => {
            PlanStopCause::Cancelled(cause)
        }
        RuleStop::NativePolicy(PolicyStateError::Automaton(AutomatonError::StateLimit {
            limit,
        })) => {
            let setting = fsl_engine_plan::plan_search::PlanLimit::MaxStates;
            PlanStopCause::LimitReached {
                limit: setting.member(),
                value: limit,
                setting: setting.setting().to_owned(),
            }
        }
        RuleStop::NativePolicy(_) | RuleStop::UnsupportedTimedPolicy { .. } => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::RuleStopped(Box::new(stop))))
        }
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::MaxClocks { max_clocks }) => {
            let limit = fsl_replay::ModelCheckLimit::MaxClocks;
            PlanStopCause::LimitReached {
                limit: limit.as_str(),
                value: max_clocks,
                setting: limit.setting().to_owned(),
            }
        }
        RuleStop::NativeTimed(fsl_eval::simulation::model::TimedStop::PredicateReadingRefused(
            original,
        )) if matches!(
            &*original,
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(_)
        ) =>
        {
            match RetainedPlanSemanticIncomplete::new(SharedClauseOutcome::from_reading(original)) {
                Ok(source) => PlanStopCause::RetainedFamilySemanticIncomplete(source),
                Err(_) => unreachable!("typed matching preceded retention"),
            }
        }
        RuleStop::NativeTimed(original) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeTimed(original))),
        )),
        RuleStop::NativeEvaluation(original) => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::NativeEvaluation(original)))
        }
        RuleStop::NativeUse(original) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeUse(original))),
        )),
        RuleStop::Letters(refusal) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::Letters(refusal))),
        )),
        RuleStop::TemporalOutcome(outcome) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::TemporalOutcome(outcome))),
        )),
        RuleStop::Temporal(refusal) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::Temporal(refusal))),
        )),
        RuleStop::SharedFamilyIncomplete(cause) => {
            PlanStopCause::SharedFamilySemanticIncomplete(cause)
        }
        RuleStop::Fault(fault) => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::Fault(fault)))
        }
        RuleStop::NativeConstruction(stop) => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::Expansion(Box::new(*stop))))
        }
        RuleStop::IdentityLimit { value } => PlanStopCause::LimitReached {
            limit: "input_bytes",
            value,
            setting: fsl_foundation::setting::Setting::IdentityInputBytes
                .name()
                .to_owned(),
        },
        RuleStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        RuleStop::FamilyIncomplete(cause) => {
            PlanStopCause::FamilySemanticIncomplete(Box::new(*cause))
        }
        RuleStop::RetainedFamilyIncomplete(source) => {
            PlanStopCause::RetainedFamilySemanticIncomplete(source)
        }
    }
}

/// The `incomplete` cause of a kernel stop observed under `exec`: a bound or
/// interruption is classified by its record, an allocation failure is the
/// native construction stop, and a semantic stop stays the rule's own stop.
pub(crate) fn kernel_cause(
    stop: filament_exact::Stop,
    exec: &EvalContext<'_>,
) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    match RuleStop::from_stop(exec, stop) {
        RuleStop::Stopped(record) => record_cause(&record),
        RuleStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        RuleStop::NativeConstruction(stop) => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::Expansion(stop)))
        }
        other => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::RuleStopped(Box::new(other))))
        }
    }
}

/// The `incomplete` cause of a stop record: an interruption keeps its
/// observed cause, every bound stop names the setting that raises it.
fn record_cause(
    record: &fsl_foundation::stop_record::StopRecord,
) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    use fsl_foundation::stop_record::StopCause;

    match record.cause {
        StopCause::Cancelled => PlanStopCause::Cancelled(filament_exact::CancelCause::Requested),
        StopCause::Deadline => PlanStopCause::Cancelled(filament_exact::CancelCause::Deadline),
        cause => PlanStopCause::LimitReached {
            limit: cause.as_str(),
            value: record.bound.unwrap_or(0),
            setting: record.setting.unwrap_or(cause.as_str()).to_owned(),
        },
    }
}

#[implements("FR-755-AC-2")]
#[implements("FR-1012-AC-19")]
pub(crate) fn checker_stop_cause(
    stop: fsl_replay::PlanCertificateCheckStop,
    exec: &EvalContext<'_>,
) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    use fsl_eval::automaton::{AutomatonError, PolicyStateError};
    use fsl_replay::{PlanCertificateCheckFailure as Failure, PlanCertificateCheckStop as Stop};

    match stop {
        Stop::NativeFailure(failure) => PlanStopCause::NativeFailure(Box::new(match *failure {
            Failure::PackageInput(original) => PlanSearchError::PackageInput(original),
            Failure::PackagePolicy(original) => PlanSearchError::PackagePolicy(original),
            Failure::NativeTimed(fsl_eval::simulation::model::TimedStop::PredicateStopped(
                stop,
            )) => {
                return kernel_cause(stop, exec);
            }
            Failure::NativePolicy(PolicyStateError::Stopped(record)) => {
                return record_cause(&record);
            }
            Failure::NativePolicy(PolicyStateError::Automaton(AutomatonError::Cancelled(
                cause,
            ))) => {
                return PlanStopCause::Cancelled(cause);
            }
            Failure::Temporal(refusal) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::Temporal(refusal)))
            }
            Failure::NativePolicy(original) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::NativePolicy(original)))
            }
            Failure::NativeTimed(original) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::NativeTimed(original)))
            }
            Failure::NativeUse(original) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::NativeUse(original)))
            }
            Failure::Letters(refusal) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::Letters(refusal)))
            }
            Failure::TemporalOutcome(outcome) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::TemporalOutcome(outcome)))
            }
            Failure::Fault(fault) => PlanSearchError::Fault(fault),
            Failure::Expansion(stop) => PlanSearchError::Expansion(Box::new(stop)),
            Failure::NativeEvaluation(outcome) => {
                PlanSearchError::NativeEvaluation(Box::new(*outcome))
            }
            Failure::RetainedNativeEvaluation(outcome) => {
                PlanSearchError::RetainedNativeEvaluation(outcome)
            }
            Failure::CheckerInput(message) => PlanSearchError::CertificateCheckerInput(message),
        })),
        Stop::LimitReached {
            limit,
            value,
            setting,
        } => PlanStopCause::LimitReached {
            limit,
            value,
            setting,
        },
        Stop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
        Stop::Stopped(stop) => return record_cause(&stop),
        Stop::ContractUndefined { clause, state } => {
            PlanStopCause::ContractUndefined { clause, state }
        }
        Stop::InvariantUndetermined { invariant, state } => {
            PlanStopCause::InvariantUndetermined { invariant, state }
        }
        Stop::SharedFamilySemanticIncomplete(cause) => {
            PlanStopCause::SharedFamilySemanticIncomplete(cause)
        }
        Stop::FamilySemanticIncomplete(cause) => PlanStopCause::FamilySemanticIncomplete(cause),
        Stop::RetainedFamilySemanticIncomplete(source) => {
            match RetainedPlanSemanticIncomplete::new(source) {
                Ok(retained) => PlanStopCause::RetainedFamilySemanticIncomplete(retained),
                Err(source) => PlanStopCause::NativeFailure(Box::new(
                    PlanSearchError::RetainedNativeEvaluation(source),
                )),
            }
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{NativePlanOperations, PlanOperations};
    use fsl_replay::plan_certificate::CheckedPlanReader;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1011-AC-2", "FR-1012-AC-19")]
    fn a_cancelled_context_stops_the_rule_as_cancelled_on_both_routes() {
        use crate::test_context::TestRoot;
        use fsl_eval::automaton::PolicyStateError;
        use fsl_replay::{PlanCertificateCheckFailure, PlanCertificateCheckStop};

        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let root = TestRoot::with_cancel(&cancel);
        let exec = root.exec();
        let search_stop = exec
            .bounds()
            .poll()
            .expect_err("the cancelled context stops");
        let search = super::stop_cause(
            super::RuleStop::NativePolicy(PolicyStateError::Stopped(
                exec.portable_stop(search_stop, None)
                    .map(|record| *record)
                    .expect("cancellation is a canonical stop"),
            )),
            &exec,
        );
        let checker_stop = exec
            .bounds()
            .poll()
            .expect_err("the cancelled context keeps stopping");
        let checker = super::checker_stop_cause(
            PlanCertificateCheckStop::NativeFailure(Box::new(
                PlanCertificateCheckFailure::NativePolicy(PolicyStateError::Stopped(
                    exec.portable_stop(checker_stop, None)
                        .map(|record| *record)
                        .expect("cancellation is a canonical stop"),
                )),
            )),
            &exec,
        );
        for stopped in [search, checker] {
            assert!(
                matches!(
                    stopped,
                    super::PlanStopCause::Cancelled(filament_exact::CancelCause::Requested)
                ),
                "a cancel stop is never a verdict: {stopped:?}"
            );
        }
    }

    #[test]
    #[trace("FR-090-AC-27")]
    fn retained_plan_and_rule_stops_keep_the_original_conjunction_cause() {
        use fsl_eval::simulation::model::{ClauseOutcome, SharedClauseOutcome};
        use std::sync::Arc;

        let original = Arc::new(ClauseOutcome::FamilyIncomplete(Box::new(
            fsl_eval::semantic_incomplete::snapshot(Box::new(
                filament_semantic_value::incomplete::UnavailableObservation::new(7),
            )),
        )));
        let expected_source = Arc::as_ptr(&original);
        let ClauseOutcome::FamilyIncomplete(cause) = original.as_ref() else {
            panic!("the fixture is a semantic-incomplete source");
        };
        let expected_cause = cause.as_ref() as *const _;
        let search_source =
            SharedClauseOutcome::from_shared("guard".to_owned(), Arc::clone(&original));
        let rule_source = search_source.clone();
        drop(original);

        let root = crate::test_context::TestRoot::new();
        let exec = root.exec();
        let operations = NativePlanOperations;
        let stopped = <NativePlanOperations as PlanOperations<CheckedPlanReader<'_>>>::retain_semantic_incomplete(
            &operations, search_source,
        )
        .map(super::PlanStopCause::RetainedFamilySemanticIncomplete)
        .expect("the producer's original family source is classified");
        let replayed = <NativePlanOperations as PlanOperations<CheckedPlanReader<'_>>>::stop_cause(
            &operations,
            <NativePlanOperations as PlanOperations<CheckedPlanReader<'_>>>::retained_rule_stop(
                &operations,
                <NativePlanOperations as PlanOperations<CheckedPlanReader<'_>>>::retain_semantic_incomplete(
                    &operations, rule_source,
                )
                .expect("the original rule source is semantic incomplete"),
            ),
            &exec,
        );
        for stop in [&stopped, &replayed] {
            let super::PlanStopCause::RetainedFamilySemanticIncomplete(source) = stop else {
                panic!("the retained source survives both stop routes: {stop:?}");
            };
            assert!(std::ptr::eq(&**source.source(), expected_source));
            let cause = source.cause();
            assert!(std::ptr::eq(cause, expected_cause));
            assert_eq!(cause.occurrence_index, Some(7));
        }
        let other = Arc::new(ClauseOutcome::NotBoolean);
        let expected_other = Arc::as_ptr(&other);
        let other = SharedClauseOutcome::from_shared("other".to_owned(), other);
        let returned = <NativePlanOperations as PlanOperations<CheckedPlanReader<'_>>>::retain_semantic_incomplete(&operations, other)
            .expect_err("a different native variant returns its original source");
        assert!(std::ptr::eq(&*returned, expected_other));
    }
}
