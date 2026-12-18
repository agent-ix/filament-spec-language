// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1978: the plan search engine (FR-755, FR-1011, FR-1012) over FSpec
//! FR-650's published counter fixture: model `M`, `Counter.value` in
//! `Int[0, 20]`, `inc` then `double`, one counter `c` with `value = 1`.
//!
//! The goal, objective and policy rules are written here as the checked
//! expressions of the fixture's unit would evaluate them; the search,
//! certificates, checker and replay are the engine's.

use filament_exact::{ObjectReference, Value};
use fsl_engine_plan::plan_search::{ObjectiveEvaluation, StepTotal};
use fsl_engine_plan::plan_source::{PlanOperations, PlanPrefix};
use fsl_eval::simulation::model::{
    Action, Draw, NativeCandidateError, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_replay::plan_certificate::{
    PlanRules, PlanStep, PlanView, RetainedPlanSemanticIncomplete, RuleStop,
};
use fsl_replay::plan_certificate_transport::CertificateStep;

struct NativePlanOperations;
fn native_view(prefix: PlanPrefix<'_, PlanStep>) -> PlanView<'_> {
    PlanView {
        states: prefix.states,
        steps: prefix.steps,
        scenarios: prefix.scenarios,
        probability: prefix.probability,
    }
}
impl<R: PlanRules> PlanOperations<R> for NativePlanOperations {
    type Step = PlanStep;
    type Stop = RuleStop;
    type Retained = RetainedPlanSemanticIncomplete;
    type StepKey = <R as PlanRules>::StepKey;
    fn direction(&self, rules: &R) -> Direction {
        PlanRules::direction(rules)
    }
    fn objective_kind(&self, rules: &R) -> ObjectiveKind {
        PlanRules::objective_kind(rules)
    }
    fn merges_prefixes(&self, rules: &R) -> bool {
        PlanRules::merges_prefixes(rules)
    }
    fn step_key(&self, rules: &mut R, step: &Self::Step) -> Result<Self::StepKey, Self::Stop> {
        PlanRules::step_key(rules, step)
    }
    fn prepare_step(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
        step: &Self::Step,
        post: &ModelSimState,
    ) -> Result<Option<Self::Step>, Self::Stop> {
        PlanRules::prepare_step(rules, &native_view(prefix), step, post)
    }
    fn prepare_replayed_step(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, PlanStep>,
        step: &PlanStep,
        post: &ModelSimState,
        recorded: &PlanStep,
    ) -> Result<Option<PlanStep>, RuleStop> {
        PlanRules::prepare_replayed_step(rules, &native_view(prefix), step, post, recorded.delay())
    }
    fn dense_timed_system<'s>(
        &self,
        rules: &'s R,
    ) -> Option<&'s fsl_eval::simulation::model::TimedSystem<'s, 's>> {
        rules.dense_timed_system()
    }
    fn native_values<'s>(&self, step: &'s PlanStep) -> Option<(&'s ObjectReference, &'s [Value])> {
        step.native_values()
    }
    fn with_delay(&self, step: &PlanStep, delay: Rational) -> PlanStep {
        step.clone().with_delay(delay)
    }
    fn minimizes_elapsed(&self, rules: &R) -> bool {
        rules.minimizes_elapsed()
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
        rules: &R,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Option<(Rational, bool)> {
        PlanRules::objective_bound(rules, &native_view(prefix))
    }
    fn native_operations(
        &self,
        rules: &R,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        PlanRules::native_operations(rules)
    }
    fn native_timed_guards(
        &self,
        rules: &R,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        PlanRules::native_timed_guards(rules)
    }
    fn probabilistic(&self, rules: &R) -> bool {
        PlanRules::probabilistic(rules)
    }
    fn policy_count(&self, rules: &R) -> usize {
        PlanRules::policy_count(rules)
    }
    fn has_empty_policy_instance(&self, rules: &mut R) -> Result<bool, Self::Stop> {
        PlanRules::has_empty_policy_instance(rules)
    }
    fn policy_states(&self, rules: &mut R) -> Result<Vec<Vec<u8>>, Self::Stop> {
        PlanRules::policy_states(rules)
    }
    fn copy_policy_states(
        &self,
        rules: &mut R,
        monitors: &[Vec<u8>],
    ) -> Result<Vec<Vec<u8>>, Self::Stop> {
        PlanRules::copy_policy_states(rules, monitors)
    }
    fn compare_policy_states(
        &self,
        rules: &mut R,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, Self::Stop> {
        PlanRules::compare_policy_states(rules, left, right)
    }
    fn push_policy_index(
        &self,
        rules: &mut R,
        bucket: &mut Vec<usize>,
        node: usize,
    ) -> Result<(), Self::Stop> {
        PlanRules::push_policy_index(rules, bucket, node)
    }
    fn policy_start(
        &self,
        rules: &mut R,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop> {
        PlanRules::policy_start(rules, policy, state)
    }
    fn policy_advance(
        &self,
        rules: &mut R,
        policy: usize,
        monitor: &[u8],
        step: &Self::Step,
        state: &ModelSimState,
    ) -> Result<MonitorStep, Self::Stop> {
        let elapsed = PlanRules::policy_elapsed(rules, policy, step)?;
        PlanRules::policy_advance(rules, policy, monitor, elapsed.as_ref(), state)
    }
    fn policy_accepts(
        &self,
        rules: &mut R,
        policy: usize,
        monitor: &[u8],
        prefix: PlanPrefix<'_, Self::Step>,
        last: &ModelSimState,
    ) -> Result<bool, Self::Stop> {
        PlanRules::policy_accepts(rules, policy, monitor, &native_view(prefix), last)
    }
    fn goal(&self, rules: &mut R, prefix: PlanPrefix<'_, Self::Step>) -> Result<bool, Self::Stop> {
        PlanRules::goal(rules, &native_view(prefix))
    }
    fn step_cost_typed(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
        index: usize,
    ) -> Result<Option<StepTotal>, Self::Stop> {
        PlanRules::step_cost_typed(rules, &native_view(prefix), index)
    }
    fn extend_step_sum(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, Self::Stop> {
        PlanRules::extend_step_sum(rules, &native_view(prefix), total, cost)
    }
    fn add_objective_values(
        &self,
        rules: &mut R,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::add_objective_values(rules, left, right)
    }
    fn objective_offset(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::objective_offset(rules, &native_view(prefix))
    }
    fn step_sum_objective(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
        total: &Rational,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::step_sum_objective(rules, &native_view(prefix), total)
    }
    fn objective(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<Option<Rational>, Self::Stop> {
        PlanRules::objective(rules, &native_view(prefix))
    }
    fn objective_evaluation(
        &self,
        rules: &mut R,
        prefix: PlanPrefix<'_, Self::Step>,
    ) -> Result<ObjectiveEvaluation, Self::Stop> {
        PlanRules::objective_evaluation(rules, &native_view(prefix))
    }
    fn begin_replay(&self, rules: &mut R) {
        PlanRules::begin_replay(rules)
    }
    fn wrap_transition(&self, invocation: ModelTransition) -> Self::Step {
        PlanStep::from(invocation)
    }
    fn retain_native_step(
        &self,
        invocation: ModelTransition,
        ordinal: Option<u64>,
        receiver: &ObjectReference,
        arguments: &[Value],
        system: &ModelSystem<'_>,
    ) -> Result<Self::Step, Self::Stop> {
        PlanStep::from_native(invocation, ordinal, receiver, arguments, system)
    }
    fn retain_action_step(
        &self,
        action: &Action,
        draw: &Draw,
        system: &ModelSystem<'_>,
    ) -> Result<Self::Step, Self::Stop> {
        PlanStep::from_action(action, draw, system)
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
    fn accounting_stop(&self, counter: &'static str, value: u64) -> Self::Stop {
        RuleStop::Accounting { counter, value }
    }
    fn retained_rule_stop(&self, source: Self::Retained) -> Self::Stop {
        RuleStop::RetainedFamilyIncomplete(source)
    }
    fn retain_semantic_incomplete(
        &self,
        source: SharedClauseOutcome,
    ) -> Result<Self::Retained, SharedClauseOutcome> {
        RetainedPlanSemanticIncomplete::new(source)
    }
    fn stop_cause(&self, stop: Self::Stop) -> PlanStopCause<Self::Stop, Self::Retained> {
        stop_cause(stop)
    }
}

/// The `incomplete` cause of a stopped rule evaluation.
#[implements("FR-1012-AC-19")]
fn stop_cause(stop: RuleStop) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    match stop {
        RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)) => {
            PlanStopCause::MeterIncomplete(original)
        }
        RuleStop::NativePolicy(_) | RuleStop::UnsupportedTimedPolicy { .. } => {
            PlanStopCause::NativeFailure(Box::new(PlanSearchError::RuleStopped(Box::new(stop))))
        }
        RuleStop::NativeTimed(original) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeTimed(original))),
        )),
        RuleStop::NativeCopy(original) => PlanStopCause::NativeFailure(Box::new(
            PlanSearchError::RuleStopped(Box::new(RuleStop::NativeCopy(original))),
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
        RuleStop::Accounting { counter, value } => PlanStopCause::LimitReached {
            limit: counter,
            value,
            setting: format!("accounting.{counter}"),
        },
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
        RuleStop::MeterIncomplete(incomplete) => PlanStopCause::MeterIncomplete(incomplete),
    }
}

fn checker_stop_cause(
    stop: fsl_replay::PlanCertificateCheckStop,
) -> PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete> {
    use fsl_replay::{PlanCertificateCheckFailure as Failure, PlanCertificateCheckStop as Stop};

    match stop {
        Stop::NativeFailure(failure) => PlanStopCause::NativeFailure(Box::new(match *failure {
            Failure::PackageInput(original) => PlanSearchError::PackageInput(original),
            Failure::PackagePolicy(original) => PlanSearchError::PackagePolicy(original),
            Failure::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)) => {
                return PlanStopCause::MeterIncomplete(original);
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
            Failure::NativeCopy(original) => {
                PlanSearchError::RuleStopped(Box::new(RuleStop::NativeCopy(original)))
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

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, Integer, Rational, ScalarLimits};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_plan::plan_search::{
    search, CertificateOutcome, CertificateRule, CheckedPackagePlanCertificateChecker, Direction,
    MonitorStep, ObjectiveKind, PlanCertificateChecker, PlanFault, PlanLengths, PlanLimit,
    PlanResult, PlanSearchError, PlanSearchLimits, PlanSearchRequest, PlanStatus, PlanStopCause,
};
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::plan_certificate_transport::CertificateKind;
use ix_trace_rs::{implements, trace};
use serde_json::json;

use crate::counter::UNLIMITED;
use crate::plan_search_world::{self as model_world, Domain, World};

type NativePayloadObserver = Box<dyn FnMut(&PlanStep)>;
type PopulationRows<'a> = &'a [(&'a str, &'a str, &'a [(&'a str, serde_json::Value)])];

const FIXTURE: &str = "proposals/planning-v1/fixtures/counter/";

/// The fixture unit's contracts on `inc` and `double`.
const CONTRACTS: &str = "pre CanInc using v on M::Counter::inc { self.value < 20 }\n\
     post Inc using v on M::Counter::inc { self.value = pre(self.value) + 1 }\n\
     pre CanDouble using v on M::Counter::double { self.value <= 10 }\n\
     post Double using v on M::Counter::double { self.value = 2 * pre(self.value) }\n";

fn counter_world() -> World {
    counter_world_with(1, "")
}

fn plan_counter_domain() -> Domain {
    let document =
        filament_specification::published_file(&format!("{FIXTURE}model.semantic-ir.json"))
            .expect("FSpec publishes the counter model")
            .to_vec();
    Domain {
        package: "example/plan-counter",
        object: "Counter",
        population: "counters",
        document,
    }
}

/// The counter at `initial`, its contracts followed by `extra` clauses.
fn counter_world_with(initial: i64, extra: &str) -> World {
    World::new(
        plan_counter_domain(),
        &format!("{CONTRACTS}{extra}"),
        model_world::INFINITE,
        &[],
        &[("c", json!({"value": {"integer": initial.to_string()}}))],
    )
}

/// The counter's policy clauses, compiled by hand to their monitors.
#[derive(Clone, Copy)]
enum Policy {
    /// `always holds(c.value != 4)`: a safety monitor.
    NotFour,
    /// `always holds(c.value != 8)`: a safety monitor.
    NotEight,
    /// `eventually holds(c.value = 3)`: a non-safety automaton.
    SomeTime,
    /// `eventually[0, 2] holds(c.value >= 4)`: a bounded safety monitor.
    SoonFour,
}

#[derive(Clone, Copy, PartialEq)]
enum Cost {
    /// The default objective, `length`.
    Length,
    /// `sum<Cost>(s in Reach.steps : if s.operation = M::Op::double then 5 else 1)`.
    DoubleCostsFive,
    /// `maximize Reach.final.value`.
    MaximizeFinal,
    /// `sum<Cost>(s in Reach.steps : if s.operation = M::Op::double then 0 else 1)`.
    FreeDouble,
    /// `maximize sum<Cost>(s in Reach.steps : 1)`: a per-step sum that is
    /// maximized, so it settles with a closure certificate.
    MaximizeLength,
    /// An objective that is undefined for every plan.
    Undefined,
}

struct Counter<'w> {
    world: &'w World,
    names: BTreeMap<String, String>,
    goal: i64,
    /// The actual field declared by this fixture's model.
    value_field: &'static str,
    cost: Cost,
    policies: Vec<Policy>,
    /// An evaluation meter of `work_units` charged once per goal evaluation.
    work_units: Option<u64>,
    used: u64,
    /// Cancelled (requested) at the goal evaluation after one held.
    trip: Option<Cancel>,
    found: bool,
    native: Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>>,
    /// Observe an actual retained payload at the library adapter boundary.
    on_native_payload: Option<NativePayloadObserver>,
}

impl<'w> Counter<'w> {
    fn new(world: &'w World, system: &ModelSystem<'_>, goal: i64) -> Self {
        let names = system
            .operations()
            .into_iter()
            .map(|(_, name, text)| (text.to_owned(), name.to_owned()))
            .collect();
        Self {
            world,
            names,
            goal,
            value_field: "value",
            cost: Cost::Length,
            policies: Vec::new(),
            work_units: None,
            used: 0,
            trip: None,
            found: false,
            native: None,
            on_native_payload: None,
        }
    }

    fn value(&self, state: &ModelSimState) -> i64 {
        self.world
            .extra
            .domain
            .integer(state, "c", self.value_field)
    }

    fn operation(&self, step: &ModelTransition) -> &str {
        self.names.get(step.operation()).map_or("", String::as_str)
    }
}

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

impl PlanRules for Counter<'_> {
    type StepKey = (u8, Vec<String>);

    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        self.native.clone()
    }

    fn direction(&self) -> Direction {
        match self.cost {
            Cost::MaximizeFinal | Cost::MaximizeLength => Direction::Maximize,
            Cost::Length | Cost::DoubleCostsFive | Cost::FreeDouble | Cost::Undefined => {
                Direction::Minimize
            }
        }
    }

    fn objective_kind(&self) -> ObjectiveKind {
        match self.cost {
            Cost::MaximizeFinal | Cost::Undefined => ObjectiveKind::General,
            Cost::Length | Cost::DoubleCostsFive | Cost::FreeDouble | Cost::MaximizeLength => {
                ObjectiveKind::StepSum
            }
        }
    }

    fn merges_prefixes(&self) -> bool {
        true
    }

    /// FSpec FR-804: `inc` is declared before `double`.
    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop> {
        if let Some(observe) = &mut self.on_native_payload {
            observe(step);
        }
        let order = match self.operation(step) {
            "inc" => 0,
            "double" => 1,
            _ => 2,
        };
        Ok((order, step.arguments().to_vec()))
    }

    fn policy_count(&self) -> usize {
        self.policies.len()
    }

    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        self.policy_advance(policy, &[0], &integer(0), state)
    }

    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        _elapsed: &Rational,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        let value = self.value(state);
        let seen = monitor.first().copied().unwrap_or(0);
        Ok(match self.policies[policy] {
            Policy::NotFour if value == 4 => MonitorStep::Reject,
            Policy::NotEight if value == 8 => MonitorStep::Reject,
            Policy::NotFour | Policy::NotEight => MonitorStep::Continue(vec![0]),
            Policy::SomeTime => MonitorStep::Continue(vec![u8::from(seen == 1 || value == 3)]),
            // The monitor counts positions up to the deadline; 255 is "met".
            Policy::SoonFour if seen == 255 || value >= 4 => MonitorStep::Continue(vec![255]),
            Policy::SoonFour if seen >= 2 => MonitorStep::Reject,
            Policy::SoonFour => MonitorStep::Continue(vec![seen + 1]),
        })
    }

    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        _plan: &PlanView<'_>,
        last: &ModelSimState,
    ) -> Result<bool, RuleStop> {
        let seen = monitor.first().copied().unwrap_or(0);
        Ok(match self.policies[policy] {
            Policy::NotFour | Policy::NotEight => true,
            Policy::SomeTime => seen == 1,
            // The terminal stutter repeats `last` up to the deadline.
            Policy::SoonFour => seen == 255 || self.value(last) >= 4,
        })
    }

    fn goal(&mut self, plan: &PlanView<'_>) -> Result<bool, RuleStop> {
        if let Some(bound) = self.work_units {
            if self.used >= bound {
                return Err(RuleStop::Accounting {
                    counter: "work_units",
                    value: bound,
                });
            }
            self.used += 1;
        }
        let holds = plan
            .states
            .last()
            .is_some_and(|state| self.value(state) == self.goal);
        // Cancel on the evaluation after the first plan was found.
        if self.found {
            if let Some(cancel) = &self.trip {
                cancel.cancel(CancelCause::Requested);
            }
        }
        self.found |= holds;
        Ok(holds)
    }

    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Rational>, RuleStop> {
        Ok(Some(match self.cost {
            Cost::DoubleCostsFive if self.operation(&plan.steps[index]) == "double" => integer(5),
            Cost::FreeDouble if self.operation(&plan.steps[index]) == "double" => integer(0),
            _ => integer(1),
        }))
    }

    fn objective(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        if self.cost == Cost::Undefined {
            return Ok(None);
        }
        Ok(plan.states.last().map(|state| integer(self.value(state))))
    }
}

/// Synthetic search fixtures use custom `PlanRules`, so this callback tests
/// only the analyzer's explicit test seam. Replay's checker tests cover the
/// actual certificate-verification rules.
struct TestOnlyCertificateChecker {
    fault: Option<PlanFault>,
}

impl PlanCertificateChecker<RuleStop, RetainedPlanSemanticIncomplete>
    for TestOnlyCertificateChecker
{
    fn check(
        &mut self,
        _ledger: fsl_eval::simulation::model::plan_ledger::PlanLedger,
        _transport: fsl_replay::plan_certificate_transport::PlanCertificateTransport,
        _budget: fsl_foundation::budget::Budget,
        _cancel: &Cancel,
        _plan_value: Option<&Rational>,
    ) -> Result<CertificateOutcome, PlanStopCause<RuleStop, RetainedPlanSemanticIncomplete>> {
        let rejected = match &self.fault {
            Some(PlanFault::DropSuccessor { entry, .. })
            | Some(PlanFault::ForgeEntryState { entry, .. })
            | Some(PlanFault::ParentCycle { entry })
            | Some(PlanFault::ForgeAccumulated { entry, .. }) => {
                Some((CertificateRule::Closure, *entry))
            }
            Some(PlanFault::ForgeInitialValue { value }) => Some((
                if *value < integer(0) {
                    CertificateRule::Initial
                } else {
                    CertificateRule::Descent
                },
                0,
            )),
            Some(PlanFault::ForgePolicyStates { .. }) => Some((CertificateRule::Initial, 0)),
            Some(PlanFault::ReportPlan(_)) | None => None,
        };
        Ok(
            rejected.map_or(CertificateOutcome::Accepted, |(rule, entry)| {
                CertificateOutcome::Rejected { rule, entry }
            }),
        )
    }
}

fn run(
    rules: &mut Counter<'_>,
    system: &ModelSystem<'_>,
    lengths: (u64, u64),
    limits: PlanSearchLimits,
    fault: Option<&PlanFault>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
{
    run_with(rules, system, lengths, limits, fault, &Cancel::new())
}

fn run_with(
    rules: &mut Counter<'_>,
    system: &ModelSystem<'_>,
    lengths: (u64, u64),
    limits: PlanSearchLimits,
    fault: Option<&PlanFault>,
    cancel: &Cancel,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
{
    let mut checker = TestOnlyCertificateChecker {
        fault: fault.cloned(),
    };
    search(
        system,
        rules,
        &NativePlanOperations,
        &mut checker,
        PlanSearchRequest {
            lengths: PlanLengths::new(lengths.0, lengths.1).expect("a length range"),
            limits,
            cancel,
            fault,
        },
    )
}

fn search_source<R: PlanRules>(
    world: &World,
    system: &ModelSystem<'_>,
    rules: &mut R,
    request: PlanSearchRequest<'_>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
{
    search_source_with(world, system, rules, vec![], UNLIMITED, request)
}

fn search_source_with<R: PlanRules>(
    world: &World,
    system: &ModelSystem<'_>,
    rules: &mut R,
    policies: Vec<&filament_checked::model::temporal::CheckedTemporalClauseNode>,
    scalar_limits: ScalarLimits,
    request: PlanSearchRequest<'_>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
{
    search_source_for_populations(
        world,
        system,
        rules,
        &[(world.extra.domain.population, &["c"])],
        policies,
        scalar_limits,
        request,
    )
}

fn search_source_for_populations<R: PlanRules>(
    world: &World,
    system: &ModelSystem<'_>,
    rules: &mut R,
    populations: &[(&str, &[&str])],
    policies: Vec<&filament_checked::model::temporal::CheckedTemporalClauseNode>,
    scalar_limits: ScalarLimits,
    request: PlanSearchRequest<'_>,
) -> Result<PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>, PlanSearchError<RuleStop>>
{
    let selection = fsl_replay::SourcePlanSelection::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &policies,
    );
    let mut checker = CheckedPackagePlanCertificateChecker::new(
        fsl_replay::checked_subject(
            &world
                .subject_populations(populations, scalar_limits)
                .simulation,
            Vec::new(),
        )
        .expect("the checked plan subject"),
        fsl_replay::PlanCertificateSelection::Source(selection),
        checker_stop_cause,
        fsl_replay::check_plan_certificate,
    );
    search(system, rules, &NativePlanOperations, &mut checker, request)
}

fn operations(
    rules: &Counter<'_>,
    result: &PlanResult<PlanStep, RuleStop, RetainedPlanSemanticIncomplete>,
) -> Vec<String> {
    result
        .plan
        .iter()
        .flat_map(|plan| plan.steps.iter())
        .map(|step| rules.operation(step).to_owned())
        .collect()
}

fn limited(limit: PlanLimit, value: u64) -> PlanSearchLimits {
    let mut limits = PlanSearchLimits::default();
    limits.set(limit, value.try_into().expect("a positive limit"));
    limits
}

/// FSpec FR-650-AC-1, FR-804-AC-1 and FR-755-AC-1: `length` gives `optimal`
/// `inc, double, double` at 3, the first of the two 3-step plans, with a
/// `potential` certificate the core accepts.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
#[trace("TC-2862", "FR-1012-AC-2")]
fn the_counter_plans_by_length_with_a_potential_certificate() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, 8);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(operations(&rules, &result), ["inc", "double", "double"]);
    assert_eq!(result.objective, Some(integer(3)));
    let certificate = result.certificate.expect("a certificate");
    assert_eq!(certificate.kind, CertificateKind::Potential);
    assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
    assert!(result.certified);
    let plan = result.plan.expect("a plan");
    assert_eq!(plan.states.len(), 4);
    let values: Vec<i64> = plan.states.iter().map(|state| rules.value(state)).collect();
    assert_eq!(values, [1, 2, 4, 8]);
    // FSpec FR-804-AC-4: the same request gives the same counts and plan.
    let again = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(again.explored, result.explored);
    assert_eq!(operations(&rules, &again), ["inc", "double", "double"]);
}

/// FSpec FR-650-AC-2 and FR-755-AC-1: the `double`-costs-five sum gives
/// `inc, inc, inc, double` at 8.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
fn the_counter_plans_by_step_cost() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, 8);
    rules.cost = Cost::DoubleCostsFive;
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(operations(&rules, &result), ["inc", "inc", "inc", "double"]);
    assert_eq!(result.objective, Some(integer(8)));
    let certificate = result.certificate.expect("a certificate");
    assert_eq!(certificate.kind, CertificateKind::Potential);
    assert!(result.certified);
}

/// FSpec FR-650-AC-3, FR-755-AC-2: goal 21 and `domain Int[0, 2]` are each
/// `infeasible` with an accepted closure certificate.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
fn unreachable_goals_are_infeasible_by_a_closure_certificate() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    for (goal, lengths) in [(21, (0, 5)), (8, (0, 2))] {
        let mut rules = Counter::new(&world, &system, goal);
        let result = run(
            &mut rules,
            &system,
            lengths,
            PlanSearchLimits::default(),
            None,
        )
        .unwrap();
        assert_eq!(result.status, PlanStatus::Infeasible);
        assert!(result.plan.is_none());
        let certificate = result.certificate.expect("a certificate");
        assert_eq!(certificate.kind, CertificateKind::Closure);
        assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
        assert!(result.certified);
    }
}

/// FSpec FR-650-AC-4, FR-803-AC-1/2/3/5 and FR-755-AC-3: a safety policy
/// prunes, a non-safety policy is decided on each completed plan, a bounded
/// one prunes at its deadline, and a policy every goal plan breaks is
/// `infeasible`.
#[test]
#[trace("TC-2105", "FR-755-AC-3")]
#[trace("TC-2862", "FR-1012-AC-1")]
fn plans_are_held_to_their_policies() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let plan = |policy: Policy| {
        let mut rules = Counter::new(&world, &system, 8);
        rules.policies = vec![policy];
        let result = run(
            &mut rules,
            &system,
            (0, 5),
            PlanSearchLimits::default(),
            None,
        )
        .unwrap();
        let values: Vec<i64> = result
            .plan
            .iter()
            .flat_map(|plan| plan.states.iter())
            .map(|state| rules.value(state))
            .collect();
        (
            result.status,
            operations(&rules, &result),
            values,
            result.certified,
        )
    };
    let (status, _, values, certified) = plan(Policy::NotFour);
    assert_eq!(status, PlanStatus::Optimal);
    assert!(certified);
    assert!(!values.contains(&4), "{values:?}");
    let (status, steps, values, _) = plan(Policy::SomeTime);
    assert_eq!(status, PlanStatus::Optimal);
    assert_eq!(steps, ["inc", "inc", "inc", "double"]);
    assert!(values.contains(&3));
    let (status, steps, _, _) = plan(Policy::SoonFour);
    assert_eq!(status, PlanStatus::Optimal);
    assert_eq!(steps, ["inc", "double", "double"]);
    let (status, _, _, certified) = plan(Policy::NotEight);
    assert_eq!(status, PlanStatus::Infeasible);
    assert!(certified);
}

/// Search bookkeeping and native replay retain the model operation's exact
/// key allowance instead of silently replacing it with the published default.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
fn search_and_replay_keep_the_original_identity_byte_allowance() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let world = counter_world();
    let wide = world_system(&world);
    assert_eq!(wide.identity_limits(), IdentityLimits::default());
    let initial = wide.try_initial().unwrap().remove(0);
    let exact = u64::try_from(
        wide.state_key(
            &initial,
            IdentityLimits {
                input_bytes: u64::MAX,
            },
        )
        .unwrap()
        .0
        .len(),
    )
    .unwrap();
    let mut rules = Counter::new(&world, &wide, 1);
    let plan = run(&mut rules, &wide, (0, 0), PlanSearchLimits::default(), None)
        .unwrap()
        .plan
        .expect("the initial state already reaches the goal");
    for bound in [0, exact - 1, exact, u64::MAX] {
        let identity = IdentityLimits { input_bytes: bound };
        let mut request = world.subject(&["c"], UNLIMITED).simulation;
        let native_joins = std::sync::Arc::new(std::sync::Mutex::new(
            fsl_package::NativeJoinBudget::new(u64::MAX, u64::MAX),
        ));
        request.input = request
            .input
            .with_reference_budget(std::sync::Arc::clone(&native_joins), identity);
        let system = ModelSystem::new(request).expect("the native model admits");
        assert_eq!(system.identity_limits(), identity);
        let (original_owner, _) = system.input().reference_budget().unwrap();
        assert!(std::sync::Arc::ptr_eq(original_owner, &native_joins));
        let mut rules = Counter::new(&world, &system, 1);
        let searched = run(
            &mut rules,
            &system,
            (0, 0),
            PlanSearchLimits::default(),
            None,
        );
        let replayed = fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &plan,
            PlanLengths::new(0, 0).unwrap(),
            ObjectiveKind::StepSum,
        );
        if bound >= exact {
            assert!(searched.unwrap().plan.is_some());
            assert_eq!(replayed.unwrap(), integer(0));
        } else {
            for stopped in [searched.map(|_| ()), replayed.map(|_| ())] {
                let Err(PlanSearchError::Encoding(EncodingRefusal::Limit(limit))) = stopped else {
                    panic!("the original encoder refusal is required: {stopped:?}");
                };
                assert_eq!(limit.configured_bound(), bound);
                assert!(limit.actual() > u128::from(bound));
                assert_eq!(limit.setting().name(), "identity.input_bytes");
            }
        }
    }
}

/// Actual probabilistic replay distinguishes the supplied state's encoder
/// refusal from a successfully encoded support that differs.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FSpec-FR-809-AC-1", "FR-1011-AC-2", "FR-1011-AC-1")]
fn probabilistic_replay_retains_the_recorded_support_identity_refusal() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_engine_plan::plan_search::{PlanOutcome, PlanScenario, ReportedPlan};
    use fsl_foundation::diagnostic::EncodingRefusal;
    use fsl_replay::plan_certificate::CheckedPlanReader;

    let world = |key| {
        World::with_profiles(
            Domain {
                package: "example/plan-probabilistic-try",
                object: "Device",
                population: "devices",
                document: filament_specification::published_file(
                    "proposals/planning-v1/fixtures/probabilistic-try/model.semantic-ir.json",
                )
                .expect("the published random model")
                .to_vec(),
            },
            "random M::Device::try(ok) ~ { true: 1, false: 1 };\n\
             post Try using p on M::Device::try { self.done = (pre(self.done) or ok) }\n\
             post Retry using p on M::Device::retry { self.done }\n\
             type Lengths = Int[0,0]; synthesis Reach using p grammar M::Device domain Lengths satisfies { true };\n",
            "filament.temporal.infinite-trace/v1",
            "profile p = \"filament.model.complete/v1\";",
            "model-steps",
            &[],
            &[(key, json!({"done":{"boolean":false},"broken":{"boolean":false}}))],
        )
    };
    let original = world("c");
    let alternate_key = "device-with-a-longer-original-object-identity";
    let alternate = world(alternate_key);
    let actual_system = world_system(&original);
    let alternate_system =
        ModelSystem::new(alternate.subject(&[alternate_key], UNLIMITED).simulation).unwrap();
    let initial = actual_system.try_initial().unwrap().remove(0);
    let wrong = alternate_system.try_initial().unwrap().remove(0);
    let wide = IdentityLimits {
        input_bytes: u64::MAX,
    };
    let bound = u64::try_from(actual_system.state_key(&initial, wide).unwrap().0.len()).unwrap();
    let wrong_key = actual_system.state_key(&wrong, wide).unwrap().0;
    assert!(u64::try_from(wrong_key.len()).unwrap() > bound);
    let system = actual_system.with_identity_limits(IdentityLimits { input_bytes: bound });
    let synthesis = &original.package.checker_record().syntheses()[0];
    let mut rules =
        CheckedPlanReader::new(&original.package, synthesis, &system, vec![], UNLIMITED).unwrap();
    assert!(rules.probabilistic());
    let plan = ReportedPlan {
        states: vec![initial.clone()],
        scenarios: vec![PlanScenario {
            outcomes: vec![PlanOutcome {
                state: initial,
                probability: integer(1),
                monitors: Vec::new(),
            }],
        }],
        steps: Vec::new(),
    };
    let mut replay = |plan: &ReportedPlan<PlanStep>| {
        fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            plan,
            PlanLengths::new(0, 0).unwrap(),
            ObjectiveKind::StepSum,
        )
    };
    assert_eq!(replay(&plan).unwrap(), integer(0));
    for replace_support in [false, true] {
        let mut altered = plan.clone();
        if replace_support {
            altered.scenarios[0].outcomes[0].state = wrong.clone();
        } else {
            altered.states[0] = wrong.clone();
        }
        let received = replay(&altered);
        let Err(PlanSearchError::Encoding(EncodingRefusal::Limit(limit))) = received else {
            panic!("the recorded state or support preserves the original refusal: {received:?}");
        };
        assert_eq!(limit.setting().name(), "identity.input_bytes");
        assert_eq!(limit.configured_bound(), bound);
        assert!(limit.actual() > u128::from(bound));
    }

    // The zero-step stochastic plan's one outcome has four length prefixes
    // plus its state bytes and the exact "1/1" weight.
    let support_bound = bound + 35;
    let run = |key_bound, evaluation_bound: Option<u64>| {
        use filament_exact::{Charge, ChargePoint, LimitKind};
        let system = world_system(&original);
        let mut rules = CheckedPlanReader::new(
            &original.package, synthesis, &system, vec![], UNLIMITED,
        ).unwrap();
        if let Some(bound) = evaluation_bound {
            system.share_evaluation_meter(ScalarLimits { work_units: bound, ..UNLIMITED });
            system.evaluation_meter().charge(
                Charge::new(ChargePoint::GraphEdge).work(Integer::one()),
            ).unwrap();
        }
        assert!(rules.probabilistic());
        let result = search(
            &system,
            &mut rules,
            &NativePlanOperations,
            &mut TestOnlyCertificateChecker { fault: None },
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 0).unwrap(),
                limits: limited(PlanLimit::MaxStateKeyBytes, key_bound),
                cancel: &Cancel::new(),
                fault: None,
            },
        ).expect("a denied key remains a typed search result");
        let work = system.evaluation_meter().consumed(LimitKind::WorkUnits);
        (result, work)
    };
    assert_eq!(run(support_bound, None).0.status, PlanStatus::Optimal);
    let (too_small, _) = run(support_bound - 1, None);
    assert_eq!(too_small.status, PlanStatus::Incomplete);
    assert!(matches!(too_small.cause, Some(PlanStopCause::LimitReached {
        ref setting, value, ..
    }) if setting == "plan_search.max_state_key_bytes" && value == support_bound - 1));
    assert!(too_small.plan.is_none() && too_small.certificate.is_none());

    let (unpaid, used) = run(support_bound, Some(1));
    assert_eq!(unpaid.status, PlanStatus::Incomplete);
    assert_eq!((unpaid.explored.states, unpaid.explored.work, used), (1, 0, 1));
    assert!(matches!(&unpaid.cause,
        Some(PlanStopCause::MeterIncomplete(stop)) if stop.limit_kind == filament_exact::LimitKind::WorkUnits
            && stop.limit == 1 && stop.consumed == 1
    ) || matches!(&unpaid.cause, Some(PlanStopCause::LimitReached { setting, value: 1, .. })
        if setting == "accounting.work_units"));
    assert!(unpaid.plan.is_none() && unpaid.certificate.is_none());
}

/// FSpec FR-801-AC-8 and FR-1012-AC-6: the canonical exploration pins the
/// counts of a stopped search, with no plan.
#[test]
#[trace("TC-2862", "FR-1012-AC-6")]
#[trace("TC-2861", "FR-1011-AC-1")]
fn the_canonical_exploration_pins_stopped_counts() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    for (limit, value, states, work) in [
        (PlanLimit::MaxStates, 2, 2, 6),
        (PlanLimit::MaxWork, 1, 1, 1),
    ] {
        let mut rules = Counter::new(&world, &system, 8);
        let result = run(&mut rules, &system, (0, 5), limited(limit, value), None).unwrap();
        assert_eq!(result.status, PlanStatus::Incomplete);
        assert_eq!(
            (result.explored.states, result.explored.work),
            (states, work)
        );
        assert!(result.plan.is_none());
        assert!(matches!(
            &result.cause,
            Some(PlanStopCause::LimitReached {
                limit: actual_limit,
                value: actual_value,
                setting: actual_setting,
            }) if *actual_limit == limit.member()
                && *actual_value == value
                && actual_setting == limit.setting()
        ));
    }
}

/// FSpec FR-801-AC-2 and FR-1011-AC-2: a denied evaluation-meter charge
/// names its `accounting` setting, not a `plan_search` one.
#[test]
#[trace("TC-2861", "FR-1011-AC-2")]
fn an_exhausted_evaluation_meter_names_its_accounting_setting() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, 8);
    rules.work_units = Some(1);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    let Some(PlanStopCause::LimitReached { setting, .. }) = result.cause else {
        panic!("a limit stop: {:?}", result.cause);
    };
    assert_eq!(setting, "accounting.work_units");
}

/// FSpec FR-650-AC-5/AC-7 and FR-755-AC-2: the certificate tamper seam makes
/// the core reject `closure` at entry 0; a rejected potential demotes the
/// plan to `feasible`, and a rejected closure for `infeasible` leaves the
/// run `incomplete` with no plan.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
fn a_tampered_certificate_is_rejected_by_the_core() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let rejected = CertificateOutcome::Rejected {
        rule: CertificateRule::Closure,
        entry: 0,
    };
    let mut rules = Counter::new(&world, &system, 8);
    let fault = PlanFault::DropSuccessor {
        entry: 0,
        successor: 1,
    };
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Feasible);
    assert_eq!(operations(&rules, &result), ["inc", "double", "double"]);
    assert_eq!(result.certificate.expect("a certificate").outcome, rejected);
    assert!(!result.certified);

    let mut rules = Counter::new(&world, &system, 21);
    let fault = PlanFault::DropSuccessor {
        entry: 0,
        successor: 0,
    };
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(result.plan.is_none());
    assert!(matches!(
        result.cause,
        Some(PlanStopCause::CertificateRejected {
            rule: CertificateRule::Closure,
            entry: 0,
        })
    ));
}

/// FSpec FR-650-AC-6 and FR-755-AC-4: a substituted plan whose fifth
/// `double` is disabled is a method failure naming step 4.
#[test]
#[trace("TC-2105", "FR-755-AC-4")]
fn a_substituted_plan_that_fails_replay_is_a_method_failure() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, 8);
    let fault = PlanFault::ReportPlan(vec!["double".to_owned(); 5]);
    let error = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .expect_err("replay fails");
    assert!(matches!(
        error,
        PlanSearchError::ReplayFailed {
            step: 4,
            operation,
        } if operation == "double"
    ));
}

/// FSpec FR-800-AC-3 and FR-802-AC-6: a goal true at the initial state is
/// the empty plan; `maximize Reach.final.value` is general and settles with
/// a `closure` certificate.
#[test]
#[trace("TC-2862", "FR-1012-AC-2")]
fn the_empty_plan_and_a_general_objective() {
    let world = counter_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, 1);
    let result = run(
        &mut rules,
        &system,
        (0, 3),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result
        .plan
        .as_ref()
        .is_some_and(|plan| plan.steps.is_empty()));
    assert_eq!(result.objective, Some(integer(0)));

    let mut rules = Counter::new(&world, &system, 8);
    rules.cost = Cost::MaximizeFinal;
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(result.objective, Some(integer(8)));
    let certificate = result.certificate.expect("a certificate");
    assert_eq!(certificate.kind, CertificateKind::Closure);
    assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
}

fn world_system(world: &World) -> ModelSystem<'_> {
    ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits")
}

/// FSpec FR-650 "admissible": an invariant that excludes the otherwise-best
/// plan changes the answer, and an invariant is evaluated at the states at
/// the maximum plan length too.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
fn a_violated_invariant_makes_a_state_inadmissible() {
    let world = counter_world_with(
        1,
        "invariant NotFour using v on M::Counter at current { self.value != 4 }\n",
    );
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    // `inc, double, double` and `inc, inc, inc, double` pass through 4.
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(
        operations(&rules, &result),
        ["inc", "inc", "double", "inc", "inc"]
    );
    assert_eq!(result.objective, Some(integer(5)));
    assert!(result.certified);

    // The same invariant at the maximum length: no plan of at most 3 steps.
    let world = counter_world_with(
        1,
        "invariant NotEight using v on M::Counter at current { self.value != 8 }\n",
    );
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    let result = run(
        &mut rules,
        &system,
        (0, 3),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Infeasible);
    assert!(result.certified);
}

/// FSpec FR-650: replay rejects a plan through a state that breaks an
/// invariant, which the substitution seam can build.
#[test]
#[trace("TC-2105", "FR-755-AC-4")]
fn replay_rejects_a_plan_through_a_violated_invariant() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    // Without the invariant the plan is a good plan; with it, it is not.
    let plain = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(plain.status, PlanStatus::Optimal);
    let world = counter_world_with(
        1,
        "invariant NotFour using v on M::Counter at current { self.value != 4 }\n",
    );
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    let fault = PlanFault::ReportPlan(vec![
        "inc".to_owned(),
        "double".to_owned(),
        "double".to_owned(),
    ]);
    let error = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .expect_err("replay rejects");
    assert!(
        matches!(error, PlanSearchError::ReplayRejected(_)),
        "{error:?}"
    );
}

/// A stopped search can report a plan only when its independent replay
/// fits the remaining evaluation allowance and cancellation permits it.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-3")]
fn exhausted_or_cancelled_search_cannot_report_an_unreplayed_plan() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 2);
    rules.work_units = Some(2);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(rules.found);
    assert!(result.plan.is_none() && !result.certified);
    assert!(matches!(
        result.cause,
        Some(PlanStopCause::LimitReached { .. })
    ));

    let cancel = Cancel::new();
    let mut rules = Counter::new(&world, &system, 2);
    rules.trip = Some(cancel.clone());
    let result = run_with(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
        &cancel,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(rules.found);
    assert!(result.plan.is_none() && !result.certified);
    assert!(matches!(
        result.cause,
        Some(PlanStopCause::Cancelled(CancelCause::Requested))
    ));
}

/// FSpec FR-802: when every goal plan has an undefined objective, the space
/// holds no admissible plan and the closure certificate is accepted.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
fn an_undefined_objective_everywhere_is_infeasible() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    rules.cost = Cost::Undefined;
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Infeasible);
    assert!(result.certified);
    assert!(result.explored.undefined_objectives > 0);
}

/// FSpec FR-650's potential `goal` rule is `pi <= 0` at goal nodes only in
/// one direction: a zero-cost step into the goal from a non-goal node is
/// still `optimal`.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
fn a_zero_cost_step_into_the_goal_is_still_optimal() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    rules.cost = Cost::FreeDouble;
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(operations(&rules, &result), ["double", "double", "double"]);
    assert_eq!(result.objective, Some(integer(0)));
    let certificate = result.certificate.expect("a certificate");
    assert_eq!(certificate.kind, CertificateKind::Potential);
    assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
}

/// FSpec FR-650: a per-step sum settled by a closure certificate has its
/// improvement rule checked against the checker's own cost sum.
#[test]
#[trace("TC-2105", "FR-755-AC-1")]
fn a_maximized_step_sum_settles_by_closure() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    rules.cost = Cost::MaximizeLength;
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(result.objective, Some(integer(5)));
    let certificate = result.certificate.expect("a certificate");
    assert_eq!(certificate.kind, CertificateKind::Closure);
    assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
}

/// FSpec FR-650: a forged entry state, and a parent record that points at
/// the entry itself, are each rejected at that entry (and terminate).
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
fn a_forged_state_and_a_parent_cycle_are_rejected() {
    let world = counter_world();
    let system = world_system(&world);
    for fault in [
        PlanFault::ForgeEntryState {
            entry: 1,
            source: 0,
        },
        PlanFault::ParentCycle { entry: 1 },
    ] {
        let mut rules = Counter::new(&world, &system, 8);
        let result = run(
            &mut rules,
            &system,
            (0, 5),
            PlanSearchLimits::default(),
            Some(&fault),
        )
        .unwrap();
        assert_eq!(result.status, PlanStatus::Feasible, "{fault:?}");
        assert_eq!(
            result.certificate.expect("a certificate").outcome,
            CertificateOutcome::Rejected {
                rule: CertificateRule::Closure,
                entry: 1,
            },
            "{fault:?}"
        );
    }
}

/// FSpec FR-650: replay recomputes the objective, so a substituted plan
/// that is admissible but worse than the certified value is rejected.
#[test]
#[trace("TC-2105", "FR-755-AC-4")]
fn a_substituted_worse_plan_is_rejected() {
    let world = counter_world();
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    let fault = PlanFault::ReportPlan(["inc", "inc", "inc", "double"].map(str::to_owned).to_vec());
    let error = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .expect_err("replay rejects");
    assert!(
        matches!(error, PlanSearchError::ReplayRejected(_)),
        "{error:?}"
    );
}

/// FSpec FR-801 "Charge order" step 4: a disabled step is charged one
/// `max_work` and yields no successor. From `value = 11`, `double` is
/// disabled; the run charges the initial admission and goal, `inc` applied,
/// its node admitted and its goal and objective, then the disabled `double`.
#[test]
#[trace("FSpec-TC-1951", "FSpec-FR-801-AC-8")]
fn a_disabled_step_is_charged() {
    let world = counter_world_with(11, "");
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 12);
    let result = run(
        &mut rules,
        &system,
        (0, 1),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert_eq!(
        (result.explored.states, result.explored.work),
        (2, 5),
        "{:?}",
        result.explored
    );
    // The fifth unit is the disabled `double`: one fewer stops there.
    let mut rules = Counter::new(&world, &system, 12);
    let result = run(
        &mut rules,
        &system,
        (0, 1),
        limited(PlanLimit::MaxWork, 4),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert_eq!(
        (result.explored.states, result.explored.work),
        (2, 4),
        "{:?}",
        result.explored
    );
    assert_eq!(operations(&rules, &result), ["inc"]);
}

#[test]
#[trace(
    "FR-1011-AC-1",
    "FR-1011-AC-2",
    "FSpec-FR-801-AC-2",
    "FSpec-FR-801-AC-8"
)]
fn plan_search_keeps_ties_and_independent_work_and_key_limits() {
    use filament_exact::{Charge, ChargePoint, LimitKind, Meter};
    use fsl_eval::simulation::model::plan_ledger::PlanLedger;

    let run = |world: &World, goal, lengths, limits, evaluation_bound: Option<u64>| {
        let mut meter = Meter::new(ScalarLimits {
            work_units: evaluation_bound.unwrap_or(u64::MAX),
            ..UNLIMITED
        });
        if evaluation_bound.is_some() {
            meter
                .charge(Charge::new(ChargePoint::GraphEdge).work(Integer::one()))
                .expect("one setup unit fits");
        }
        let system = world_system(world).with_plan_ledger(PlanLedger::from_original_meter(meter));
        let mut rules = Counter::new(world, &system, goal);
        rules.native = Some(native_order(&system, &["inc", "double"]).into());
        let result = search(
            &system,
            &mut rules,
            &NativePlanOperations,
            &mut TestOnlyCertificateChecker { fault: None },
            PlanSearchRequest {
                lengths,
                limits,
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .expect("a typed limit must remain a search result");
        let steps = operations(&rules, &result);
        let work = system.plan_ledger().meter().consumed(LimitKind::WorkUnits);
        (result, steps, work)
    };
    let world = counter_world();
    let lengths = PlanLengths::new(0, 2).unwrap();
    let (complete, steps, _) = run(&world, 4, lengths, PlanSearchLimits::default(), None);
    assert_eq!(complete.status, PlanStatus::Optimal);
    assert_eq!(complete.objective, Some(integer(2)));
    // From 1, both inc and double reach 2 at the first step and cost one.
    // The earlier inc prefix survives and reaches 4 by doubling.
    assert_eq!(steps, ["inc", "double"]);

    let (duplicate, _, _) = run(
        &world,
        4,
        lengths,
        limited(PlanLimit::MaxWork, 4),
        None,
    );
    assert_eq!(duplicate.status, PlanStatus::Incomplete);
    assert_eq!((duplicate.explored.states, duplicate.explored.work), (2, 4));
    assert!(matches!(
        duplicate.cause,
        Some(PlanStopCause::LimitReached { ref setting, value: 4, .. })
            if setting == "plan_search.max_work"
    ));
    assert!(duplicate.plan.is_none() && duplicate.certificate.is_none());

    let (small_key, _, _) = run(
        &world,
        4,
        lengths,
        limited(PlanLimit::MaxStateKeyBytes, 1),
        None,
    );
    assert_eq!(small_key.status, PlanStatus::Incomplete);
    assert_eq!((small_key.explored.states, small_key.explored.work), (0, 0));
    assert!(matches!(
        small_key.cause,
        Some(PlanStopCause::LimitReached { ref setting, value: 1, .. })
            if setting == "plan_search.max_state_key_bytes"
    ));
    assert!(small_key.certificate.is_none());

    let (evaluation, _, consumed) = run(&world, 4, lengths, PlanSearchLimits::default(), Some(1));
    assert_eq!(evaluation.status, PlanStatus::Incomplete);
    assert_eq!((evaluation.explored.states, evaluation.explored.work), (0, 0));
    assert_eq!(consumed, 1);
    match &evaluation.cause {
        Some(PlanStopCause::LimitReached { setting, value, .. }) => {
            assert_eq!(setting, "accounting.work_units");
            assert_eq!(*value, 1);
        }
        Some(PlanStopCause::MeterIncomplete(stop)) => {
            assert_eq!(stop.limit_kind, LimitKind::WorkUnits);
            assert_eq!(stop.limit, 1);
            assert_eq!(stop.consumed, 1);
        }
        other => panic!("expected exhaustion of the original work allowance: {other:?}"),
    }
    assert!(evaluation.certificate.is_none());

    let cut = counter_world_with(11, "");
    let (cut, steps, _) = run(
        &cut,
        12,
        PlanLengths::new(0, 1).unwrap(),
        limited(PlanLimit::MaxWork, 4),
        None,
    );
    assert_eq!(cut.status, PlanStatus::Incomplete);
    assert_eq!((cut.explored.states, cut.explored.work), (2, 4));
    assert_eq!(steps, ["inc"]);
    assert_eq!(cut.objective, Some(integer(1)));
    assert!(matches!(
        cut.cause,
        Some(PlanStopCause::LimitReached { ref setting, value: 4, .. })
            if setting == "plan_search.max_work"
    ));
    assert!(cut.certificate.is_none());
    assert!(!cut.certified);
}

#[test]
#[trace("FR-1011-AC-1", "FSpec-FR-801-AC-2", "FSpec-FR-803-AC-3")]
fn native_plan_counts_rejected_and_duplicate_policy_updates() {
    use filament_exact::{LimitKind, Meter};
    use fsl_eval::simulation::model::plan_ledger::PlanLedger;
    use fsl_replay::plan_certificate::CheckedPlanReader;

    let world = World::new(
        plan_counter_domain(),
        &format!(
            "{CONTRACTS}\ntype Lengths = Int[0,2];\n\
          synthesis Reach using t grammar M::Counter domain Lengths satisfies \
          {{ forall(c in Reach.final.counters: c.value = 4) }};"
        ),
        model_world::INFINITE,
        &[model_world::Clause {
            activation: "on origin",
            formula: "always holds(c.value != 3)",
        }],
        &[("c", json!({"value":{"integer":"1"}}))],
    );
    let run = |limits| {
        let cancel = Cancel::new();
        let system = world_system(&world)
            .with_plan_ledger(PlanLedger::from_original_meter(Meter::new(UNLIMITED)));
        system.cancel_plan_with(&cancel);
        let policy = &world.package.checked().temporal_clauses()[0];
        let synthesis = &world.package.checker_record().syntheses()[0];
        let mut rules = CheckedPlanReader::with_shared_meter(
            &world.package,
            synthesis,
            &system,
            vec![policy],
            UNLIMITED,
        )
        .unwrap();
        let result = search_source_with(
            &world,
            &system,
            &mut rules,
            vec![policy],
            UNLIMITED,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 2).unwrap(),
                limits,
                cancel: &cancel,
                fault: None,
            },
        )
        .unwrap();
        let plan = result.plan.as_ref().map(|plan| {
            assert!(plan.scenarios.iter().all(|scenario| scenario.outcomes.iter().all(|outcome|
                outcome.monitors.len() == 1 && !outcome.monitors[0].is_empty()
            )));
            plan.steps.iter().map(|step| rules.operation_name(step).unwrap().to_owned())
                .collect::<Vec<_>>()
        });
        let work = system.plan_ledger().meter().consumed(LimitKind::WorkUnits);
        (result, plan, work)
    };

    let (complete, plan, work) = run(PlanSearchLimits::default());
    assert_eq!(complete.status, PlanStatus::Optimal);
    assert_eq!((complete.explored.states, complete.explored.work), (3, 14));
    assert_eq!(plan.unwrap(), ["inc", "double"]);
    assert_eq!(complete.certificate.unwrap().outcome, CertificateOutcome::Accepted);
    assert!(work > 0);

    // Both first steps reach the same active monitor at value 2. The next
    // applied inc reads the monitor and rejects value 3 without a new state.
    for bound in [7, 10] {
        let (stopped, plan, _) = run(limited(PlanLimit::MaxWork, bound));
        assert_eq!(stopped.status, PlanStatus::Incomplete);
        assert_eq!((stopped.explored.states, stopped.explored.work), (2, bound));
        assert!(matches!(
            stopped.cause,
            Some(PlanStopCause::LimitReached { limit: "max_work", value, ref setting })
                if value == bound && setting == "plan_search.max_work"
        ));
        assert!(plan.is_none() && stopped.certificate.is_none());
    }
}

/// A meter on which the cube invariant below is undetermined from
/// `value = 4` up: its product needs more than 5 integer bits there, while
/// the counter's own operations (results of at most 20) stay within 5.
const SMALL_INTEGERS: ScalarLimits = ScalarLimits {
    integer_bits: 5,
    ..UNLIMITED
};

/// The cube invariant that the `SMALL_INTEGERS` meter cannot decide from
/// `value = 4` up (an evaluation stopped by the meter: FR-120 "Invariants").
const CUBE: &str = "invariant Cube using v on M::Counter at current { self.value * self.value * self.value >= 0 }\n";

fn undecided_system(world: &World) -> ModelSystem<'_> {
    ModelSystem::new(world.subject(&["c"], SMALL_INTEGERS).simulation).expect("admits")
}

/// An undetermined invariant is not a violation: when the only goal path
/// crosses such a state the result is `incomplete` naming the invariant,
/// never `infeasible`.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
#[trace("TC-2862", "FR-1012-AC-7")]
fn an_undetermined_invariant_on_the_only_path_is_incomplete() {
    let world = counter_world_with(1, CUBE);
    let system = undecided_system(&world);
    let mut rules = Counter::new(&world, &system, 8);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(!result.certified);
    assert!(result.plan.is_none());
    assert!(matches!(
        &result.cause,
        Some(PlanStopCause::InvariantUndetermined { invariant, .. }) if invariant == "Cube"
    ));
}

/// A found plan plus an undecided prune elsewhere is `incomplete` carrying
/// the plan, never `optimal`; a replay of a plan through the undecided state
/// is not admissible evidence.
#[test]
#[trace("TC-2105", "FR-755-AC-2")]
#[trace("TC-2862", "FR-1012-AC-7")]
fn an_undecided_prune_caps_a_found_plan_at_incomplete() {
    let world = counter_world_with(1, CUBE);
    let system = undecided_system(&world);
    let mut rules = Counter::new(&world, &system, 2);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(!result.certified);
    assert!(result.certificate.is_none());
    assert_eq!(operations(&rules, &result), ["inc"]);
    assert_eq!(result.objective, Some(integer(1)));
    assert!(matches!(
        &result.cause,
        Some(PlanStopCause::InvariantUndetermined { invariant, .. }) if invariant == "Cube"
    ));

    // `inc, double` crosses the undecided state 4.
    let fault = PlanFault::ReportPlan(["inc", "double"].map(str::to_owned).to_vec());
    let mut rules = Counter::new(&world, &system, 2);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(result.plan.is_none());
}

/// A source plan with one non-safety policy whose truth needs continuation.
fn source_policy_world(start: &[(&str, serde_json::Value)]) -> World {
    World::new(
        model_world::counter(),
        "type Lengths = Int[0, 0];\n\
         synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };\n",
        model_world::INFINITE,
        &[model_world::Clause {
            activation: "on origin",
            formula: "eventually holds(c.value = 3)",
        }],
        start,
    )
}

#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-15")]
fn source_plan_policy_selection_stops_before_copying_request() {
    use std::convert::Infallible;
    use std::mem::size_of;

    use filament_checked::model::temporal::CheckedTemporalClauseNode;
    use filament_exact::{CancelCause, ChargePoint, Integer, LimitKind};
    use fsl_analyze::plan_adapter::{
        execute_plan_with, PlanAdapterError, PlanExecutionError, PlanExecutionInput, PlanRenderFailure,
    };
    use fsl_eval::automaton::PolicyStateError;

    let world = source_policy_world(&[("c", json!({"value": {"integer": "0"}}))]);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let name = world.package.checked().temporal_clauses()[0].clause().name();
    let policies = vec![name.to_owned(); 32];
    let run = |scalar, cancel: &Cancel| {
        let failure = execute_plan_with(
            PlanExecutionInput::new(
                &world.package,
                synthesis,
                world.subject(&["c"], UNLIMITED).simulation,
                &policies,
                PlanLengths::new(0, 0).unwrap(),
                scalar,
                PlanSearchLimits::default(),
                cancel,
                None,
            ),
            |_, _, _| -> Result<(), Infallible> { panic!("policy selection stopped before rendering") },
        ).expect_err("the original policy-selection stop must reach the command");
        let PlanRenderFailure::Analysis(failure) = failure else {
            panic!("unexpected render failure: {failure:?}");
        };
        let PlanExecutionError::Search(PlanAdapterError::Search(PlanSearchError::RuleStopped(stop))) = *failure else {
            panic!("unexpected policy-selection refusal: {failure:?}");
        };
        *stop
    };
    for (scalar, counter, amount) in [
        (ScalarLimits { work_units: 0, ..UNLIMITED }, LimitKind::WorkUnits, 1),
        (ScalarLimits { result_units: 0, ..UNLIMITED }, LimitKind::ResultUnits,
            policies.len().saturating_mul(size_of::<&CheckedTemporalClauseNode>())),
    ] {
        let cause = run(scalar, &Cancel::new());
        assert!(matches!(cause, RuleStop::NativePolicy(PolicyStateError::Accounting(ref original))
            if original.limit_kind == counter && original.limit == 0 && original.consumed == 0
                && original.charge_point == ChargePoint::ModelCandidate
                && original.next_charge == Integer::from(amount)), "{cause:?}");
    }
    let deadline = Cancel::new();
    deadline.cancel(CancelCause::Deadline);
    assert!(matches!(run(UNLIMITED, &deadline),
        RuleStop::NativePolicy(PolicyStateError::Cancelled(CancelCause::Deadline))));
}

/// Policy prefixes, separate policies and terminal reads all use the
/// request meter; a successful exact-bound first read leaves no second budget.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-2")]
fn source_policy_reads_share_the_request_work_counter() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::plan_certificate::CheckedPlanReader;

    let world = source_policy_world(&[("c", json!({"value": {"integer": "0"}}))]);
    let system = world_system(&world);
    let state = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("one initial state");
    let node = &world.package.checked().temporal_clauses()[0];
    let synthesis = &world.package.checker_record().syntheses()[0];
    let mut calibration = CheckedPlanReader::new(
        &world.package,
        synthesis,
        &system,
        vec![node, node],
        UNLIMITED,
    )
    .expect("the source plan and policies are checked");
    assert!(matches!(
        calibration.policy_start(0, &state),
        Ok(MonitorStep::Continue(_))
    ));
    let one_read = system.evaluation_meter().consumed(LimitKind::WorkUnits);
    assert!(one_read > 0, "the canonical policy read must charge work");
    let limits = ScalarLimits {
        work_units: one_read,
        ..UNLIMITED
    };
    let synthesis = &world.package.checker_record().syntheses()[0];
    for next in ["other-policy", "advance", "terminal"] {
        let mut rules =
            CheckedPlanReader::new(&world.package, synthesis, &system, vec![node, node], limits)
                .expect("the source plan and policies are checked");
        let MonitorStep::Continue(monitor) = rules
            .policy_start(0, &state)
            .expect("the exact-bound first policy read completes")
        else {
            panic!("an unsettled prefix is retained");
        };
        let stopped = match next {
            "other-policy" => rules.policy_start(1, &state).map(|_| ()),
            "advance" => rules
                .policy_advance(0, &monitor, &integer(0), &state)
                .map(|_| ()),
            "terminal" => rules
                .policy_accepts(
                    0,
                    &monitor,
                    &PlanView {
                        states: std::slice::from_ref(&state),
                        steps: &[],
                        scenarios: &[],
                        probability: None,
                    },
                    &state,
                )
                .map(|_| ()),
            _ => unreachable!("the listed read modes are exhaustive"),
        };
        assert!(
            matches!(&stopped,
                Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
                    if original.limit_kind == LimitKind::WorkUnits && original.limit == one_read
            ),
            "the next policy read uses the exhausted request budget: {stopped:?}"
        );
    }
}

/// A policy quantified over two objects shares one budget across instances.
#[test]
#[trace("FR-1011-AC-2", "FSpec-FR-801-AC-2")]
fn source_policy_instances_share_the_request_work_counter() {
    use filament_exact::{LimitKind, Meter};
    use fsl_eval::simulation::model::{read_clause, ClauseReading};
    use fsl_eval::simulation::TransitionSystem;

    let both = source_policy_world(&[
        ("c", json!({"value": {"integer": "0"}})),
        ("d", json!({"value": {"integer": "0"}})),
    ]);
    let system = ModelSystem::new(both.subject(&["c", "d"], UNLIMITED).simulation)
        .expect("both objects are in the universe");
    let state = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("one initial state");
    let node = &both.package.checked().temporal_clauses()[0];
    let mut calibration = Meter::new(UNLIMITED);
    assert_eq!(
        read_clause(
            &system,
            node,
            std::slice::from_ref(&state),
            false,
            &mut calibration,
        )
        .expect("both instances read with an unlimited budget"),
        ClauseReading::Undecided
    );
    let total_work = calibration.consumed(LimitKind::WorkUnits);
    assert!(
        total_work > 1,
        "two nontrivial policy instances charge work"
    );
    let budget = total_work - 1;
    let mut meter = Meter::new(ScalarLimits {
        work_units: budget,
        ..UNLIMITED
    });
    assert_eq!(
        read_clause(
            &system,
            &both.package.checked().temporal_clauses()[0],
            std::slice::from_ref(&state),
            false,
            &mut meter,
        )
        .expect("accounting is a typed policy reading"),
        ClauseReading::Incomplete {
            counter: "work_units",
            value: budget
        }
    );
}

/// Closing an unmet eventual policy rejects the candidate; the low-level
/// clause reader retains logical empty-quantifier semantics. Plan search
/// rejects an empty requested policy before reaching this reader.
#[test]
#[trace("FSpec-FR-803")]
fn source_policy_acceptance_requires_closed_truth_and_raw_clause_reading() {
    use filament_exact::Meter;
    use fsl_eval::simulation::model::{read_clause, ClauseReading};
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::plan_certificate::CheckedPlanReader;

    for empty in [false, true] {
        let objects = if empty {
            Vec::new()
        } else {
            vec![("c", json!({"value": {"integer": "0"}}))]
        };
        let world = source_policy_world(&objects);
        let keys = if empty { vec![] } else { vec!["c"] };
        let system = ModelSystem::new(world.subject(&keys, UNLIMITED).simulation)
            .expect("the declared population is complete");
        let state = system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .next()
            .expect("one initial state");
        let node = &world.package.checked().temporal_clauses()[0];
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![node],
            UNLIMITED,
        )
        .expect("the source plan is checked");
        let MonitorStep::Continue(monitor) = rules
            .policy_start(0, &state)
            .expect("the initial policy prefix reads")
        else {
            panic!("the initial prefix cannot refute eventual truth");
        };
        assert_eq!(
            rules
                .policy_accepts(
                    0,
                    &monitor,
                    &PlanView {
                        states: std::slice::from_ref(&state),
                        steps: &[],
                        scenarios: &[],
                        probability: None
                    },
                    &state
                )
                .expect("the closed policy reads"),
            empty
        );
        assert_eq!(
            read_clause(
                &system,
                node,
                std::slice::from_ref(&state),
                true,
                &mut Meter::new(UNLIMITED),
            )
            .expect("the closed policy is readable"),
            if empty {
                ClauseReading::Holds
            } else {
                ClauseReading::Violated
            }
        );
    }
}

/// A genuine authored native model, retaining its declared operation order.
fn native_plan_world(model: &str, contracts: &str, start: &[(&str, serde_json::Value)]) -> World {
    native_plan_world_with_clauses(model, contracts, &[], start)
}

/// The authentic timed guard permits a delay beyond its canonical minimum.
#[test]
#[trace("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
fn timed_replay_checks_a_recorded_delay_against_the_native_guard() {
    use fsl_replay::plan_certificate::CheckedPlanReader;

    let world = World::with_profiles(
        Domain {
            package: "example/plan-timed-go",
            object: "Machine",
            population: "machines",
            document: filament_specification::published_file(
                "proposals/planning-v1/fixtures/timed-go/model.semantic-ir.json",
            )
            .expect("FSpec publishes the native timed model")
            .to_vec(),
        },
        "dimension Time; unit s : Time = rational(1,1); time M dense unit s;\n\
         pre CanGo using p on M::Machine::go { self.x >= 2 s and not self.done }\n\
         post Go using p on M::Machine::go { self.done }\n\
         type Lengths = Int[1,1];\n\
         synthesis Reach using planProfile grammar M::Machine domain Lengths satisfies { Reach.final.done };\n",
        "filament.temporal.timed/v1",
        "profile p = \"filament.model.complete/v1\";\nprofile planProfile = \"filament.temporal.complete/v1\";",
        "model-time",
        &[],
        &[("c", json!({"done":{"boolean":false}}))],
    );
    let system = world_system(&world);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let mut rules =
        CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED).unwrap();
    let lengths = PlanLengths::new(1, 1).unwrap();
    let result = search_source_with(
        &world,
        &system,
        &mut rules,
        vec![],
        UNLIMITED,
        PlanSearchRequest {
            lengths,
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    let mut plan = result.plan.expect("one invocation reaches the goal");
    assert_eq!(plan.steps[0].delay(), &integer(2));
    let kind = rules.objective_kind();

    plan.steps[0] = plan.steps[0].clone().with_delay(integer(3));
    assert_eq!(
        fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &plan,
            lengths,
            kind,
        )
        .unwrap(),
        integer(1),
    );
    plan.steps[0] = plan.steps[0].clone().with_delay(integer(1));
    assert!(matches!(
        fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &plan,
            lengths,
            kind,
        ),
        Err(PlanSearchError::ReplayFailed { step: 0, .. })
    ));
}




fn native_plan_world_with_clauses(
    model: &str,
    contracts: &str,
    clauses: &[model_world::Clause<'_>],
    start: &[(&str, serde_json::Value)],
) -> World {
    native_plan_world_with_profile(model, contracts, model_world::INFINITE, clauses, start)
}

fn native_plan_world_with_profile(
    model: &str,
    contracts: &str,
    profile: &str,
    clauses: &[model_world::Clause<'_>],
    start: &[(&str, serde_json::Value)],
) -> World {
    native_plan_world_with_clock(model, contracts, (profile, "model-steps"), clauses, start)
}

fn native_plan_world_with_clock(
    model: &str,
    contracts: &str,
    profile_and_clock: (&str, &str),
    clauses: &[model_world::Clause<'_>],
    start: &[(&str, serde_json::Value)],
) -> World {
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("test", "native-plan-model"),
        "native-plan-model.fsl",
        model.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the authored native model source admits");
    let packages = fsl_model_intake::package_input_from_sources([("test/native-plan", &source)])
        .expect("the authored model compiles without modifying emitted JSON");
    let profiles = if profile_and_clock.1 == "model-time" {
        "profile planProfile = \"filament.temporal.complete/v1\";"
    } else {
        ""
    };
    World::with_profiles(
        Domain {
            package: "test/native-plan",
            object: "Counter",
            population: "counters",
            document: serde_json::to_vec(
                packages
                    .get("test/native-plan")
                    .expect("the compiled package is present")
                    .tree(),
            )
            .expect("the neutral package value serializes"),
        },
        contracts,
        profile_and_clock.0,
        profiles,
        profile_and_clock.1,
        clauses,
        start,
    )
}

fn finite_argument_world(
    model: &str,
    grammar: &'static str,
    population: &'static str,
    body: &str,
    populations: PopulationRows<'_>,
) -> World {
    let source = fsl_cst::diagnostic::read_source(
        fsl_foundation::SourceIdentity::new("test", "finite-arguments-model"),
        "finite-arguments-model.fsl",
        model.as_bytes(),
        fsl_cst::SyntaxLimits::default().source_bytes,
    )
    .expect("the authored finite model source admits");
    let packages = fsl_model_intake::package_input_from_sources([("test/native-plan", &source)])
        .expect("the authored finite model compiles");
    World::with_populations(
        Domain {
            package: "test/native-plan",
            object: grammar,
            population,
            document: serde_json::to_vec(
                packages
                    .get("test/native-plan")
                    .expect("the compiled package is present")
                    .tree(),
            )
            .expect("the neutral package value serializes"),
        },
        body,
        model_world::INFINITE,
        populations,
    )
}

const DRAIN_MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/native-plan";
object Server {
  drained: Boolean;
  operation drain(s: Server) modifies self.drained {
    pre Ready { s = self and not self.drained };
    post Drained { self.drained };
  }
}
population servers: Server;
"#;

/// The authored drain example exercises the actual native reference values,
/// source argument fields and independently checked potential certificate.
#[test]
#[trace("FSpec-FR-800-AC-1", "FSpec-FR-804-AC-3")]
fn finite_reference_arguments_drain_two_servers_and_survive_replay() {
    use filament_exact::Value;
    use fsl_engine_plan::plan_search::replay;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let servers = [
        ("n2", json!({"drained":{"boolean":false}})),
        ("n1", json!({"drained":{"boolean":false}})),
    ];
    let world = finite_argument_world(
        DRAIN_MODEL,
        "Server",
        "servers",
        "type Lengths = Int[0,2]; synthesis Reach using t grammar M::Server domain Lengths satisfies { Reach.length = 2 and forall(s in Reach.final.servers: s.drained) and forall(s in Reach.steps: s.arguments.s = s.arguments.s and forall(t in Reach.steps: s.index != t.index implies s.arguments.s != t.arguments.s)) };",
        &[("servers", "Server", &servers)],
    );
    let system = ModelSystem::new(
        world
            .subject_populations(&[("servers", &["n1", "n2"])], UNLIMITED)
            .simulation,
    )
    .expect("the real servers admit");
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![],
        UNLIMITED,
    )
    .expect("the finite source plan admits");
    let result = search_source_for_populations(
        &world,
        &system,
        &mut rules,
        &[("servers", &["n1", "n2"])],
        vec![],
        UNLIMITED,
        PlanSearchRequest {
            lengths: PlanLengths::new(0, 2).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .expect("the native plan is replayed");
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result.certified);
    assert_eq!(result.objective, Some(integer(2)));
    let plan = result.plan.expect("two drains reach the goal");
    let mut receivers = Vec::new();
    for step in &plan.steps {
        let (receiver, arguments) = step
            .native_values()
            .expect("the actual runtime values are retained");
        assert!(matches!(arguments, [Value::Reference(argument)] if argument == receiver));
        receivers.push(receiver.object().as_str().to_owned());
    }
    assert_eq!(receivers, ["n1", "n2"]);
    assert_eq!(plan.states.len(), 3);
    rules.begin_replay();
    assert_eq!(
        fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &plan,
            PlanLengths::new(0, 2).unwrap(),
            ObjectiveKind::StepSum
        )
        .unwrap(),
        integer(2)
    );

    let mut identities = plan.clone();
    for step in &mut identities.steps {
        *step = PlanStep::new(step.invocation().clone(), step.outcome_ordinal());
    }
    rules.begin_replay();
    assert_eq!(
        replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &identities,
            PlanLengths::new(0, 2).unwrap(),
            ObjectiveKind::StepSum
        )
        .unwrap(),
        integer(2),
        "replay reconstructs typed values from native invocation identities"
    );
    let forged = ModelTransition::new(
        plan.steps[0].operation().to_owned(),
        plan.steps[0].receiver().map(str::to_owned),
        plan.steps[1].arguments().to_vec(),
        filament_canonical::Limits::new(4096),
    )
    .unwrap();
    let mut inconsistent = plan.clone();
    inconsistent.steps[0] = PlanStep::new(forged, plan.steps[0].outcome_ordinal());
    rules.begin_replay();
    assert!(replay::replay(&system, &NativePlanOperations, &mut rules, &inconsistent, PlanLengths::new(0, 2).unwrap(), ObjectiveKind::StepSum).is_err(),
        "another server argument violates drain's receiver-equality contract and the recorded transition");
}

/// Canonical argument order is parameter-major, using the enum's admitted
/// ranks rather than the order of cases in its unordered authored spelling.
#[test]
#[trace("FSpec-FR-804-AC-3", "FSpec-FR-804-AC-4")]
fn finite_reference_and_enum_arguments_follow_typed_product_order() {
    use filament_exact::Value;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let robots = [("b", json!({})), ("a", json!({}))];
    let world = finite_argument_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; enum Cell { c1, c0 } object Robot { operation move(r: Robot, c: Cell); } population robots: Robot;",
        "Robot",
        "robots",
        "type Lengths = Int[1,1]; synthesis Reach using t grammar M::Robot domain Lengths satisfies { forall(s in Reach.steps: s.arguments.r = s.arguments.r and s.arguments.c = M::Cell::c0) };",
        &[("robots", "Robot", &robots)],
    );
    let system = ModelSystem::new(
        world
            .subject_populations(&[("robots", &["a", "b"])], UNLIMITED)
            .simulation,
    )
    .unwrap();
    let mut rows = Vec::new();
    system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["move"]),
            None,
            &mut |event| {
                if let Event::Completed {
                    receiver,
                    arguments,
                    ..
                } = event
                {
                    let [Value::Reference(target), Value::Enum(cell)] = arguments else {
                        panic!("native values retain both declared types");
                    };
                    rows.push((
                        receiver.object().as_str().to_owned(),
                        target.object().as_str().to_owned(),
                        cell.rank(),
                    ));
                }
                Control::Continue
            },
        )
        .unwrap();
    assert_eq!(
        rows,
        [
            ("a".to_owned(), "a".to_owned(), 0),
            ("a".to_owned(), "a".to_owned(), 1),
            ("a".to_owned(), "b".to_owned(), 0),
            ("a".to_owned(), "b".to_owned(), 1),
            ("b".to_owned(), "a".to_owned(), 0),
            ("b".to_owned(), "a".to_owned(), 1),
            ("b".to_owned(), "b".to_owned(), 0),
            ("b".to_owned(), "b".to_owned(), 1),
        ]
    );
    for _ in 0..2 {
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![],
            UNLIMITED,
        )
        .unwrap();
        let result = search_source_for_populations(
            &world,
            &system,
            &mut rules,
            &[("robots", &["a", "b"])],
            vec![],
            UNLIMITED,
            PlanSearchRequest {
                lengths: PlanLengths::new(1, 1).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .unwrap();
        assert_eq!(result.status, PlanStatus::Optimal);
        assert!(result.certified);
        let step = &result.plan.as_ref().unwrap().steps[0];
        let (receiver, arguments) = step.native_values().unwrap();
        assert_eq!(receiver.object().as_str(), "a");
        assert!(
            matches!(&arguments[0], Value::Reference(reference) if reference.object().as_str() == "a")
        );
        assert!(matches!(&arguments[1], Value::Enum(member) if member.rank() == 0));
    }
}

#[test]
#[trace("FSpec-FR-800-AC-1", "FSpec-FR-804-AC-3")]
fn finite_arguments_keep_mixed_receiver_types_and_source_union_cases() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let model = DRAIN_MODEL.replace("population servers", "object Router { active: Boolean; operation drain(s: Server) modifies self.active { pre Idle { not self.active }; post Routed { self.active }; } } population routers: Router;\npopulation servers");
    let servers = [
        ("n1", json!({"drained":{"boolean":false}})),
        ("n2", json!({"drained":{"boolean":false}})),
    ];
    let routers = [("r", json!({"active":{"boolean":false}}))];
    let world = finite_argument_world(
        &model,
        "Server",
        "servers",
        "type Lengths = Int[3,3]; synthesis Reach using t grammar M::Server domain Lengths satisfies { forall(s in Reach.final.servers: s.drained) and forall(r in Reach.final.routers: r.active) and forall(s in Reach.steps: s.receiver = s.receiver and s.arguments.s = s.arguments.s) };",
        &[
            ("routers", "Router", &routers),
            ("servers", "Server", &servers),
        ],
    );
    let system = ModelSystem::new(
        world
            .subject_populations(
                &[("servers", &["n1", "n2"]), ("routers", &["r"])],
                UNLIMITED,
            )
            .simulation,
    )
    .unwrap();
    let synthesis = &world.package.checker_record().syntheses()[0];
    assert_eq!(synthesis.plan().unwrap().shape().receiver_cases().len(), 2);
    let mut rules =
        CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED).unwrap();
    let result = search_source_for_populations(
        &world,
        &system,
        &mut rules,
        &[("servers", &["n1", "n2"]), ("routers", &["r"])],
        vec![],
        UNLIMITED,
        PlanSearchRequest {
            lengths: PlanLengths::new(3, 3).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result.certified);
    let plan = result.plan.unwrap();
    let names: Vec<_> = plan
        .steps
        .iter()
        .map(|step| rules.operation_name(step).unwrap())
        .collect();
    assert_eq!(names, ["drain", "drain", "drain"]);
    assert_ne!(
        rules.operation(&plan.steps[0]).unwrap().declaring(),
        rules.operation(&plan.steps[2]).unwrap().declaring(),
        "the declaring type keeps equal operation basenames distinct"
    );
    let receivers: Vec<_> = plan
        .steps
        .iter()
        .map(|step| step.native_values().unwrap().0.object_type().clone())
        .collect();
    assert_ne!(receivers[0], receivers[2]);
}

/// An empty but admitted target population has a genuinely empty invocation
/// product. Its one-step plan space is infeasible, with no missing argument.
#[test]
#[trace("FSpec-FR-800", "FSpec-FR-806-AC-5")]
fn finite_reference_arguments_over_an_empty_population_have_no_invocations() {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let robots = [("r", json!({}))];
    let world = finite_argument_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; object Server {} object Robot { operation choose(s: Server); } population servers: Server; population robots: Robot;",
        "Robot", "robots", "bound EmptyServers on M::servers [0]\ntype Lengths = Int[1,1]; synthesis Reach using t grammar M::Robot domain Lengths satisfies { true };",
        &[("servers","Server",&[]),("robots","Robot",&robots)]);
    let system = ModelSystem::new(
        world
            .subject_populations(&[("servers", &[]), ("robots", &["r"])], UNLIMITED)
            .simulation,
    )
    .expect("the complete empty target population admits");
    let mut began = 0;
    system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["choose"]),
            None,
            &mut |event| {
                if let Event::Begin(_) = event {
                    began += 1;
                }
                Control::Continue
            },
        )
        .unwrap();
    assert_eq!(began, 0);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![],
        UNLIMITED,
    )
    .unwrap();
    let result = search_source_for_populations(
        &world,
        &system,
        &mut rules,
        &[("servers", &[]), ("robots", &["r"])],
        vec![],
        UNLIMITED,
        PlanSearchRequest {
            lengths: PlanLengths::new(1, 1).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Infeasible);
    assert!(result.certified);
    assert!(result.plan.is_none());
}

/// Runtime conformance preserves most-specific type identity and uses the
/// full typed reference order instead of identity-first canonical JSON.
#[test]
#[trace("FSpec-FR-800", "FSpec-FR-804-AC-3")]
fn finite_reference_arguments_preserve_subtypes_and_canonical_identity_order() {
    use filament_exact::Value;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let bases = [("z", json!({}))];
    let children = [("a", json!({}))];
    let foreign = [("q", json!({}))];
    let world = finite_argument_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; object Base { operation select(target: Base); } object Child extends Base {} object Foreign {} population children: Child; population foreign: Foreign; population bases: Base;",
        "Base","bases","", &[("children","Child",&children),("foreign","Foreign",&foreign),("bases","Base",&bases)]);
    let system = ModelSystem::new(
        world
            .subject_populations(
                &[("children", &["a"]), ("foreign", &["q"]), ("bases", &["z"])],
                UNLIMITED,
            )
            .simulation,
    )
    .unwrap();
    let mut values = Vec::new();
    system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["select"]),
            None,
            &mut |event| {
                if let Event::Completed {
                    receiver,
                    arguments,
                    ..
                } = event
                {
                    let [Value::Reference(target)] = arguments else {
                        panic!("one admitted reference argument");
                    };
                    values.push((receiver.clone(), target.clone()));
                }
                Control::Continue
            },
        )
        .unwrap();
    assert_eq!(
        values.len(),
        4,
        "both conforming receivers and both conforming targets"
    );
    let mut expected: Vec<_> = system
        .invocation_receivers(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
        )
        .unwrap()
        .into_iter()
        .map(|(_, reference)| reference)
        .filter(|reference| reference.object().as_str() != "q")
        .collect();
    expected.sort();
    let expected_pairs: Vec<_> = expected
        .iter()
        .flat_map(|receiver| {
            expected
                .iter()
                .map(move |target| (receiver.clone(), target.clone()))
        })
        .collect();
    assert_eq!(values, expected_pairs);
    assert_ne!(expected[0].object_type(), expected[1].object_type());
    let mut lexical = expected.clone();
    lexical.sort_by_key(|reference| {
        fsl_eval::simulation::model::reference_canonical_text(reference).unwrap()
    });
    assert_ne!(
        lexical, expected,
        "the fixture must distinguish JSON identity-first order from typed reference order"
    );
}

/// The later reference domain follows the admitted post-state, while a
/// value captured from an earlier invocation keeps its historical identity.
#[test]
#[trace("FSpec-FR-800")]
fn finite_reference_arguments_exclude_objects_deleted_by_an_earlier_step() {
    use filament_exact::Value;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let model = DRAIN_MODEL.replace("population servers", "object Controller { operation remove() deletes Server; operation choose(s: Server); } population controllers: Controller;\npopulation servers");
    let servers = [
        ("n1", json!({"drained":{"boolean":false}})),
        ("n2", json!({"drained":{"boolean":false}})),
    ];
    let controllers = [("c", json!({}))];
    let world = finite_argument_world(
        &model,
        "Controller",
        "controllers",
        "",
        &[
            ("servers", "Server", &servers),
            ("controllers", "Controller", &controllers),
        ],
    );
    let system = ModelSystem::new(
        world
            .subject_populations(
                &[("servers", &["n1", "n2"]), ("controllers", &["c"])],
                UNLIMITED,
            )
            .simulation,
    )
    .unwrap();
    let initial = system
        .try_initial()
        .expect("the fixture native initial domain constructs")[0]
        .clone();
    let mut historical = None;
    system.visit_plan_candidates(&initial,&native_order(&system,&["choose"]),None,&mut |event| {
        if let Event::Completed { arguments, .. }=event {
            if matches!(&arguments[0],Value::Reference(reference) if reference.object().as_str()=="n2") { historical=Some(arguments[0].clone()); }
        }
        Control::Continue
    }).unwrap();
    let mut removed = None;
    system
        .visit_plan_candidates(
            &initial,
            &native_order(&system, &["remove"]),
            None,
            &mut |event| {
                if let Event::Completed { state, .. } = event {
                    let servers = &state.state().populations[&world.extra.domain.key("servers")];
                    if servers.contains_key("n1") && !servers.contains_key("n2") {
                        removed = Some(state.clone());
                    }
                }
                Control::Continue
            },
        )
        .unwrap();
    let removed = removed.expect("the native delete relation admits removing n2");
    let mut targets = Vec::new();
    system
        .visit_plan_candidates(
            &removed,
            &native_order(&system, &["choose"]),
            None,
            &mut |event| {
                if let Event::Completed { arguments, .. } = event {
                    let [Value::Reference(reference)] = arguments else {
                        panic!("one typed reference");
                    };
                    targets.push(reference.object().as_str().to_owned());
                }
                Control::Continue
            },
        )
        .unwrap();
    assert_eq!(targets, ["n1"]);
    assert!(
        matches!(historical,Some(Value::Reference(reference)) if reference.object().as_str()=="n2")
    );
}

/// The first retained outcome has seven semantic occurrences: the outcome
/// collection, step, receiver, two arguments, population and object.
#[test]
#[trace("FSpec-FR-801-AC-2", "FSpec-FR-804")]
fn finite_argument_retention_denies_the_exact_named_occurrence_bound() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    use fsl_eval::simulation::ExpansionLimit;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let robots = [("a", json!({}))];
    let world=finite_argument_world("language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; enum Cell { c0, c1 } object Robot { operation move(r: Robot, c: Cell); } population robots: Robot;",
        "Robot","robots","type Lengths = Int[1,1]; synthesis Reach using t grammar M::Robot domain Lengths satisfies { true };",&[("robots","Robot",&robots)]);
    let system = ModelSystem::new(
        world
            .subject_populations(&[("robots", &["a"])], UNLIMITED)
            .simulation,
    )
    .unwrap();
    let limits = ScalarLimits {
        value_occurrences: 6,
        ..UNLIMITED
    };
    system.share_evaluation_meter(limits);
    let mut began = 0;
    let mut completed = 0;
    let stop = system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["move"]),
            None,
            &mut |event| {
                match event {
                    Event::Begin(_) => began += 1,
                    Event::Completed { .. } => completed += 1,
                    _ => {}
                }
                Control::Continue
            },
        )
        .expect_err("a six-occurrence budget cannot retain the seven-occurrence outcome");
    let NativeCandidateError::Expansion(stop) = stop else {
        panic!("expected the original expansion stop: {stop:?}");
    };
    assert_eq!((began, completed), (1, 0));
    assert_eq!(
        stop.limit,
        Some(ExpansionLimit::EvaluationMeter(LimitKind::ValueOccurrences))
    );
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![],
        limits,
    )
    .unwrap();
    let result = search_source_with(
        &world,
        &system,
        &mut rules,
        vec![],
        limits,
        PlanSearchRequest {
            lengths: PlanLengths::new(1, 1).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(result.plan.is_none());
    assert!(
        matches!(result.cause,Some(PlanStopCause::LimitReached {ref setting,value:6,..}) if setting=="accounting.value_occurrences")
    );
}

fn finite_payload_world() -> World {
    native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,0]; enum Cell { c0 } object Counter { number: ValueRange; operation move(r: Counter, c: Cell); } population counters: Counter;",
        "", &[("c",json!({"number":{"integer":"0"}}))],
    )
}

fn finite_payload_rules<'a>(world: &'a World, system: &ModelSystem<'_>) -> Counter<'a> {
    let mut rules = Counter::new(world, system, 0);
    rules.value_field = "number";
    rules.native = Some(native_order(system, &["move"]).into());
    rules
}

fn finite_payload_observer() -> (Cancel, std::sync::Arc<std::sync::atomic::AtomicUsize>) {
    let polls = std::sync::Arc::new(std::sync::atomic::AtomicUsize::new(0));
    let observed = polls.clone();
    let cancel = Cancel::observing(move || {
        observed.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
    });
    (cancel, polls)
}

fn finite_payload_cancel_at(
    target: usize,
    cause: CancelCause,
) -> (Cancel, std::sync::Arc<std::sync::Mutex<Option<Cancel>>>) {
    let slot = std::sync::Arc::new(std::sync::Mutex::new(None::<Cancel>));
    let weak = std::sync::Arc::downgrade(&slot);
    let polls = std::sync::atomic::AtomicUsize::new(0);
    let cancel = Cancel::observing(move || {
        if polls.fetch_add(1, std::sync::atomic::Ordering::Relaxed) + 1 == target {
            if let Some(slot) = weak.upgrade() {
                if let Some(cancel) = slot.lock().unwrap().as_ref() {
                    cancel.cancel(cause);
                }
            }
        }
    });
    *slot.lock().unwrap() = Some(cancel.clone());
    (cancel, slot)
}

/// The separate retained invocation payload must be funded after the native
/// candidate completes, using the same result allowance.
#[test]
#[trace("FSpec-FR-801", "FSpec-FR-804")]
fn finite_payload_retention_stops_after_a_real_completed_invocation() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let world = finite_payload_world();
    let visit = |result_units| {
        let system = world_system(&world);
        system.share_evaluation_meter(ScalarLimits {
            result_units,
            ..UNLIMITED
        });
        let mut completed = None;
        system
            .visit_plan_candidates(
                &system.try_initial().expect("the fixture native initial domain constructs")[0],
                &native_order(&system, &["move"]),
                None,
                &mut |event| {
                    if let Event::Completed {
                        transition, outcome, receiver, arguments, ..
                    } = event {
                        assert!(matches!(arguments, [Value::Reference(target), Value::Enum(case)] if target == receiver && case.rank() == 0));
                        let prefix = system.evaluation_meter().consumed(LimitKind::ResultUnits);
                        let retained = PlanStep::from_native(
                            transition.clone(), outcome, receiver, arguments, &system,
                        );
                        assert!(completed.replace((prefix, retained)).is_none());
                        return Control::Stop;
                    }
                    Control::Continue
                },
            )
            .unwrap();
        let (prefix, retained) = completed.expect("one real native invocation completes");
        let consumed = system.evaluation_meter().consumed(LimitKind::ResultUnits);
        (prefix, retained, consumed)
    };
    let (prefix, retained, exact) = visit(u64::MAX);
    assert!(retained.unwrap().native_values().is_some());
    assert!(exact > prefix);
    let (before, retained, consumed) = visit(exact);
    assert_eq!((before, consumed), (prefix, exact));
    assert!(retained.is_ok());
    let (before, retained, consumed) = visit(exact - 1);
    assert_eq!((before, consumed), (prefix, prefix));
    assert!(matches!(retained, Err(RuleStop::Accounting { counter: "result_units", value })
        if value == exact - 1));
}

fn finite_payload_retention_ends(system: &ModelSystem<'_>) -> Vec<u64> {
    use filament_exact::{ChargeAdmission, ChargePoint, LimitKind};
    let mut meter = system.evaluation_meter();
    let capture = meter
        .disable_charge_capture()
        .unwrap()
        .expect("native charge capture is complete");
    let mut prefix = 0;
    let mut ends = Vec::new();
    for charge in capture.events() {
        assert_eq!(charge.admission, ChargeAdmission::Admitted);
        let results = charge.result_units.to_u64().unwrap();
        prefix += results;
        if charge.point == ChargePoint::CollectionResultRetain
            && results == 4
            && charge.sizes.contains(&(LimitKind::ValueOccurrences, Integer::from(4_u64)))
        {
            ends.push(prefix);
        }
    }
    assert_eq!(prefix, meter.consumed(LimitKind::ResultUnits));
    ends
}

/// Native payload retention in the test-only search path and replay preserves
/// shared-meter accounting and cancellation causes.
#[test]
#[trace("FSpec-FR-650", "FSpec-FR-801")]
fn finite_payload_search_and_replay_preserve_retention_stops() {
    use filament_exact::LimitKind;
    use std::sync::{atomic::Ordering, Arc, Mutex};
    let world = finite_payload_world();
    let system = world_system(&world);
    system.share_evaluation_meter(UNLIMITED);
    system
        .evaluation_meter()
        .enable_charge_capture(65_536, 65_536);
    let (cancel, polls) = finite_payload_observer();
    system.cancel_plan_with(&cancel);
    let checkpoints = Arc::new(Mutex::new(Vec::new()));
    let observed = checkpoints.clone();
    let counted = polls.clone();
    let mut rules = finite_payload_rules(&world, &system);
    rules.on_native_payload = Some(Box::new(move |step| {
        assert!(step.native_values().is_some());
        observed
            .lock()
            .unwrap()
            .push(counted.load(Ordering::Relaxed));
    }));
    let result = run_with(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        None,
        &cancel,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result.certified);
    let plan = result.plan.unwrap();
    let checkpoints = checkpoints.lock().unwrap().clone();
    assert_eq!(
        checkpoints.len(),
        1,
        "the producer rule hook observes its payload once"
    );
    let ends = finite_payload_retention_ends(&system);
    assert_eq!(ends.len(), 2, "producer and replay each retain one payload");
    let producer_limit = ends[0] - 1;
    let replay_limit = ends[1] - 1;

    // The producer's native candidate completed, but its payload cannot be retained.
    system.share_evaluation_meter(ScalarLimits {
        result_units: producer_limit,
        ..UNLIMITED
    });
    let mut rules = finite_payload_rules(&world, &system);
    let stopped = run(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(stopped.status, PlanStatus::Incomplete);
    assert!(stopped.plan.is_none() && stopped.certificate.is_none() && !stopped.certified);
    assert!(matches!(stopped.cause, Some(PlanStopCause::LimitReached { ref setting, value, .. })
        if setting == "accounting.result_units" && value == producer_limit));
    assert_eq!(
        system.evaluation_meter().consumed(LimitKind::ResultUnits),
        ends[0] - 4
    );

    // The checker accepts the written certificate. One short of final replay's
    // payload grant still stops the item after the goal is found.
    system.share_evaluation_meter(ScalarLimits {
        result_units: replay_limit,
        ..UNLIMITED
    });
    let mut rules = finite_payload_rules(&world, &system);
    let checked = run(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(checked.status, PlanStatus::Incomplete);
    assert!(!checked.certified);
    assert_eq!(
        checked
            .certificate
            .as_ref()
            .map(|certificate| &certificate.outcome),
        Some(&CertificateOutcome::Accepted),
    );
    assert!(
        rules.found,
        "the one-step search goal was found before final replay stopped"
    );
    assert!(
        matches!(checked.cause,Some(PlanStopCause::LimitReached{ref setting,value,..}) if setting=="accounting.result_units" && value == replay_limit)
    );
    assert_eq!(
        system.evaluation_meter().consumed(LimitKind::ResultUnits),
        ends[1] - 4
    );

    system.share_evaluation_meter(UNLIMITED);
    system
        .evaluation_meter()
        .enable_charge_capture(65_536, 65_536);
    let mut rules = finite_payload_rules(&world, &system);
    let replay = |rules: &mut Counter<'_>| {
        fsl_engine_plan::plan_search::replay::replay(
            &system,
            &NativePlanOperations,
            rules,
            &plan,
            PlanLengths::new(1, 1).unwrap(),
            ObjectiveKind::StepSum,
        )
    };
    replay(&mut rules).unwrap();
    let ends = finite_payload_retention_ends(&system);
    assert_eq!(ends.len(), 1);
    let replay_limit = ends[0] - 1;
    system.share_evaluation_meter(ScalarLimits {
        result_units: replay_limit,
        ..UNLIMITED
    });
    let (native_cancel, native_polls) = finite_payload_observer();
    system.cancel_plan_with(&native_cancel);
    let mut rules = finite_payload_rules(&world, &system);
    let replayed = replay(&mut rules);
    assert!(matches!(
        replayed,
        Err(PlanSearchError::RuleStopped(stop)) if matches!(*stop, RuleStop::Accounting {
            counter: "result_units",
            value
        } if value == replay_limit)
    ));
    assert_eq!(
        system.evaluation_meter().consumed(LimitKind::ResultUnits),
        ends[0] - 4
    );
    let payload_poll = native_polls.load(Ordering::Relaxed);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        system.share_evaluation_meter(UNLIMITED);
        let (cancel, _keep_slot) = finite_payload_cancel_at(payload_poll, cause);
        system.cancel_plan_with(&cancel);
        let mut rules = finite_payload_rules(&world, &system);
        let replayed = replay(&mut rules);
        assert!(
            matches!(replayed,Err(PlanSearchError::RuleStopped(stop)) if matches!(*stop, RuleStop::Cancelled(found) if found==cause))
        );
        assert_eq!(
            system.evaluation_meter().consumed(LimitKind::ResultUnits),
            ends[0] - 4
        );
    }
}

fn native_order(
    system: &ModelSystem<'_>,
    names: &[&str],
) -> Vec<(filament_exact::EffectiveId, String)> {
    let operations = system.operations();
    names
        .iter()
        .map(|name| {
            let (declaring, _, _) = operations
                .iter()
                .find(|(_, found, _)| found == name)
                .expect("the declared operation exists");
            (declaring.clone(), (*name).to_owned())
        })
        .collect()
}

/// The callback gates an invocation before any precondition or frame trial
/// consumes its request evaluation budget.
#[test]
#[trace("FSpec-FR-801")]
fn native_invocation_gate_precedes_contract_evaluation() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl, NativeCandidateEvent, NativeCandidateVisit,
    };
    let world = native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,3]; object Counter { number: ValueRange; operation apply(): Boolean modifies self.number; } population counters: Counter;",
        "post Applied using v on M::Counter::apply { convert<Integer>(self.number) = pre(self.number) + 1 }\n",
        &[("c", json!({"number":{"integer":"0"}}))]);
    let system = world_system(&world);
    system.share_evaluation_meter(UNLIMITED);
    let mut began = 0;
    let visit = system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["apply"]),
            None,
            &mut |event| match event {
                NativeCandidateEvent::Begin(_) => {
                    began += 1;
                    NativeCandidateControl::Stop
                }
                NativeCandidateEvent::Completed { .. }
                | NativeCandidateEvent::Disabled(_)
                | NativeCandidateEvent::Undetermined { .. } => {
                    panic!("a stopped invocation evaluates no contract or frame")
                }
            },
        )
        .expect("the caller can stop at the invocation gate");
    assert_eq!(visit, NativeCandidateVisit::Stopped);
    assert_eq!(began, 1);
    assert_eq!(system.evaluation_meter().consumed(LimitKind::WorkUnits), 0);
}

/// Raw rejected frame trials spend evaluation accounting, while remaining
/// one logical invocation with the same two distinct Boolean results. The
/// postcondition is not a directly solved assignment (FR-120), so the frame
/// still trials each candidate; `self.number = 1` would be narrowed to one
/// candidate and spend the same work for both ranges.
#[test]
#[trace("FSpec-FR-801")]
fn rejected_native_frame_trials_do_not_become_extra_invocations() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl, NativeCandidateEvent, NativeCandidateVisit,
    };
    let mut charges = Vec::new();
    for upper in [1, 3] {
        let model = format!("language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,{upper}]; object Counter {{ number: ValueRange; operation apply(): Boolean modifies self.number; }} population counters: Counter;");
        let world = native_plan_world(
            &model,
            "post Applied using v on M::Counter::apply { self.number + 0 = 1 }\n",
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        system.share_evaluation_meter(UNLIMITED);
        let (mut began, mut outcomes) = (0, Vec::new());
        let visit = system
            .visit_plan_candidates(
                &system
                    .try_initial()
                    .expect("the fixture native initial domain constructs")[0],
                &native_order(&system, &["apply"]),
                None,
                &mut |event| {
                    match event {
                        NativeCandidateEvent::Begin(_) => began += 1,
                        NativeCandidateEvent::Completed { state, outcome, .. } => outcomes
                            .push((outcome, world.extra.domain.integer(state, "c", "number"))),
                        NativeCandidateEvent::Disabled(_)
                        | NativeCandidateEvent::Undetermined { .. } => {
                            panic!("the postcondition admits exactly one state for both results")
                        }
                    }
                    NativeCandidateControl::Continue
                },
            )
            .expect("finite raw trials complete");
        assert_eq!(visit, NativeCandidateVisit::Complete);
        assert_eq!(began, 1);
        assert_eq!(outcomes, [(Some(0), 1), (Some(1), 1)]);
        charges.push(system.evaluation_meter().consumed(LimitKind::WorkUnits));
    }
    assert!(
        charges[1] > charges[0],
        "extra rejected frame trials spend only evaluation work: {charges:?}"
    );
}

/// The receiver is ordered before parameters. Typed Int order puts 2 before
/// 10 even though canonical JSON text would do the reverse.
#[test]
#[trace("FSpec-FR-804")]
fn native_invocations_follow_operation_receiver_and_typed_argument_order() {
    use fsl_eval::simulation::model::{
        NativeCandidateControl, NativeCandidateEvent, NativeCandidateVisit,
    };
    let world = native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,0]; type ArgumentRange = Int[2,10]; object Counter { number: ValueRange; operation zeta(amount: ArgumentRange); operation alpha(amount: ArgumentRange); } population counters: Counter;",
        "", &[("9",json!({"number":{"integer":"0"}})),("10",json!({"number":{"integer":"0"}}))]);
    let system = ModelSystem::new(world.subject(&["9", "10"], UNLIMITED).simulation)
        .expect("both native receivers admit");
    let mut invocations = Vec::new();
    let operations = system.operations();
    let visit = system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["zeta", "alpha"]),
            None,
            &mut |event| {
                if let NativeCandidateEvent::Begin(transition) = event {
                    let name = operations
                        .iter()
                        .find(|(_, _, text)| *text == transition.operation())
                        .expect("declared operation")
                        .1;
                    let receiver: serde_json::Value =
                        serde_json::from_str(transition.receiver().expect("a receiver")).unwrap();
                    let argument: serde_json::Value =
                        serde_json::from_str(&transition.arguments()[0]).unwrap();
                    invocations.push((
                        name.to_owned(),
                        receiver["identity"].as_str().unwrap().to_owned(),
                        argument["value"].as_str().unwrap().parse::<i64>().unwrap(),
                    ));
                    NativeCandidateControl::Skip
                } else {
                    panic!("a skipped invocation produces no evaluation event")
                }
            },
        )
        .expect("the finite invocation product visits without evaluation");
    assert_eq!(visit, NativeCandidateVisit::Complete);
    let mut expected = Vec::new();
    for operation in ["zeta", "alpha"] {
        for receiver in ["10", "9"] {
            for argument in 2..=10 {
                expected.push((operation.to_owned(), receiver.to_owned(), argument));
            }
        }
    }
    assert_eq!(invocations, expected);
}

/// Result ordering precedes canonical state ordering and keeps every native
/// result/post-state pair, including different results sharing one post-state.
#[test]
#[trace("FSpec-FR-804")]
fn native_outcomes_keep_all_results_in_result_then_state_order() {
    use fsl_eval::simulation::model::{
        NativeCandidateControl, NativeCandidateEvent, NativeCandidateVisit,
    };
    for (declaration, field) in [("", "Int[0,2]"), ("type Amount = Int[0,2];", "Amount")] {
        let model = format!("language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; {declaration} object Counter {{ number: {field}; operation choose(): Boolean modifies self.number; }} population counters: Counter;");
        let world = native_plan_world(
        &model,
        "post Chosen using v on M::Counter::choose { (not result and self.number >= 1) or (result and self.number <= 1) }\n",
        &[("c", json!({"number":{"integer":"0"}}))],
    );
        let types = world.package.checked().scope().types();
        let counter = types
            .object_types()
            .find(|object| object.name() == "M::Counter")
            .unwrap();
        let value = types
            .attributes(counter.key())
            .unwrap()
            .iter()
            .find(|attribute| attribute.field().name() == "number")
            .unwrap();
        let filament_exact::ValueType::Int(bounds) = value.field().value_type() else {
            panic!("native frame enumeration must use the actual admitted bounded type");
        };
        assert_eq!(
            (bounds.lower().to_string(), bounds.upper().to_string()),
            ("0".to_owned(), "2".to_owned())
        );
        let system = world_system(&world);
        let mut outcomes = Vec::new();
        let visit = system
            .visit_plan_candidates(
                &system
                    .try_initial()
                    .expect("the fixture native initial domain constructs")[0],
                &native_order(&system, &["choose"]),
                None,
                &mut |event| {
                    match event {
                        NativeCandidateEvent::Begin(_) => {}
                        NativeCandidateEvent::Completed { state, outcome, .. } => outcomes
                            .push((outcome, world.extra.domain.integer(state, "c", "number"))),
                        NativeCandidateEvent::Disabled(_)
                        | NativeCandidateEvent::Undetermined { .. } => {
                            panic!("four valid native pairs exist")
                        }
                    }
                    NativeCandidateControl::Continue
                },
            )
            .expect("the finite native relation completes");
        assert_eq!(visit, NativeCandidateVisit::Complete);
        assert_eq!(
            outcomes,
            [(Some(0), 1), (Some(1), 2), (Some(2), 0), (Some(3), 1)]
        );
    }
}

/// Input admission enforces inline bounds before native invocation, with the
/// same refusal family as an explicitly named bounded model type.
#[test]
#[trace("FR-710-AC-5", "FSpec-FR-106", "FSpec-FR-154")]
fn inline_integer_initial_values_refuse_outside_the_declared_interval() {
    use fsl_semantics::model::observation::AdmissionFailure;
    for initial in [-1, 3] {
        let mut causes = Vec::new();
        for (declaration, field) in [("", "Int[0,2]"), ("type Amount = Int[0,2];", "Amount")] {
            let model = format!("language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; {declaration} object Counter {{ number: {field}; operation choose(): Boolean modifies self.number; }} population counters: Counter;");
            let world = native_plan_world(
                &model,
                "",
                &[("c", json!({"number":{"integer":initial.to_string()}}))],
            );
            let failure = match ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation) {
                Ok(_) => panic!("{initial} must not admit under {field}"),
                Err(failure) => failure,
            };
            let AdmissionFailure::Refused(record) = failure else {
                panic!("out-of-range input must refuse: {failure:?}");
            };
            assert_eq!(record.catalog.code(), "invalid_runtime_input");
            causes.push(record.catalog.cause().to_owned());
        }
        assert_eq!(
            causes[0], causes[1],
            "inline and named ranges share the same input-admission owner"
        );
    }
}

/// Native replay binds the exact ordinal, even when two results share one
/// post-state. The certificate also retains every ordinal's successor row.
#[test]
#[trace("FSpec-FR-650", "FSpec-FR-804")]
fn native_replay_and_certificate_bind_each_multiple_outcome_ordinal() {
    use fsl_engine_plan::plan_search::replay;
    let world = native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,2]; object Counter { number: ValueRange; operation choose(): Boolean modifies self.number; } population counters: Counter;",
        "post Chosen using v on M::Counter::choose { (not result and self.number >= 1) or (result and self.number <= 1) }\n",
        &[("c",json!({"number":{"integer":"0"}}))]);
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 2);
    rules.value_field = "number";
    rules.native = Some(native_order(&system, &["choose"]).into());
    let result = run(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        None,
    )
    .expect("the finite native plan replays and checks");
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result.certified);
    assert_eq!(
        result.certificate.as_ref().expect("a certificate").outcome,
        CertificateOutcome::Accepted
    );
    let plan = result.plan.expect("a one-step native plan");
    assert_eq!(plan.steps.len(), 1);
    assert_eq!(plan.steps[0].outcome_ordinal(), Some(1));
    assert_eq!(
        replay::replay(
            &system,
            &NativePlanOperations,
            &mut rules,
            &plan,
            PlanLengths::new(1, 1).unwrap(),
            ObjectiveKind::StepSum
        )
        .unwrap(),
        integer(1)
    );
    for ordinal in [None, Some(0), Some(4)] {
        let mut forged = plan.clone();
        forged.steps[0] = PlanStep::new(plan.steps[0].invocation().clone(), ordinal);
        assert!(
            matches!(
                replay::replay(
                    &system,
                    &NativePlanOperations,
                    &mut rules,
                    &forged,
                    PlanLengths::new(1, 1).unwrap(),
                    ObjectiveKind::StepSum
                ),
                Err(PlanSearchError::ReplayFailed { step: 0, .. })
            ),
            "ordinal {ordinal:?} must not select the recorded post-state"
        );
    }
    // Ordinals 0 and 3 both reach value1. Removing just ordinal3 must
    // still break closure rather than being covered by ordinal0's state.
    let fault = PlanFault::DropSuccessor {
        entry: 0,
        successor: 3,
    };
    let tampered = run(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        Some(&fault),
    )
    .expect("a rejected certificate remains an honest feasible result");
    assert!(!tampered.certified);
    assert_eq!(
        tampered
            .certificate
            .expect("a certificate rejection")
            .outcome,
        CertificateOutcome::Rejected {
            rule: CertificateRule::Closure,
            entry: 0
        }
    );
}

/// An ordinal on a single-outcome invocation, or a receiver of another
/// admitted model member, cannot replay as the recorded native invocation.
#[test]
#[trace("FSpec-FR-650", "FSpec-FR-804")]
fn native_replay_refuses_single_outcome_ordinals_and_wrong_receivers() {
    use fsl_engine_plan::plan_search::replay;
    let world = native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,1]; object Counter { number: ValueRange; operation settle() modifies self.number; } object Other { number: ValueRange; } population counters: Counter;",
        "post Settles using v on M::Counter::settle { self.number = 1 }\n",
        &[("c",json!({"number":{"integer":"0"}}))]);
    let system = world_system(&world);
    let mut rules = Counter::new(&world, &system, 1);
    rules.value_field = "number";
    rules.native = Some(native_order(&system, &["settle"]).into());
    let result = run(
        &mut rules,
        &system,
        (1, 1),
        PlanSearchLimits::default(),
        None,
    )
    .expect("the single-outcome plan replays");
    assert_eq!(result.status, PlanStatus::Optimal);
    let plan = result.plan.expect("a reported plan");
    assert_eq!(plan.steps[0].outcome_ordinal(), None);
    let mut ordinal = plan.clone();
    ordinal.steps[0] = PlanStep::new(plan.steps[0].invocation().clone(), Some(0));
    assert!(
        matches!(
            replay::replay(
                &system,
                &NativePlanOperations,
                &mut rules,
                &ordinal,
                PlanLengths::new(1, 1).unwrap(),
                ObjectiveKind::StepSum
            ),
            Err(PlanSearchError::ReplayFailed { step: 0, .. })
        ),
        "single-outcome invocations require an absent ordinal"
    );
    let mut receiver: serde_json::Value = serde_json::from_str(
        plan.steps[0]
            .receiver()
            .expect("an object operation has a receiver"),
    )
    .unwrap();
    receiver["object_type"]["original"]["node"] = json!("ix://test/native-plan/Other");
    receiver["universe"]["path"][2] = json!("ix://test/native-plan/Other");
    let invocation = ModelTransition::new(
        plan.steps[0].operation().to_owned(),
        Some(receiver.to_string()),
        plan.steps[0].arguments().to_vec(),
        filament_canonical::Limits::new(4096),
    )
    .expect("the forged foreign receiver remains canonical typed JSON");
    let mut foreign = plan.clone();
    foreign.steps[0] = PlanStep::new(invocation, None);
    assert!(
        matches!(
            replay::replay(
                &system,
                &NativePlanOperations,
                &mut rules,
                &foreign,
                PlanLengths::new(1, 1).unwrap(),
                ObjectiveKind::StepSum
            ),
            Err(PlanSearchError::ReplayFailed { step: 0, .. })
        ),
        "a different model member cannot reuse Counter's invocation"
    );
}

/// The implicit outcome collection uses the caller's named retention size,
/// without publishing a partial sorted invocation or imposing a hidden cap.
#[test]
#[trace("FSpec-FR-801", "FR-1011-AC-2")]
fn native_outcome_collection_names_its_retained_value_limit() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl, NativeCandidateEvent, NativeCandidateVisit,
    };
    use fsl_eval::simulation::ExpansionLimit;
    let world = native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type ValueRange = Int[0,1]; object Counter { number: ValueRange; operation choose(): Boolean modifies self.number; } population counters: Counter;",
        "", &[("c",json!({"number":{"integer":"0"}}))]);
    let collect = |bound| {
        let system = world_system(&world);
        system.share_evaluation_meter(ScalarLimits {
            value_occurrences: bound,
            ..UNLIMITED
        });
        let mut began = 0;
        let mut outcomes = Vec::new();
        let visit = system.visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["choose"]),
            None,
            &mut |event| {
                match event {
                    NativeCandidateEvent::Begin(_) => began += 1,
                    NativeCandidateEvent::Completed { state, outcome, .. } => {
                        outcomes.push((outcome, world.extra.domain.integer(state, "c", "number")));
                    }
                    NativeCandidateEvent::Disabled(_)
                    | NativeCandidateEvent::Undetermined { .. } => {
                        panic!("all four Boolean-result/post-state pairs are valid");
                    }
                }
                NativeCandidateControl::Continue
            },
        );
        let consumed = system
            .evaluation_meter()
            .consumed(LimitKind::ValueOccurrences);
        (visit, began, outcomes, consumed)
    };
    // Calibrate the real walk before exercising its exact boundary. This count
    // includes source evaluation as well as the retained outcome collection.
    let (visit, began, outcomes, complete_value_occurrences) = collect(UNLIMITED.value_occurrences);
    assert_eq!(began, 1);
    assert_eq!(
        visit.expect("the unlimited walk completes"),
        NativeCandidateVisit::Complete
    );
    let expected = [(Some(0), 0), (Some(1), 1), (Some(2), 0), (Some(3), 1)];
    assert_eq!(outcomes, expected);
    assert!(
        complete_value_occurrences > 1,
        "the four outcomes consume value occurrences"
    );
    eprintln!("native outcome collection value_occurrences = {complete_value_occurrences}");
    for bound in [complete_value_occurrences - 1, complete_value_occurrences] {
        let (visit, began, outcomes, consumed) = collect(bound);
        assert_eq!(began, 1);
        if bound < complete_value_occurrences {
            let fsl_eval::simulation::model::NativeCandidateError::Expansion(stop) =
                visit.expect_err("one fewer value occurrence refuses the full collection")
            else {
                panic!("the original collection, rather than its invocation key, must stop");
            };
            assert_eq!(stop.cause.code(), "resource_exhausted");
            assert_eq!(stop.cause.cause(), "insufficient-next-charge");
            assert_eq!(
                stop.limit,
                Some(ExpansionLimit::EvaluationMeter(LimitKind::ValueOccurrences))
            );
            assert_eq!(LimitKind::ValueOccurrences.as_str(), "value_occurrences");
            assert!(
                outcomes.is_empty(),
                "an incomplete collection publishes no partial sorted outcomes: {outcomes:?}"
            );
        } else {
            assert_eq!(
                visit.expect("the exact total size admits all outcomes"),
                NativeCandidateVisit::Complete
            );
            assert_eq!(outcomes, expected);
            assert_eq!(consumed, bound, "the exact measured boundary is sufficient");
        }
    }
}

/// Intercept the real source arithmetic at the first potential addition.
/// Every other rule remains the production source adapter's implementation.
struct CancelPotentialAdd<'a, 'c> {
    source: fsl_replay::plan_certificate::CheckedPlanReader<'a>,
    system: &'a ModelSystem<'a>,
    cancel: &'c Cancel,
    cause: CancelCause,
    reached: bool,
}

impl<'a> PlanRules for CancelPotentialAdd<'a, '_> {
    type StepKey = <fsl_replay::plan_certificate::CheckedPlanReader<'a> as PlanRules>::StepKey;
    fn direction(&self) -> Direction {
        self.source.direction()
    }
    fn objective_kind(&self) -> ObjectiveKind {
        self.source.objective_kind()
    }
    fn merges_prefixes(&self) -> bool {
        self.source.merges_prefixes()
    }
    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop> {
        self.source.step_key(step)
    }
    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        self.source.native_operations()
    }
    fn policy_count(&self) -> usize {
        self.source.policy_count()
    }
    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        self.source.policy_start(policy, state)
    }
    fn policy_elapsed<'step>(
        &mut self,
        policy: usize,
        step: &'step PlanStep,
    ) -> Result<std::borrow::Cow<'step, Rational>, RuleStop> {
        self.source.policy_elapsed(policy, step)
    }
    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        elapsed: &Rational,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop> {
        self.source.policy_advance(policy, monitor, elapsed, state)
    }
    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        plan: &PlanView<'_>,
        last: &ModelSimState,
    ) -> Result<bool, RuleStop> {
        self.source.policy_accepts(policy, monitor, plan, last)
    }
    fn goal(&mut self, plan: &PlanView<'_>) -> Result<bool, RuleStop> {
        self.source.goal(plan)
    }
    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Rational>, RuleStop> {
        self.source.step_cost(plan, index)
    }
    fn step_cost_typed(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<fsl_engine_plan::plan_search::StepTotal>, RuleStop> {
        self.source.step_cost_typed(plan, index)
    }
    fn extend_step_sum(
        &mut self,
        plan: &PlanView<'_>,
        total: &fsl_engine_plan::plan_search::StepTotal,
        cost: &fsl_engine_plan::plan_search::StepTotal,
    ) -> Result<Option<fsl_engine_plan::plan_search::StepTotal>, RuleStop> {
        self.source.extend_step_sum(plan, total, cost)
    }
    fn add_objective_values(
        &mut self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        self.reached = true;
        self.system.cancel_plan_with(self.cancel);
        self.cancel.cancel(self.cause);
        self.source.add_objective_values(left, right)
    }
    fn objective_offset(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.source.objective_offset(plan)
    }
    fn step_sum_objective(
        &mut self,
        plan: &PlanView<'_>,
        total: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        self.source.step_sum_objective(plan, total)
    }
    fn objective(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        self.source.objective(plan)
    }
    fn begin_replay(&mut self) {
        self.source.begin_replay();
    }
}

fn lambda_objective_world(objective: &str, types: &str) -> World {
    lambda_objective_world_for_goal(objective, types, "Reach.length >= 1", (0, 3))
}

fn lambda_objective_world_for_goal(
    objective: &str,
    types: &str,
    goal: &str,
    length_interval: (u64, u64),
) -> World {
    native_plan_world(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; type Amount = Int[0,3]; object Counter { number: Amount; operation inc() modifies self.number; } population counters: Counter;",
        &format!("{types}\npost Inc using v on M::Counter::inc {{ (pre(self.number) = 0 and self.number = 1) or (pre(self.number) = 1 and self.number = 2) or (pre(self.number) = 2 and self.number = 3) }}\ntype Lengths = Int[{},{}]; synthesis Reach using v grammar M::Counter domain Lengths {objective} satisfies {{ {goal} }};", length_interval.0, length_interval.1),
        &[("c",json!({"number":{"integer":"0"}}))],
    )
}

/// An original checked expression cannot be evaluated through a foreign
/// package owner, and the original fault is a method failure, not a result.
#[test]
#[trace("FR-1012-AC-19", "FR-755-AC-2")]
fn plan_expression_owner_fault_keeps_its_native_cause_through_search() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = lambda_objective_world("", "");
    let foreign = lambda_objective_world("", "");
    let system = world_system(&world);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let initial = system
        .try_initial()
        .expect("the genuine native initial state")
        .remove(0);
    {
        let mut rules =
            CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED)
                .expect("the original plan owner admits");
        assert!(!rules
            .goal(&PlanView {
                states: std::slice::from_ref(&initial),
                steps: &[],
                scenarios: &[],
                probability: None,
            })
            .expect("the same goal has a native Boolean under its actual owner"));
    }
    let mut rules =
        CheckedPlanReader::new(&foreign.package, synthesis, &system, vec![], UNLIMITED)
            .expect("the native reader reaches original expression evaluation");
    let cancel = Cancel::new();
    let result = search_source(
        &world,
        &system,
        &mut rules,
        PlanSearchRequest {
            lengths: PlanLengths::new(0, 3).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &cancel,
            fault: None,
        },
    );
    let Err(PlanSearchError::Fault(fault)) = result else {
        panic!("a foreign original owner is a native contract fault, never a cancellation or plan result");
    };
    assert_eq!(fault.stage(), "plan-terms");
    assert_eq!(
        fault.invariant(),
        "source-node-belongs-to-selected-synthesis"
    );
    assert_eq!(cancel.tripped(), None);
}

/// Cancellation must survive the new typed addition and offset paths as
/// requested/deadline cancellation, independently from named accounting stops.
#[test]
#[trace("FSpec-FR-801-AC-2", "FSpec-FR-801-AC-3", "FSpec-FR-802-AC-7")]
fn lambda_objective_arithmetic_distinguishes_cancellation_from_accounting() {
    use fsl_engine_plan::plan_search::StepTotal;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = lambda_objective_world_for_goal(
        "minimize Reach.steps.sum(s => convert<Cost>(0.10)) + 0.05",
        "type Cost = Decimal[0,10000;2,2;exact];",
        "Reach.length >= 1",
        (2, 2),
    );
    let system = world_system(&world);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let mut rules =
        CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED).unwrap();
    let result = search_source(
        &world,
        &system,
        &mut rules,
        PlanSearchRequest {
            lengths: fsl_analyze::plan_adapter::plan_lengths(synthesis).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal);
    assert!(result.certified);
    let certificate = result
        .certificate
        .as_ref()
        .expect("an optimality certificate");
    assert_eq!(certificate.kind, CertificateKind::Potential);
    assert_eq!(certificate.outcome, CertificateOutcome::Accepted);
    assert_eq!(
        result.objective,
        Some(Rational::new(Integer::from(1_i64), Integer::from(4_i64)).expect("one quarter"))
    );
    let plan = result.plan.unwrap();
    let first = PlanView {
        states: &plan.states[..2],
        steps: &plan.steps[..1],
        scenarios: &[],
        probability: None,
    };
    let cost = rules.step_cost_typed(&first, 0).unwrap().unwrap();
    let total = rules
        .extend_step_sum(&first, &StepTotal::from_rational(integer(0)), &cost)
        .unwrap()
        .unwrap();
    let second_cost = rules
        .step_cost_typed(&native_view(plan.view()), 1)
        .unwrap()
        .unwrap();
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        for operation in ["typed-add", "potential-add", "offset", "objective"] {
            system.share_evaluation_meter(UNLIMITED);
            let mut rules =
                CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED)
                    .unwrap();
            let cancel = Cancel::new();
            system.cancel_plan_with(&cancel);
            cancel.cancel(cause);
            let outcome = match operation {
                "typed-add" => rules
                    .extend_step_sum(&native_view(plan.view()), &total, &second_cost)
                    .map(|_| ()),
                "potential-add" => rules
                    .add_objective_values(&integer(2), &integer(7))
                    .map(|_| ()),
                "offset" => rules
                    .objective_offset(&native_view(plan.view()))
                    .map(|_| ()),
                "objective" => rules
                    .step_sum_objective(&native_view(plan.view()), &integer(0))
                    .map(|_| ()),
                _ => unreachable!(),
            };
            assert!(
                matches!(
                    outcome,
                    Err(RuleStop::Cancelled(actual)) if actual == cause
                ),
                "{operation}"
            );
        }
    }
    let accounting_limits = ScalarLimits {
        work_units: 0,
        ..UNLIMITED
    };
    system.share_evaluation_meter(accounting_limits);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        synthesis,
        &system,
        vec![],
        accounting_limits,
    )
    .unwrap();
    assert!(matches!(
        rules.add_objective_values(&integer(2), &integer(7)),
        Err(RuleStop::Accounting {
            counter: "work_units",
            value: 0
        })
    ));
    let world = lambda_objective_world_for_goal(
        "minimize Reach.steps.sum(s => convert<Cost>(0.10)) + 0.05",
        "type Cost = Decimal[0,10000;2,2;exact];",
        "Reach.final.number = 3",
        (0, 3),
    );
    let system = world_system(&world);
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        system.share_evaluation_meter(UNLIMITED);
        let cancel = Cancel::new();
        let source = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![],
            UNLIMITED,
        )
        .unwrap();
        let mut rules = CancelPotentialAdd {
            source,
            system: &system,
            cancel: &cancel,
            cause,
            reached: false,
        };
        let result = search_source(
            &world,
            &system,
            &mut rules,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 3).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &cancel,
                fault: None,
            },
        )
        .unwrap();
        assert!(
            rules.reached,
            "the real potential addition must be reached before cancellation"
        );
        assert_eq!(result.status, PlanStatus::Incomplete);
        assert!(matches!(
            result.cause,
            Some(PlanStopCause::Cancelled(actual)) if actual == cause
        ));
        assert!(!result.certified);
        assert!(result.certificate.is_none());
        assert_eq!(
            result.plan.unwrap().steps.len(),
            3,
            "an admissible goal was found before certificate construction was cancelled"
        );
    }
}

/// The checker recomputes a negative-cost prefix rather than trusting the
/// recorded total in a closure node without cost dominance.
#[test]
#[trace("FSpec-FR-802-AC-4", "FSpec-FR-650")]
fn lambda_objective_certificate_rejects_a_forged_accumulated_total() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = lambda_objective_world("minimize Reach.steps.sum(s => -2) + 7", "");
    let system = world_system(&world);
    for forged in [false, true] {
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![],
            UNLIMITED,
        )
        .unwrap();
        let fault = PlanFault::ForgeAccumulated {
            entry: 1,
            value: integer(999),
        };
        let result = search_source(
            &world,
            &system,
            &mut rules,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 3).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: forged.then_some(&fault),
            },
        )
        .unwrap();
        if forged {
            assert!(!result.certified);
            assert_eq!(
                result.certificate.unwrap().outcome,
                CertificateOutcome::Rejected {
                    rule: CertificateRule::Closure,
                    entry: 0
                }
            );
        } else {
            assert_eq!(result.status, PlanStatus::Optimal);
            assert_eq!(result.objective, Some(integer(1)));
            assert_eq!(
                result.certificate.unwrap().outcome,
                CertificateOutcome::Accepted
            );
        }
    }
}

/// A potential with an initial value that omits or doubles the constant
/// offset cannot certify the independently recomputed source objective.
#[test]
#[trace("FSpec-FR-802-AC-1", "FSpec-FR-650")]
fn lambda_objective_certificate_rejects_a_forged_initial_offset() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = lambda_objective_world("minimize Reach.steps.sum(s => 2) + 7", "");
    let system = world_system(&world);
    for (forged, rule) in [
        (-5, CertificateRule::Initial),
        (9, CertificateRule::Descent),
    ] {
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![],
            UNLIMITED,
        )
        .unwrap();
        let fault = PlanFault::ForgeInitialValue {
            value: integer(forged),
        };
        let result = search_source(
            &world,
            &system,
            &mut rules,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 3).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: Some(&fault),
            },
        )
        .unwrap();
        assert!(!result.certified);
        assert_eq!(
            result.certificate.unwrap().outcome,
            CertificateOutcome::Rejected { rule, entry: 0 }
        );
    }
}

/// A complete-plan-dependent summand remains a general objective; length
/// and final-value objectives retain their actual classification and proof.
#[test]
#[trace("FSpec-FR-802-AC-1", "FSpec-FR-802-AC-6")]
fn lambda_objective_classification_preserves_whole_plan_terms_and_default_length() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for (objective, kind, expected, certificate, length) in [
        ("", ObjectiveKind::StepSum, 1, CertificateKind::Potential, 1),
        (
            "maximize Reach.final.number",
            ObjectiveKind::General,
            3,
            CertificateKind::Closure,
            3,
        ),
        (
            "maximize Reach.steps.sum(s => Reach.length)",
            ObjectiveKind::General,
            9,
            CertificateKind::Closure,
            3,
        ),
    ] {
        let world = lambda_objective_world(objective, "");
        let system = world_system(&world);
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![],
            UNLIMITED,
        )
        .unwrap();
        assert_eq!(rules.objective_kind(), kind);
        let result = search_source(
            &world,
            &system,
            &mut rules,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 3).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .unwrap();
        assert_eq!(result.status, PlanStatus::Optimal);
        assert_eq!(result.objective, Some(integer(expected)));
        assert_eq!(result.plan.unwrap().steps.len(), length);
        let proof = result.certificate.unwrap();
        assert_eq!(proof.kind, certificate);
        assert_eq!(proof.outcome, CertificateOutcome::Accepted);
    }
}

// An operation's `pre` and `post` clauses are members of the declaring type
// (`Counter/<clause name>`, FR-710, FSpec FR-154-AC-12), so each clause name
// is used once in `Counter`.
const POLICY_DIAMOND_MODEL: &str = r#"language "ix:native" edition "1-draft";
domain "test/native-plan";
object Counter {
  number: Int[0,4];
  operation right() modifies self.number { pre RightPre { self.number = 0 }; post RightPost { self.number = 1 }; }
  operation left() modifies self.number { pre LeftPre { self.number = 0 }; post LeftPost { self.number = 2 }; }
  operation combine() modifies self.number { pre CombinePre { self.number = 1 or self.number = 2 }; post CombinePost { self.number = 3 }; }
  operation settle() modifies self.number { pre SettlePre { self.number = 3 }; post SettlePost { self.number = 4 }; }
}
population counters: Counter;
"#;

// A mixed unit/imported case retains the existing unit-contract regression.
const POLICY_DIAMOND_CONTRACTS: &str = r#"
pre RightStart using v on M::Counter::right { self.number = 0 }
post RightNext using v on M::Counter::right { self.number = 1 }
pre LeftStart using v on M::Counter::left { self.number = 0 }
post LeftNext using v on M::Counter::left { self.number = 2 }
pre CombineBranch using v on M::Counter::combine { self.number = 1 or self.number = 2 }
post CombineNext using v on M::Counter::combine { self.number = 3 }
pre SettleJoined using v on M::Counter::settle { self.number = 3 }
post SettleNext using v on M::Counter::settle { self.number = 4 }
"#;

/// Each plan retains its selected source after all operation anchors are keyed.
#[test]
#[trace("FR-400-AC-74")]
fn plan_time_references_keep_each_original_source_after_lowering() {
    let other = POLICY_DIAMOND_MODEL.replacen(
        "domain \"test/native-plan\";",
        "domain \"test/other-native-plan\";",
        1,
    );
    let sources = [
        ("first-time-source-model", POLICY_DIAMOND_MODEL),
        ("second-time-source-model", other.as_str()),
    ]
    .map(|(identity, text)| {
        fsl_cst::diagnostic::read_source(
            fsl_foundation::SourceIdentity::new("test", identity),
            &format!("{identity}.fsl"),
            text.as_bytes(),
            fsl_cst::SyntaxLimits::default().source_bytes,
        )
        .expect("the original authored model source admits")
    });
    let packages = fsl_model_intake::package_input_from_sources([
        ("test/native-plan", &sources[0]),
        ("test/other-native-plan", &sources[1]),
    ])
    .expect("the two distinct native model artifacts compile");
    let graph = crate::shared_world::declarations(
        r#"language "ix:native" edition "1-draft";
profile t = "filament.temporal.complete/v1";
model M = "test/native-plan";
model N = "test/other-native-plan";
dimension Time; unit ms : Time = rational(1,1);
time M tick M::Counter::right period 5 ms unit ms;
time N tick N::Counter::right period 7 ms unit ms;
type Lengths = Int[0,0];
synthesis First using t grammar M::Counter domain Lengths satisfies { true };
synthesis Second using t grammar N::Counter domain Lengths satisfies { true };"#,
        &crate::shared_world::UnitSource {
            authority: "test",
            identity: "plan-time-source-unit",
            path: "plan-time-source-unit.fsl",
        },
        "plan-time-source-unit",
        &packages,
        crate::shared_world::OperationClauses::Parsed,
        Vec::new(),
    )
    .expect("the unit assembles with its original native models")
    .check(
        filament_semantic_value::checking::CheckMode::Linked,
        Default::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the unit checks with distinct model time sources");
    let package = fsl_package::CheckedPackage::link(graph);
    for (name, model) in [("First", "M"), ("Second", "N")] {
        let synthesis = package
            .checker_record()
            .syntheses()
            .iter()
            .find(|synthesis| synthesis.name() == name)
            .expect("the original synthesis is present");
        let time = synthesis.plan_facts().unwrap().time_source().unwrap();
        let native = package
            .checked()
            .time_sources()
            .iter()
            .find(|native| native.model() == model)
            .expect("the selected native model time source is present");
        assert_eq!(time, native);
        assert!(time.tick_operation_anchor().is_some());
    }
}

/// Tick elapsed preparation uses its original full operation identity and
/// funded exact period; other native operations retain zero elapsed.
#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-19", "FSpec-FR-808-AC-1")]
#[trace("FR-400-AC-74")]
fn native_tick_plan_preparation_keeps_original_period_accounting_and_cancellation() {
    use filament_exact::LimitKind;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for period in [
        "5",
        "100000000000000000000000000000000000000000000000000000000000000000000",
    ] {
        let world = native_plan_world_with_profile(
            POLICY_DIAMOND_MODEL,
            &format!("dimension Time; unit ms : Time = rational(1,1); time M tick M::Counter::right period {period} ms unit ms; type Lengths = Int[1,1]; synthesis Reach using t grammar M::Counter domain Lengths satisfies {{ Reach.elapsed = {period} ms }};"),
            "filament.temporal.complete/v1",
            &[],
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        let initial = system
            .try_initial()
            .expect("native initial state")
            .remove(0);
        let synthesis = &world.package.checker_record().syntheses()[0];
        let time: &filament_checked::model::timed::CheckedTimeSourceRef = synthesis
            .plan_facts()
            .expect("the original plan metadata")
            .time_source()
            .expect("the original native time source");
        let native = world
            .package
            .checked()
            .time_sources()
            .iter()
            .find(|native| native.model_node() == time.model_node())
            .expect("the owning package's exact native time-source join");
        assert_eq!(time.model(), native.model());
        assert_eq!(time.model_node(), native.model_node());
        assert_eq!(time.source(), native.source());
        assert_eq!(time.unit(), native.unit());
        assert_eq!(time.unit_node(), native.unit_node());
        assert_eq!(time.time_dimension(), native.time_dimension());
        assert_eq!(time.tick_operation_key(), native.tick_operation_key());
        assert_eq!(time.tick_operation_anchor(), native.tick_operation_anchor());
        let selector =
            CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED).unwrap();
        let operations = selector
            .native_operations()
            .expect("actual declared operations");
        let mut candidates = Vec::new();
        system
            .visit_plan_candidates(&initial, &operations, None, &mut |event| {
                match event {
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        outcome,
                    } => {
                        let name = selector
                            .operation_name(transition)
                            .expect("declared native operation")
                            .to_owned();
                        let step = PlanStep::from_native(
                            transition.clone(),
                            outcome,
                            receiver,
                            arguments,
                            &system,
                        )
                        .expect("original native step");
                        candidates.push((name, step, state.clone()));
                    }
                    Event::Undetermined { outcome, .. } => {
                        panic!("native setup must decide: {outcome:?}")
                    }
                    Event::Begin(_) | Event::Disabled(_) => {}
                }
                Control::Continue
            })
            .expect("actual native successor relation");
        assert_eq!(candidates.len(), 2, "right and left are both enabled");
        for (name, step, post) in candidates {
            let request_cancel = Cancel::new();
            system.cancel_plan_with(&request_cancel);
            let prefix = PlanView {
                states: std::slice::from_ref(&initial),
                steps: &[],
                scenarios: &[],
                probability: None,
            };
            let mut reader =
                CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED)
                    .unwrap();
            let prepared = reader
                .prepare_step(&prefix, &step, &post)
                .unwrap()
                .expect("native timed step");
            assert!(prepared.delay().is_zero(), "tick time is not a dense delay");
            let paid = preparation_totals(&system);
            let completed_states = [initial.clone(), post.clone()];
            let completed = PlanView {
                states: &completed_states,
                steps: std::slice::from_ref(&prepared),
                scenarios: &[],
                probability: None,
            };
            assert_eq!(
                reader
                    .goal(&completed)
                    .expect("original native elapsed goal"),
                name == "right"
            );
            assert!(
                paid.0 > 0,
                "actual full tick identity comparison is metered"
            );
            let mut reader = CheckedPlanReader::new(
                &world.package,
                synthesis,
                &system,
                vec![],
                ScalarLimits {
                    work_units: 0,
                    ..UNLIMITED
                },
            )
            .unwrap();
            assert!(matches!(
                reader.prepare_step(&prefix, &step, &post),
                Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
                    if original.limit_kind == LimitKind::WorkUnits && original.limit == 0 && original.consumed == 0
            ));
            assert_eq!(preparation_totals(&system), (0, 0));
            if name == "right" && period.len() > 2 {
                assert!(
                    paid.1 > 0,
                    "the large original period owns native integer storage"
                );
                let mut reader = CheckedPlanReader::new(
                    &world.package,
                    synthesis,
                    &system,
                    vec![],
                    ScalarLimits {
                        result_units: 0,
                        ..UNLIMITED
                    },
                )
                .unwrap();
                assert!(matches!(
                    reader.prepare_step(&prefix, &step, &post),
                    Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
                        if original.limit_kind == LimitKind::ResultUnits && original.limit == 0 && original.consumed == 0
                ));
                assert_eq!(preparation_totals(&system).1, 0);
            }
            for cause in [CancelCause::Requested, CancelCause::Deadline] {
                let cancel = Cancel::new();
                system.cancel_plan_with(&cancel);
                let mut reader =
                    CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED)
                        .unwrap();
                cancel.cancel(cause);
                assert!(
                    matches!(reader.prepare_step(&prefix, &step, &post), Err(RuleStop::Cancelled(actual)) if actual == cause)
                );
                assert_eq!(preparation_totals(&system), (0, 0));
            }
        }
    }
}

fn positive_policy_world(formula: &str) -> World {
    policy_diamond_world(formula, true)
}

fn plan_tail_world(profile: &str, terminal: bool, formula: &str) -> World {
    let maximum = if terminal { 1 } else { 2 };
    let model = format!(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; \
         object Counter {{ number: Int[0,2]; operation inc() modifies self.number {{ \
         pre Enabled {{ self.number < {maximum} }}; \
         post Advanced {{ (pre(self.number) = 0 and self.number = 1) \
         or (pre(self.number) = 1 and self.number = 2) }}; }} }} \
         population counters: Counter;"
    );
    native_plan_world_with_profile(
        &model,
        "type Lengths = Int[1,1]; synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };",
        profile,
        &[model_world::Clause { activation: "on origin", formula }],
        &[("c", json!({"number":{"integer":"0"}}))],
    )
}

/// A plan's counted final-state stutter is independent of model terminality
/// and of the closed finite boundary used for bounded model behaviours.
#[test]
#[trace("FR-1012-AC-15")]
fn step_profile_plan_tails_keep_counting_through_search_replay_and_certification() {
    use fsl_eval::simulation::model::{read_clause, ClauseReading};
    use fsl_eval::simulation::model::{NativeCandidateControl, NativeCandidateEvent};
    use fsl_replay::plan_certificate::CheckedPlanReader;

    for profile in [model_world::INFINITE, model_world::BOUNDED] {
        for terminal in [false, true] {
            for (formula, kept, bounded_model_holds) in [
                ("always[0,4] holds(c.number >= 0)", true, false),
                ("eventually[0,4] holds(c.number = 2)", false, false),
                (
                    "capture n: Int[0,2] = c.number; eventually[0,4] holds(c.number > n)",
                    true,
                    true,
                ),
                (
                    "capture n: Int[0,2] = c.number; always[0,4] holds(c.number = n)",
                    false,
                    false,
                ),
            ] {
                let world = plan_tail_world(profile, terminal, formula);
                let system = world_system(&world);
                let synthesis = &world.package.checker_record().syntheses()[0];
                let node = &world.package.checked().temporal_clauses()[0];
                let mut rules = CheckedPlanReader::new(
                    &world.package,
                    synthesis,
                    &system,
                    vec![node],
                    UNLIMITED,
                )
                .expect("the step-profile policy has a plan consumer");
                let result = search_source_with(
                    &world,
                    &system,
                    &mut rules,
                    vec![node],
                    UNLIMITED,
                    PlanSearchRequest {
                        lengths: PlanLengths::new(1, 1).unwrap(),
                        limits: PlanSearchLimits::default(),
                        cancel: &Cancel::new(),
                        fault: None,
                    },
                )
                .expect("search, native replay and independent checking finish");
                assert_eq!(
                    result.status,
                    if kept {
                        PlanStatus::Optimal
                    } else {
                        PlanStatus::Infeasible
                    },
                    "{profile} terminal={terminal}: {formula}"
                );
                assert!(result.certified, "{profile} terminal={terminal}: {formula}");
                let proof = result
                    .certificate
                    .expect("a complete search needs a certificate");
                assert_eq!(proof.outcome, CertificateOutcome::Accepted);
                assert_eq!(
                    proof.kind,
                    if kept {
                        CertificateKind::Potential
                    } else {
                        CertificateKind::Closure
                    }
                );
                if kept {
                    let plan = result.plan.expect("the kept one-step plan is replayed");
                    assert_eq!(plan.steps.len(), 1);
                    let mut has_successor = false;
                    system.visit_plan_candidates(
                        plan.states.last().unwrap(),
                        &rules.native_operations().expect("native grammar operations"),
                        None,
                        &mut |event| {
                            match event {
                                NativeCandidateEvent::Completed { .. } => has_successor = true,
                                NativeCandidateEvent::Undetermined { outcome, .. } => {
                                    panic!("terminality must be decided by the native grammar: {outcome:?}");
                                }
                                NativeCandidateEvent::Begin(_) | NativeCandidateEvent::Disabled(_) => {}
                            }
                            NativeCandidateControl::Continue
                        },
                    ).expect("the original native grammar relation is complete");
                    assert_eq!(
                        !has_successor, terminal,
                        "{profile}: native plan terminality"
                    );
                    let model_reading = read_clause(
                        &system,
                        node,
                        &plan.states,
                        true,
                        &mut system.evaluation_meter(),
                    )
                    .unwrap();
                    assert_eq!(
                        model_reading,
                        if profile == model_world::BOUNDED && !bounded_model_holds {
                            ClauseReading::Violated
                        } else {
                            ClauseReading::Holds
                        },
                        "generic model closure must retain its own boundary"
                    );
                } else {
                    assert!(result.plan.is_none());
                }
            }
        }
    }
}

/// Rejected certificates and exhausted search bounds never turn into proved
/// optimality or infeasibility on the newly admitted profile route.
#[test]
#[trace("FR-1012-AC-15", "FR-1011-AC-1", "FR-755-AC-2")]
fn step_profile_plan_tails_preserve_certificate_demotion_and_named_limits() {
    use fsl_replay::plan_certificate::CheckedPlanReader;

    for profile in [model_world::INFINITE, model_world::BOUNDED] {
        for kept in [false, true] {
            let formula = if kept {
                "always[0,4] holds(c.number >= 0)"
            } else {
                "eventually[0,4] holds(c.number = 2)"
            };
            let world = plan_tail_world(profile, false, formula);
            let system = world_system(&world);
            let synthesis = &world.package.checker_record().syntheses()[0];
            let node = &world.package.checked().temporal_clauses()[0];
            for tamper in [false, true] {
                let mut rules = CheckedPlanReader::new(
                    &world.package,
                    synthesis,
                    &system,
                    vec![node],
                    UNLIMITED,
                )
                .unwrap();
                let fault = PlanFault::DropSuccessor {
                    entry: 0,
                    successor: 0,
                };
                let result = search_source_with(
                    &world,
                    &system,
                    &mut rules,
                    vec![node],
                    UNLIMITED,
                    PlanSearchRequest {
                        lengths: PlanLengths::new(1, 1).unwrap(),
                        limits: if tamper {
                            PlanSearchLimits::default()
                        } else {
                            limited(PlanLimit::MaxWork, 1)
                        },
                        cancel: &Cancel::new(),
                        fault: tamper.then_some(&fault),
                    },
                )
                .unwrap();
                assert!(!result.certified);
                if tamper {
                    assert_eq!(
                        result.status,
                        if kept {
                            PlanStatus::Feasible
                        } else {
                            PlanStatus::Incomplete
                        }
                    );
                    assert_eq!(
                        result.certificate.unwrap().outcome,
                        CertificateOutcome::Rejected {
                            rule: CertificateRule::Closure,
                            entry: 0
                        }
                    );
                    assert_eq!(result.plan.is_some(), kept);
                } else {
                    assert_eq!(result.status, PlanStatus::Incomplete);
                    assert!(
                        matches!(result.cause, Some(PlanStopCause::LimitReached { ref setting, .. }) if setting == "plan_search.max_work")
                    );
                    assert!(result.certificate.is_none());
                }
            }
        }
    }
}

/// A natively valid, independently certified one-step candidate still fails
/// replay when the requested policy excludes its post-state.
#[test]
#[trace("FR-1012-AC-15")]
fn step_profile_plan_tails_reject_a_policy_breaking_reported_candidate() {
    use fsl_replay::plan_certificate::CheckedPlanReader;

    for profile in [model_world::INFINITE, model_world::BOUNDED] {
        let world = native_plan_world_with_profile(
            POLICY_DIAMOND_MODEL,
            "type Lengths = Int[1,1]; synthesis Reach using v grammar M::Counter domain Lengths maximize Reach.final.number satisfies { true };",
            profile,
            &[model_world::Clause { activation: "on origin", formula: "always[0,4] holds(c.number != 2)" }],
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        let synthesis = &world.package.checker_record().syntheses()[0];
        let node = &world.package.checked().temporal_clauses()[0];
        let mut unrestricted =
            CheckedPlanReader::new(&world.package, synthesis, &system, vec![], UNLIMITED).unwrap();
        let candidate = search_source(
            &world,
            &system,
            &mut unrestricted,
            PlanSearchRequest {
                lengths: PlanLengths::new(1, 1).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .unwrap();
        assert_eq!(candidate.status, PlanStatus::Optimal);
        assert!(candidate.certified);
        assert_eq!(candidate.objective, Some(integer(2)));
        let steps = candidate
            .plan
            .expect("the unrestricted candidate replays")
            .steps;
        assert_eq!(steps.len(), 1);
        let fault = PlanFault::ReportPlan(
            steps
                .iter()
                .map(|step| {
                    fsl_engine_plan::plan_search::replay::operation_name(&system, step.invocation())
                        .expect("the native candidate retains its operation identity")
                        .to_owned()
                })
                .collect(),
        );
        let mut restricted =
            CheckedPlanReader::new(&world.package, synthesis, &system, vec![node], UNLIMITED)
                .unwrap();
        let error = search_source_with(
            &world,
            &system,
            &mut restricted,
            vec![node],
            UNLIMITED,
            PlanSearchRequest {
                lengths: PlanLengths::new(1, 1).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: Some(&fault),
            },
        )
        .expect_err("the requested policy rejects the substituted candidate");
        assert!(
            matches!(error, PlanSearchError::ReplayRejected(_)),
            "{error:?}"
        );
    }
}

fn policy_diamond_world(formula: &str, unit_contracts: bool) -> World {
    let contracts = if unit_contracts {
        POLICY_DIAMOND_CONTRACTS
    } else {
        ""
    };
    native_plan_world_with_clauses(POLICY_DIAMOND_MODEL,
        &format!("{contracts}\ntype Lengths = Int[0,3]; synthesis Reach using t grammar M::Counter domain Lengths satisfies {{ forall(c in Reach.final.counters: c.number = 4) }};\n"),
        &[model_world::Clause { activation: "on origin", formula }],
        &[("c", json!({"number":{"integer":"0"}}))])
}

/// Inline requires disable operations before their states, and inline ensures
/// admit only their exact post-states, independently of the synthesis goal.
#[test]
#[trace("FR-1012-AC-19", "FR-262-AC-14")]
fn imported_operation_contracts_enforce_preconditions_and_exact_poststates() {
    use filament_exact::{ChargePoint, LimitKind};
    use fsl_eval::automaton::PolicyStateError;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event, NativeCandidateVisit,
    };
    let world = policy_diamond_world("always holds(c.number >= 0)", false);
    let system = world_system(&world);
    let order = native_order(&system, &["right", "left", "combine", "settle"]);
    let operations = system.operations();
    let mut pending = vec![system
        .try_initial()
        .expect("the fixture native initial domain constructs")[0]
        .clone()];
    let mut seen = std::collections::BTreeSet::new();
    while let Some(state) = pending.pop() {
        let before = world.extra.domain.integer(&state, "c", "number");
        if !seen.insert(before) {
            continue;
        }
        let mut completed = Vec::new();
        let mut disabled = Vec::new();
        let name = |transition: &ModelTransition| {
            operations
                .iter()
                .find(|(_, _, text)| *text == transition.operation())
                .unwrap()
                .1
                .to_owned()
        };
        system
            .visit_plan_candidates(&state, &order, None, &mut |event| {
                match event {
                    Event::Completed {
                        transition, state, ..
                    } => {
                        completed.push((
                            name(transition),
                            world.extra.domain.integer(state, "c", "number"),
                        ));
                        pending.push(state.clone());
                    }
                    Event::Disabled(transition) => disabled.push(name(transition)),
                    Event::Undetermined { outcome, .. } => {
                        panic!("inline scalar contract must decide: {outcome:?}")
                    }
                    Event::Begin(_) => {}
                }
                Control::Continue
            })
            .unwrap();
        completed.sort();
        disabled.sort();
        let expected = match before {
            0 => vec![("left".to_owned(), 2), ("right".to_owned(), 1)],
            1 | 2 => vec![("combine".to_owned(), 3)],
            3 => vec![("settle".to_owned(), 4)],
            4 => vec![],
            other => panic!("unexpected inline post-state {other}"),
        };
        assert_eq!(completed, expected, "pre-state {before}");
        let expected_disabled: Vec<_> = ["combine", "left", "right", "settle"]
            .into_iter()
            .filter(|operation| !expected.iter().any(|(name, _)| name == operation))
            .map(str::to_owned)
            .collect();
        assert_eq!(disabled, expected_disabled, "pre-state {before}");
    }
    assert_eq!(seen.into_iter().collect::<Vec<_>>(), [0, 1, 2, 3, 4]);
    let start = system.try_initial().unwrap().remove(0);
    // Invocation identity is funded before the operation callback.
    system.share_evaluation_meter(UNLIMITED);
    let mut at_operation = None;
    let visited = system
        .visit_plan_candidates(&start, &order, None, &mut |event| {
            assert!(matches!(event, Event::Begin(_)));
            at_operation = Some(system.evaluation_meter().consumed(LimitKind::WorkUnits));
            Control::Stop
        })
        .unwrap();
    assert_eq!(visited, NativeCandidateVisit::Stopped);
    let at_operation = at_operation.expect("the first admitted operation was reached");
    assert!(at_operation > 0);
    system.share_evaluation_meter(ScalarLimits {
        work_units: 0,
        ..UNLIMITED
    });
    let stopped = system
        .visit_plan_candidates(&start, &order, None, &mut |_| {
            panic!("identity stopped first")
        })
        .unwrap_err();
    let NativeCandidateError::Identity(PolicyStateError::Accounting(identity)) = stopped else {
        panic!("expected the original candidate identity stop: {stopped:?}");
    };
    assert_eq!(identity.limit_kind, LimitKind::WorkUnits);
    assert_eq!(identity.limit, 0);
    assert_eq!(identity.consumed, 0);
    assert_eq!(identity.next_charge, Integer::from(75_u64));
    assert_eq!(identity.charge_point, ChargePoint::ModelCandidate);

    system.share_evaluation_meter(ScalarLimits {
        work_units: at_operation,
        ..UNLIMITED
    });
    let mut began = false;
    let stopped = system
        .visit_plan_candidates(&start, &order, None, &mut |event| {
            assert!(matches!(event, Event::Begin(_)));
            began = true;
            Control::Continue
        })
        .unwrap_err();
    assert!(began);
    let NativeCandidateError::Expansion(stopped) = stopped else {
        panic!("expected the original expansion stop: {stopped:?}");
    };
    assert_eq!(
        stopped.limit,
        Some(fsl_eval::simulation::ExpansionLimit::EvaluationMeter(
            filament_exact::LimitKind::WorkUnits
        ))
    );
    assert_eq!(
        system.evaluation_meter().consumed(LimitKind::WorkUnits),
        at_operation
    );
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        system.share_evaluation_meter(UNLIMITED);
        let cancel = Cancel::new();
        let stopped = system
            .visit_plan_candidates(&start, &order, Some(&cancel), &mut |event| {
                assert!(matches!(event, Event::Begin(_)));
                cancel.cancel(cause);
                Control::Continue
            })
            .unwrap_err();
        assert!(
            matches!(stopped, NativeCandidateError::Cancelled(original) if original == cause),
            "expected the original cancellation stop: {stopped:?}"
        );
        assert_eq!(
            system.evaluation_meter().consumed(LimitKind::WorkUnits),
            at_operation
        );
        assert_eq!(system.plan_cancel_cause(), Some(cause));
    }
}

/// An inherited operation uses its actual declaring owner and typed receiver,
/// reference/integer arguments and result, alongside ordinary unit contracts.
#[test]
#[trace("FSpec-FR-800")]
fn imported_operation_contracts_bind_inherited_arguments_and_result() {
    use filament_exact::Value;
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let world = finite_argument_world(r#"language "ix:native" edition "1-draft";
domain "test/native-plan";
type Amount = Int[0,1];
object Base {
  number: Int[0,1];
  operation choose(target: Base, amount: Amount): Boolean modifies self.number {
    pre Start { target = self and amount = 1 and self.number = 0 };
    post Next { self.number = amount and pre(self.number) = 0 and result };
  }
}
object Counter extends Base {
  operation stay(target: Base, amount: Amount): Boolean modifies self.number {
    pre Start { target = self and amount = 0 and self.number = 0 };
    post Next { self.number = amount and not result };
  }
}
population counters: Counter;
"#, "Counter", "counters",
        "pre UnitArgument using v on M::Counter::choose { amount >= 0 }\npost UnitResult using v on M::Counter::choose { result }",
        &[("counters", "Counter", &[("c", json!({"number":{"integer":"0"}})),
            ("d", json!({"number":{"integer":"0"}}))])]);
    let system = ModelSystem::new(
        world
            .subject_populations(&[("counters", &["c", "d"])], UNLIMITED)
            .simulation,
    )
    .unwrap();
    let operations = system.operations();
    let mut completed = Vec::new();
    system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &native_order(&system, &["choose", "stay"]),
            None,
            &mut |event| {
                match event {
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        ..
                    } => {
                        let operation = operations
                            .iter()
                            .find(|(_, _, text)| *text == transition.operation())
                            .unwrap()
                            .1;
                        let [Value::Reference(target), Value::Integer(amount)] = arguments else {
                            panic!("actual admitted reference and integer arguments");
                        };
                        assert_eq!(target, receiver);
                        let expected: i64 = if operation == "choose" { 1 } else { 0 };
                        assert_eq!(amount.to_string(), expected.to_string());
                        let object = state
                            .state()
                            .populations
                            .values()
                            .find_map(|objects| objects.get(receiver.object().as_str()))
                            .unwrap();
                        let Some(Value::Integer(number)) = object.fields.values().next() else {
                            panic!("the inherited integer field is present");
                        };
                        assert_eq!(number.to_string(), expected.to_string());
                        assert_eq!(
                            state.reached_by().unwrap().result.as_deref(),
                            Some(if operation == "choose" {
                                r#"{"type":"boolean","value":true}"#
                            } else {
                                r#"{"type":"boolean","value":false}"#
                            })
                        );
                        completed
                            .push((operation.to_owned(), receiver.object().as_str().to_owned()));
                    }
                    Event::Undetermined { outcome, .. } => {
                        panic!("typed operation contract must decide: {outcome:?}")
                    }
                    Event::Begin(_) | Event::Disabled(_) => {}
                }
                Control::Continue
            },
        )
        .unwrap();
    completed.sort();
    assert_eq!(
        completed,
        [
            ("choose".to_owned(), "c".to_owned()),
            ("choose".to_owned(), "d".to_owned()),
            ("stay".to_owned(), "c".to_owned()),
            ("stay".to_owned(), "d".to_owned())
        ]
    );
}

/// Different past witnesses survive a native diamond; equal obligations merge
/// and retain the earlier declared branch. Replay/checking reconstruct both.
#[test]
#[trace("FSpec-FR-803-AC-3")]
fn positive_source_policies_preserve_witnesses_and_canonical_native_order() {
    assert_policy_diamond(true);
}

/// Inline contracts alone preserve exact branches, states and independent proof.
#[test]
#[trace("FSpec-FR-803-AC-3")]
fn imported_operation_contracts_preserve_diamond_witnesses_and_proof() {
    assert_policy_diamond(false);
}

fn assert_policy_diamond(unit_contracts: bool) {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for (formula, expected) in [
        ("eventually[0,3] holds(c.number = 2)", "left"),
        ("always holds(c.number >= 0)", "right"),
        ("always[0,5] holds(c.number <= 4)", "right"),
    ] {
        let world = policy_diamond_world(formula, unit_contracts);
        if !unit_contracts {
            assert!(world.package.checked().state_clauses().is_empty());
            assert_eq!(world.package.checked().operation_clauses().len(), 8);
        }
        let types = world.package.checked().scope().types();
        let counter = types
            .object_types()
            .find(|object| object.name() == "M::Counter")
            .unwrap();
        let field = types
            .attributes(counter.key())
            .unwrap()
            .iter()
            .find(|field| field.field().name() == "number")
            .unwrap();
        let filament_exact::ValueType::Int(bounds) = field.field().value_type() else {
            panic!("actual admitted native interval");
        };
        assert_eq!(
            (bounds.lower().to_string(), bounds.upper().to_string()),
            ("0".to_owned(), "4".to_owned())
        );
        let system = world_system(&world);
        let node = &world.package.checked().temporal_clauses()[0];
        let mut retained = None;
        for _ in 0..2 {
            let mut rules = CheckedPlanReader::new(
                &world.package,
                &world.package.checker_record().syntheses()[0],
                &system,
                vec![node],
                UNLIMITED,
            )
            .unwrap();
            let result = search_source_with(
                &world,
                &system,
                &mut rules,
                vec![node],
                UNLIMITED,
                PlanSearchRequest {
                    lengths: PlanLengths::new(0, 3).unwrap(),
                    limits: PlanSearchLimits::default(),
                    cancel: &Cancel::new(),
                    fault: None,
                },
            )
            .unwrap();
            assert!(rules.fault().is_none(), "{:?}", rules.fault());
            assert_eq!(result.status, PlanStatus::Optimal);
            assert!(result.certified);
            assert_eq!(result.objective, Some(integer(3)));
            assert_eq!(
                result.certificate.as_ref().unwrap().outcome,
                CertificateOutcome::Accepted
            );
            let plan = result.plan.as_ref().unwrap();
            let names: Vec<_> = plan
                .steps
                .iter()
                .map(|step| rules.operation_name(step).unwrap())
                .collect();
            assert_eq!(names, [expected, "combine", "settle"]);
            let numbers: Vec<_> = plan
                .states
                .iter()
                .map(|state| world.extra.domain.integer(state, "c", "number"))
                .collect();
            assert_eq!(numbers, [0, if expected == "left" { 2 } else { 1 }, 3, 4]);
            rules.begin_replay();
            assert_eq!(
                fsl_engine_plan::plan_search::replay::replay(
                    &system,
                    &NativePlanOperations,
                    &mut rules,
                    plan,
                    PlanLengths::new(0, 3).unwrap(),
                    ObjectiveKind::StepSum,
                )
                .unwrap(),
                integer(3)
            );
            assert_eq!(
                fsl_eval::simulation::model::read_clause(
                    &system,
                    node,
                    &plan.states,
                    true,
                    &mut filament_exact::Meter::new(UNLIMITED)
                )
                .unwrap(),
                fsl_eval::simulation::model::ClauseReading::Holds
            );
            let evidence = (numbers, result.explored, result.certificate);
            if let Some(previous) = &retained {
                assert_eq!(&evidence, previous);
            } else {
                retained = Some(evidence);
            }
        }
    }
}

/// Safety rejects before goal evaluation and gives a checked infeasibility
/// certificate; state substitution and missing successors cannot certify.
#[test]
#[trace("FSpec-FR-803-AC-5")]
fn positive_source_policies_refuse_broken_safety_and_forged_certificates() {
    assert_policy_diamond_forgery(true);
}

/// Inline-only contracts reject missing successors and substituted proof states.
#[test]
#[trace("FSpec-FR-803-AC-5")]
fn imported_operation_contracts_reject_safety_and_forged_certificates() {
    assert_policy_diamond_forgery(false);
}

fn assert_policy_diamond_forgery(unit_contracts: bool) {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = policy_diamond_world("always holds(c.number != 4)", unit_contracts);
    let system = world_system(&world);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![&world.package.checked().temporal_clauses()[0]],
        UNLIMITED,
    )
    .unwrap();
    let result = search_source_with(
        &world,
        &system,
        &mut rules,
        vec![&world.package.checked().temporal_clauses()[0]],
        UNLIMITED,
        PlanSearchRequest {
            lengths: PlanLengths::new(0, 3).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Infeasible);
    assert!(result.plan.is_none());
    assert_eq!(
        result.certificate.unwrap().outcome,
        CertificateOutcome::Accepted
    );
    let world = policy_diamond_world("always holds(c.number >= 0)", unit_contracts);
    let system = world_system(&world);
    for fault in [
        PlanFault::DropSuccessor {
            entry: 0,
            successor: 0,
        },
        PlanFault::ForgeEntryState {
            entry: 1,
            source: 0,
        },
    ] {
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![&world.package.checked().temporal_clauses()[0]],
            UNLIMITED,
        )
        .unwrap();
        let result = search_source_with(
            &world,
            &system,
            &mut rules,
            vec![&world.package.checked().temporal_clauses()[0]],
            UNLIMITED,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 3).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: Some(&fault),
            },
        )
        .unwrap();
        assert!(!result.certified, "{fault:?}");
        assert!(
            matches!(
                result.certificate.unwrap().outcome,
                CertificateOutcome::Rejected { .. }
            ),
            "{fault:?}"
        );
    }
}

/// A valid but incorrect recorded monitor cannot pass independent initial
/// reconstruction, even when its own canonical context and framing are valid.
#[test]
#[trace("FSpec-FR-803")]
fn positive_source_policy_certificate_rejects_a_substituted_monitor() {
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = positive_policy_world("eventually[0,3] holds(c.number = 2)");
    let system = world_system(&world);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![&world.package.checked().temporal_clauses()[0]],
        UNLIMITED,
    )
    .unwrap();
    let fault = PlanFault::ForgePolicyStates {
        entry: 0,
        source: 1,
    };
    let result = search_source_with(
        &world,
        &system,
        &mut rules,
        vec![&world.package.checked().temporal_clauses()[0]],
        UNLIMITED,
        PlanSearchRequest {
            lengths: PlanLengths::new(0, 3).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: Some(&fault),
        },
    )
    .unwrap();
    assert!(!result.certified);
    assert_eq!(
        result.certificate.unwrap().outcome,
        CertificateOutcome::Rejected {
            rule: CertificateRule::Initial,
            entry: 0
        }
    );
}

/// Positive source policies retain their original cumulative work/storage
/// denial and request/deadline cancellation, without another per-policy meter.
#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-19")]
fn positive_source_policy_accounting_and_cancellation_keep_the_original_session() {
    use filament_exact::{CancelCause, ScalarLimits};
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for world in [
        positive_policy_world("always holds(c.number >= 0)"),
        positive_policy_world("capture n: Int[0,4] = c.number; always holds(c.number >= n)"),
        plan_tail_world(
            model_world::BOUNDED,
            false,
            "always[0,4] holds(c.number >= 0)",
        ),
    ] {
        let system = world_system(&world);
        let node = &world.package.checked().temporal_clauses()[0];
        let initial = system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        for (counter, limits) in [
            (
                "work_units",
                ScalarLimits {
                    work_units: 0,
                    ..UNLIMITED
                },
            ),
            (
                "result_units",
                ScalarLimits {
                    result_units: 0,
                    projection_bytes: 0,
                    ..UNLIMITED
                },
            ),
        ] {
            let mut rules = CheckedPlanReader::new(
                &world.package,
                &world.package.checker_record().syntheses()[0],
                &system,
                vec![node, node],
                limits,
            )
            .unwrap();
            assert!(matches!(rules.policy_start(0,&initial),
                    Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
                    if original.limit_kind.as_str() == counter && original.limit == 0 && original.consumed == 0));
        }
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let system = world_system(&world);
            let mut rules = CheckedPlanReader::new(
                &world.package,
                &world.package.checker_record().syntheses()[0],
                &system,
                vec![node],
                UNLIMITED,
            )
            .unwrap();
            let MonitorStep::Continue(bytes) = rules.policy_start(0, &initial).unwrap() else {
                panic!("safe initial state")
            };
            let cancel = Cancel::new();
            system.cancel_plan_with(&cancel);
            cancel.cancel(cause);
            assert!(matches!(
                rules.policy_advance(0, &bytes, &integer(0), &initial),
                Err(RuleStop::Cancelled(actual)) if actual == cause
            ));
            assert!(matches!(
                rules.policy_accepts(0, &bytes, &PlanView { states: std::slice::from_ref(&initial), steps: &[], scenarios: &[], probability: None }, &initial),
                Err(RuleStop::Cancelled(actual)) if actual == cause
            ));
        }
    }
}

/// The budgeted model-owned instance collector preserves ordinary ordering,
/// two-instance source bindings and the empty listing.
#[test]
#[trace("FSpec-FR-803")]
fn positive_source_policy_instances_preserve_order_and_original_denials() {
    use filament_exact::{CancelCause, LimitKind, Meter, ScalarLimits};
    use fsl_eval::automaton::PolicyStateError;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for start in [
        vec![
            ("b", json!({"number":{"integer":"0"}})),
            ("a", json!({"number":{"integer":"0"}})),
        ],
        vec![],
    ] {
        let world = native_plan_world_with_clauses(
            POLICY_DIAMOND_MODEL,
            "type Lengths = Int[0,1]; synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };",
            &[model_world::Clause { activation: "on origin", formula: "always holds(c.number >= 0)" }],
            &start,
        );
        let keys: Vec<_> = start.iter().map(|(key, _)| *key).collect();
        let system = ModelSystem::new(world.subject(&keys, UNLIMITED).simulation).unwrap();
        let node = &world.package.checked().temporal_clauses()[0];
        let over = &node.clause().over().1;
        let expected = system.instances(over).unwrap();
        let actual = system
            .instances_with_meter(over, &mut Meter::new(UNLIMITED))
            .unwrap();
        assert_eq!(actual, expected);
        if !start.is_empty() {
            assert_eq!(
                actual
                    .iter()
                    .map(|instance| instance.key.as_str())
                    .collect::<Vec<_>>(),
                ["b", "a"]
            );
            let error = system
                .instances_with_meter(
                    over,
                    &mut Meter::new(ScalarLimits {
                        result_units: 0,
                        projection_bytes: 0,
                        ..UNLIMITED
                    }),
                )
                .unwrap_err();
            assert!(
                matches!(error,PolicyStateError::Accounting(denial) if denial.limit_kind == LimitKind::ResultUnits && denial.limit == 0)
            );
        }
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![node],
            UNLIMITED,
        )
        .unwrap();
        let state = system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .remove(0);
        let MonitorStep::Continue(bytes) = rules.policy_start(0, &state).unwrap() else {
            panic!("all admitted instances are safe")
        };
        assert!(rules
            .policy_accepts(
                0,
                &bytes,
                &PlanView {
                    states: std::slice::from_ref(&state),
                    steps: &[],
                    scenarios: &[],
                    probability: None
                },
                &state
            )
            .unwrap());
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            cancel.cancel(cause);
            let error = system
                .instances_with_meter(over, &mut Meter::new(UNLIMITED).with_cancel(cancel))
                .unwrap_err();
            assert!(matches!(error,PolicyStateError::Cancelled(actual) if actual == cause));
        }
    }
}

/// FR-1012 policy instancing uses FR-125's admitted keys, so a key that is
/// only available for a later operation is not monitored as an instance.
#[test]
#[trace("TC-520", "FR-125-AC-8", "FR-125-AC-10")]
fn source_policy_instances_exclude_unadmitted_universe_keys() {
    use filament_exact::Meter;

    let world = source_policy_world(&[("c", json!({"value": {"integer": "0"}}))]);
    let system = ModelSystem::new(world.subject(&["c", "created-later"], UNLIMITED).simulation)
        .expect("the population is bounded");
    let node = &world.package.checked().temporal_clauses()[0];
    let actual = system
        .instances_with_meter(&node.clause().over().1, &mut Meter::new(UNLIMITED))
        .expect("the metered listing succeeds");

    assert_eq!(
        actual
            .iter()
            .map(|instance| instance.key.as_str())
            .collect::<Vec<_>>(),
        ["c"]
    );
}

/// Supported source-policy forms enter the policy adapter instead of being
/// rejected at the former staged boundary.
#[test]
#[trace(
    "FSpec-FR-803-AC-1",
    "FSpec-FR-803-AC-2",
    "FSpec-FR-803-AC-3",
    "FSpec-FR-803-AC-5"
)]
fn positive_source_policy_stage_boundary_keeps_required_future_forms_explicit() {
    use fsl_eval::simulation::TransitionSystem;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    for formula in [
        "eventually holds(c.number = 2)",
        "capture n: Int[0,4] = c.number; always holds(c.number >= n)",
        "eventually[1,3] holds(c.number = 2)",
    ] {
        let world = positive_policy_world(formula);
        let system = world_system(&world);
        let state = system
            .try_initial()
            .expect("the fixture native initial domain constructs")
            .into_iter()
            .next()
            .expect("one initial state");
        let node = &world.package.checked().temporal_clauses()[0];
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![node],
            UNLIMITED,
        )
        .expect("the supported positive-length policy is admitted");
        assert!(
            matches!(rules.policy_start(0, &state), Ok(MonitorStep::Continue(_))),
            "{formula}"
        );
    }
}

const _: fn() = || {
    fn send_sync<T: Send + Sync>() {}
    send_sync::<fsl_eval::simulation::model::PreparedClauseLetters<'static, 'static>>();
    send_sync::<fsl_replay::plan_certificate::CheckedPlanReader<'static>>();
};

fn preparation_totals(system: &ModelSystem<'_>) -> (u64, u64) {
    use filament_exact::LimitKind;
    let meter = system.evaluation_meter();
    (
        meter.consumed(LimitKind::WorkUnits),
        meter.consumed(LimitKind::ResultUnits),
    )
}

#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-21")]
fn refused_legacy_plan_reader_keeps_the_existing_session_prefix() {
    use filament_exact::{Charge, ChargePoint};
    use fsl_replay::plan_certificate::{CheckedPlanReader, PlanReaderError};

    let world = plan_tail_world(
        model_world::BOUNDED,
        false,
        "always[0,2] holds(c.number >= 0) and eventually[0,2] holds(c.number = 2)",
    );
    let system = world_system(&world);
    system.share_evaluation_meter(UNLIMITED);
    system.evaluation_meter().charge(
        Charge::new(ChargePoint::ModelCandidate).work(Integer::one()).results(1),
    ).unwrap();
    let original = preparation_totals(&system);
    assert_eq!(original, (1, 1));

    let refused = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![&world.package.checked().temporal_clauses()[0]],
        ScalarLimits { work_units: 1, ..UNLIMITED },
    );
    assert!(matches!(refused, Err(PlanReaderError::UnsupportedForm { .. })));
    assert_eq!(preparation_totals(&system), original);
    assert_eq!(system.meter_limits(), UNLIMITED);
}

/// Prepared identities survive reuse, but observations never survive a read scope.
#[test]
#[trace("FSpec-FR-803-AC-1")]
fn prepared_policy_readers_release_observations_and_read_changed_states() {
    use filament_exact::Meter;
    use fsl_eval::automaton::StepPolicy;
    use fsl_eval::model_subject::ModelLetters;
    use fsl_eval::temporal::AtomReading;
    let world = positive_policy_world("always holds(c.number != 4)");
    let system = world_system(&world);
    let initial = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut violating = initial.clone();
    for _ in 0..3 {
        violating = system
            .successors(&violating)
            .unwrap()
            .successors
            .remove(0)
            .1;
    }
    assert_eq!(world.extra.domain.integer(&violating, "c", "number"), 4);
    let node = &world.package.checked().temporal_clauses()[0];
    let instance = system.instances(&node.clause().over().1).unwrap().remove(0);
    let policy = StepPolicy::new(node.clause()).unwrap();
    let mut meter = Meter::new(UNLIMITED);
    let prepared = system
        .prepare_clause_letters_with_meter(node, &mut meter)
        .unwrap();
    for (state, expected) in [
        (&initial, AtomReading::True),
        (&initial, AtomReading::True),
        (&violating, AtomReading::False),
    ] {
        let letters = prepared.reader();
        assert_eq!(letters.observations(), 0);
        assert!(letters.take_call_failure().is_none());
        assert!(letters.take_use_failure().is_none());
        let actual = letters
            .atom(policy.atom(), &instance, state, &mut meter)
            .unwrap();
        assert_eq!(actual, expected);
        assert_eq!(
            letters.observations(),
            1,
            "even the same state is observed afresh"
        );
        assert!(letters.take_call_failure().is_none());
        assert!(letters.take_use_failure().is_none());
    }
    let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![node],
        UNLIMITED,
    )
    .unwrap();
    let MonitorStep::Continue(before) = rules.policy_start(0, &initial).unwrap() else {
        panic!("initial safety")
    };
    assert_eq!(
        rules
            .policy_advance(0, &before, &integer(0), &violating)
            .unwrap(),
        MonitorStep::Reject
    );
    assert!(matches!(
        rules
            .policy_advance(0, &before, &integer(0), &initial)
            .unwrap(),
        MonitorStep::Continue(_)
    ));
}

/// Identical native advances save only actual preparation and its retained storage.
#[test]
#[trace("FR-1011-AC-2", "NFR-009-AC-1")]
fn prepared_policy_readers_fund_cold_storage_and_keep_actual_atom_work() {
    use filament_exact::{ChargeAdmission, ChargePoint, LimitKind, Meter};
    use fsl_eval::automaton::StepPolicy;
    use fsl_eval::simulation::model::PreparedClauseLetters;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = positive_policy_world("always holds(c.number >= 0)");
    let system = world_system(&world);
    let node = &world.package.checked().temporal_clauses()[0];
    let state = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![node],
        UNLIMITED,
    )
    .unwrap();
    let MonitorStep::Continue(before) = rules.policy_start(0, &state).unwrap() else {
        panic!("initial safety")
    };
    let prep_before = preparation_totals(&system);
    let prepared = system
        .clause_letters_with_meter(node, &mut system.evaluation_meter())
        .unwrap();
    let prep_after = preparation_totals(&system);
    drop(prepared);
    let preparation = (prep_after.0 - prep_before.0, prep_after.1 - prep_before.1);
    rules.begin_replay();
    assert_eq!(preparation_totals(&system), prep_after);
    let mut intervals = Vec::new();
    for _ in 0..2 {
        let start = preparation_totals(&system);
        system
            .evaluation_meter()
            .enable_charge_capture(10_000, 10_000);
        assert_eq!(
            rules
                .policy_advance(0, &before, &integer(0), &state)
                .unwrap(),
            MonitorStep::Continue(before.clone())
        );
        let end = preparation_totals(&system);
        let capture = system
            .evaluation_meter()
            .disable_charge_capture()
            .unwrap()
            .expect("bounded native advance capture complete");
        assert!(capture
            .events()
            .iter()
            .all(|event| event.admission == ChargeAdmission::Admitted));
        assert_eq!(
            capture
                .events()
                .iter()
                .filter(|event| event.point == ChargePoint::TemporalVisit)
                .count(),
            1,
            "both cold and warm advances execute the actual automaton update"
        );
        intervals.push((end.0 - start.0, end.1 - start.1));
    }
    assert_eq!(
        intervals[0].0 - intervals[1].0,
        preparation.0 + 1,
        "the cold call also initializes its newly admitted cache slot"
    );
    assert_eq!(
        intervals[0].1 - intervals[1].1,
        preparation.1
            + u64::try_from(std::mem::size_of::<Option<PreparedClauseLetters<'_, '_>>>()).unwrap()
    );
    assert!(intervals[1].0 > 0, "warm reads still pay atom/monitor work");
    let end = preparation_totals(&system);
    assert!(rules
        .policy_accepts(
            0,
            &before,
            &PlanView {
                states: std::slice::from_ref(&state),
                steps: &[],
                scenarios: &[],
                probability: None
            },
            &state
        )
        .unwrap());
    let closed = preparation_totals(&system);
    assert!(closed.0 > end.0, "terminal/admission visits are paid");
    assert!(
        closed.0 - end.0 < preparation.0,
        "warm atom-free close omits construction"
    );
    let policy = StepPolicy::new(node.clause()).unwrap();
    let mut admission = Meter::new(UNLIMITED);
    policy
        .admit_source_monitor(1, &before, &mut admission)
        .unwrap();
    for _ in 0..2 {
        let start = preparation_totals(&system);
        assert_eq!(
            rules.policy_start(0, &state).unwrap(),
            MonitorStep::Continue(before.clone())
        );
        let end = preparation_totals(&system);
        assert_eq!(
            (end.0 - start.0, end.1 - start.1),
            (
                intervals[1].0 + preparation.0 - admission.consumed(LimitKind::WorkUnits),
                intervals[1].1 + preparation.1 - admission.consumed(LimitKind::ResultUnits),
            ),
            "each new trace prepares afresh, omits previous-monitor admission, and retains paid capacity"
        );
    }
}

/// Exact limits admit the actual native result; a one-short charge is never spent.
#[test]
#[trace("FR-1011-AC-2", "NFR-009-AC-1")]
#[trace("FR-1012-AC-19")]
fn prepared_policy_readers_preserve_exact_bounds_and_first_unpaid_event() {
    use filament_exact::{ChargeAdmission, LimitKind, Meter};
    use fsl_eval::automaton::{PolicyState, SafetyState, StepPolicy};
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = positive_policy_world("always holds(c.number >= 0)");
    let node = &world.package.checked().temporal_clauses()[0];
    let policy = StepPolicy::new(node.clause()).unwrap();
    let before = policy
        .encode_source_monitor(
            1,
            &[PolicyState::Safety(SafetyState::Carried)],
            &mut Meter::new(UNLIMITED),
        )
        .unwrap();
    let system = world_system(&world);
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![node],
        UNLIMITED,
    )
    .unwrap();
    assert_eq!(
        rules
            .policy_advance(
                0,
                &before,
                &integer(0),
                &system
                    .try_initial()
                    .expect("the fixture native initial domain constructs")[0],
            )
            .unwrap(),
        MonitorStep::Continue(before.clone())
    );
    let exact = preparation_totals(&system);
    for (kind, bound, succeeds) in [
        (LimitKind::WorkUnits, exact.0, true),
        (LimitKind::WorkUnits, exact.0 - 1, false),
        (LimitKind::ResultUnits, exact.1, true),
        (LimitKind::ResultUnits, exact.1 - 1, false),
    ] {
        let system = world_system(&world);
        let limits = match kind {
            LimitKind::WorkUnits => ScalarLimits {
                work_units: bound,
                ..UNLIMITED
            },
            _ => ScalarLimits {
                result_units: bound,
                projection_bytes: bound,
                ..UNLIMITED
            },
        };
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![node],
            limits,
        )
        .unwrap();
        system
            .evaluation_meter()
            .enable_charge_capture(10_000, 10_000);
        let result = rules.policy_advance(
            0,
            &before,
            &integer(0),
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
        );
        let totals = preparation_totals(&system);
        let captured = system
            .evaluation_meter()
            .disable_charge_capture()
            .unwrap()
            .expect("bounded native capture complete");
        let paid = captured
            .events()
            .iter()
            .filter(|event| event.admission == ChargeAdmission::Admitted)
            .fold((0_u64, 0_u64), |sum, event| {
                (
                    sum.0 + event.work_units.to_u64().unwrap(),
                    sum.1 + event.result_units.to_u64().unwrap(),
                )
            });
        assert_eq!(
            paid, totals,
            "denied charge is not part of the original prefix"
        );
        if succeeds {
            assert_eq!(result.unwrap(), MonitorStep::Continue(before.clone()));
            assert_eq!(totals, exact);
            assert!(captured
                .events()
                .iter()
                .all(|event| event.admission == ChargeAdmission::Admitted));
        } else {
            let Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(
                original,
            ))) = result
            else {
                panic!("the original native policy denial is retained whole: {result:?}");
            };
            assert_eq!(original.limit_kind, kind);
            assert_eq!(original.limit, bound);
            let denied = captured
                .events()
                .iter()
                .find(|event| event.admission != ChargeAdmission::Admitted)
                .expect("first unpaid event");
            assert_eq!(
                captured.events().last(),
                Some(denied),
                "the native call stops at its first unpaid event"
            );
            let (used, requested) = if kind == LimitKind::WorkUnits {
                (totals.0, denied.work_units.to_u64().unwrap())
            } else {
                (totals.1, denied.result_units.to_u64().unwrap())
            };
            assert!(used <= bound && used + requested > bound);
            assert_eq!(original.consumed, used);
            assert_eq!(original.next_charge, Integer::from(requested));
            assert_eq!(original.charge_point, denied.point);
            assert!(
                matches!(rules.policy_advance(0, &before, &integer(0), &system.try_initial()
                    .expect("the fixture native initial domain constructs")[0]),
                    Err(RuleStop::NativePolicy(
                        fsl_eval::automaton::PolicyStateError::Accounting(original)
                    )) if original.limit_kind == kind && original.limit == bound),
                "retry cannot acquire a fresh allowance or publish a partial monitor"
            );
            let retried = preparation_totals(&system);
            assert!(retried.0 >= totals.0 && retried.1 >= totals.1);
            assert!(if kind == LimitKind::WorkUnits {
                retried.0 <= bound
            } else {
                retried.1 <= bound
            });
        }
    }
}

/// Replay discards preparation without changing ordinary or diagnostic meter ownership.
#[test]
#[trace("FR-1011-AC-2", "NFR-009-AC-1", "FSpec-FR-801-AC-3")]
fn prepared_policy_readers_keep_replay_grants_and_original_cancellation() {
    use fsl_eval::simulation::model::ExpansionLimits;
    use fsl_foundation::budget::DiagnosticBudget;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = positive_policy_world("always holds(c.number >= 0)");
    let node = &world.package.checked().temporal_clauses()[0];
    for diagnostic in [false, true] {
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            let diagnostic_limits = ScalarLimits {
                work_units: 1_000_000,
                ..UNLIMITED
            };
            let budget = DiagnosticBudget::new(1 << 20, diagnostic_limits, &cancel);
            let system = world_system(&world);
            let system = if diagnostic {
                system.for_diagnostics(&budget, ExpansionLimits { max_candidates: 0 })
            } else {
                system
            };
            let state = system
                .try_initial()
                .expect("the fixture native initial domain constructs")
                .remove(0);
            let mut rules = CheckedPlanReader::new(
                &world.package,
                &world.package.checker_record().syntheses()[0],
                &system,
                vec![node],
                UNLIMITED,
            )
            .unwrap();
            let MonitorStep::Continue(before) = rules.policy_start(0, &state).unwrap() else {
                panic!("initial safety")
            };
            let paid = preparation_totals(&system);
            rules.begin_replay();
            assert_eq!(
                *system.evaluation_meter().limits(),
                if diagnostic {
                    diagnostic_limits
                } else {
                    UNLIMITED
                },
                "replay preserves the effective owner's grant"
            );
            assert_eq!(preparation_totals(&system), paid);
            assert_eq!(
                rules
                    .policy_advance(0, &before, &integer(0), &state)
                    .unwrap(),
                MonitorStep::Continue(before.clone())
            );
            let after = preparation_totals(&system);
            assert!(after.0 > paid.0);
            if diagnostic {
                budget.cancel(cause);
            } else {
                system.cancel_plan_with(&cancel);
                cancel.cancel(cause);
            }
            assert!(matches!(
                rules.policy_advance(0, &before, &integer(0), &state),
                Err(RuleStop::Cancelled(actual)) if actual == cause
            ));
            assert!(matches!(
                rules.policy_accepts(0, &before, &PlanView { states: std::slice::from_ref(&state), steps: &[], scenarios: &[], probability: None }, &state),
                Err(RuleStop::Cancelled(actual)) if actual == cause
            ));
            assert_eq!(preparation_totals(&system), after);
            rules.begin_replay();
            assert_eq!(preparation_totals(&system), after);
            assert!(matches!(
                rules.policy_advance(0, &before, &integer(0), &state),
                Err(RuleStop::Cancelled(actual)) if actual == cause
            ));
        }
    }
    let cancel = Cancel::new();
    let limits = ScalarLimits {
        work_units: 1,
        ..UNLIMITED
    };
    let budget = DiagnosticBudget::new(1 << 20, limits, &cancel);
    let system =
        world_system(&world).for_diagnostics(&budget, ExpansionLimits { max_candidates: 0 });
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![node],
        UNLIMITED,
    )
    .unwrap();
    assert!(matches!(
        rules.policy_start(
            0,
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
        ),
        Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
            if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == 1
    ));
    let paid = preparation_totals(&system);
    assert_eq!(paid.0, 1);
    rules.begin_replay();
    assert_eq!(preparation_totals(&system), paid);
    assert!(matches!(
        rules.policy_start(
            0,
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
        ),
        Err(RuleStop::NativePolicy(fsl_eval::automaton::PolicyStateError::Accounting(original)))
            if original.limit_kind == filament_exact::LimitKind::WorkUnits && original.limit == 1
    ));
    assert_eq!(preparation_totals(&system), paid);
}

/// Empty-instance close still prepares, and malformed monitors refuse before preparation.
#[test]
#[trace("FR-1012-AC-11")]
fn prepared_policy_readers_preserve_cold_empty_close_and_malformed_monitors() {
    use filament_exact::{LimitKind, Meter};
    use fsl_eval::automaton::StepPolicy;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let clauses = [model_world::Clause {
        activation: "on origin",
        formula: "always holds(c.number >= 0)",
    }];
    let world = native_plan_world_with_clauses(
        POLICY_DIAMOND_MODEL,
        "type Lengths = Int[0,0]; synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };",
        &clauses,
        &[],
    );
    let system = ModelSystem::new(world.subject(&[], UNLIMITED).simulation).unwrap();
    let node = &world.package.checked().temporal_clauses()[0];
    let mut rules = CheckedPlanReader::new(
        &world.package,
        &world.package.checker_record().syntheses()[0],
        &system,
        vec![node],
        UNLIMITED,
    )
    .unwrap();
    let policy = StepPolicy::new(node.clause()).unwrap();
    let before = policy
        .encode_source_monitor(0, &[], &mut Meter::new(UNLIMITED))
        .unwrap();
    let state = system
        .try_initial()
        .expect("the fixture native initial domain constructs")
        .remove(0);
    assert!(rules.has_empty_policy_instance().unwrap());
    let mut malformed = Meter::new(UNLIMITED);
    assert!(policy
        .admit_source_monitor(0, &[0], &mut malformed)
        .is_err());
    for _ in 0..2 {
        let start = preparation_totals(&system);
        assert!(rules.policy_advance(0, &[0], &integer(0), &state).is_err());
        let end = preparation_totals(&system);
        assert_eq!(
            end.0 - start.0,
            malformed.consumed(LimitKind::WorkUnits),
            "a malformed monitor refuses before preparation even on a cold cache"
        );
    }
    assert!(system
        .clause_letters_with_meter(node, &mut Meter::new(UNLIMITED))
        .is_ok());
    let mut close_work = Vec::new();
    for _ in 0..2 {
        let start = preparation_totals(&system);
        assert!(
            rules
                .policy_accepts(
                    0,
                    &before,
                    &PlanView {
                        states: std::slice::from_ref(&state),
                        steps: &[],
                        scenarios: &[],
                        probability: None
                    },
                    &state
                )
                .unwrap(),
            "valid empty close retains its checked preparation"
        );
        close_work.push(preparation_totals(&system).0 - start.0);
    }
    assert!(
        close_work[0] > close_work[1],
        "valid empty close prepares once"
    );
    for policies in [vec![node], vec![]] {
        let no_policy = policies.is_empty();
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            policies.clone(),
            UNLIMITED,
        )
        .unwrap();
        let result = search_source_with(
            &world,
            &system,
            &mut rules,
            policies.clone(),
            UNLIMITED,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 0).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .unwrap();
        if no_policy {
            assert_eq!(result.status, PlanStatus::Optimal);
            assert!(result.plan.unwrap().steps.is_empty());
            assert!(result.certified);
        } else {
            assert_eq!(result.status, PlanStatus::Inconclusive);
            assert_eq!(result.explored, Default::default());
            assert!(matches!(
                result.cause,
                Some(PlanStopCause::Inconclusive(cause))
                    if matches!(*cause, fsl_replay::InconclusiveCause::NoInstance)
            ));
            assert!(result.plan.is_none());
            assert!(result.certificate.is_none());
            assert!(!result.certified);
        }
    }
}

fn undefined_guard_world() -> World {
    let document =
        filament_specification::published_file(&format!("{FIXTURE}model.semantic-ir.json"))
            .expect("FSpec publishes the counter model")
            .to_vec();
    World::with_kernel_functions(
        Domain {
            package: "example/plan-counter",
            object: "Counter",
            population: "counters",
            document,
        },
        &format!("{CONTRACTS}pre Gap using v on M::Counter::inc {{ q(2 - self.value) >= 0 }}\n"),
        "function q using v(x: Integer): Integer pure { 6 mod x }\n",
        model_world::INFINITE,
        &[],
        &[("c", json!({"value": {"integer": "1"}}))],
    )
}

/// A contract conjunction with no value at a reachable state is no disabled
/// step (ADR-018 UE-6). `inc`'s guard `6 mod (2 - value) >= 0` has no value
/// at the reachable value 2, so a goal at 8 and a goal at 21 are each
/// `incomplete` with the `ContractUndefined` cause naming `Gap`, never
/// `optimal`, `infeasible` or certified.
fn undefined_guard(goal: i64) {
    let world = undefined_guard_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let mut rules = Counter::new(&world, &system, goal);
    let result = run(
        &mut rules,
        &system,
        (0, 5),
        PlanSearchLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Incomplete);
    assert!(!result.certified);
    assert!(result.certificate.is_none());
    assert!(result.plan.is_none(), "no plan is reported past the guard");
    assert!(result.objective.is_none());
    assert!(matches!(
        &result.cause,
        Some(PlanStopCause::ContractUndefined { clause, .. }) if clause == "Gap"
    ));
}

#[test]
#[trace("FR-1012-AC-9")]
fn a_goal_reached_through_an_undefined_guard_is_incomplete() {
    undefined_guard(8);
}

#[test]
#[trace("FR-1012-AC-9")]
fn a_goal_past_an_undefined_guard_is_not_infeasible() {
    undefined_guard(21);
}

/// The native candidate walk, which source plan requests use, names the
/// undecided clause, not the operation: from the value 1 `inc` completes at
/// 2, and from 2 its `Gap` guard has no value.
#[test]
#[trace("FR-1012-AC-9")]
fn a_native_candidate_event_names_the_clause_with_no_value() {
    use fsl_eval::simulation::model::{
        NativeCandidateControl as Control, NativeCandidateEvent as Event,
    };
    let world = undefined_guard_world();
    let system = ModelSystem::new(world.subject(&["c"], UNLIMITED).simulation).expect("admits");
    let order = native_order(&system, &["inc"]);
    let mut next = None;
    system
        .visit_plan_candidates(
            &system
                .try_initial()
                .expect("the fixture native initial domain constructs")[0],
            &order,
            None,
            &mut |event| {
                if let Event::Completed { state, .. } = event {
                    next = Some(state.clone());
                }
                Control::Continue
            },
        )
        .unwrap();
    let mut undefined = Vec::new();
    system
        .visit_plan_candidates(
            &next.expect("inc completes at 1"),
            &order,
            None,
            &mut |event| {
                if let Event::Undetermined {
                    clause, outcome, ..
                } = event
                {
                    undefined.push((
                        clause.to_owned(),
                        matches!(
                            &*outcome,
                            fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(_)
                                | fsl_eval::simulation::model::ClauseOutcome::FamilyUndefined(_)
                        ),
                    ));
                }
                Control::Continue
            },
        )
        .unwrap();
    assert_eq!(undefined, [("Gap".to_owned(), true)]);
}

/// The public constructor's original key cap applies to the actual operation
/// identity before the native candidate gate admits interpreter work.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
fn native_plan_invocation_keeps_the_operation_identity_refusal() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use filament_semantic_value::model_transition::{TransitionCause, TransitionSite};
    use fsl_eval::automaton::PolicyStateError;
    use fsl_eval::simulation::model::{
        ModelKeyError, NativeCandidateControl, NativeCandidateError,
    };
    let operation = "choose".repeat(128);
    let domain = format!(
        "language \"ix:native\" edition \"1-draft\"; domain \"test/native-plan\"; \
         object Counter {{ number: Int[0,1]; operation {operation}() modifies self.number; }} \
         population counters: Counter;"
    );
    let world = finite_argument_world(
        &domain,
        "Counter",
        "counters",
        "",
        &[("counters", "Counter", &[("c", json!({"number":{"integer":"0"}}))])],
    );
    let uncapped = world_system(&world);
    let initial = uncapped.try_initial().unwrap().remove(0);
    let original = uncapped.operations().into_iter().find(|(_, name, _)| *name == operation).unwrap();
    let required = u64::try_from(original.2.len()).unwrap();
    let allowed = required - 1;
    let identity = IdentityLimits { input_bytes: allowed };
    assert!(uncapped.state_key(&initial, identity).is_ok());

    let mut request = world.subject_populations(&[("counters", &["c"])], UNLIMITED).simulation;
    request.input = request.input.with_reference_budget(
        std::sync::Arc::new(std::sync::Mutex::new(fsl_package::NativeJoinBudget::new(
            u64::MAX, u64::MAX,
        ))),
        identity,
    );
    let system = ModelSystem::new(request).expect("admit the constructor's original allowance");
    let mut visits = 0;
    let refusal = system.visit_plan_candidates(
        &initial,
        &native_order(&system, &[operation.as_str()]),
        None,
        &mut |_| {
            visits += 1;
            NativeCandidateControl::Continue
        },
    ).expect_err("the operation text exceeds the selected identity allowance");
    let NativeCandidateError::Identity(PolicyStateError::NativeKey(ModelKeyError::Transition(
        original,
    ))) = refusal else {
        panic!("expected the native operation identity refusal, got {refusal:?}");
    };
    assert_eq!(original.site(), TransitionSite::Operation);
    assert_eq!(*original.cause(), TransitionCause::InputBytes { bound: allowed, required });
    assert_eq!(visits, 0);
}

/// Canonical policy histories retain this model operation's exact identity
/// allowance, including zero and the exact encoded byte boundary.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
fn native_policy_histories_keep_the_original_identity_byte_allowance() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::automaton::{policy_states_equal, retain_policy_trace, PolicyStateError};
    use fsl_eval::simulation::model::ModelKeyError;
    use fsl_foundation::diagnostic::EncodingRefusal;
    let world = native_plan_world(
        POLICY_DIAMOND_MODEL,
        "type Lengths = Int[0,0]; synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };",
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let wide = world_system(&world);
    let initial = wide.try_initial().unwrap().remove(0);
    let bytes = wide
        .state_key(
            &initial,
            IdentityLimits {
                input_bytes: u64::MAX,
            },
        )
        .unwrap()
        .0;
    let exact = u64::try_from(bytes.len()).unwrap();
    assert!(exact > 0);
    for bound in [0, exact - 1, exact, u64::MAX] {
        let system =
            world_system(&world).with_identity_limits(IdentityLimits { input_bytes: bound });
        system.share_evaluation_meter(UNLIMITED);
        let initial = system.try_initial().unwrap().remove(0);
        let equal =
            policy_states_equal(&system, &initial, &initial, &mut system.evaluation_meter());
        let prefix = vec![initial];
        let mut traces = Vec::new();
        let mut index = Vec::new();
        let retained = retain_policy_trace(
            &system,
            0,
            prefix,
            Vec::new(),
            &mut traces,
            &mut index,
            &mut system.evaluation_meter(),
        );
        if bound >= exact {
            assert!(equal.unwrap());
            assert!(retained.is_ok(), "{retained:?}");
            assert_eq!(traces.len(), 1);
            assert_eq!(index.len(), 1);
        } else {
            for original in [equal.map(|_| ()), retained.map(|_| ())] {
                let Err(PolicyStateError::NativeKey(ModelKeyError::Encoding(
                    EncodingRefusal::Limit(limit),
                ))) = original
                else {
                    panic!("the original key's exact configured byte refusal is required: {original:?}");
                };
                assert_eq!(limit.configured_bound(), bound);
                assert!(limit.actual() > u128::from(bound));
                assert_eq!(limit.setting().name(), "identity.input_bytes");
            }
            assert!(traces.is_empty());
            assert!(index.is_empty());
        }
    }
}
/// Prepared native letters keep their subject's exact identity allowance on
/// both cold observations and cached repeat reads.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
fn prepared_policy_readers_keep_the_original_identity_allowance() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_eval::automaton::StepPolicy;
    use fsl_eval::model_subject::{AtomStop, ModelLetters};
    use fsl_eval::temporal::AtomReading;
    use fsl_foundation::diagnostic::EncodingRefusal;

    let world = positive_policy_world("always holds(c.number != 4)");
    let wide = world_system(&world);
    let initial = wide.try_initial().unwrap().remove(0);
    let bytes = wide
        .state_key(
            &initial,
            IdentityLimits {
                input_bytes: u64::MAX,
            },
        )
        .unwrap()
        .0;
    let exact = u64::try_from(bytes.len()).unwrap();
    assert!(exact > 0);
    let node = &world.package.checked().temporal_clauses()[0];
    let policy = StepPolicy::new(node.clause()).unwrap();
    for bound in [0, exact - 1, exact, u64::MAX] {
        let system =
            world_system(&world).with_identity_limits(IdentityLimits { input_bytes: bound });
        system.share_evaluation_meter(UNLIMITED);
        let initial = system.try_initial().unwrap().remove(0);
        let instance = system.instances(&node.clause().over().1).unwrap().remove(0);
        let prepared = system
            .prepare_clause_letters_with_meter(node, &mut system.evaluation_meter())
            .unwrap();
        let letters = prepared.reader();
        for _ in 0..2 {
            let actual = letters.atom(
                policy.atom(),
                &instance,
                &initial,
                &mut system.evaluation_meter(),
            );
            if bound >= exact {
                assert_eq!(actual.unwrap(), AtomReading::True);
                assert_eq!(letters.observations(), 1);
            } else {
                let Err(AtomStop::Encoding(EncodingRefusal::Limit(limit))) = actual else {
                    panic!("prepared letters must keep the original identity refusal: {actual:?}");
                };
                assert_eq!(limit.configured_bound(), bound);
                assert!(limit.actual() > u128::from(bound));
                assert_eq!(limit.setting().name(), "identity.input_bytes");
                assert_eq!(letters.observations(), 0);
            }
        }
    }
}

/// A compact policy stops at the original native observation refusal;
/// an unread atom is never evidence that the policy is false.
#[test]
#[trace("FR-259-AC-6", "FR-259-AC-7", "FR-1012-AC-19")]
fn compact_policy_readers_keep_the_original_identity_refusal() {
    use filament_semantic_value::identity_limits::IdentityLimits;
    use fsl_foundation::diagnostic::EncodingRefusal;
    use fsl_replay::plan_certificate::CheckedPlanReader;
    let world = positive_policy_world("always holds(c.number != 4)");
    let wide = world_system(&world);
    let initial = wide.try_initial().unwrap().remove(0);
    let exact = u64::try_from(
        wide.state_key(
            &initial,
            IdentityLimits {
                input_bytes: u64::MAX,
            },
        )
        .unwrap()
        .0
        .len(),
    )
    .unwrap();
    assert!(exact > 0);
    for bound in [0, exact - 1, exact, u64::MAX] {
        let system =
            world_system(&world).with_identity_limits(IdentityLimits { input_bytes: bound });
        let initial = system.try_initial().unwrap().remove(0);
        let node = &world.package.checked().temporal_clauses()[0];
        let mut rules = CheckedPlanReader::new(
            &world.package,
            &world.package.checker_record().syntheses()[0],
            &system,
            vec![node],
            UNLIMITED,
        )
        .unwrap();
        let actual = rules.policy_start(0, &initial);
        if bound >= exact {
            assert!(matches!(actual, Ok(MonitorStep::Continue(_))), "{actual:?}");
        } else {
            let Err(RuleStop::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(
                EncodingRefusal::Limit(limit),
            ))) = actual
            else {
                panic!("the original native atom refusal must stop the policy: {actual:?}");
            };
            assert_eq!(limit.configured_bound(), bound);
            assert!(limit.actual() > u128::from(bound));
            assert_eq!(limit.setting().name(), "identity.input_bytes");
        }
    }
}

/// A clock-free native transition may occur at different dense times. Those
/// actual stamps must distinguish policy histories with the same native states.
#[test]
#[trace("FR-1011-AC-2", "FR-1012-AC-19")]
fn native_policy_timestamps_keep_distinct_times_and_original_stops() {
    use fsl_eval::automaton::{
        append_policy_stamp, append_policy_state, copy_policy_stamps, copy_policy_trace,
        retain_policy_trace, PolicyStateError,
    };
    use fsl_eval::simulation::TransitionSystem as _;
    let world = native_plan_world_with_profile(
        POLICY_DIAMOND_MODEL,
        "dimension Time; unit ms : Time = rational(1,1); time M dense unit ms; type Lengths = Int[1,1]; synthesis Reach using t grammar M::Counter domain Lengths satisfies { true };",
        "filament.temporal.complete/v1",
        &[],
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let system = world_system(&world);
    let initial = system.try_initial().unwrap().remove(0);
    let post = system.successors(&initial).unwrap().successors.remove(0).1;
    system.share_evaluation_meter(UNLIMITED);
    let mut states = Vec::new();
    for state in [&initial, &post] {
        append_policy_state(&system, &mut states, state, &mut system.evaluation_meter()).unwrap();
    }
    let mut traces = Vec::new();
    let mut index = Vec::new();
    let mut ids = Vec::new();
    for delay in [1, 2, 1] {
        let mut stamps = Vec::new();
        for increment in [0, delay] {
            append_policy_stamp(
                &system,
                &mut stamps,
                &integer(increment),
                &mut system.evaluation_meter(),
            )
            .unwrap();
        }
        let prefix = copy_policy_trace(&system, &states, &mut system.evaluation_meter()).unwrap();
        let id = retain_policy_trace(
            &system,
            0,
            prefix,
            stamps,
            &mut traces,
            &mut index,
            &mut system.evaluation_meter(),
        )
        .unwrap();
        assert_eq!(
            copy_policy_stamps(&system, 0, &id, &index, &mut system.evaluation_meter()).unwrap(),
            [integer(0), integer(delay)],
        );
        ids.push(id);
    }
    assert_ne!(ids[0], ids[1], "different original times cannot merge");
    assert_eq!(
        ids[0], ids[2],
        "identical original histories retain their stable identity"
    );
    assert_eq!(traces.len(), 2);
    for (limits, counter) in [
        (
            ScalarLimits {
                work_units: 0,
                ..UNLIMITED
            },
            "work_units",
        ),
        (
            ScalarLimits {
                result_units: 0,
                ..UNLIMITED
            },
            "result_units",
        ),
    ] {
        system.share_evaluation_meter(limits);
        let result = append_policy_stamp(
            &system,
            &mut Vec::new(),
            &integer(1),
            &mut system.evaluation_meter(),
        );
        assert!(
            matches!(result, Err(PolicyStateError::Accounting(original)) if original.limit_kind.as_str() == counter)
        );
    }
    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        system.share_evaluation_meter(UNLIMITED);
        let cancel = Cancel::new();
        system.cancel_plan_with(&cancel);
        cancel.cancel(cause);
        assert!(matches!(
            append_policy_stamp(&system, &mut Vec::new(), &integer(1), &mut system.evaluation_meter()),
            Err(PolicyStateError::Cancelled(actual)) if actual == cause,
        ));
        assert_eq!(preparation_totals(&system), (0, 0));
    }
}

#[test]
#[trace("FR-1012-AC-22", "FR-1012-AC-23")]
fn independent_fixed_plan_rules_reject_forged_goal_free_answers() {
    use fsl_replay::plan_certificate_transport::CertificateKind;
    use fsl_replay::{PlanCertificateCheckRequest, PlanCertificateCheckStop, PlanCertificateOutcome};

    fn check_forged_answer(
        mut request: PlanCertificateCheckRequest<'_>,
    ) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
        assert!(request.plan_value.is_some(), "the producer found a replayable plan");
        request.plan_value = None;
        request.transport.kind = CertificateKind::Closure;
        for entry in &mut request.transport.entries {
            entry.value = None;
        }
        fsl_replay::check_plan_certificate(request)
    }

    let counted = (model_world::BOUNDED, "model-steps");
    let tick = ("filament.temporal.timed/v1", "model-time");
    let tick_source = "dimension Time; unit ms : Time = rational(1,1); time M tick M::Counter::right period 2 ms unit ms;";
    for (length, time, clock, activation, formula) in [
        (0, "", counted, "on origin", "once[1,1] not holds(c.number = 0) and once[1,1] (eventually[1,1] holds(c.number = 0)) and eventually[1,1] (always[0,1] holds(c.number = 0))"),
        (1, "", counted, "on each (q: M::Counter) when (q.number >= 0)", "capture e: Boolean = q.number >= 0; always[0,1] eventually[0,1] holds((c.number >= 0) = e)"),
        (0, tick_source, tick, "on origin", "eventually[2 ms,2 ms] holds(c.number = 0)"),
        (0, tick_source, tick, "on each (q: M::Counter)", "eventually(0 ms,2 ms] holds(c.number = 0)"),
        (1, tick_source, tick, "on each (q: M::Counter) when (q.number >= 0)", "eventually(0 ms,2 ms] holds(c.number >= 0)"),
    ] {
        let synthesis_profile = if time.is_empty() { "v" } else { "planProfile" };
        let world = native_plan_world_with_clock(
            POLICY_DIAMOND_MODEL,
            &format!("{time} type Lengths = Int[{length},{length}]; synthesis Reach using {synthesis_profile} grammar M::Counter domain Lengths satisfies {{ true }};"),
            clock,
            &[model_world::Clause { activation, formula }],
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        let synthesis = &world.package.checker_record().syntheses()[0];
        let policy = &world.package.checked().temporal_clauses()[0];
        let policies = [policy];
        let selection = fsl_replay::SourcePlanSelection::new(&world.package, synthesis, &policies);
        let mut checker = CheckedPackagePlanCertificateChecker::new(
            fsl_replay::checked_subject(&world.subject_populations(&[("counters", &["c"])], UNLIMITED).simulation, Vec::new()).unwrap(),
            fsl_replay::PlanCertificateSelection::Source(selection),
            checker_stop_cause,
            check_forged_answer,
        );
        let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(&world.package, synthesis, &system, vec![policy], UNLIMITED).unwrap();
        let result = search(&system, &mut rules, &NativePlanOperations, &mut checker, PlanSearchRequest {
            lengths: PlanLengths::new(length, length).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        }).unwrap();
        assert_eq!(result.status, PlanStatus::Feasible, "{formula}: {result:?}");
        let certificate = result.certificate.expect("the altered certificate was checked");
        assert!(matches!(certificate.outcome, CertificateOutcome::Rejected { rule: CertificateRule::GoalFree, .. }), "{certificate:?}");
    }
}
#[test]
#[trace("FR-1012-AC-24")]
fn independent_dense_plan_rules_reject_flipped_idle_tail_labels() {
    use fsl_replay::{
        PlanCertificateCheckRequest, PlanCertificateCheckStop, PlanCertificateOutcome,
    };

    fn flip_labels(
        mut request: PlanCertificateCheckRequest<'_>,
    ) -> Result<PlanCertificateOutcome, PlanCertificateCheckStop> {
        for cell in &mut request.transport.entries[0].timed_cells {
            assert_eq!(cell.1, request.plan_value.is_none());
            cell.1 = !cell.1;
        }
        assert!(!request.transport.entries[0].timed_cells.is_empty());
        fsl_replay::check_plan_certificate(request)
    }

    let clock = ("filament.temporal.timed/v1", "model-time");
    for (formula, expected) in [
        (
            "always[1 half,1 half] holds(c.number != 0)",
            PlanStatus::Incomplete,
        ),
        (
            "eventually[2 ms,2 ms] holds(c.number = 0)",
            PlanStatus::Incomplete,
        ),
        (
            "always[0 ms,1 ms] holds(c.number = 0)",
            PlanStatus::Feasible,
        ),
        (
            "always[0 ms,1 ms] (eventually[0 ms,1 ms] holds(c.number = 0) and holds(c.number >= 0))",
            PlanStatus::Feasible,
        ),
        (
            "eventually(3 ms,*) holds(c.number = 0)",
            PlanStatus::Feasible,
        ),
    ] {
        let world = native_plan_world_with_clock(
            POLICY_DIAMOND_MODEL,
            "dimension Time; unit ms : Time = rational(1,1); unit half : Time = rational(1,2) * ms; time M dense unit ms; type Lengths = Int[0,0]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies { true };",
            clock,
            &[model_world::Clause { activation: "on origin", formula }],
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        let synthesis = &world.package.checker_record().syntheses()[0];
        let policy = &world.package.checked().temporal_clauses()[0];
        let policies = [policy];
        let selection = fsl_replay::SourcePlanSelection::new(&world.package, synthesis, &policies);
        let mut checker = CheckedPackagePlanCertificateChecker::new(
            fsl_replay::checked_subject(
                &world
                    .subject_populations(&[("counters", &["c"])], UNLIMITED)
                    .simulation,
                Vec::new(),
            )
            .unwrap(),
            fsl_replay::PlanCertificateSelection::Source(selection),
            checker_stop_cause,
            flip_labels,
        );
        let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(
            &world.package,
            synthesis,
            &system,
            vec![policy],
            UNLIMITED,
        )
        .unwrap();
        let result = fsl_analyze::plan_search::search(
            &system,
            &mut rules,
            &mut checker,
            PlanSearchRequest {
                lengths: PlanLengths::new(0, 0).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            },
        )
        .unwrap();
        assert_eq!(result.status, expected, "{formula}: {result:?}");
        let certificate = result
            .certificate
            .expect("the altered certificate was checked");
        assert!(
            matches!(
                certificate.outcome,
                CertificateOutcome::Rejected {
                    rule: CertificateRule::Closure,
                    entry: 0
                }
            ),
            "{certificate:?}"
        );
    }
}
#[test]
#[trace("FR-1012-AC-24")]
fn an_unbounded_dense_source_window_holds_on_every_divergent_tail() {
    let world = native_plan_world_with_clock(
        POLICY_DIAMOND_MODEL,
        "dimension Time; unit ms : Time = rational(1,1); time M dense unit ms; type Lengths = Int[0,0]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies { true };",
        ("filament.temporal.timed/v1", "model-time"),
        &[model_world::Clause {
            activation: "on origin",
            formula: "eventually(3 ms,*) holds(c.number = 0)",
        }],
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let system = world_system(&world);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let policy = &world.package.checked().temporal_clauses()[0];
    let policies = [policy];
    let selection = fsl_replay::SourcePlanSelection::new(&world.package, synthesis, &policies);
    let mut checker = CheckedPackagePlanCertificateChecker::new(
        fsl_replay::checked_subject(
            &world
                .subject_populations(&[("counters", &["c"])], UNLIMITED)
                .simulation,
            Vec::new(),
        )
        .unwrap(),
        fsl_replay::PlanCertificateSelection::Source(selection),
        checker_stop_cause,
        fsl_replay::check_plan_certificate,
    );
    let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(
        &world.package,
        synthesis,
        &system,
        vec![policy],
        UNLIMITED,
    )
    .unwrap();
    let result = fsl_analyze::plan_search::search(
        &system,
        &mut rules,
        &mut checker,
        PlanSearchRequest {
            lengths: PlanLengths::new(0, 0).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        },
    )
    .unwrap();
    assert_eq!(result.status, PlanStatus::Optimal, "{result:?}");
    assert!(result.plan.unwrap().steps.is_empty());
    assert_eq!(
        result.certificate.unwrap().outcome,
        CertificateOutcome::Accepted
    );
}

#[test]
#[trace("FR-1012-AC-19", "FR-1012-AC-24")]
fn dense_policy_preparation_uses_the_current_request_ledger() {
    use filament_exact::{ChargePoint, LimitKind};
    use fsl_eval::automaton::PolicyStateError;

    let world = native_plan_world_with_clock(
        POLICY_DIAMOND_MODEL,
        "dimension Time; unit ms : Time = rational(1,1); time M dense unit ms; type Lengths = Int[0,0]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies { true };",
        ("filament.temporal.timed/v1", "model-time"),
        &[model_world::Clause {
            activation: "on origin",
            formula: "eventually[0 ms,1 ms] holds(c.number = 0)",
        }],
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let system = world_system(&world);
    let synthesis = &world.package.checker_record().syntheses()[0];
    let policy = &world.package.checked().temporal_clauses()[0];
    let mut reader = fsl_replay::plan_certificate::CheckedPlanReader::new(
        &world.package,
        synthesis,
        &system,
        vec![policy],
        UNLIMITED,
    )
    .unwrap();
    assert!(!reader.has_empty_policy_instance().unwrap());

    system.share_evaluation_meter(ScalarLimits { work_units: 0, ..UNLIMITED });
    let original = reader.has_empty_policy_instance().unwrap_err();
    let RuleStop::NativePolicy(PolicyStateError::Accounting(next)) = original else {
        panic!("expected the original temporal visit denial: {original:?}");
    };
    assert_eq!(next.limit_kind, LimitKind::WorkUnits);
    assert_eq!(next.limit, 0);
    assert_eq!(next.consumed, 0);
    assert_eq!(next.next_charge, Integer::one());
    assert_eq!(next.charge_point, ChargePoint::TemporalVisit);

    system.share_evaluation_meter(ScalarLimits { result_units: 0, ..UNLIMITED });
    let original = reader.has_empty_policy_instance().unwrap_err();
    let RuleStop::NativePolicy(PolicyStateError::Accounting(next)) = original else {
        panic!("expected the original program storage denial: {original:?}");
    };
    assert_eq!(next.limit_kind, LimitKind::ResultUnits);
    assert_eq!(next.limit, 0);
    assert_eq!(next.consumed, 0);
    assert_eq!(
        next.next_charge,
        Integer::from(std::mem::size_of::<Option<fsl_eval::automaton::TimedClaim>>()),
    );
    assert_eq!(next.charge_point, ChargePoint::ModelCandidate);

    let cancel = Cancel::new();
    system.cancel_plan_with(&cancel);
    system.share_evaluation_meter(UNLIMITED);
    cancel.cancel(CancelCause::Deadline);
    assert!(matches!(reader.has_empty_policy_instance(), Err(RuleStop::Cancelled(CancelCause::Deadline))));
}

#[test]
#[trace("FR-1012-AC-23")]
fn independent_tick_checker_rejects_forged_wins_at_wrong_ticks_and_activations() {
    let model = r#"language "ix:native" edition "1-draft";
        domain "test/native-plan";
        object Counter {
            number: Int[0,3];
            operation work() modifies self.number { pre Work { self.number = 0 }; post Worked { self.number = 2 }; }
            operation tick() modifies self.number { pre Tick { self.number = 2 }; post Ticked { self.number = 3 }; }
        }
        population counters: Counter;"#;
    let captured = "capture e: Boolean = q.number = 2; once[2 ms,2 ms] holds((c.number = 2) = e)";
    let tick = ("filament.temporal.timed/v1", "model-time");
    let word = |activation, formula| model_world::Clause { activation, formula };
    for (length, clauses, rejection) in [
        (0, [word("on origin", "eventually[2 ms,2 ms] holds(c.number = 0)"),
             word("on origin", "eventually[1 ms,1 ms] holds(c.number = 0)")], CertificateRule::Goal),
        (2, [word("on each (q: M::Counter) when (q.number = 3)", captured),
             word("on each (q: M::Counter) when (q.number >= 2)", captured)], CertificateRule::Closure),
    ] {
        let world = native_plan_world_with_clock(
            model,
            &format!("dimension Time; unit ms : Time = rational(1,1); time M tick M::Counter::tick period 2 ms unit ms; type Lengths = Int[{length},{length}]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies {{ true }};"),
            tick,
            &clauses,
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let synthesis = &world.package.checker_record().syntheses()[0];
        let policies = world.package.checked().temporal_clauses();
        let supplied = &policies[0];
        for (checked, expected) in [(&policies[0], None), (&policies[1], Some(rejection))] {
            let system = world_system(&world);
            let policy = [checked];
            let selection = fsl_replay::SourcePlanSelection::new(&world.package, synthesis, &policy);
            let mut checker = CheckedPackagePlanCertificateChecker::new(
                fsl_replay::checked_subject(&world.subject_populations(&[("counters", &["c"])], UNLIMITED).simulation, Vec::new()).unwrap(),
                fsl_replay::PlanCertificateSelection::Source(selection),
                checker_stop_cause,
                fsl_replay::check_plan_certificate,
            );
            let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(&world.package, synthesis, &system, vec![supplied], UNLIMITED).unwrap();
            let result = search(&system, &mut rules, &NativePlanOperations, &mut checker, PlanSearchRequest {
                lengths: PlanLengths::new(length, length).unwrap(),
                limits: PlanSearchLimits::default(),
                cancel: &Cancel::new(),
                fault: None,
            }).unwrap();
            assert!(result.plan.is_some(), "the producer supplied the genuine sibling witness: {result:?}");
            let outcome = result.certificate.expect("actual independent certificate verdict").outcome;
            match expected {
                None => assert_eq!(outcome, CertificateOutcome::Accepted),
                Some(expected) => assert_eq!(outcome, CertificateOutcome::Rejected { rule: expected, entry: 0 }),
            }
        }
    }
}

#[trace("FR-1012-AC-23")]
#[test]
fn native_tick_word_funds_the_original_allocation_prefix() {
    use filament_exact::{ChargePoint, LimitKind};
    use fsl_eval::simulation::model::{read_prepared_tick_plan_clause, ClauseSource};
    use fsl_eval::temporal::{TemporalOutcome, TimedTrace};

    for activation in ["on origin", "on each (q: M::Counter)"] {
        let world = native_plan_world_with_clock(
            POLICY_DIAMOND_MODEL,
            "dimension Time; unit ms : Time = rational(1,1); time M tick M::Counter::right period 2 ms unit ms; type Lengths = Int[0,0]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies { true };",
            ("filament.temporal.timed/v1", "model-time"),
            &[model_world::Clause { activation, formula: "eventually[64 ms,64 ms] true" }],
            &[("c", json!({"number":{"integer":"0"}}))],
        );
        let system = world_system(&world);
        let clause = &world.package.checked().temporal_clauses()[0];
        let states = system.try_initial().unwrap();
        let instances = system
            .instances_with_meter(&clause.clause().over().1, &mut system.fresh_meter())
            .unwrap();
        let letters = system
            .prepare_plan_clause_letters(ClauseSource::Source(clause), &mut system.fresh_meter())
            .unwrap();
        let trace = TimedTrace::lasso(vec![integer(0)], 0, integer(2)).unwrap();
        let read = || {
            read_prepared_tick_plan_clause::<RuleStop>(
                &letters,
                &instances,
                &states,
                &trace,
                &mut system.evaluation_meter(),
            )
            .unwrap()
        };

        system.share_evaluation_meter(UNLIMITED);
        assert!(matches!(read(), TemporalOutcome::Holds), "{activation}");
        let (work, exact) = preparation_totals(&system);
        assert!(exact > 0 && work > 0);
        system.share_evaluation_meter(ScalarLimits {
            result_units: exact,
            ..UNLIMITED
        });
        assert!(matches!(read(), TemporalOutcome::Holds), "{activation}");
        assert_eq!(preparation_totals(&system), (work, exact));
        for bound in [0, exact - 1] {
            system.share_evaluation_meter(ScalarLimits {
                result_units: bound,
                ..UNLIMITED
            });
            let TemporalOutcome::Incomplete(first) = read() else {
                panic!("{activation} did not deny storage at {bound}")
            };
            let (prefix_work, prefix_storage) = preparation_totals(&system);
            assert_eq!(first.limit_kind, LimitKind::ResultUnits);
            assert_eq!(first.charge_point, ChargePoint::ModelCandidate);
            assert_eq!(first.limit, bound);
            assert_eq!(first.consumed, prefix_storage);
            assert!(first.consumed + first.next_charge.to_u64().unwrap() > bound);
            assert!(prefix_work < work);
        }
        let cancel = Cancel::new();
        system.share_evaluation_meter(UNLIMITED);
        system.cancel_plan_with(&cancel);
        cancel.cancel(CancelCause::Requested);
        assert!(matches!(read(), TemporalOutcome::Incomplete(first) if first.consumed == 0));
        assert_eq!(preparation_totals(&system), (0, 0));
        assert_eq!(system.plan_cancel_cause(), Some(CancelCause::Requested));
    }

    let world = native_plan_world_with_clock(
        POLICY_DIAMOND_MODEL,
        "dimension Time; unit ms : Time = rational(1,1); time M tick M::Counter::right period 2 ms unit ms; type Lengths = Int[0,0]; synthesis Reach using planProfile grammar M::Counter domain Lengths satisfies { true };",
        ("filament.temporal.timed/v1", "model-time"),
        &[model_world::Clause { activation: "on origin", formula: "eventually[0 ms,1 ms] false" }],
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let system = world_system(&world);
    let clause = &world.package.checked().temporal_clauses()[0];
    let states = system.try_initial().unwrap();
    let instances = system.instances_with_meter(
        &clause.clause().over().1,
        &mut system.fresh_meter(),
    ).unwrap();
    let letters = system.prepare_plan_clause_letters(
        ClauseSource::Source(clause),
        &mut system.fresh_meter(),
    ).unwrap();
    let read = |trace: &TimedTrace| {
        read_prepared_tick_plan_clause::<RuleStop>(
            &letters,
            &instances,
            &states,
            trace,
            &mut system.evaluation_meter(),
        ).unwrap()
    };

    for (through, insufficient) in [(integer(0), true), (integer(1), false), (integer(2), false)] {
        system.share_evaluation_meter(UNLIMITED);
        let trace = TimedTrace::through(vec![integer(0)], through).unwrap();
        let result = read(&trace);
        assert_eq!(
            matches!(result, TemporalOutcome::Pending),
            insufficient,
            "finite trace through its boundary yields {result:?}",
        );
        if !insufficient {
            assert!(matches!(result, TemporalOutcome::Violated { .. }), "{result:?}");
        }
    }

    let trace = TimedTrace::through(vec![integer(0)], integer(1)).unwrap();
    system.share_evaluation_meter(UNLIMITED);
    assert!(matches!(read(&trace), TemporalOutcome::Violated { .. }));
    let (work, exact_storage) = preparation_totals(&system);
    assert!(work > 0 && exact_storage > 0);

    system.share_evaluation_meter(ScalarLimits { result_units: exact_storage, ..UNLIMITED });
    assert!(matches!(read(&trace), TemporalOutcome::Violated { .. }));
    assert_eq!(preparation_totals(&system), (work, exact_storage));

    system.share_evaluation_meter(ScalarLimits { result_units: exact_storage - 1, ..UNLIMITED });
    let TemporalOutcome::Incomplete(first) = read(&trace) else {
        panic!("the one-short through arithmetic allowance is incomplete")
    };
    let (prefix_work, prefix_storage) = preparation_totals(&system);
    assert_eq!(first.limit_kind, LimitKind::ResultUnits);
    assert_eq!(first.charge_point, ChargePoint::ModelCandidate);
    assert_eq!(first.limit, exact_storage - 1);
    assert_eq!(first.consumed, prefix_storage);
    assert!(first.consumed + first.next_charge.to_u64().unwrap() > exact_storage - 1);
    assert!(prefix_work < work);
}

#[test]
#[trace("FR-1012-AC-22")]
fn independent_counted_checker_requires_the_reported_value_to_have_a_goal() {
    let clock = (model_world::BOUNDED, "model-steps");
    let world = native_plan_world_with_clock(
        POLICY_DIAMOND_MODEL,
        "type Lengths = Int[0,0]; synthesis Reach using v grammar M::Counter domain Lengths satisfies { true };",
        clock,
        &[
            model_world::Clause { activation: "on origin", formula: "eventually[1,1] (holds(c.number = 0) and holds(true))" },
            model_world::Clause { activation: "on origin", formula: "eventually[1,1] (holds(c.number != 0) and holds(true))" },
        ],
        &[("c", json!({"number":{"integer":"0"}}))],
    );
    let synthesis = &world.package.checker_record().syntheses()[0];
    let policies = world.package.checked().temporal_clauses();
    for (checked, expected) in [(&policies[0], CertificateOutcome::Accepted),
                                (&policies[1], CertificateOutcome::Rejected { rule: CertificateRule::Goal, entry: 0 })] {
        let system = world_system(&world);
        let policy = [checked];
        let selection = fsl_replay::SourcePlanSelection::new(&world.package, synthesis, &policy);
        let mut checker = CheckedPackagePlanCertificateChecker::new(
            fsl_replay::checked_subject(&world.subject_populations(&[("counters", &["c"])], UNLIMITED).simulation, Vec::new()).unwrap(),
            fsl_replay::PlanCertificateSelection::Source(selection),
            checker_stop_cause,
            fsl_replay::check_plan_certificate,
        );
        let mut rules = fsl_replay::plan_certificate::CheckedPlanReader::new(&world.package, synthesis, &system, vec![&policies[0]], UNLIMITED).unwrap();
        let result = search(&system, &mut rules, &NativePlanOperations, &mut checker, PlanSearchRequest {
            lengths: PlanLengths::new(0, 0).unwrap(),
            limits: PlanSearchLimits::default(),
            cancel: &Cancel::new(),
            fault: None,
        }).unwrap();
        assert!(result.plan.is_some(), "the producer supplied the genuine sibling witness: {result:?}");
        assert_eq!(result.certificate.unwrap().outcome, expected);
    }
}
