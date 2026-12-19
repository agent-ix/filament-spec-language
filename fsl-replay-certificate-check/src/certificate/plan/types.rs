// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FR-650 plan-certificate data and rule interface.

pub(crate) use crate::limits::plan_search::{PlanLimit, PlanSearchLimits};
use filament_exact::{CancelCause, LimitKind, Needed, PhysicalStop, Rational, Stop};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::exec::Exec;
use fsl_foundation::stop_record::{NotAStop, StopCause, StopRecord};
use fsl_eval::simulation::model::{
    Action, Draw, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::ExpansionStop;
use ix_trace_rs::implements;

pub(crate) fn zero() -> Rational {
    Rational::from_integer(filament_exact::Integer::from(0_i64))
}

/// The plan lengths the declaration's `domain` admits: an integer range
/// with both bounds and no negative value (FSpec FR-650, FR-806).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct PlanLengths {
    min: u64,
    max: u64,
}

impl PlanLengths {
    /// The lengths `min..=max`; `None` when `min > max`.
    pub(crate) const fn new(min: u64, max: u64) -> Option<Self> {
        if min > max {
            None
        } else {
            Some(Self { min, max })
        }
    }

    /// Whether a plan of `length` steps is a value of the domain.
    pub(crate) const fn contains(&self, length: u64) -> bool {
        self.min <= length && length <= self.max
    }

    /// `max D`, the longest plan explored.
    pub(crate) const fn max(&self) -> u64 {
        self.max
    }
}

/// The objective's direction (FSpec FR-802 "Comparison").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum Direction {
    /// Smaller values improve.
    Minimize,
    /// Greater values improve.
    Maximize,
}

/// FSpec FR-802's classification of the objective.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ObjectiveKind {
    /// A sum of per-step costs (including `length`, whose cost is 1 per
    /// step): [`PlanRules::step_cost`] supplies each term.
    StepSum,
    /// Any other objective: [`PlanRules::objective`] evaluates it on a
    /// completed plan.
    General,
}

/// The result of evaluating a general objective on a completed plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ObjectiveEvaluation {
    /// A comparable exact projection of the typed objective value.
    Value(Rational),
    /// The objective is undefined for this plan.
    Undefined,
    /// A floating-point NaN excludes this plan under FR-802.
    NaN,
}

/// A policy monitor's verdict after reading one position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum MonitorStep {
    /// The prefix is still admissible; the monitor's next canonical state.
    Continue(Vec<u8>),
    /// A safety monitor rejected the prefix, which is pruned (FSpec FR-803).
    Reject,
}

/// A plan-owned invocation identity plus its canonical runtime outcome.
/// Native ModelTransition remains unchanged for every other model caller.
#[derive(Clone, Debug)]
pub(crate) struct PlanStep {
    invocation: ModelTransition,
    outcome_ordinal: Option<u64>,
    delay: Rational,
    objective_bound: Option<(Rational, bool)>,
    native: Option<std::sync::Arc<(filament_exact::ObjectReference, Vec<filament_exact::Value>)>>,
    scheduled: Option<std::sync::Arc<ScheduledIdentity>>,
}

/// One model state and its exact weight in a probabilistic plan prefix.
#[derive(Clone, Debug)]
pub(crate) struct PlanOutcome {
    /// The model state reached on this outcome.
    pub(crate) state: ModelSimState,
    /// The exact probability of reaching `state`.
    pub(crate) probability: Rational,
    /// Policy monitor state on this outcome.
    pub(crate) monitors: Vec<Vec<u8>>,
}

/// One adversarial choice of the model's stochastic transition relation.
#[derive(Clone, Debug)]
pub(crate) struct PlanScenario {
    /// The exact weighted support in this adversarial scenario.
    pub(crate) outcomes: Vec<PlanOutcome>,
}

impl PartialEq for PlanStep {
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn eq(&self, other: &Self) -> bool {
        self.invocation == other.invocation
            && self.outcome_ordinal == other.outcome_ordinal
            && self.delay == other.delay
            && self.objective_bound == other.objective_bound
    }
}
impl Eq for PlanStep {}
impl PartialOrd for PlanStep {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}
impl Ord for PlanStep {
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        (
            &self.invocation,
            self.outcome_ordinal,
            &self.delay,
            &self.objective_bound,
        )
            .cmp(&(
                &other.invocation,
                other.outcome_ordinal,
                &other.delay,
                &other.objective_bound,
            ))
    }
}
impl PlanStep {
    /// Reconstitute checker-local transition data from the base transport.
    pub(crate) fn from_certificate_step(
        step: crate::plan_certificate_transport::CertificateStep,
    ) -> Self {
        Self {
            invocation: step.invocation,
            outcome_ordinal: step.outcome_ordinal,
            delay: step.delay,
            objective_bound: step.objective_bound,
            native: step.native,
            scheduled: step.scheduled,
        }
    }

    /// Bind an invocation to an ordinal, present only for multiple outcomes.
    pub(crate) fn new(invocation: ModelTransition, outcome_ordinal: Option<u64>) -> Self {
        Self {
            invocation,
            outcome_ordinal,
            delay: zero(),
            objective_bound: None,
            native: None,
            scheduled: None,
        }
    }

    /// Attach a timed delay and its exact elapsed infimum contribution.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub(crate) fn with_timed_objective(
        mut self,
        delay: Rational,
        infimum: Rational,
        attained: bool,
    ) -> Self {
        self.delay = delay;
        self.objective_bound = Some((infimum, attained));
        self
    }

    /// The exact delay before this invocation, zero for untimed plans.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub(crate) fn delay(&self) -> &Rational {
        &self.delay
    }

    pub(crate) fn with_delay(mut self, delay: Rational) -> Self {
        self.delay = delay;
        self
    }

    /// Retain the values supplied by the native runtime's Completed event.
    /// The runtime constructs the transition from these same admitted values.
    ///
    /// # Errors
    ///
    /// [`RuleStop::Stopped`] when the retained step (its receiver, arguments
    /// and identity) would hold more value occurrences than the context's
    /// `value_occurrences` limit, or when cancellation was observed.
    pub(crate) fn from_native(
        invocation: ModelTransition,
        outcome_ordinal: Option<u64>,
        receiver: &filament_exact::ObjectReference,
        arguments: &[filament_exact::Value],
        exec: &Exec<'_>,
    ) -> Result<Self, RuleStop> {
        exec.poll()?;
        let mut occurrences: u64 = 2;
        for value in arguments {
            let count = value
                .occ(exec.bounds(), exec.storage().budget())
                .map_err(|stop| RuleStop::from_stop(exec, stop))?;
            occurrences = occurrences.saturating_add(count.to_u64().unwrap_or(u64::MAX));
        }
        let bound = exec.bounds().limits().value_occurrences;
        if occurrences > bound {
            return Err(RuleStop::from_stop(
                exec,
                Stop::ValueLimit {
                    limit: LimitKind::ValueOccurrences,
                    bound,
                    needed: Needed::Exact(occurrences),
                },
            ));
        }
        Ok(Self {
            invocation,
            outcome_ordinal,
            delay: zero(),
            objective_bound: None,
            native: Some(std::sync::Arc::new((receiver.clone(), arguments.to_vec()))),
            scheduled: None,
        })
    }

    /// Retain one representative draw for an action while keeping the
    /// scheduled identity, and hence plan arguments, free of random values.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    pub(crate) fn from_action(
        action: &Action,
        draw: &Draw,
        system: &ModelSystem<'_>,
        exec: &Exec<'_>,
    ) -> Result<Self, RuleStop> {
        let positions = system
            .random_parameter_positions(&action.identity.operation)
            .collect::<Vec<_>>();
        let mut random = positions.iter().copied().zip(draw.random.iter());
        let mut arguments = Vec::with_capacity(draw.transition.arguments().len());
        let mut scheduled = action.identity.arguments.iter();
        for position in 0..draw.transition.arguments().len() {
            if positions.binary_search(&position).is_ok() {
                let Some((_, value)) = random.next() else {
                    return Err(RuleStop::Cancelled(CancelCause::Requested));
                };
                arguments.push(value.clone());
            } else {
                let Some(value) = scheduled.next() else {
                    return Err(RuleStop::Cancelled(CancelCause::Requested));
                };
                arguments.push(value.clone());
            }
        }
        if scheduled.next().is_some() || random.next().is_some() {
            return Err(RuleStop::Cancelled(CancelCause::Requested));
        }
        let mut step = Self::from_native(
            draw.transition.clone(),
            None,
            &action.identity.receiver,
            &arguments,
            exec,
        )?;
        step.scheduled = Some(std::sync::Arc::new(action.identity.clone()));
        Ok(step)
    }

    /// The scheduled identity, when random draws are grouped into an action.
    pub(crate) fn scheduled_identity(&self) -> Option<&ScheduledIdentity> {
        self.scheduled.as_deref()
    }

    /// The native receiver and argument values that produced this invocation.
    /// Library-created identities acquire these values only by native replay.
    pub(crate) fn native_values(
        &self,
    ) -> Option<(&filament_exact::ObjectReference, &[filament_exact::Value])> {
        self.native
            .as_ref()
            .map(|native| (&native.0, native.1.as_slice()))
    }
    /// The ordinary native invocation.
    pub(crate) fn invocation(&self) -> &ModelTransition {
        &self.invocation
    }
    /// Zero-based canonical outcome, absent for single-outcome invocations.
    pub(crate) fn outcome_ordinal(&self) -> Option<u64> {
        self.outcome_ordinal
    }
}
impl std::ops::Deref for PlanStep {
    type Target = ModelTransition;
    fn deref(&self) -> &Self::Target {
        &self.invocation
    }
}
impl From<ModelTransition> for PlanStep {
    fn from(invocation: ModelTransition) -> Self {
        Self::new(invocation, None)
    }
}

/// A plan, or a plan prefix: its states from the initial state and the
/// step between each adjacent pair.
#[derive(Clone, Copy, Debug)]
pub(crate) struct PlanView<'p> {
    /// The initial state followed by each step's post-state.
    pub(crate) states: &'p [ModelSimState],
    /// The steps, in plan order.
    pub(crate) steps: &'p [PlanStep],
    /// The adversarial scenarios and their exact weighted supports, or empty
    /// for the ordinary single-state plan route.
    pub(crate) scenarios: &'p [PlanScenario],
    /// The exact probability that the plan's goal holds on its outcomes.
    pub(crate) probability: Option<&'p Rational>,
}

impl PlanView<'_> {
    /// The number of steps.
    pub(crate) fn length(&self) -> usize {
        self.steps.len()
    }
}

/// Why an evaluation the search or the checker asked for stopped it.
#[derive(Debug)]
pub(crate) enum RuleStop {
    /// The original temporal refusal, without string projection or cancellation.
    Temporal(fsl_eval::temporal::TemporalRefusal),
    /// The original native atom refusal, without reducing it to policy false.
    NativeEvaluation(Box<fsl_eval::simulation::model::ClauseOutcome>),
    /// Original checked call or consuming-use preparation, kept whole.
    NativeUse(fsl_eval::value::TemporalUseFailure),
    /// Original native numeric capacity/allocation failure, retained whole.
    NativeCopy(filament_exact::IdentityCopyError<std::convert::Infallible>),
    /// Original model-policy operation failure not reduced to cancellation.
    NativePolicy(fsl_eval::automaton::PolicyStateError),
    /// Original native timed predicate or move stop, retained whole.
    NativeTimed(fsl_eval::simulation::model::TimedStop),
    /// The original refusal of native clause bindings.
    Letters(fsl_eval::simulation::model::LettersRefusal),
    /// A native temporal settlement that supplies no Boolean policy decision.
    TemporalOutcome(fsl_eval::temporal::TemporalOutcome),
    /// An original family cause already retained by its native shared owner.
    SharedFamilyIncomplete(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original independent evaluator contract fault.
    Fault(filament_semantic_value::catalog::InternalFault),
    /// The original native model constructor stopped before a state existed.
    NativeConstruction(ExpansionStop),
    /// A value, storage, search, live-frame or input bound stopped the
    /// evaluation. It establishes nothing about the plan.
    Stopped(Box<StopRecord>),
    /// The existing per-identity encoding byte bound stopped a rule key.
    IdentityLimit {
        /// The bound in force.
        value: u64,
    },
    /// The run was cancelled or its deadline expired, with the observed cause.
    Cancelled(CancelCause),
    /// A semantic family stopped independently of any bound.
    FamilyIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
}

impl From<Box<StopRecord>> for RuleStop {
    /// A cancel or deadline stop keeps its observed cause; every other record
    /// is a bound stop.
    fn from(record: Box<StopRecord>) -> Self {
        match record.cause {
            StopCause::Deadline => Self::Cancelled(CancelCause::Deadline),
            StopCause::Cancelled => Self::Cancelled(CancelCause::Requested),
            _ => Self::Stopped(record),
        }
    }
}

impl RuleStop {
    /// Classify a kernel stop observed under `exec`: a bound or interruption
    /// becomes its record, an allocation failure its native construction stop,
    /// and anything else an evaluator fault.
    pub(crate) fn from_stop(exec: &Exec<'_>, stop: Stop) -> Self {
        match exec.stop_record(stop) {
            Ok(record) => record.into(),
            Err(NotAStop(Stop::Physical(PhysicalStop::Allocation { requested_bytes }))) => {
                Self::NativeConstruction(ExpansionStop::allocation(requested_bytes))
            }
            Err(NotAStop(_)) => Self::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-reader",
                "kernel-stop-is-a-bound-or-an-allocation",
            )),
        }
    }
}

impl From<fsl_eval::temporal::TemporalRefusal> for RuleStop {
    #[implements("FR-1012-AC-19")]
    fn from(original: fsl_eval::temporal::TemporalRefusal) -> Self {
        Self::Temporal(original)
    }
}
impl From<fsl_eval::value::TemporalUseFailure> for RuleStop {
    #[implements("FR-1012-AC-19")]
    fn from(original: fsl_eval::value::TemporalUseFailure) -> Self {
        Self::NativeUse(original)
    }
}

impl From<fsl_eval::model_subject::AtomStop> for RuleStop {
    fn from(original: fsl_eval::model_subject::AtomStop) -> Self {
        use fsl_eval::model_subject::AtomStop;
        match original {
            AtomStop::Encoding(original) => {
                Self::Temporal(fsl_eval::temporal::TemporalRefusal::Encoding(original))
            }
            AtomStop::Stopped(record) => record.into(),
            AtomStop::FamilyIncomplete(original) => Self::FamilyIncomplete(original),
            AtomStop::Refused(original) => Self::NativeEvaluation(original),
            AtomStop::Unobservable(original) => Self::NativeConstruction(original),
            AtomStop::Fault(original) => Self::Fault(original),
        }
    }
}

impl From<fsl_eval::automaton::PolicyStateError> for RuleStop {
    fn from(original: fsl_eval::automaton::PolicyStateError) -> Self {
        match original {
            fsl_eval::automaton::PolicyStateError::Stopped(record) => record.into(),
            fsl_eval::automaton::PolicyStateError::NativeCopy(original) => Self::NativeCopy(original),
            other => Self::NativePolicy(other),
        }
    }
}

impl From<fsl_eval::automaton::AutomatonError> for RuleStop {
    fn from(original: fsl_eval::automaton::AutomatonError) -> Self {
        match original {
            fsl_eval::automaton::AutomatonError::Stopped(record) => record.into(),
            other => Self::NativePolicy(fsl_eval::automaton::PolicyStateError::Automaton(other)),
        }
    }
}

impl From<fsl_eval::temporal::TemporalOutcome> for RuleStop {
    fn from(original: fsl_eval::temporal::TemporalOutcome) -> Self {
        Self::TemporalOutcome(original)
    }
}

impl From<fsl_eval::simulation::model::PlanRegionFailure> for RuleStop {
    fn from(original: fsl_eval::simulation::model::PlanRegionFailure) -> Self {
        use fsl_eval::simulation::model::PlanRegionFailure;
        match original {
            PlanRegionFailure::Automaton(original) => original.into(),
            PlanRegionFailure::Stopped(record) => record.into(),
            PlanRegionFailure::Native(original) => Self::NativeTimed(original),
        }
    }
}

/// A semantic-incomplete cause retained in the producer's original
/// conjunction table, including that table's selected entry authority.
#[derive(Debug)]
pub(crate) struct RetainedPlanSemanticIncomplete {
    source: SharedClauseOutcome,
}

impl RetainedPlanSemanticIncomplete {
    /// Validate the original native variant, returning any other handle unchanged.
    #[implements("FR-090-AC-27")]
    pub(crate) fn new(source: SharedClauseOutcome) -> Result<Self, SharedClauseOutcome> {
        if matches!(
            &*source,
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(_)
        ) {
            Ok(Self { source })
        } else {
            Err(source)
        }
    }

    /// Consume the retained wrapper and return its original native outcome.
    pub(crate) fn into_source(self) -> SharedClauseOutcome {
        self.source
    }
}

/// A running exact objective value, including its family's admitted payload.
/// The payload preserves Decimal scale and rounding state across extensions;
/// ordering and certificate values use the exact Rational projection.
#[derive(Clone, Debug)]
pub(crate) struct StepTotal {
    /// Exact rational projection used for comparisons and certificate values.
    pub(crate) value: Rational,
    pub(crate) carried: Option<filament_exact::Value>,
}

impl StepTotal {
    /// A Rational-only adapter's running value. Source adapters retain their
    /// typed payload instead of reconstructing it from this projection.
    pub(crate) fn from_rational(value: Rational) -> Self {
        Self {
            value,
            carried: None,
        }
    }
}

/// The goal, objective and policy rules of one plan synthesis, evaluated
/// by the caller over its checked expressions and the execution context.
///
/// Every method that evaluates an expression returns `Ok(false)` or
/// `Ok(None)` when the evaluation is undefined (FSpec FR-800 "The goal",
/// FR-802), and [`RuleStop`] when a bound or cancellation stops it.
pub(crate) trait PlanRules {
    fn has_fixed_word_policy(&self) -> bool {
        false
    }

    fn dense_policy_bounds(&self) -> impl Iterator<Item = &Rational> {
        std::iter::empty()
    }

    fn is_dense_policy(&self, _policy: usize) -> bool {
        false
    }

    fn dense_policy_quiescent(&self, _states: &[&ModelSimState]) -> Result<bool, RuleStop> {
        Err(fsl_eval::automaton::PolicyStateError::Invalid.into())
    }

    fn dense_policy_instances(&mut self, _policy: usize) -> Result<usize, RuleStop> {
        Err(fsl_eval::automaton::PolicyStateError::Invalid.into())
    }

    fn dense_policy_bad(
        &mut self,
        _owner: &mut super::timed_regions::PlanZones<'_, '_, '_>,
        _policy: usize,
        _instance: usize,
        _states: &[&ModelSimState],
        _cell: &crate::certificate::zone::Zone<filament_exact::Integer>,
        _prefix: bool,
    ) -> Result<Vec<crate::certificate::zone::Zone<filament_exact::Integer>>, RuleStop> {
        Err(fsl_eval::automaton::PolicyStateError::Invalid.into())
    }

    /// FSpec FR-804's step order key: operation declaration order, then the
    /// arguments in their canonical value order.
    type StepKey: Ord + Clone;

    /// Lend the checker-owned dense timed subject.
    fn dense_timed_system(&self) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
        None
    }
    /// Re-read the checker's own comparisons over the complete timed word.
    fn timed_goal_bounds(&self) -> Result<Vec<(bool, Rational)>, RuleStop> {
        Ok(Vec::new())
    }
    /// Whether the original objective minimizes dense elapsed time.
    fn minimizes_elapsed(&self) -> bool {
        false
    }
    /// Read the authored objective at the checker's own exact elapsed endpoint.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &mut self,
        _plan: &PlanView<'_>,
        elapsed: &Rational,
    ) -> Result<Rational, RuleStop> {
        Ok(elapsed.clone())
    }

    /// The objective's direction.
    fn direction(&self) -> Direction;

    /// The FR-804 order key of `step`.
    ///
    /// # Errors
    /// [`RuleStop`] if the admitted invocation values cannot be retained or
    /// validated under the request's execution context.
    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop>;

    /// Attach plan-specific transition data, such as a timed delay, after the
    /// source model has produced the discrete invocation and post-state.
    ///
    /// # Errors
    /// [`RuleStop`] if the rule cannot derive or admit the transition data.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn prepare_step(
        &mut self,
        _prefix: &PlanView<'_>,
        step: &PlanStep,
        _post: &ModelSimState,
    ) -> Result<Option<PlanStep>, RuleStop> {
        Ok(Some(step.clone()))
    }

    /// The admitted native operation order when this rule uses the gated
    /// source cursor. Other model integrations retain their native interface.
    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        None
    }

    /// Read the checker's own admitted timed guards to defer to native zones.
    fn native_timed_guards(
        &self,
    ) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String, String)]>> {
        None
    }

    /// Whether actions with random arguments are drawn from the model.
    fn probabilistic(&self) -> bool {
        false
    }

    /// The number of policy clauses, in the request's `policy` order.
    fn policy_count(&self) -> usize;

    /// Whether any requested policy has no admitted instance. Implementations
    /// must distinguish a non-reference `over` binding from an empty object
    /// population.
    fn has_empty_policy_instance(&mut self) -> Result<bool, RuleStop> {
        Ok(false)
    }

    /// Allocate the ordered policy vector before retaining any monitor.
    ///
    /// # Errors
    /// [`RuleStop`] before denied storage growth.
    fn policy_states(&mut self) -> Result<Vec<Vec<u8>>, RuleStop> {
        Ok(Vec::with_capacity(self.policy_count()))
    }

    /// Compare monitor vectors through the rule's representation ledger.
    ///
    /// # Errors
    /// The original bound or cancellation stop before inspected bytes.
    fn compare_policy_states(
        &mut self,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, RuleStop> {
        Ok(left.cmp(right))
    }

    /// Policy `policy`'s monitor after reading the initial state.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop>;

    /// The increment from the original prepared step, on this policy's clock.
    /// Model-step policies do not read time; timed rules override tick handling.
    ///
    /// # Errors
    /// The original time-source selection, bound or cancellation stop.
    #[implements("FSpec-FR-808-AC-1")]
    fn policy_elapsed<'step>(
        &mut self,
        _policy: usize,
        step: &'step PlanStep,
    ) -> Result<std::borrow::Cow<'step, Rational>, RuleStop> {
        Ok(std::borrow::Cow::Borrowed(step.delay()))
    }

    /// Policy `policy`'s monitor after the actual elapsed increment and state.
    ///
    /// # Errors
    /// The original native evaluation, bound or cancellation stop.
    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        elapsed: &Rational,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop>;

    /// Whether policy `policy` holds on a completed plan whose monitor is
    /// `monitor`, using the original plan steps and the actual outcome's last
    /// state `last`, read with its terminal stutter (FSpec FR-803).
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        plan: &PlanView<'_>,
        last: &ModelSimState,
    ) -> Result<bool, RuleStop>;

    /// Whether `plan` reaches the goal.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn goal(&mut self, plan: &PlanView<'_>) -> Result<bool, RuleStop>;

    /// The cost of step `index` of `plan`, for a [`ObjectiveKind::StepSum`]
    /// objective; `None` when it is undefined.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Rational>, RuleStop>;

    /// Evaluate one step's cost with any admitted numeric payload needed by
    /// later additions. The default preserves existing Rational adapters.
    ///
    /// # Errors
    /// [`RuleStop`] for cancellation or a denied bound.
    fn step_cost_typed(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<StepTotal>, RuleStop> {
        Ok(self.step_cost(plan, index)?.map(StepTotal::from_rational))
    }

    /// Extend an ordered sum after the engine has inspected the step's sign.
    /// The default preserves existing Rational-only adapters; source rules
    /// retain the actual Decimal policy/scale payload and use typed addition.
    ///
    /// # Errors
    /// [`RuleStop`] for cancellation or a denied bound.
    fn extend_step_sum(
        &mut self,
        plan: &PlanView<'_>,
        total: &StepTotal,
        cost: &StepTotal,
    ) -> Result<Option<StepTotal>, RuleStop> {
        Ok(self
            .accumulate_step_cost(plan, &total.value, &cost.value)?
            .map(StepTotal::from_rational))
    }

    /// Rational-only fallback for the default `extend_step_sum` adapter.
    /// `plan` includes the new step. Source rules override `extend_step_sum`
    /// to retain the complete admitted payload and apply its numeric policy.
    /// A resource denial returns a stop.
    fn accumulate_step_cost(
        &mut self,
        _plan: &PlanView<'_>,
        total: &Rational,
        cost: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        self.add_objective_values(total, cost)
    }

    /// Add exact objective projections while constructing or checking a
    /// certificate. Evaluating implementations admit values under the execution context.
    fn add_objective_values(
        &mut self,
        left: &Rational,
        right: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        Ok(Some(left.add(right)))
    }

    /// The constant offset of a per-step objective, evaluated independently
    /// of its steps. It is added once, including for an empty plan.
    fn objective_offset(&mut self, _plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop> {
        Ok(Some(zero()))
    }

    /// Complete a per-step objective from its accumulated costs and its
    /// constant offset. Implementations with typed arithmetic apply that
    /// arithmetic and its bounds here, preserving authored domain failures.
    fn step_sum_objective(
        &mut self,
        plan: &PlanView<'_>,
        total: &Rational,
    ) -> Result<Option<Rational>, RuleStop> {
        match self.objective_offset(plan)? {
            Some(offset) => self.add_objective_values(total, &offset),
            None => Ok(None),
        }
    }

    /// The objective value of a completed `plan`, for an
    /// [`ObjectiveKind::General`] objective; `None` when it is undefined.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn objective(&mut self, plan: &PlanView<'_>) -> Result<Option<Rational>, RuleStop>;

    /// Evaluate a general objective while retaining the distinction between
    /// undefined values and NaNs. Existing exact adapters keep their
    /// `objective` implementation and use this default.
    #[implements("FSpec-FR-802-AC-5")]
    fn objective_evaluation(
        &mut self,
        plan: &PlanView<'_>,
    ) -> Result<ObjectiveEvaluation, RuleStop> {
        Ok(self
            .objective(plan)?
            .map_or(ObjectiveEvaluation::Undefined, ObjectiveEvaluation::Value))
    }
}
