// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared FR-650 plan-certificate data and rule interface.

use filament_exact::{CancelCause, Integer, LimitKind, Needed, Rational, RationalArithmetic, Stop};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::automaton::PolicyStateError;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, Draw, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::ExpansionStop;
use fsl_foundation::stop_record::{StopCause, StopRecord};
use ix_trace_rs::implements;

use super::exact_ops::{self, Route};

use fsl_replay_base::plan_certificate::types::vocabulary;
pub use vocabulary::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanLengths, PlanOutcome,
    PlanScenario, StepTotal,
};

/// The exact zero, admitted against the route.
pub(crate) fn zero(route: &(impl Route + ?Sized)) -> Result<Rational, Stop> {
    exact_ops::whole(&Integer::zero(), route)
}

/// A copy of `bound`, its value admitted against the route.
fn copy_bound(
    bound: Option<&(Rational, bool)>,
    route: &(impl Route + ?Sized),
) -> Result<Option<(Rational, bool)>, Stop> {
    bound
        .map(|(value, attained)| Ok((exact_ops::copy_rational(value, route)?, *attained)))
        .transpose()
}

/// A copy of `monitors`, each byte vector admitted against the route.
pub(crate) fn copy_monitors(
    monitors: &[Vec<u8>],
    route: &(impl Route + ?Sized),
) -> Result<Vec<Vec<u8>>, Stop> {
    let mut copied = Vec::new();
    exact_ops::growth(&mut copied, monitors.len(), route)?;
    for monitor in monitors {
        let mut bytes = Vec::new();
        exact_ops::growth(&mut bytes, monitor.len(), route)?;
        bytes.extend_from_slice(monitor);
        copied.push(bytes);
    }
    Ok(copied)
}

/// A value either lent by its owner or derived and owned here.
#[derive(Debug)]
pub enum Lent<'a, T> {
    /// The owner's value, borrowed.
    Borrowed(&'a T),
    /// A value derived for this reading.
    Owned(T),
}

impl<T> std::ops::Deref for Lent<'_, T> {
    type Target = T;
    fn deref(&self) -> &T {
        match self {
            Self::Borrowed(value) => value,
            Self::Owned(value) => value,
        }
    }
}

/// A copy of `outcome`, its state, probability and monitors admitted
/// against the route.
pub(crate) fn copy_outcome(
    outcome: &PlanOutcome,
    system: &ModelSystem<'_>,
    route: &(impl Route + ?Sized),
) -> Result<PlanOutcome, PolicyStateError> {
    Ok(PlanOutcome {
        state: system.clone_state_within(
            &outcome.state,
            system.identity_limits(),
            route.bounds(),
            route.storage(),
        )?,
        probability: exact_ops::copy_rational(&outcome.probability, route)?,
        monitors: copy_monitors(&outcome.monitors, route)?,
    })
}

/// A plan-owned invocation identity plus its canonical runtime outcome.
/// Native ModelTransition remains unchanged for every other model caller.
/// A step is copied with [`PlanStep::copy`], which admits its exact values
/// against the route and shares its native values and scheduled identity.
#[derive(Debug)]
pub struct PlanStep {
    invocation: ModelTransition,
    outcome_ordinal: Option<u64>,
    delay: Rational,
    objective_bound: Option<(Rational, bool)>,
    native: Option<std::sync::Arc<(filament_exact::ObjectReference, Vec<filament_exact::Value>)>>,
    scheduled: Option<std::sync::Arc<ScheduledIdentity>>,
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

impl PlanStep {
    /// Copy an already admitted invocation and its exact plan data under the
    /// caller's execution context.
    ///
    /// # Errors
    /// The route stops when the copy cannot fit its bounds or storage, or
    /// cancellation is observed.
    pub fn checked_copy(&self, exec: &EvalContext<'_>) -> Result<Self, RuleStop> {
        exec.poll()?;
        let stop = |stop| RuleStop::from_stop(exec, stop);
        let delay = exact_ops::copy_rational(&self.delay, exec).map_err(stop)?;
        let objective_bound = copy_bound(self.objective_bound.as_ref(), exec).map_err(stop)?;
        let bytes = u64::try_from(self.invocation.retained_bytes()).map_err(|_| {
            stop(Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: Needed::Unrepresentable,
            }))
        })?;
        let _lease = exec.builder().reserve(bytes).map_err(stop)?;
        exec.poll()?;
        Ok(Self {
            invocation: self.invocation.clone(),
            outcome_ordinal: self.outcome_ordinal,
            delay,
            objective_bound,
            native: self.native.clone(),
            scheduled: self.scheduled.clone(),
        })
    }

    /// Bind an invocation to an ordinal, present only for multiple outcomes.
    /// Its zero delay is admitted against the route.
    ///
    /// # Errors
    /// The route's stop while admitting the zero delay.
    pub fn new(
        invocation: ModelTransition,
        outcome_ordinal: Option<u64>,
        exec: &EvalContext<'_>,
    ) -> Result<Self, Stop> {
        Ok(Self {
            invocation,
            outcome_ordinal,
            delay: zero(exec)?,
            objective_bound: None,
            native: None,
            scheduled: None,
        })
    }

    /// A copy of this step: its invocation, delay and objective bound admitted
    /// against the route, its native values and scheduled identity shared.
    pub(crate) fn copy(
        &self,
        system: &ModelSystem<'_>,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, PolicyStateError> {
        Ok(Self {
            invocation: system.clone_transition_within(
                &self.invocation,
                system.identity_limits(),
                route.bounds(),
                route.storage(),
            )?,
            outcome_ordinal: self.outcome_ordinal,
            delay: exact_ops::copy_rational(&self.delay, route)?,
            objective_bound: copy_bound(self.objective_bound.as_ref(), route)?,
            native: self.native.clone(),
            scheduled: self.scheduled.clone(),
        })
    }

    /// Attach the exact nonnegative timed delay before this invocation.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub fn with_delay(mut self, delay: Rational) -> Self {
        self.delay = delay;
        self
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
    pub fn delay(&self) -> &Rational {
        &self.delay
    }

    /// The exact elapsed infimum contribution and whether this step attains it.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub(crate) fn objective_bound(&self) -> Option<(&Rational, bool)> {
        self.objective_bound
            .as_ref()
            .map(|(value, attained)| (value, *attained))
    }

    /// Retain the values supplied by the native runtime's Completed event.
    /// The runtime constructs the transition from these same admitted values.
    ///
    /// # Errors
    ///
    /// [`RuleStop::Kernel`] when the retained step (its receiver, arguments
    /// and identity) would hold more value occurrences than the context's
    /// `value_occurrences` limit, or when cancellation was observed.
    pub fn from_native(
        invocation: ModelTransition,
        outcome_ordinal: Option<u64>,
        receiver: &filament_exact::ObjectReference,
        arguments: Vec<filament_exact::Value>,
        exec: &EvalContext<'_>,
    ) -> Result<Self, RuleStop> {
        exec.poll()?;
        let stopped = |stop| RuleStop::from_stop(exec, stop);
        let mut occurrences: u64 = 2;
        for value in &arguments {
            let count = value.occ(exec.bounds(), exec.builder()).map_err(stopped)?;
            occurrences = occurrences.saturating_add(count.to_u64().unwrap_or(u64::MAX));
        }
        let bound = exec.bounds().limits().value_occurrences;
        if occurrences > bound {
            return Err(stopped(Stop::ValueLimit {
                limit: LimitKind::ValueOccurrences,
                bound,
                needed: Needed::Exact(occurrences),
            }));
        }
        Ok(Self {
            invocation,
            outcome_ordinal,
            delay: zero(exec).map_err(stopped)?,
            objective_bound: None,
            native: Some(std::sync::Arc::new((receiver.clone(), arguments))),
            scheduled: None,
        })
    }

    /// Retain one representative draw for an action while keeping the
    /// scheduled identity, and hence plan arguments, free of random values.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    pub fn from_action(
        action: &Action,
        draw: &Draw,
        system: &ModelSystem<'_>,
        exec: &EvalContext<'_>,
    ) -> Result<Self, RuleStop> {
        let stopped = |stop| RuleStop::from_stop(exec, stop);
        let malformed = || {
            RuleStop::Fault(filament_semantic_value::catalog::InternalFault::new(
                "plan-step",
                "draw-arguments-fill-the-declared-positions",
            ))
        };
        let mut positions = Vec::new();
        for position in system.random_parameter_positions(&action.identity.operation) {
            exact_ops::growth(&mut positions, 1, exec).map_err(stopped)?;
            positions.push(position);
        }
        let mut random = positions.iter().copied().zip(draw.random.iter());
        let mut arguments = Vec::new();
        exact_ops::growth(&mut arguments, draw.transition.arguments().len(), exec)
            .map_err(stopped)?;
        let mut scheduled = action.identity.arguments.iter();
        for position in 0..draw.transition.arguments().len() {
            let value = if positions.binary_search(&position).is_ok() {
                random.next().map(|(_, value)| value)
            } else {
                scheduled.next()
            };
            let value = value.ok_or_else(malformed)?;
            arguments.push(value.checked_copy(exec.bounds(), exec.builder()).map_err(stopped)?);
        }
        if scheduled.next().is_some() || random.next().is_some() {
            return Err(malformed());
        }
        let transition = system
            .clone_transition_within(
                &draw.transition,
                system.identity_limits(),
                exec.bounds(),
                exec.builder(),
            )
            .map_err(|original| RuleStop::from(PolicyStateError::NativeKey(original)))?;
        let mut step = Self::from_native(
            transition,
            None,
            &action.identity.receiver,
            arguments,
            exec,
        )?;
        let identity = system
            .clone_scheduled_identity_with_budget(&action.identity, system.identity_limits(), exec)
            .map_err(|original| RuleStop::from(PolicyStateError::NativeKey(original)))?;
        step.scheduled = Some(std::sync::Arc::new(identity));
        Ok(step)
    }

    /// The scheduled identity, when random draws are grouped into an action.
    pub fn scheduled_identity(&self) -> Option<&ScheduledIdentity> {
        self.scheduled.as_deref()
    }

    /// The native receiver and argument values that produced this invocation.
    /// Library-created identities acquire these values only by native replay.
    pub fn native_values(
        &self,
    ) -> Option<(&filament_exact::ObjectReference, &[filament_exact::Value])> {
        self.native
            .as_ref()
            .map(|native| (&native.0, native.1.as_slice()))
    }
    /// Move a producer step into the replay-owned data-only certificate form.
    pub fn into_certificate_step(
        self,
    ) -> fsl_replay_base::plan_certificate_transport::CertificateStep {
        fsl_replay_base::plan_certificate_transport::CertificateStep {
            invocation: self.invocation,
            outcome_ordinal: self.outcome_ordinal,
            delay: self.delay,
            objective_bound: self.objective_bound,
            native: self.native,
            scheduled: self.scheduled,
        }
    }
    /// The ordinary native invocation.
    pub fn invocation(&self) -> &ModelTransition {
        &self.invocation
    }
    /// Zero-based canonical outcome, absent for single-outcome invocations.
    pub fn outcome_ordinal(&self) -> Option<u64> {
        self.outcome_ordinal
    }
}
impl std::ops::Deref for PlanStep {
    type Target = ModelTransition;
    fn deref(&self) -> &Self::Target {
        &self.invocation
    }
}

/// A plan, or a plan prefix: its states from the initial state and the
/// step between each adjacent pair.
#[derive(Clone, Copy, Debug)]
pub struct PlanView<'p> {
    /// The initial state followed by each step's post-state.
    pub states: &'p [ModelSimState],
    /// The steps, in plan order.
    pub steps: &'p [PlanStep],
    /// The adversarial scenarios and their exact weighted supports, or empty
    /// for the ordinary single-state plan route.
    pub scenarios: &'p [PlanScenario],
    /// The exact probability that the plan's goal holds on its outcomes.
    pub probability: Option<&'p Rational>,
}

impl PlanView<'_> {
    /// The number of steps.
    pub(crate) fn length(&self) -> usize {
        self.steps.len()
    }
}

/// Why an evaluation the search or the checker asked for stopped it.
#[derive(Debug)]
pub enum RuleStop {
    /// A selected timed clause refused its original native translation layout.
    UnsupportedTimedPolicy {
        /// The policy's ordinal in the request.
        ordinal: usize,
        /// The original unsupported operator shape or clock layout.
        form: fsl_eval::automaton::AutomatonError,
    },
    /// The original temporal refusal, without string projection or cancellation.
    Temporal(fsl_eval::temporal::TemporalRefusal),
    /// The original native atom refusal, without reducing it to policy false.
    NativeEvaluation(Box<fsl_eval::simulation::model::ClauseOutcome>),
    /// Original checked call or consuming-use preparation, kept whole.
    NativeUse(fsl_eval::value::TemporalUseFailure),
    /// A kernel stop met where no route context classified it, carried
    /// unchanged. It establishes nothing about the plan.
    Kernel(Stop),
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
    /// The original evaluator contract fault, distinct from cancellation.
    Fault(filament_semantic_value::catalog::InternalFault),
    /// The original native model constructor stopped before a state existed.
    NativeConstruction(Box<ExpansionStop>),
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
    /// The original semantic cause retained in its native conjunction table.
    RetainedFamilyIncomplete(RetainedPlanSemanticIncomplete),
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
    /// and a semantic stop is carried unchanged.
    pub fn from_stop(exec: &EvalContext<'_>, stop: Stop) -> Self {
        match exec.route().stop_record(stop) {
            Ok(record) => record.into(),
            Err(fsl_foundation::stop_record::NotAStop(Stop::Physical(
                filament_exact::PhysicalStop::Allocation { requested_bytes },
            ))) => Self::NativeConstruction(Box::new(ExpansionStop::allocation(requested_bytes))),
            Err(fsl_foundation::stop_record::NotAStop(other)) => Self::Kernel(other),
        }
    }
}

impl From<Stop> for RuleStop {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Cancelled { cause } => Self::Cancelled(cause),
            other => Self::Kernel(other),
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
            AtomStop::Unobservable(original) => Self::NativeConstruction(Box::new(original)),
            AtomStop::Fault(original) => Self::Fault(original),
        }
    }
}

impl From<fsl_eval::automaton::PolicyStateError> for RuleStop {
    fn from(original: fsl_eval::automaton::PolicyStateError) -> Self {
        match original {
            fsl_eval::automaton::PolicyStateError::Stopped(stop) => stop.into(),
            fsl_eval::automaton::PolicyStateError::Cancelled(cause) => Self::Cancelled(cause),
            other => Self::NativePolicy(other),
        }
    }
}

impl From<fsl_eval::automaton::AutomatonError> for RuleStop {
    fn from(original: fsl_eval::automaton::AutomatonError) -> Self {
        match original {
            fsl_eval::automaton::AutomatonError::Cancelled(cause) => Self::Cancelled(cause),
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
pub struct RetainedPlanSemanticIncomplete {
    source: SharedClauseOutcome,
}

impl RetainedPlanSemanticIncomplete {
    /// Validate the original native variant, returning any other handle unchanged.
    #[implements("FR-090-AC-27")]
    pub fn new(source: SharedClauseOutcome) -> Result<Self, SharedClauseOutcome> {
        if matches!(
            &*source,
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(_)
        ) {
            Ok(Self { source })
        } else {
            Err(source)
        }
    }

    /// Borrow the validated original semantic cause without projecting it.
    #[implements("FR-090-AC-27")]
    pub fn cause(&self) -> &fsl_foundation::semantic_incomplete::SemanticIncomplete {
        match &*self.source {
            fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(cause) => cause,
            _ => unreachable!("the retained source variant was validated before construction"),
        }
    }

    /// Borrow the original conjunction handle with its owner and selected entry.
    #[implements("FR-090-AC-27")]
    pub fn source(&self) -> &SharedClauseOutcome {
        &self.source
    }
}

/// The goal, objective and policy rules of one plan synthesis, evaluated
/// by the caller over its checked expressions and the execution context.
///
/// Every method that evaluates an expression returns `Ok(false)` or
/// `Ok(None)` when the evaluation is undefined (FSpec FR-800 "The goal",
/// FR-802), and [`RuleStop`] when a bound or cancellation stops it. Each
/// evaluating method borrows the route's evaluation context for its call.
pub trait PlanRules {
    /// FSpec FR-804's step order key: operation declaration order, then the
    /// arguments in their canonical value order.
    type StepKey;

    /// The FSpec FR-804 order of two step keys. Exact values are compared
    /// under the route, so the order can stop.
    ///
    /// # Errors
    /// [`RuleStop`] when the route stops the comparison.
    fn compare_step_keys(
        &mut self,
        left: &Self::StepKey,
        right: &Self::StepKey,
        exec: &mut EvalContext<'_>,
    ) -> Result<std::cmp::Ordering, RuleStop>;

    /// The objective's direction.
    fn direction(&self) -> Direction;

    /// The objective's FR-802 classification.
    fn objective_kind(&self) -> ObjectiveKind;

    /// Whether prefixes with equal search nodes may be merged: false when
    /// the goal or the objective reads `steps` other than through a
    /// per-step sum (FSpec FR-801 "Search nodes and completeness").
    fn merges_prefixes(&self) -> bool;

    /// The FR-804 order key of `step`.
    ///
    /// # Errors
    /// [`RuleStop`] if the admitted invocation values cannot be retained or
    /// validated under the request's execution context.
    fn step_key(
        &mut self,
        step: &PlanStep,
        exec: &mut EvalContext<'_>,
    ) -> Result<Self::StepKey, RuleStop>;

    /// Make an owned copy of a previously admitted step key under the route's
    /// current bounds and storage owner.
    ///
    /// # Errors
    /// [`RuleStop`] when the copied key cannot be admitted by the route.
    fn copy_step_key(
        &self,
        key: &Self::StepKey,
        exec: &EvalContext<'_>,
    ) -> Result<Self::StepKey, RuleStop>;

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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<PlanStep>, RuleStop> {
        step.checked_copy(exec).map(Some)
    }

    /// Qualify an actual reported invocation delay against the native path.
    ///
    /// # Errors
    /// As in [Self::prepare_step].
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
    fn prepare_replayed_step(
        &mut self,
        prefix: &PlanView<'_>,
        step: &PlanStep,
        post: &ModelSimState,
        delay: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<PlanStep>, RuleStop> {
        let prepared = self.prepare_step(prefix, step, post, exec)?;
        Ok(prepared.filter(|step| step.delay() == delay))
    }

    /// Lend the plan's original dense timed subject.
    fn dense_timed_system(&self) -> Option<&fsl_eval::simulation::model::TimedSystem<'_, '_>> {
        None
    }
    /// Whether the original declaration minimizes exact elapsed time.
    fn minimizes_elapsed(&self) -> bool {
        false
    }
    /// Read the authored objective at the exact endpoint of an elapsed cell.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn objective_at_elapsed(
        &mut self,
        _plan: &PlanView<'_>,
        elapsed: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Rational, RuleStop> {
        exact_ops::copy_rational(elapsed, &*exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// A lower bound on the completed plan's objective, and whether a plan
    /// attains it. Timed elapsed sources provide FR-808's exact infimum.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    ///
    /// # Errors
    /// [`RuleStop`] when the route stops the exact sum.
    fn objective_bound(
        &self,
        _plan: &PlanView<'_>,
        _exec: &EvalContext<'_>,
    ) -> Result<Option<(Rational, bool)>, RuleStop> {
        Ok(None)
    }

    /// The admitted native operation order when this rule uses the gated
    /// source cursor. Other model integrations retain their native interface.
    fn native_operations(&self) -> Option<std::sync::Arc<[(filament_exact::EffectiveId, String)]>> {
        None
    }

    /// The timed guards deferred to the timed transition relation.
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
    fn has_empty_policy_instance(&mut self, _exec: &mut EvalContext<'_>) -> Result<bool, RuleStop> {
        Ok(false)
    }

    /// Allocate the ordered policy vector before retaining any monitor.
    ///
    /// # Errors
    /// [`RuleStop`] before denied storage growth.
    fn policy_states(&mut self, exec: &mut EvalContext<'_>) -> Result<Vec<Vec<u8>>, RuleStop> {
        let mut states = Vec::new();
        exact_ops::growth(&mut states, self.policy_count(), &*exec)
            .map_err(|stop| RuleStop::from_stop(exec, stop))?;
        Ok(states)
    }

    /// Retain an independent copy of policy-state vectors on the caller's ledger.
    ///
    /// # Errors
    /// [`RuleStop`] before any denied representation allocation.
    fn copy_policy_states(
        &mut self,
        monitors: &[Vec<u8>],
        exec: &mut EvalContext<'_>,
    ) -> Result<Vec<Vec<u8>>, RuleStop> {
        copy_monitors(monitors, &*exec).map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// Compare monitor vectors through the rule's representation ledger.
    ///
    /// # Errors
    /// The original bound or cancellation stop before inspected bytes.
    fn compare_policy_states(
        &mut self,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
        _exec: &mut EvalContext<'_>,
    ) -> Result<std::cmp::Ordering, RuleStop> {
        Ok(left.cmp(right))
    }

    /// Retain a node index in a model-key bucket.
    ///
    /// # Errors
    /// The original representation storage or cancellation stop.
    fn push_policy_index(
        &mut self,
        bucket: &mut Vec<usize>,
        node: usize,
        exec: &mut EvalContext<'_>,
    ) -> Result<(), RuleStop> {
        exact_ops::growth(bucket, 1, &*exec).map_err(|stop| RuleStop::from_stop(exec, stop))?;
        bucket.push(node);
        Ok(())
    }

    /// Policy `policy`'s monitor after reading the initial state.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
        exec: &mut EvalContext<'_>,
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
        _exec: &mut EvalContext<'_>,
    ) -> Result<Lent<'step, Rational>, RuleStop> {
        Ok(Lent::Borrowed(step.delay()))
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
        exec: &mut EvalContext<'_>,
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
        exec: &mut EvalContext<'_>,
    ) -> Result<bool, RuleStop>;

    /// Whether `plan` reaches the goal.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn goal(&mut self, plan: &PlanView<'_>, exec: &mut EvalContext<'_>) -> Result<bool, RuleStop>;

    /// The cost of step `index` of `plan`, for a [`ObjectiveKind::StepSum`]
    /// objective; `None` when it is undefined.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
        exec: &mut EvalContext<'_>,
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<StepTotal>, RuleStop> {
        Ok(self
            .step_cost(plan, index, exec)?
            .map(StepTotal::from_rational))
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<StepTotal>, RuleStop> {
        Ok(self
            .accumulate_step_cost(plan, &total.value, &cost.value, exec)?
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
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        self.add_objective_values(total, cost, exec)
    }

    /// Add exact objective projections while constructing or checking a
    /// certificate. Evaluating implementations admit values under the execution context.
    fn add_objective_values(
        &mut self,
        left: &Rational,
        right: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        exact_ops::rational(RationalArithmetic::Add(left, right), &*exec)
            .map(Some)
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// The constant offset of a per-step objective, evaluated independently
    /// of its steps. It is added once, including for an empty plan.
    fn objective_offset(
        &mut self,
        _plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        zero(&*exec)
            .map(Some)
            .map_err(|stop| RuleStop::from_stop(exec, stop))
    }

    /// Complete a per-step objective from its accumulated costs and its
    /// constant offset. Implementations with typed arithmetic apply that
    /// arithmetic and its bounds here, preserving authored domain failures.
    fn step_sum_objective(
        &mut self,
        plan: &PlanView<'_>,
        total: &Rational,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop> {
        match self.objective_offset(plan, exec)? {
            Some(offset) => self.add_objective_values(total, &offset, exec),
            None => Ok(None),
        }
    }

    /// The objective value of a completed `plan`, for an
    /// [`ObjectiveKind::General`] objective; `None` when it is undefined.
    ///
    /// # Errors
    /// [`RuleStop`] when a bound or a cancellation stops the evaluation.
    fn objective(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<Option<Rational>, RuleStop>;

    /// Evaluate a general objective while retaining the distinction between
    /// undefined values and NaNs. Existing exact adapters keep their
    /// `objective` implementation and use this default.
    #[implements("FSpec-FR-802-AC-5")]
    fn objective_evaluation(
        &mut self,
        plan: &PlanView<'_>,
        exec: &mut EvalContext<'_>,
    ) -> Result<ObjectiveEvaluation, RuleStop> {
        Ok(self
            .objective(plan, exec)?
            .map_or(ObjectiveEvaluation::Undefined, ObjectiveEvaluation::Value))
    }

    /// Called before the native replay of a reported plan (FSpec FR-801,
    /// FR-650): an implementation drops the evaluation state it prepared
    /// during the search. The default changes nothing.
    fn begin_replay(&mut self) {}
}
