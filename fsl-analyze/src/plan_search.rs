// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650 and FR-800 to FR-804: bounded, metered, certified plan
//! search over a native state model (FR-755, FR-1011, FR-1012).
//!
//! The search is separate from `fsl-replay`'s proof-composition planner and
//! from the verification planner. It enumerates operation plans over
//! [`ModelSystem`] up to the declared plan length in FSpec FR-801's
//! canonical sequential exploration, keys every search node by the
//! canonical state key, the policy monitor states and the step count, and
//! hands the caller-evaluated goal, objective and policy rules to the
//! [`PlanRules`] it is given. Every reported plan is replayed natively
//! ([`replay`]). The current producer-local `certificate::check` also uses
//! that [`PlanRules`] value and is not an independent checker. ADR-040 D-9
//! tracks its replacement in `fsl-replay` under QSL-4411; until then it is a
//! named exception and must not be described as a core checker.

pub mod certificate;
mod distribution;
pub mod replay;

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, LimitKind, Rational};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::{Setting, SettingLimits};
use fsl_eval::simulation::model::{
    Action, Draw, ModelFinding, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, TransitionSystem};
use ix_trace_rs::implements;

pub use certificate::{Certificate, CertificateKind, CertificateOutcome, CertificateRule};

/// One FSpec FR-801 planner limit member.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum PlanLimit {
    /// `max_states`: one per distinct search node admitted.
    MaxStates,
    /// `max_work`: steps applied, monitor updates, goal and objective
    /// evaluations and frontier comparisons.
    MaxWork,
    /// `max_certificate_entries`: one per certificate entry written.
    MaxCertificateEntries,
    /// `max_check_work`: one per entry read and one per successor
    /// re-derived by the certificate checker.
    MaxCheckWork,
    /// `max_state_key_bytes`: the byte length of one canonical state key.
    MaxStateKeyBytes,
}

impl PlanLimit {
    /// Every member, in FSpec FR-801's table order.
    pub const ALL: [Self; 5] = [
        Self::MaxStates,
        Self::MaxWork,
        Self::MaxCertificateEntries,
        Self::MaxCheckWork,
        Self::MaxStateKeyBytes,
    ];

    /// The bare member name a plan request's `limits` object uses.
    pub const fn member(self) -> &'static str {
        match self {
            Self::MaxStates => "max_states",
            Self::MaxWork => "max_work",
            Self::MaxCertificateEntries => "max_certificate_entries",
            Self::MaxCheckWork => "max_check_work",
            Self::MaxStateKeyBytes => "max_state_key_bytes",
        }
    }

    /// The `plan_search.<member>` setting name (FSpec FR-461 Behavior 5).
    pub const fn setting(self) -> &'static str {
        match self {
            Self::MaxStates => "plan_search.max_states",
            Self::MaxWork => "plan_search.max_work",
            Self::MaxCertificateEntries => "plan_search.max_certificate_entries",
            Self::MaxCheckWork => "plan_search.max_check_work",
            Self::MaxStateKeyBytes => "plan_search.max_state_key_bytes",
        }
    }

    /// The member named `member`, if it is one of FR-801's.
    pub fn from_member(member: &str) -> Option<Self> {
        Self::ALL.into_iter().find(|limit| limit.member() == member)
    }

    /// The member whose setting is `setting`, if it is one of FR-801's.
    pub fn from_setting(setting: &str) -> Option<Self> {
        Self::ALL
            .into_iter()
            .find(|limit| limit.setting() == setting)
    }

    /// FSpec FR-801's published default for this member.
    pub const fn default_value(self) -> u64 {
        match self {
            Self::MaxStates => 10_000_000,
            Self::MaxWork | Self::MaxCheckWork => 100_000_000,
            Self::MaxCertificateEntries => 16_777_216,
            Self::MaxStateKeyBytes => 1_048_576,
        }
    }
}

/// FSpec FR-801's planner limits, every member at least 1.
///
/// [`Default`] gives the published defaults; [`Self::set`] replaces one
/// member for one request and leaves the others at their values.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanSearchLimits {
    max_states: u64,
    max_work: u64,
    max_certificate_entries: u64,
    max_check_work: u64,
    max_state_key_bytes: u64,
}

impl Default for PlanSearchLimits {
    fn default() -> Self {
        Self {
            max_states: PlanLimit::MaxStates.default_value(),
            max_work: PlanLimit::MaxWork.default_value(),
            max_certificate_entries: PlanLimit::MaxCertificateEntries.default_value(),
            max_check_work: PlanLimit::MaxCheckWork.default_value(),
            max_state_key_bytes: PlanLimit::MaxStateKeyBytes.default_value(),
        }
    }
}

impl PlanSearchLimits {
    /// Replace `limit` with `value`.
    pub fn set(&mut self, limit: PlanLimit, value: std::num::NonZeroU64) {
        *self.slot(limit) = value.get();
    }

    /// The value in force for `limit`.
    pub const fn get(&self, limit: PlanLimit) -> u64 {
        match limit {
            PlanLimit::MaxStates => self.max_states,
            PlanLimit::MaxWork => self.max_work,
            PlanLimit::MaxCertificateEntries => self.max_certificate_entries,
            PlanLimit::MaxCheckWork => self.max_check_work,
            PlanLimit::MaxStateKeyBytes => self.max_state_key_bytes,
        }
    }

    /// Every member in force by setting name, defaults filled (FSpec
    /// FR-805 `limits`).
    pub fn by_setting(&self) -> BTreeMap<&'static str, u64> {
        PlanLimit::ALL
            .into_iter()
            .map(|limit| (limit.setting(), self.get(limit)))
            .collect()
    }

    fn slot(&mut self, limit: PlanLimit) -> &mut u64 {
        match limit {
            PlanLimit::MaxStates => &mut self.max_states,
            PlanLimit::MaxWork => &mut self.max_work,
            PlanLimit::MaxCertificateEntries => &mut self.max_certificate_entries,
            PlanLimit::MaxCheckWork => &mut self.max_check_work,
            PlanLimit::MaxStateKeyBytes => &mut self.max_state_key_bytes,
        }
    }
}

impl SettingLimits for PlanSearchLimits {
    fn bounds(&self) -> Vec<(Setting, u64)> {
        PlanLimit::ALL
            .into_iter()
            .map(|limit| (setting_for(limit), self.get(limit)))
            .collect()
    }

    fn set_bound(&mut self, setting: Setting, bound: u64) -> bool {
        let limit = match setting {
            Setting::PlanSearchMaxStates => PlanLimit::MaxStates,
            Setting::PlanSearchMaxWork => PlanLimit::MaxWork,
            Setting::PlanSearchMaxCertificateEntries => PlanLimit::MaxCertificateEntries,
            Setting::PlanSearchMaxCheckWork => PlanLimit::MaxCheckWork,
            Setting::PlanSearchMaxStateKeyBytes => PlanLimit::MaxStateKeyBytes,
            _ => return false,
        };
        *self.slot(limit) = bound;
        true
    }
}

fn setting_for(limit: PlanLimit) -> Setting {
    match limit {
        PlanLimit::MaxStates => Setting::PlanSearchMaxStates,
        PlanLimit::MaxWork => Setting::PlanSearchMaxWork,
        PlanLimit::MaxCertificateEntries => Setting::PlanSearchMaxCertificateEntries,
        PlanLimit::MaxCheckWork => Setting::PlanSearchMaxCheckWork,
        PlanLimit::MaxStateKeyBytes => Setting::PlanSearchMaxStateKeyBytes,
    }
}

/// The plan lengths the declaration's `domain` admits: an integer range
/// with both bounds and no negative value (FSpec FR-650, FR-806).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct PlanLengths {
    min: u64,
    max: u64,
}

impl PlanLengths {
    /// The lengths `min..=max`; `None` when `min > max`.
    pub const fn new(min: u64, max: u64) -> Option<Self> {
        if min > max {
            None
        } else {
            Some(Self { min, max })
        }
    }

    /// Whether a plan of `length` steps is a value of the domain.
    pub const fn contains(&self, length: u64) -> bool {
        self.min <= length && length <= self.max
    }

    /// `max D`, the longest plan explored.
    pub const fn max(&self) -> u64 {
        self.max
    }
}

/// The objective's direction (FSpec FR-802 "Comparison").
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Direction {
    /// Smaller values improve.
    Minimize,
    /// Greater values improve.
    Maximize,
}

/// FSpec FR-802's classification of the objective.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ObjectiveKind {
    /// A sum of per-step costs (including `length`, whose cost is 1 per
    /// step): [`PlanRules::step_cost`] supplies each term.
    StepSum,
    /// Any other objective: [`PlanRules::objective`] evaluates it on a
    /// completed plan.
    General,
}

/// The result of evaluating a general objective on a completed plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ObjectiveEvaluation {
    /// A comparable exact projection of the typed objective value.
    Value(Rational),
    /// The objective is undefined for this plan.
    Undefined,
    /// A floating-point NaN excludes this plan under FR-802.
    NaN,
}

/// A policy monitor's verdict after reading one position.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum MonitorStep {
    /// The prefix is still admissible; the monitor's next canonical state.
    Continue(Vec<u8>),
    /// A safety monitor rejected the prefix, which is pruned (FSpec FR-803).
    Reject,
}

/// A plan-owned invocation identity plus its canonical runtime outcome.
/// Native ModelTransition remains unchanged for every other model caller.
#[derive(Clone, Debug)]
pub struct PlanStep {
    invocation: ModelTransition,
    outcome_ordinal: Option<u64>,
    delay: Rational,
    objective_bound: Option<(Rational, bool)>,
    native: Option<std::sync::Arc<NativeInvocation>>,
    scheduled: Option<std::sync::Arc<ScheduledIdentity>>,
}

/// One model state and its exact weight in a probabilistic plan prefix.
#[derive(Clone, Debug)]
pub struct PlanOutcome {
    /// The model state reached on this outcome.
    pub state: ModelSimState,
    /// The exact probability of reaching `state`.
    pub probability: Rational,
    /// Policy monitor state on this outcome.
    pub monitors: Vec<Vec<u8>>,
}

/// One adversarial choice of the model's stochastic transition relation.
#[derive(Clone, Debug)]
pub struct PlanScenario {
    /// The exact weighted support in this adversarial scenario.
    pub outcomes: Vec<PlanOutcome>,
}

#[derive(Debug)]
struct NativeInvocation {
    receiver: filament_exact::ObjectReference,
    arguments: Vec<filament_exact::Value>,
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
    /// Bind an invocation to an ordinal, present only for multiple outcomes.
    pub fn new(invocation: ModelTransition, outcome_ordinal: Option<u64>) -> Self {
        Self {
            invocation,
            outcome_ordinal,
            delay: zero(),
            objective_bound: None,
            native: None,
            scheduled: None,
        }
    }

    /// Attach the exact nonnegative timed delay before this invocation.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub fn with_delay(mut self, delay: Rational) -> Self {
        self.delay = delay;
        self
    }

    /// Attach a timed delay and its exact elapsed infimum contribution.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    pub fn with_timed_objective(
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
    pub fn objective_bound(&self) -> Option<(&Rational, bool)> {
        self.objective_bound
            .as_ref()
            .map(|(value, attained)| (value, *attained))
    }

    /// Retain the values supplied by the native runtime's Completed event.
    /// The runtime constructs the transition from these same admitted values.
    pub(crate) fn from_native(
        invocation: ModelTransition,
        outcome_ordinal: Option<u64>,
        receiver: &filament_exact::ObjectReference,
        arguments: &[filament_exact::Value],
        system: &ModelSystem<'_>,
    ) -> Result<Self, RuleStop> {
        use filament_exact::{Charge, ChargePoint, Integer};
        let occurrences = arguments
            .iter()
            .fold(Integer::from(2_i64), |count, value| count.add(&value.occ()));
        system
            .evaluation_meter()
            .charge(
                Charge::new(ChargePoint::CollectionResultRetain)
                    .exact_size(LimitKind::ValueOccurrences, occurrences.clone())
                    .exact_results(occurrences),
            )
            .map_err(|incomplete| match system.plan_cancel_cause() {
                Some(cause) => RuleStop::Cancelled(cause),
                None => RuleStop::Accounting {
                    counter: incomplete.limit_kind.as_str(),
                    value: incomplete.limit,
                },
            })?;
        Ok(Self {
            invocation,
            outcome_ordinal,
            delay: zero(),
            objective_bound: None,
            native: Some(std::sync::Arc::new(NativeInvocation {
                receiver: receiver.clone(),
                arguments: arguments.to_vec(),
            })),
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
            system,
        )?;
        step.scheduled = Some(std::sync::Arc::new(action.identity.clone()));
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
            .map(|native| (&native.receiver, native.arguments.as_slice()))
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
impl From<ModelTransition> for PlanStep {
    fn from(invocation: ModelTransition) -> Self {
        Self::new(invocation, None)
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
    pub fn length(&self) -> usize {
        self.steps.len()
    }
}

/// Why an evaluation the search or the checker asked for stopped it.
#[derive(Debug)]
pub enum RuleStop {
    /// The original native model constructor stopped before a state existed.
    NativeConstruction(ExpansionStop),
    /// The evaluation meter denied a charge (`accounting.<counter>`).
    Accounting {
        /// The counter, e.g. `work_units`.
        counter: &'static str,
        /// The bound in force.
        value: u64,
    },
    /// The existing per-identity encoding byte bound stopped a rule key.
    IdentityLimit {
        /// The bound in force.
        value: u64,
    },
    /// The run was cancelled.
    Cancelled(CancelCause),
    /// A semantic family stopped independently of the meter.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic cause retained in its native conjunction table.
    RetainedFamilyIncomplete(RetainedPlanSemanticIncomplete),
    /// Meter denied bytes while retaining semantic-incomplete projection fields.
    MeterIncomplete(filament_exact::Incomplete),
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

/// A running exact objective value, including its family's admitted payload.
/// The payload preserves Decimal scale and rounding state across extensions;
/// ordering and certificate values use the exact Rational projection.
#[derive(Clone, Debug)]
pub struct StepTotal {
    pub(crate) value: Rational,
    pub(crate) carried: Option<filament_exact::Value>,
}

impl StepTotal {
    /// A Rational-only adapter's running value. Source adapters retain their
    /// typed payload instead of reconstructing it from this projection.
    pub fn from_rational(value: Rational) -> Self {
        Self {
            value,
            carried: None,
        }
    }

    /// The exact mathematical value used for canonical objective ordering.
    pub fn value(&self) -> &Rational {
        &self.value
    }
}

/// The goal, objective and policy rules of one plan synthesis, evaluated
/// by the caller over its checked expressions and the evaluation meter.
///
/// Every method that evaluates an expression returns `Ok(false)` or
/// `Ok(None)` when the evaluation is undefined (FSpec FR-800 "The goal",
/// FR-802), and [`RuleStop`] when a meter or cancellation stops it.
pub trait PlanRules {
    /// FSpec FR-804's step order key: operation declaration order, then the
    /// arguments in their canonical value order.
    type StepKey: Ord + Clone;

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
    /// validated under the request's evaluation meter.
    fn step_key(&mut self, step: &PlanStep) -> Result<Self::StepKey, RuleStop>;

    /// Attach plan-specific transition data, such as a timed delay, after the
    /// source model has produced the discrete invocation and post-state.
    ///
    /// # Errors
    /// [`RuleStop`] if the rule cannot derive or meter the transition data.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn prepare_step(
        &mut self,
        _prefix: &PlanView<'_>,
        step: &PlanStep,
        _post: &ModelSimState,
    ) -> Result<Option<PlanStep>, RuleStop> {
        Ok(Some(step.clone()))
    }

    /// A lower bound on the completed plan's objective, and whether a plan
    /// attains it. Timed elapsed sources provide FR-808's exact infimum.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn objective_bound(&self, _plan: &PlanView<'_>) -> Option<(Rational, bool)> {
        None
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

    /// Retain an independent copy of policy-state vectors on the caller's ledger.
    ///
    /// # Errors
    /// [`RuleStop`] before any denied representation allocation.
    fn copy_policy_states(&mut self, monitors: &[Vec<u8>]) -> Result<Vec<Vec<u8>>, RuleStop> {
        Ok(monitors.to_vec())
    }

    /// Compare monitor vectors through the rule's representation ledger.
    ///
    /// # Errors
    /// The original accounting or cancellation stop before inspected bytes.
    fn compare_policy_states(
        &mut self,
        left: &[Vec<u8>],
        right: &[Vec<u8>],
    ) -> Result<std::cmp::Ordering, RuleStop> {
        Ok(left.cmp(right))
    }

    /// Retain a node index in a model-key bucket.
    ///
    /// # Errors
    /// The original representation storage or cancellation stop.
    fn push_policy_index(&mut self, bucket: &mut Vec<usize>, node: usize) -> Result<(), RuleStop> {
        bucket.push(node);
        Ok(())
    }

    /// Policy `policy`'s monitor after reading the initial state.
    ///
    /// # Errors
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
    fn policy_start(
        &mut self,
        policy: usize,
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop>;

    /// Policy `policy`'s monitor after reading `state` from `monitor`.
    ///
    /// # Errors
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
    fn policy_advance(
        &mut self,
        policy: usize,
        monitor: &[u8],
        state: &ModelSimState,
    ) -> Result<MonitorStep, RuleStop>;

    /// Whether policy `policy` holds on a completed plan whose monitor is
    /// `monitor` after its last state `last`, read with the terminal
    /// stutter of `last` (FSpec FR-803).
    ///
    /// # Errors
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
    fn policy_accepts(
        &mut self,
        policy: usize,
        monitor: &[u8],
        last: &ModelSimState,
    ) -> Result<bool, RuleStop>;

    /// Whether `plan` reaches the goal.
    ///
    /// # Errors
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
    fn goal(&mut self, plan: &PlanView<'_>) -> Result<bool, RuleStop>;

    /// The cost of step `index` of `plan`, for a [`ObjectiveKind::StepSum`]
    /// objective; `None` when it is undefined.
    ///
    /// # Errors
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
    fn step_cost(
        &mut self,
        plan: &PlanView<'_>,
        index: usize,
    ) -> Result<Option<Rational>, RuleStop>;

    /// Evaluate one step's cost with any admitted numeric payload needed by
    /// later additions. The default preserves existing Rational adapters.
    ///
    /// # Errors
    /// [`RuleStop`] for cancellation or a denied shared-meter charge.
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
    /// [`RuleStop`] for cancellation or a denied shared-meter charge.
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
    /// certificate. Evaluating implementations charge their numeric meter.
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
    /// arithmetic and its meter here, preserving authored domain failures.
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
    /// [`RuleStop`] when the meter or a cancellation stops the evaluation.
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

    /// Called before the native replay of a reported plan. The replay runs
    /// under its own allowance (FSpec FR-801, FR-650): an implementation
    /// whose evaluation meter or cancellation stopped the search restores a
    /// fresh meter for the replay's evaluations here, so a stopped search
    /// still reports its best plan. The default changes nothing.
    fn begin_replay(&mut self) {}
}

/// FR-755's two library test seams, never reachable from a request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum PlanFault {
    /// Replace the reported plan with these operations (by name, each
    /// applied as the first enabled invocation of that operation in step
    /// order) before native replay.
    ReportPlan(Vec<String>),
    /// Remove the `successor`th successor record (zero-based, in step
    /// order) of certificate entry `entry` before the core checker reads it.
    DropSuccessor {
        /// The entry's index in the certificate.
        entry: usize,
        /// The record's index in that entry.
        successor: usize,
    },
    /// Replace the state of certificate entry `entry` with the state of
    /// entry `source`, leaving its key alone, before the core checker reads
    /// it. A library test seam for the checker's key check, beyond FR-650's
    /// two named seams.
    ForgeEntryState {
        /// The entry whose state is replaced.
        entry: usize,
        /// The entry whose state is copied.
        source: usize,
    },
    /// Substitute another reached monitor vector before certificate checking.
    ForgePolicyStates {
        /// Certificate entry receiving the substitution.
        entry: usize,
        /// Certificate entry supplying valid but potentially different states.
        source: usize,
    },
    /// Replace a recorded prefix total before independent certificate checking.
    ForgeAccumulated {
        /// The certificate entry whose recorded total is replaced.
        entry: usize,
        /// The forged total; the checker must derive the actual total itself.
        value: Rational,
    },
    /// Replace the initial potential before its offset and descent checks.
    ForgeInitialValue {
        /// The forged remaining cost at the initial certificate entry.
        value: Rational,
    },
    /// Point the parent record of certificate entry `entry` at the entry
    /// itself before the core checker reads it. A library test seam for the
    /// checker's parent check, beyond FR-650's two named seams.
    ParentCycle {
        /// The entry whose parent record is replaced.
        entry: usize,
    },
}

/// FSpec FR-650's result kind.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PlanStatus {
    /// A plan whose optimality certificate the core accepted.
    Optimal,
    /// A plan whose optimality is not certified.
    Feasible,
    /// No admissible plan, by a closure certificate the core accepted.
    Infeasible,
    /// A limit, a cancellation or a rejected closure certificate stopped
    /// the search before a definite answer.
    Incomplete,
    /// A requested policy has no admitted instance, so it cannot be read as
    /// satisfied or violated.
    Inconclusive,
}

/// Why a search ended `incomplete` or `inconclusive` (FSpec FR-801, FR-650).
#[derive(Debug)]
pub enum PlanStopCause {
    /// An original native failure prevented the next evaluation or model state.
    NativeFailure(PlanSearchError),
    /// The requested policy set contains a policy with no admitted instance.
    Inconclusive(Box<fsl_replay::InconclusiveCause>),
    /// A planner limit or an evaluation-meter counter denied a charge.
    LimitReached {
        /// The member or counter name, e.g. `max_states`.
        limit: &'static str,
        /// The bound in force.
        value: u64,
        /// Its setting name, e.g. `plan_search.max_states`.
        setting: String,
    },
    /// A caller cancellation or the request deadline.
    Cancelled(CancelCause),
    /// Every exact boundary schedule in the admitted class misses the
    /// requested hybrid dwell grid, without a proof of infeasibility.
    GridExhausted {
        /// The positive dwell grid supplied by the caller.
        dwell_grid: Rational,
    },
    /// The core rejected the closure certificate for `infeasible`.
    CertificateRejected {
        /// The first failing rule.
        rule: CertificateRule,
        /// The entry it failed at.
        entry: usize,
    },
    /// A state's expansion evaluated a contract conjunction with no value
    /// (ADR-018 UE-6): it is never read as a disabled step, so no complete
    /// exploration, and no certificate resting on it, exists.
    ContractUndefined {
        /// The conjunction's clause name.
        clause: String,
        /// The canonical key of the first such state.
        state: Vec<u8>,
    },
    /// A state was pruned because an invariant could not be decided there,
    /// so no complete exploration, and no certificate resting on it, exists.
    InvariantUndetermined {
        /// The invariant's name.
        invariant: String,
        /// The canonical key of the first such state.
        state: Vec<u8>,
    },
    /// A family-specific semantic result stopped an evaluation.
    FamilySemanticIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic cause retained in its native conjunction table.
    RetainedFamilySemanticIncomplete(RetainedPlanSemanticIncomplete),
    /// The evaluation meter denied a funded semantic-incomplete projection.
    MeterIncomplete(filament_exact::Incomplete),
}

impl PlanStopCause {
    /// Preserve a semantic family cause in the planning result.
    #[implements("FR-090-AC-27")]
    pub(crate) fn from_family_incomplete(
        cause: fsl_foundation::semantic_incomplete::SemanticIncomplete,
    ) -> Self {
        Self::FamilySemanticIncomplete(cause)
    }
}

/// Map the shared clause outcome into this route's family-incomplete stop.
#[implements("FR-090-AC-27")]
pub(crate) fn family_incomplete_stop(
    outcome: fsl_eval::simulation::model::ClauseOutcome,
) -> Option<PlanStopCause> {
    outcome.into_family_incomplete(PlanStopCause::from_family_incomplete)
}

/// Retain the producer's original semantic-incomplete outcome unchanged.
#[implements("FR-090-AC-27")]
pub(crate) fn retained_family_incomplete_stop(
    outcome: SharedClauseOutcome,
) -> Result<PlanStopCause, SharedClauseOutcome> {
    RetainedPlanSemanticIncomplete::new(outcome)
        .map(PlanStopCause::RetainedFamilySemanticIncomplete)
}

/// The search and objective-exclusion counts (FSpec FR-801, FR-802).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PlanExplored {
    /// Search nodes admitted.
    pub states: u64,
    /// `max_work` units granted.
    pub work: u64,
    /// Plans excluded for a NaN objective.
    pub nan_objectives: u64,
    /// Plans excluded for an undefined objective.
    pub undefined_objectives: u64,
}

/// A natively replayed plan.
#[derive(Clone, Debug)]
pub struct ReportedPlan {
    /// The initial state followed by every post-state.
    pub states: Vec<ModelSimState>,
    /// The exact support and weights at the end of each adversarial scenario.
    pub scenarios: Vec<PlanScenario>,
    /// The steps, in plan order.
    pub steps: Vec<PlanStep>,
}

impl ReportedPlan {
    /// The plan as a [`PlanView`].
    pub fn view(&self) -> PlanView<'_> {
        PlanView {
            states: &self.states,
            steps: &self.steps,
            scenarios: &self.scenarios,
            probability: None,
        }
    }
}

/// One plan search's result (FSpec FR-650 "Result").
#[derive(Debug)]
pub struct PlanResult {
    /// The result kind.
    pub status: PlanStatus,
    /// The reported plan, replayed natively; none when no admissible plan
    /// is reported.
    pub plan: Option<ReportedPlan>,
    /// The reported plan's exact objective value.
    pub objective: Option<Rational>,
    /// An exact infimum for an unattained timed elapsed minimum.
    pub bound: Option<PlanBound>,
    /// The certificate the search wrote and the core checked, when one was.
    pub certificate: Option<CertificateReport>,
    /// Whether the core accepted the result's certificate (`certified`).
    pub certified: bool,
    /// The search counts.
    pub explored: PlanExplored,
    /// The stop cause of an `incomplete` result or the cause of an
    /// `inconclusive` result.
    pub cause: Option<PlanStopCause>,
    /// The index of the first negative step cost, which reclassified a
    /// per-step sum as general for this run (FSpec FR-802).
    pub negative_step: Option<usize>,
}

/// An exact lower bound whose minimum is not attained by the reported plan.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PlanBound {
    /// The exact infimum in the objective's numeric projection.
    pub value: Rational,
    /// Whether a plan reaches this bound.
    pub attained: bool,
}

/// The certificate summary an outcome document carries (FSpec FR-805).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CertificateReport {
    /// `potential` or `closure`.
    pub kind: CertificateKind,
    /// The number of entries.
    pub entries: u64,
    /// The core checker's verdict.
    pub outcome: CertificateOutcome,
}

/// A plan search's inputs other than the model and its rules.
#[derive(Clone, Copy, Debug)]
pub struct PlanSearchRequest<'r> {
    /// The plan lengths the declaration's domain admits.
    pub lengths: PlanLengths,
    /// The planner limits in force.
    pub limits: PlanSearchLimits,
    /// The run's cancellation, which a deadline also trips.
    pub cancel: &'r Cancel,
    /// The test seam to apply, when a library caller passes one.
    pub fault: Option<&'r PlanFault>,
}

/// A plan search that could not produce a result.
#[derive(Debug, thiserror::Error)]
pub enum PlanSearchError {
    /// The request owner refused projected fields or path materialization.
    #[error("plan output materialization stopped: {0}")]
    Output(#[from] fsl_replay::CauseCodecError),
    /// The original native clause failed, retaining its request and point.
    #[error("native clause evaluation failed: {0:?}")]
    NativeEvaluation(fsl_eval::simulation::model::ClauseOutcome),
    /// The original native failure retained in its conjunction table.
    #[error("native clause evaluation failed: {0:?}")]
    RetainedNativeEvaluation(SharedClauseOutcome),
    /// A family incomplete cause reached wire output before owner funding.
    #[error("semantic incomplete catalog fields have not been projected")]
    IncompleteProjectionPending,
    /// The model has not exactly one initial state.
    #[error("a plan starts from exactly one bound initial state; the model has {0}")]
    InitialStates(usize),
    /// A canonical state key could not be encoded.
    #[error("a state key could not be encoded")]
    StateKey,
    /// A transition key could not be encoded.
    #[error("a transition key could not be encoded")]
    TransitionKey,
    /// Native expansion broke an invariant of the model system.
    #[error("native model expansion failed: {}/{}", .0.cause.code(), .0.cause.cause())]
    Expansion(ExpansionStop),
    /// A reported plan failed native replay: a method failure naming the
    /// first failing step (FSpec FR-650, exit 30).
    #[error("plan replay failed at step {step}: `{operation}` is not enabled there")]
    ReplayFailed {
        /// The zero-based index of the failing step.
        step: usize,
        /// The operation's name.
        operation: String,
    },
    /// A replayed plan breaks a policy or misses the goal.
    #[error("plan replay failed: {0}")]
    ReplayRejected(&'static str),
    /// An evaluation the replay asked for was stopped by the meter or a
    /// cancellation. Never a method failure: the run settles `incomplete`.
    #[error("plan replay was stopped: {0:?}")]
    RuleStopped(RuleStop),
    /// A plan passes through a state whose invariant cannot be decided: it
    /// is not admissible evidence, and the run settles `incomplete`.
    #[error("plan replay reached a state whose invariant `{0}` is undetermined")]
    InvariantUndetermined(String),
}

/// A search node's identity (FSpec FR-801 "Search nodes").
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct NodeKey {
    pub(crate) state: Vec<u8>,
    pub(crate) monitors: Vec<Vec<u8>>,
    pub(crate) depth: u64,
    /// The accumulated cost, kept when cost dominance does not apply.
    pub(crate) accumulated: Option<Rational>,
    /// A distinct prefix index, when prefixes are never merged.
    pub(crate) prefix: Option<usize>,
}

impl NodeKey {
    pub(crate) fn with_monitors(&self, monitors: Vec<Vec<u8>>) -> Self {
        Self {
            state: self.state.clone(),
            monitors,
            depth: self.depth,
            accumulated: self.accumulated.clone(),
            prefix: self.prefix,
        }
    }
}

/// The model part of a product key. Monitor bytes are compared explicitly
/// within this key's bucket so comparison can return the caller's refusal.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct ModelNodeKey {
    state: Vec<u8>,
    depth: u64,
    accumulated: Option<Rational>,
    prefix: Option<usize>,
}

impl NodeKey {
    fn model_key(&self) -> ModelNodeKey {
        ModelNodeKey {
            state: self.state.clone(),
            depth: self.depth,
            accumulated: self.accumulated.clone(),
            prefix: self.prefix,
        }
    }
}

/// One admitted search node.
#[derive(Clone, Debug)]
pub(crate) struct Node<K> {
    pub(crate) key: NodeKey,
    pub(crate) state: ModelSimState,
    pub(crate) scenarios: Vec<PlanScenario>,
    pub(crate) depth: u64,
    /// The representative prefix's accumulated per-step cost.
    pub(crate) accumulated: StepTotal,
    /// The representative prefix: parent node and step.
    pub(crate) parent: Option<(usize, PlanStep)>,
    /// The representative prefix's FR-804 step keys.
    pub(crate) prefix: Vec<(K, Option<u64>)>,
    /// The node's goal verdict and objective value, when it was evaluated
    /// and holds.
    pub(crate) goal: Option<Rational>,
    /// Successor records in step order: step, successor node index and the
    /// step's cost (zero for a general objective).
    pub(crate) successors: Vec<(PlanStep, usize, Rational)>,
    pub(crate) expanded: bool,
}

/// The search's internal state, shared with the certificate writer.
pub(crate) struct Search<'s, 'a, R: PlanRules> {
    pub(crate) system: &'s ModelSystem<'a>,
    pub(crate) rules: &'s mut R,
    pub(crate) request: PlanSearchRequest<'s>,
    pub(crate) kind: ObjectiveKind,
    pub(crate) dominance: bool,
    pub(crate) nodes: Vec<Node<R::StepKey>>,
    pub(crate) index: BTreeMap<ModelNodeKey, Vec<usize>>,
    pub(crate) explored: PlanExplored,
    pub(crate) budget: Budget,
    pub(crate) negative_step: Option<usize>,
    /// The first state pruned for an undetermined invariant: its canonical
    /// key and the invariant's name.
    pub(crate) undecided: Option<(Vec<u8>, String)>,
    /// The first state whose expansion evaluated a contract conjunction with
    /// no value: its canonical key and the clause's name (ADR-018 UE-6).
    pub(crate) undefined: Option<(Vec<u8>, String)>,
}

/// What a state's invariants say about it.
pub(crate) enum Admission {
    /// Every invariant holds.
    Admitted,
    /// An invariant is violated.
    Violated,
    /// No invariant is violated and the named one cannot be decided.
    Undetermined(String),
}

/// Classify `state` by its invariant findings; a violation outweighs an
/// undetermined invariant.
pub(crate) fn admission(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
) -> Result<Admission, ExpansionStop> {
    let mut undetermined = None;
    for finding in system.invariant_findings_at(state)? {
        match finding {
            ModelFinding::InvariantUndetermined {
                clause, evaluation, ..
            } => {
                if system.shares_evaluation_meter() {
                    if let fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete) =
                        evaluation.as_ref()
                    {
                        return Err(ExpansionStop {
                            allocation_requested: None,
                            cause: filament_semantic_value::catalog::CatalogCode::new(
                                "resource_exhausted",
                                "insufficient-next-charge",
                            ),
                            limit: Some(ExpansionLimit::EvaluationMeter(incomplete.limit_kind)),
                        });
                    }
                }
                undetermined.get_or_insert(clause);
            }
            _ => return Ok(Admission::Violated),
        }
    }
    Ok(undetermined.map_or(Admission::Admitted, Admission::Undetermined))
}

/// One candidate invocation of a state: its step, and the post-state when
/// the step is enabled.
struct Candidate<K> {
    key: (K, Option<u64>),
    step: PlanStep,
    post: Option<ModelSimState>,
}

/// A charge or an evaluation stopped the search.
enum Stop {
    Cause(PlanStopCause),
    /// A negative per-step cost reclassifies the objective (FSpec FR-802).
    Negative(usize),
    Error(PlanSearchError),
}

impl From<RuleStop> for Stop {
    fn from(stop: RuleStop) -> Self {
        Self::Cause(stop_cause(stop))
    }
}

/// The `incomplete` cause of a stopped rule evaluation.
#[implements("FR-262-AC-14")]
#[implements("FR-090-AC-27")]
pub(crate) fn stop_cause(stop: RuleStop) -> PlanStopCause {
    match stop {
        RuleStop::NativeConstruction(stop) => {
            PlanStopCause::NativeFailure(PlanSearchError::Expansion(stop))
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
        RuleStop::FamilyIncomplete(cause) => PlanStopCause::from_family_incomplete(cause),
        RuleStop::RetainedFamilyIncomplete(source) => {
            PlanStopCause::RetainedFamilySemanticIncomplete(source)
        }
        RuleStop::MeterIncomplete(incomplete) => PlanStopCause::MeterIncomplete(incomplete),
    }
}

impl From<PlanSearchError> for Stop {
    fn from(error: PlanSearchError) -> Self {
        Self::Error(error)
    }
}

/// Search the plan space of `system` under `rules` and `request`
/// (FSpec FR-650, FR-801's canonical sequential exploration).
///
/// # Errors
/// [`PlanSearchError`] for a model that cannot be searched and for a
/// reported plan that fails native replay (a method failure).
#[implements("FR-1012-AC-11")]
pub fn search<R: PlanRules>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    request: PlanSearchRequest<'_>,
) -> Result<PlanResult, PlanSearchError> {
    let initial = system.try_initial().map_err(PlanSearchError::Expansion)?;
    if initial.len() != 1 {
        return Err(PlanSearchError::InitialStates(initial.len()));
    }
    match rules.has_empty_policy_instance() {
        Ok(true) => {
            return Ok(PlanResult {
                status: PlanStatus::Inconclusive,
                plan: None,
                objective: None,
                bound: None,
                certificate: None,
                certified: false,
                explored: PlanExplored::default(),
                cause: Some(PlanStopCause::Inconclusive(Box::new(
                    fsl_replay::InconclusiveCause::NoInstance,
                ))),
                negative_step: None,
            });
        }
        Ok(false) => {}
        Err(stop) => {
            return Ok(PlanResult {
                status: PlanStatus::Incomplete,
                plan: None,
                objective: None,
                bound: None,
                certificate: None,
                certified: false,
                explored: PlanExplored::default(),
                cause: Some(stop_cause(stop)),
                negative_step: None,
            });
        }
    }
    let kind = rules.objective_kind();
    let mut dominance = kind == ObjectiveKind::StepSum && rules.merges_prefixes();
    let mut negative_step = None;
    loop {
        let mut search = Search {
            system,
            rules: &mut *rules,
            request,
            budget: Budget::from_settings(&request.limits, system.meter_limits(), request.cancel),
            kind,
            dominance,
            nodes: Vec::new(),
            index: BTreeMap::new(),
            explored: PlanExplored::default(),
            negative_step,
            undecided: None,
            undefined: None,
        };
        match search.explore() {
            Ok(()) => return search.settle(),
            Err(Stop::Negative(step)) if negative_step.is_none() => {
                // FSpec FR-802: a negative step cost reclassifies the
                // objective as general for this run; the search restarts
                // keeping the accumulated value in every node.
                negative_step = Some(step);
                dominance = false;
            }
            Err(Stop::Negative(_)) => return search.settle(),
            Err(Stop::Cause(cause)) => return search.stopped(cause),
            Err(Stop::Error(error)) => return Err(error),
        }
    }
}

impl<R: PlanRules> Search<'_, '_, R> {
    /// FSpec FR-801 "Charge order" step 5: grant one `limit` unit or deny.
    fn charge(&mut self, limit: PlanLimit) -> Result<(), Stop> {
        let bound = self.request.limits.get(limit);
        let count = match limit {
            PlanLimit::MaxStates => &mut self.explored.states,
            PlanLimit::MaxWork => &mut self.explored.work,
            PlanLimit::MaxCertificateEntries
            | PlanLimit::MaxCheckWork
            | PlanLimit::MaxStateKeyBytes => {
                return Ok(());
            }
        };
        if let Err(stop) = self.budget.charge(setting_for(limit), 1) {
            return Err(match stop {
                BudgetStop::Cancelled(cause) => {
                    Stop::Cause(PlanStopCause::Cancelled(cause))
                }
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) => {
                    Stop::Cause(limit_reached(limit, bound))
                }
            });
        }
        *count += 1;
        Ok(())
    }

    fn state_key(&self, state: &ModelSimState) -> Result<Vec<u8>, Stop> {
        let (key, _) = self
            .system
            .state_key(
                state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
            )
            .map_err(|_| Stop::Error(PlanSearchError::StateKey))?;
        let bound = self.request.limits.get(PlanLimit::MaxStateKeyBytes);
        let key_bytes = u64::try_from(key.len()).unwrap_or(u64::MAX);
        if let Err(stop) = self
            .budget
            .admit_size(Setting::PlanSearchMaxStateKeyBytes, key_bytes)
        {
            return Err(match stop {
                BudgetStop::Cancelled(cause) => {
                    Stop::Cause(PlanStopCause::Cancelled(cause))
                }
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) => Stop::Cause(limit_reached(
                    PlanLimit::MaxStateKeyBytes,
                    bound,
                )),
            });
        }
        Ok(key)
    }

    /// Canonical key for exact state support, weights and per-outcome
    /// monitors. Scenario and support order do not affect node identity.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn distribution_key(&self, scenarios: &[PlanScenario]) -> Result<Vec<u8>, Stop> {
        let bound = self.request.limits.get(PlanLimit::MaxStateKeyBytes);
        distribution::key(self.system, scenarios, bound).map_err(|error| match error {
            distribution::DistributionKeyError::State => Stop::Error(PlanSearchError::StateKey),
            distribution::DistributionKeyError::Limit => {
                Stop::Cause(limit_reached(PlanLimit::MaxStateKeyBytes, bound))
            }
        })
    }

    /// Keep the established single-state identity for ordinary plans; only
    /// probabilistic nodes include support weights and outcome monitors.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn node_state_key(
        &self,
        state: &ModelSimState,
        scenarios: &[PlanScenario],
    ) -> Result<Vec<u8>, Stop> {
        if self.rules.probabilistic() {
            self.distribution_key(scenarios)
        } else {
            self.state_key(state)
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-10")]
    fn explore(&mut self) -> Result<(), Stop> {
        let Some(start) = self
            .system
            .try_initial()
            .map_err(|stop| Stop::Error(PlanSearchError::Expansion(stop)))?
            .into_iter()
            .next()
        else {
            return Err(Stop::Error(PlanSearchError::InitialStates(0)));
        };
        // FSpec FR-801 "Charge order" step 4: the initial node's admission
        // is charged before its monitors are read.
        self.charge(PlanLimit::MaxStates)?;
        if !self.admissible(&start)? {
            // The initial state breaks an invariant (FSpec FR-650): no plan
            // is admissible and the space is empty.
            return Ok(());
        }
        let mut monitors = self.rules.policy_states()?;
        for policy in 0..self.rules.policy_count() {
            self.charge(PlanLimit::MaxWork)?;
            match self.rules.policy_start(policy, &start)? {
                MonitorStep::Continue(state) => monitors.push(state),
                // The initial state breaks a safety policy: no plan is
                // admissible and the space is empty.
                MonitorStep::Reject => return Ok(()),
            }
        }
        let outcome_monitors = monitors.clone();
        let initial_scenario = PlanScenario {
            outcomes: vec![PlanOutcome {
                state: start.clone(),
                probability: Rational::from_integer(filament_exact::Integer::one()),
                monitors: outcome_monitors,
            }],
        };
        let key = NodeKey {
            state: self.node_state_key(&start, std::slice::from_ref(&initial_scenario))?,
            monitors,
            depth: 0,
            accumulated: (!self.dominance && self.kind == ObjectiveKind::StepSum).then(zero),
            prefix: (!self.rules.merges_prefixes()).then_some(0),
        };
        self.rules
            .push_policy_index(self.index.entry(key.model_key()).or_default(), 0)?;
        self.nodes.push(Node {
            key,
            state: start.clone(),
            scenarios: vec![initial_scenario],
            depth: 0,
            accumulated: StepTotal::from_rational(zero()),
            parent: None,
            prefix: Vec::new(),
            goal: None,
            successors: Vec::new(),
            expanded: false,
        });
        self.evaluate_goal(0)?;
        let mut layer = vec![0];
        for _ in 0..self.request.lengths.max() {
            self.order_layer(&mut layer);
            let mut next = Vec::new();
            for &node in &layer {
                self.expand(node, &mut next)?;
            }
            if next.is_empty() {
                break;
            }
            layer = next;
        }
        Ok(())
    }

    /// FSpec FR-801 "Order within a layer": accumulated value for a
    /// per-step sum, then the representative prefix in step order.
    pub(crate) fn order_layer(&self, layer: &mut [usize]) {
        let direction = self.rules.direction();
        let sum = self.kind == ObjectiveKind::StepSum;
        layer.sort_by(|left, right| {
            let left = &self.nodes[*left];
            let right = &self.nodes[*right];
            let by_value = if sum {
                match direction {
                    Direction::Minimize => left.accumulated.value.cmp(&right.accumulated.value),
                    Direction::Maximize => right.accumulated.value.cmp(&left.accumulated.value),
                }
            } else {
                std::cmp::Ordering::Equal
            };
            by_value.then_with(|| left.prefix.cmp(&right.prefix))
        });
    }

    /// Whether `state` is admissible (FSpec FR-650): every state clause and
    /// invariant of the model holds. A violated invariant makes it
    /// inadmissible. An invariant that cannot be decided is not a
    /// violation: the state is not expanded, the first such prune is
    /// recorded, and the run can then only settle `incomplete`.
    fn admissible(&mut self, state: &ModelSimState) -> Result<bool, Stop> {
        match admission(self.system, state).map_err(|stop| match self.request.cancel.cause() {
            Some(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
            None => expansion_stop(stop, self.system),
        })? {
            Admission::Admitted => Ok(true),
            Admission::Violated => Ok(false),
            Admission::Undetermined(invariant) => {
                if self.undecided.is_none() {
                    let key = self.state_key(state)?;
                    self.undecided = Some((key, invariant));
                }
                Ok(false)
            }
        }
    }

    /// Keep the first contract conjunction with no value among `findings`, at
    /// `state` (ADR-018 UE-6): the search is then not complete, whatever it
    /// finds elsewhere.
    #[implements("FR-1012-AC-9")]
    fn note_undefined_contract(
        &mut self,
        state: &ModelSimState,
        findings: &[ModelFinding],
    ) -> Result<(), Stop> {
        if self.undefined.is_none() {
            if let Some(contract) = findings.iter().find_map(ModelFinding::undefined_contract) {
                let key = self.state_key(state)?;
                self.undefined = Some((key, contract.clause));
            }
        }
        Ok(())
    }

    /// Every candidate invocation of `state`, enabled or not, in FSpec
    /// FR-804's step order.
    fn candidates(&mut self, state: &ModelSimState) -> Result<Vec<Candidate<R::StepKey>>, Stop> {
        let expansion = self
            .system
            .successors(state)
            .map_err(|stop| expansion_stop(stop, self.system))?;
        self.note_undefined_contract(state, &expansion.findings)?;
        let identities = self
            .system
            .transition_identities(state)
            .map_err(|stop| expansion_stop(stop, self.system))?;
        let mut candidates: Vec<_> = expansion
            .successors
            .into_iter()
            .map(|(step, post)| {
                let step = PlanStep::from(step);
                Ok(Candidate {
                    key: (self.rules.step_key(&step)?, None),
                    step,
                    post: Some(post),
                })
            })
            .collect::<Result<_, RuleStop>>()?;
        let mut enabled: BTreeMap<_, Vec<PlanStep>> = BTreeMap::new();
        for candidate in &candidates {
            enabled
                .entry(candidate.key.0.clone())
                .or_default()
                .push(candidate.step.clone());
        }
        for step in identities {
            let step = PlanStep::from(step);
            let key = self.rules.step_key(&step)?;
            let already_enabled = enabled.get(&key).is_some_and(|steps| steps.contains(&step));
            if !already_enabled {
                candidates.push(Candidate {
                    key: (key, None),
                    step,
                    post: None,
                });
            }
        }
        candidates.sort_by(|left, right| left.key.cmp(&right.key));
        Ok(candidates)
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14")]
    #[implements("FR-090-AC-27")]
    fn expand(&mut self, parent: usize, next: &mut Vec<usize>) -> Result<(), Stop> {
        if self.rules.probabilistic() {
            return self.expand_probabilistic(parent, next);
        }
        if let Some(operations) = self.rules.native_operations() {
            use fsl_eval::simulation::model::{
                NativeCandidateControl as Control, NativeCandidateEvent as Event,
            };
            let system = self.system;
            let state = self.nodes[parent].state.clone();
            let cancel = self.request.cancel;
            let timed_guards = self.rules.native_timed_guards();
            let mut stopped = None;
            let mut visitor = |event: Event<'_>| {
                let result = match event {
                    Event::Begin(_) => self.charge(PlanLimit::MaxWork),
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        outcome,
                    } => PlanStep::from_native(
                        transition.clone(),
                        outcome,
                        receiver,
                        arguments,
                        system,
                    )
                    .map_err(Stop::from)
                    .and_then(|step| {
                        let (states, steps) = self.prefix_of(parent);
                        let prefix = PlanView {
                            states: &states,
                            steps: &steps,
                            scenarios: &[],
                            probability: None,
                        };
                        self.rules
                            .prepare_step(&prefix, &step, state)
                            .map_err(Stop::from)
                    })
                    .and_then(|step| {
                        let Some(step) = step else {
                            return Ok(());
                        };
                        self.rules
                            .step_key(&step)
                            .map_err(Stop::from)
                            .and_then(|key| {
                                self.admit_candidate(
                                    parent,
                                    next,
                                    (key, outcome),
                                    step,
                                    Some(state.clone()),
                                )
                            })
                    }),
                    Event::Disabled(_) => Ok(()),
                    Event::Undetermined {
                        outcome, clause, ..
                    } => match &*outcome {
                        fsl_eval::simulation::model::ClauseOutcome::KernelUndefined(_)
                        | fsl_eval::simulation::model::ClauseOutcome::FamilyUndefined(_) => {
                            // A contract with no value is no disabled
                            // invocation (ADR-018 UE-6).
                            if self.undefined.is_none() {
                                self.state_key(&state).map(|key| {
                                    self.undefined = Some((key, clause.to_owned()));
                                })
                            } else {
                                Ok(())
                            }
                        }
                        fsl_eval::simulation::model::ClauseOutcome::Incomplete(incomplete) => {
                            Err(Stop::Cause(PlanStopCause::LimitReached {
                                limit: incomplete.limit_kind.as_str(),
                                value: incomplete.limit,
                                setting: format!("accounting.{}", incomplete.limit_kind.as_str()),
                            }))
                        }
                        fsl_eval::simulation::model::ClauseOutcome::FamilyIncomplete(_) => {
                            Err(Stop::Cause(
                                retained_family_incomplete_stop(outcome)
                                    .expect("family-incomplete outcome maps to a semantic stop"),
                            ))
                        }
                        fsl_eval::simulation::model::ClauseOutcome::Allocation { .. } => Err(
                            Stop::Error(PlanSearchError::RetainedNativeEvaluation(outcome)),
                        ),
                        fsl_eval::simulation::model::ClauseOutcome::KernelRefused(_)
                        | fsl_eval::simulation::model::ClauseOutcome::FamilyRefused(_)
                        | fsl_eval::simulation::model::ClauseOutcome::NotBoolean
                        | fsl_eval::simulation::model::ClauseOutcome::Stopped(_) => {
                            Err(Stop::Error(PlanSearchError::ReplayRejected(
                                "a native operation did not produce a defined runtime outcome",
                            )))
                        }
                    },
                };
                match result {
                    Ok(()) => Control::Continue,
                    Err(stop) => {
                        stopped = Some(stop);
                        Control::Stop
                    }
                }
            };
            let visited = match timed_guards {
                Some(timed_guards) => system.visit_timed_plan_candidates(
                    &state,
                    &operations,
                    &timed_guards,
                    Some(cancel),
                    &mut visitor,
                ),
                None => {
                    system.visit_plan_candidates(&state, &operations, Some(cancel), &mut visitor)
                }
            };
            visited.map_err(|stop| match cancel.cause() {
                Some(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
                None => expansion_stop(stop, system),
            })?;
            if let Some(stop) = stopped {
                return Err(stop);
            }
            self.nodes[parent].expanded = true;
            return Ok(());
        }
        let state = self.nodes[parent].state.clone();
        let candidates = self.candidates(&state)?;
        self.nodes[parent].expanded = true;
        for Candidate { key, step, post } in candidates {
            self.charge(PlanLimit::MaxWork)?;
            self.admit_candidate(parent, next, key, step, post)?;
        }
        Ok(())
    }

    /// Expand one open-loop action across the complete support of every
    /// adversarial scenario at this node.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn expand_probabilistic(&mut self, parent: usize, next: &mut Vec<usize>) -> Result<(), Stop> {
        let parent_scenarios = self.nodes[parent].scenarios.clone();
        let Some(first_outcome) = parent_scenarios
            .first()
            .and_then(|scenario| scenario.outcomes.first())
        else {
            return Ok(());
        };
        let first_actions = self.actions_at(&first_outcome.state)?;
        let Some(first_actions) = first_actions else {
            return Ok(());
        };
        let mut action_sets = vec![first_actions];
        let mut skip_first = true;
        for scenario in &parent_scenarios {
            for outcome in &scenario.outcomes {
                if skip_first {
                    skip_first = false;
                    continue;
                }
                let Some(actions) = self.actions_at(&outcome.state)? else {
                    return Ok(());
                };
                action_sets.push(actions);
            }
        }
        let mut action_candidates = Vec::new();
        for action in action_sets[0].iter() {
            if action_sets.iter().all(|actions| {
                actions
                    .iter()
                    .any(|candidate| candidate.identity == action.identity)
            }) {
                action_candidates.push(action.clone());
            }
        }

        self.nodes[parent].expanded = true;
        for action in action_candidates {
            let mut scenarios = Vec::new();
            let mut enabled = true;
            for parent_scenario in &parent_scenarios {
                let Some(mut variants) =
                    self.scenario_variants(parent_scenario, &action.identity)?
                else {
                    enabled = false;
                    break;
                };
                scenarios.append(&mut variants);
            }
            if !enabled || scenarios.is_empty() {
                continue;
            }
            let Some(draw) = action.draws.first() else {
                continue;
            };
            let step = PlanStep::from_action(&action, draw, self.system).map_err(Stop::from)?;
            let (states, steps) = self.prefix_of(parent);
            let prefix = PlanView {
                states: &states,
                steps: &steps,
                scenarios: &parent_scenarios,
                probability: None,
            };
            let representative = scenarios
                .first()
                .and_then(|scenario| scenario.outcomes.first())
                .map(|outcome| &outcome.state)
                .ok_or_else(|| Stop::Error(PlanSearchError::StateKey))?;
            let Some(step) = self
                .rules
                .prepare_step(&prefix, &step, representative)
                .map_err(Stop::from)?
            else {
                continue;
            };
            let key = self.rules.step_key(&step).map_err(Stop::from)?;
            self.admit_scenarios(parent, next, (key, None), step, scenarios)?;
        }
        Ok(())
    }

    #[implements("FR-262-AC-14")]
    #[implements("FR-090-AC-27")]
    fn actions_at(&mut self, state: &ModelSimState) -> Result<Option<Vec<Action>>, Stop> {
        use fsl_eval::simulation::model::{
            ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
        };
        let Some(operations) = self.rules.native_operations() else {
            return Err(Stop::Error(PlanSearchError::ReplayRejected(
                "probabilistic search requires native operation identities",
            )));
        };
        let system = self.system;
        let cancel = self.request.cancel;
        let mut actions: Vec<Action> = Vec::new();
        let mut stopped = None;
        let visited =
            system.visit_plan_candidates(state, &operations, Some(cancel), &mut |event| {
                let result = match event {
                    Event::Begin(_) => self.charge(PlanLimit::MaxWork),
                    Event::Completed {
                        transition,
                        receiver,
                        arguments,
                        state,
                        ..
                    } => match distribution::derive_action(
                        system, transition, receiver, arguments, state,
                    ) {
                        Ok(action) => {
                            distribution::group_action(&mut actions, action);
                            Ok(())
                        }
                        Err(distribution::ActionDerivationError) => {
                            Err(Stop::Error(PlanSearchError::ReplayRejected(
                                "a native random value is absent from its checked support",
                            )))
                        }
                    },
                    Event::Disabled(_) => Ok(()),
                    Event::Undetermined {
                        outcome, clause, ..
                    } => match &*outcome {
                        ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                            if self.undefined.is_none() {
                                self.state_key(state).map(|key| {
                                    self.undefined = Some((key, clause.to_owned()));
                                })
                            } else {
                                Ok(())
                            }
                        }
                        ClauseOutcome::Incomplete(incomplete) => {
                            Err(Stop::Cause(PlanStopCause::LimitReached {
                                limit: incomplete.limit_kind.as_str(),
                                value: incomplete.limit,
                                setting: format!("accounting.{}", incomplete.limit_kind.as_str()),
                            }))
                        }
                        ClauseOutcome::FamilyIncomplete(_) => Err(Stop::Cause(
                            retained_family_incomplete_stop(outcome)
                                .expect("family-incomplete outcome maps to a semantic stop"),
                        )),
                        ClauseOutcome::Allocation { .. } => Err(Stop::Error(
                            PlanSearchError::RetainedNativeEvaluation(outcome),
                        )),
                        ClauseOutcome::KernelRefused(_)
                        | ClauseOutcome::FamilyRefused(_)
                        | ClauseOutcome::NotBoolean
                        | ClauseOutcome::Stopped(_) => {
                            Err(Stop::Error(PlanSearchError::ReplayRejected(
                                "a native operation did not produce a defined runtime outcome",
                            )))
                        }
                    },
                };
                match result {
                    Ok(()) => Control::Continue,
                    Err(stop) => {
                        stopped = Some(stop);
                        Control::Stop
                    }
                }
            });
        visited.map_err(|stop| match cancel.cause() {
            Some(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
            None => expansion_stop(stop, system),
        })?;
        if let Some(stop) = stopped {
            return Err(stop);
        }
        Ok(Some(actions))
    }

    /// Apply an action to one prior scenario. A draw's probability is shared
    /// by each of its adversarial successors; those alternatives become
    /// separate scenarios instead of splitting or summing their mass.
    fn scenario_variants(
        &mut self,
        scenario: &PlanScenario,
        identity: &ScheduledIdentity,
    ) -> Result<Option<Vec<PlanScenario>>, Stop> {
        let mut partials = vec![PlanScenario {
            outcomes: Vec::new(),
        }];
        for prior in &scenario.outcomes {
            let Some(actions) = self.actions_at(&prior.state)? else {
                return Ok(None);
            };
            let Some(action) = actions
                .into_iter()
                .find(|action| action.identity == *identity)
            else {
                return Ok(None);
            };
            let mut per_prior = vec![PlanScenario {
                outcomes: Vec::new(),
            }];
            for draw in action.draws {
                if draw.successors.is_empty() {
                    return Ok(None);
                }
                let weight = prior.probability.mul(&draw.probability);
                let mut extended = Vec::new();
                for partial in &per_prior {
                    for (_, successor) in &draw.successors {
                        self.charge(PlanLimit::MaxWork)?;
                        let mut support = partial.clone();
                        support.outcomes.push(PlanOutcome {
                            state: successor.clone(),
                            probability: weight.clone(),
                            monitors: prior.monitors.clone(),
                        });
                        extended.push(support);
                    }
                }
                per_prior = extended;
            }
            let mut combined = Vec::new();
            for partial in &partials {
                for support in &per_prior {
                    self.charge(PlanLimit::MaxWork)?;
                    let mut scenario = partial.clone();
                    scenario.outcomes.extend(support.outcomes.iter().cloned());
                    combined.push(scenario);
                }
            }
            partials = combined;
        }
        for scenario in &mut partials {
            self.canonicalize_scenario(scenario)?;
        }
        Ok(Some(partials))
    }

    fn canonicalize_scenario(&self, scenario: &mut PlanScenario) -> Result<(), Stop> {
        let mut keyed = scenario
            .outcomes
            .drain(..)
            .map(|outcome| Ok((self.state_key(&outcome.state)?, outcome)))
            .collect::<Result<Vec<_>, Stop>>()?;
        keyed.sort_by(|(left_key, left), (right_key, right)| {
            left_key
                .cmp(right_key)
                .then_with(|| left.monitors.cmp(&right.monitors))
        });
        for (state_key, outcome) in keyed {
            if let Some(previous) = scenario.outcomes.last_mut() {
                if self.state_key(&previous.state)? == state_key
                    && previous.monitors == outcome.monitors
                {
                    previous.probability = previous.probability.add(&outcome.probability);
                    continue;
                }
            }
            scenario.outcomes.push(outcome);
        }
        Ok(())
    }

    /// Process a native outcome under its invocation's already granted apply.
    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    fn admit_candidate(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
        step_key: (R::StepKey, Option<u64>),
        step: PlanStep,
        post: Option<ModelSimState>,
    ) -> Result<(), Stop> {
        let Some(state) = post else {
            return Ok(());
        };
        self.admit_scenarios(
            parent,
            next,
            step_key,
            step,
            vec![PlanScenario {
                outcomes: vec![PlanOutcome {
                    state,
                    probability: Rational::from_integer(filament_exact::Integer::one()),
                    monitors: self.nodes[parent].key.monitors.clone(),
                }],
            }],
        )
    }

    /// Admit a fixed action sequence's complete probabilistic support.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn admit_scenarios(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
        step_key: (R::StepKey, Option<u64>),
        step: PlanStep,
        mut scenarios: Vec<PlanScenario>,
    ) -> Result<(), Stop> {
        let depth = self.nodes[parent].depth + 1;
        let Some(state) = scenarios
            .first()
            .and_then(|scenario| scenario.outcomes.first())
            .map(|outcome| outcome.state.clone())
        else {
            return Ok(());
        };
        for scenario in &mut scenarios {
            for outcome in &mut scenario.outcomes {
                if !self.admissible(&outcome.state)? {
                    return Ok(());
                }
                for policy in 0..self.rules.policy_count() {
                    self.charge(PlanLimit::MaxWork)?;
                    let previous = outcome
                        .monitors
                        .get(policy)
                        .or_else(|| self.nodes[parent].key.monitors.get(policy))
                        .ok_or_else(|| {
                            Stop::Error(PlanSearchError::ReplayRejected(
                                "a policy outcome has no parent monitor",
                            ))
                        })?;
                    match self
                        .rules
                        .policy_advance(policy, previous, &outcome.state)?
                    {
                        MonitorStep::Continue(monitor) => {
                            if outcome.monitors.len() <= policy {
                                outcome.monitors.push(monitor);
                            } else {
                                outcome.monitors[policy] = monitor;
                            }
                        }
                        MonitorStep::Reject => return Ok(()),
                    }
                }
            }
        }
        let monitors = scenarios
            .first()
            .and_then(|scenario| scenario.outcomes.first())
            .map(|outcome| outcome.monitors.clone())
            .unwrap_or_default();
        let mut prefix = self.nodes[parent].prefix.clone();
        prefix.push(step_key);
        let (accumulated, cost) = if self.kind == ObjectiveKind::StepSum {
            let (states, steps) = self.prefix_with(parent, &step, &state);
            let view = PlanView {
                states: &states,
                steps: &steps,
                scenarios: &scenarios,
                probability: None,
            };
            let Some(cost) = self.rules.step_cost_typed(&view, steps.len() - 1)? else {
                self.explored.undefined_objectives += 1;
                return Ok(());
            };
            if cost.value < zero() && self.negative_step.is_none() {
                return Err(Stop::Negative(steps.len() - 1));
            }
            let Some(total) =
                self.rules
                    .extend_step_sum(&view, &self.nodes[parent].accumulated, &cost)?
            else {
                self.explored.undefined_objectives += 1;
                return Ok(());
            };
            (total, cost.value)
        } else {
            (StepTotal::from_rational(zero()), zero())
        };
        let key = NodeKey {
            state: self.node_state_key(&state, &scenarios)?,
            monitors,
            depth,
            accumulated: (!self.dominance && self.kind == ObjectiveKind::StepSum)
                .then(|| accumulated.value.clone()),
            prefix: (!self.rules.merges_prefixes()).then_some(self.nodes.len()),
        };
        let model_key = key.model_key();
        let mut existing = None;
        if let Some(bucket) = self.index.get(&model_key) {
            for &candidate in bucket {
                if self
                    .rules
                    .compare_policy_states(&self.nodes[candidate].key.monitors, &key.monitors)?
                    == std::cmp::Ordering::Equal
                {
                    existing = Some(candidate);
                    break;
                }
            }
        }
        if let Some(existing) = existing {
            // Frontier comparison with the admitted node.
            self.charge(PlanLimit::MaxWork)?;
            self.nodes[parent]
                .successors
                .push((step.clone(), existing, cost.clone()));
            if self.dominance
                && self.better(&accumulated.value, &self.nodes[existing].accumulated.value)
            {
                // Cost dominance: the strictly better prefix becomes the
                // representative. The goal depends on the node alone, so
                // only a goal node's per-step sum value changes.
                let was_goal = self.nodes[existing].goal.is_some();
                let node = &mut self.nodes[existing];
                node.accumulated = accumulated;
                node.parent = Some((parent, step));
                node.prefix = prefix;
                if was_goal {
                    self.evaluate_goal_value(existing)?;
                }
            }
            return Ok(());
        }
        self.charge(PlanLimit::MaxStates)?;
        let index = self.nodes.len();
        self.rules
            .push_policy_index(self.index.entry(model_key).or_default(), index)?;
        self.nodes.push(Node {
            key,
            state: state.clone(),
            scenarios,
            depth,
            accumulated,
            parent: Some((parent, step.clone())),
            prefix,
            goal: None,
            successors: Vec::new(),
            expanded: false,
        });
        self.nodes[parent].successors.push((step, index, cost));
        self.evaluate_goal(index)?;
        if depth < self.request.lengths.max() {
            next.push(index);
        }
        Ok(())
    }

    fn better(&self, candidate: &Rational, kept: &Rational) -> bool {
        match self.rules.direction() {
            Direction::Minimize => candidate < kept,
            Direction::Maximize => candidate > kept,
        }
    }

    /// The representative prefix of `parent` extended by one step.
    fn prefix_with(
        &self,
        parent: usize,
        step: &PlanStep,
        state: &ModelSimState,
    ) -> (Vec<ModelSimState>, Vec<PlanStep>) {
        let (mut states, mut steps) = self.prefix_of(parent);
        states.push(state.clone());
        steps.push(step.clone());
        (states, steps)
    }

    /// The representative prefix that admitted node `index`.
    pub(crate) fn prefix_of(&self, index: usize) -> (Vec<ModelSimState>, Vec<PlanStep>) {
        prefix_of(&self.nodes, index)
    }

    /// The goal evaluation of a node whose step count is in `D`, and its
    /// objective evaluation when the goal holds.
    fn evaluate_goal(&mut self, index: usize) -> Result<(), Stop> {
        if !self.request.lengths.contains(self.nodes[index].depth) {
            return Ok(());
        }
        self.charge(PlanLimit::MaxWork)?;
        if !self.goal_holds(index)? {
            return Ok(());
        }
        self.charge(PlanLimit::MaxWork)?;
        self.evaluate_goal_value(index)
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    fn goal_holds(&mut self, index: usize) -> Result<bool, Stop> {
        let (states, steps) = self.prefix_of(index);
        let scenarios = self.nodes[index].scenarios.clone();
        let view = PlanView {
            states: &states,
            steps: &steps,
            scenarios: &scenarios,
            probability: None,
        };
        if !self.rules.goal(&view)? {
            return Ok(false);
        }
        let scenarios = self.nodes[index].scenarios.clone();
        for scenario in &scenarios {
            for outcome in &scenario.outcomes {
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    if !self.rules.policy_accepts(policy, monitor, &outcome.state)? {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    fn evaluate_goal_value(&mut self, index: usize) -> Result<(), Stop> {
        let value = match self.kind {
            ObjectiveKind::StepSum => {
                let (states, steps) = self.prefix_of(index);
                let scenarios = self.nodes[index].scenarios.clone();
                self.rules
                    .step_sum_objective(
                        &PlanView {
                            states: &states,
                            steps: &steps,
                            scenarios: &scenarios,
                            probability: None,
                        },
                        &self.nodes[index].accumulated.value,
                    )?
                    .map_or(ObjectiveEvaluation::Undefined, ObjectiveEvaluation::Value)
            }
            ObjectiveKind::General => {
                let (states, steps) = self.prefix_of(index);
                let scenarios = self.nodes[index].scenarios.clone();
                self.rules.objective_evaluation(&PlanView {
                    states: &states,
                    steps: &steps,
                    scenarios: &scenarios,
                    probability: None,
                })?
            }
        };
        match value {
            ObjectiveEvaluation::Value(value) => self.nodes[index].goal = Some(value),
            ObjectiveEvaluation::Undefined => self.explored.undefined_objectives += 1,
            ObjectiveEvaluation::NaN => self.explored.nan_objectives += 1,
        }
        Ok(())
    }

    /// The best goal node in FSpec FR-804's plan order: objective, then
    /// length, then the steps.
    pub(crate) fn best(&self) -> Option<usize> {
        let direction = self.rules.direction();
        (0..self.nodes.len())
            .filter(|index| self.nodes[*index].goal.is_some())
            .min_by(|left, right| {
                let (left, right) = (&self.nodes[*left], &self.nodes[*right]);
                let by_value = match direction {
                    Direction::Minimize => left.goal.cmp(&right.goal),
                    Direction::Maximize => right.goal.cmp(&left.goal),
                };
                by_value
                    .then_with(|| left.depth.cmp(&right.depth))
                    .then_with(|| left.prefix.cmp(&right.prefix))
            })
    }

    /// The best plan found so far, replayed, for an `incomplete` result.
    fn stopped(mut self, cause: PlanStopCause) -> Result<PlanResult, PlanSearchError> {
        let best = self.best();
        // A conjunction with no value on the way refutes (ADR-018 UE-6): no
        // plan is a claim, so none is reported.
        let best = best.filter(|_| !matches!(cause, PlanStopCause::ContractUndefined { .. }));
        let (plan, objective) = match best {
            Some(index) => match self.replayed(index) {
                Ok((plan, value)) => (Some(plan), Some(value)),
                // A plan that cannot be replayed even under the replay's own
                // allowance is not reported; the stop is the search's own.
                Err(
                    PlanSearchError::RuleStopped(_) | PlanSearchError::InvariantUndetermined(_),
                ) => (None, None),
                Err(error) => return Err(error),
            },
            None => (None, None),
        };
        Ok(PlanResult {
            status: PlanStatus::Incomplete,
            plan,
            objective,
            bound: None,
            certificate: None,
            certified: false,
            explored: self.explored,
            cause: Some(cause),
            negative_step: self.negative_step,
        })
    }

    /// Replay the plan of node `index`, or the substituted plan.
    ///
    /// The replay runs under its own allowance ([`PlanRules::begin_replay`])
    /// and recomputes the plan's objective; a value that differs from the
    /// one the search found for the node is a method failure.
    fn replayed(&mut self, index: usize) -> Result<(ReportedPlan, Rational), PlanSearchError> {
        self.rules.begin_replay();
        let lengths = self.request.lengths;
        let (plan, value) = match self.request.fault {
            Some(PlanFault::ReportPlan(operations)) => replay::substitute(
                self.system,
                &mut *self.rules,
                operations,
                lengths,
                self.kind,
            )?,
            _ => {
                let (states, steps) = self.prefix_of(index);
                let plan = ReportedPlan {
                    states,
                    scenarios: self.nodes[index].scenarios.clone(),
                    steps,
                };
                let value =
                    replay::replay(self.system, &mut *self.rules, &plan, lengths, self.kind)?;
                (plan, value)
            }
        };
        if self.nodes[index].goal.as_ref() != Some(&value) {
            return Err(PlanSearchError::ReplayRejected(
                "the replayed objective differs from the certified value",
            ));
        }
        Ok((plan, value))
    }

    /// Build the result of a complete exploration.
    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    fn settle(mut self) -> Result<PlanResult, PlanSearchError> {
        if let Some((state, clause)) = self.undefined.take() {
            // A contract conjunction has no value at a reachable state, so
            // the exploration is not known complete: never `optimal` or
            // `infeasible`, and no plan found there is certified.
            return self.stopped(PlanStopCause::ContractUndefined { clause, state });
        }
        if let Some((state, invariant)) = self.undecided.take() {
            // A state was pruned for an undetermined invariant, so the
            // exploration is not known complete: never `optimal` or
            // `infeasible`; a plan found is carried as the best plan.
            return self.stopped(PlanStopCause::InvariantUndetermined { invariant, state });
        }
        let best = self.best();
        let potential = self.kind == ObjectiveKind::StepSum
            && self.rules.direction() == Direction::Minimize
            && self.negative_step.is_none();
        let kind = if best.is_some() && potential {
            CertificateKind::Potential
        } else {
            CertificateKind::Closure
        };
        let mut written = match certificate::write(&mut self, kind) {
            Ok(written) => written,
            Err(limit) => return self.stopped(limit),
        };
        match self.request.fault {
            Some(PlanFault::DropSuccessor { entry, successor }) => {
                written.drop_successor(*entry, *successor);
            }
            Some(PlanFault::ForgeEntryState { entry, source }) => {
                written.forge_state(*entry, *source);
            }
            Some(PlanFault::ParentCycle { entry }) => written.parent_cycle(*entry),
            Some(PlanFault::ForgeAccumulated { entry, value }) => {
                written.forge_accumulated(*entry, value.clone())
            }
            Some(PlanFault::ForgePolicyStates { entry, source }) => {
                if let Err(stop) = written.forge_policy_states(*entry, *source, &mut *self.rules) {
                    return self.stopped(stop_cause(stop));
                }
            }
            Some(PlanFault::ForgeInitialValue { value }) => {
                written.forge_initial_value(value.clone())
            }
            Some(PlanFault::ReportPlan(_)) | None => {}
        }
        let entries = written.entries();
        let goal_value = best.and_then(|index| self.nodes[index].goal.clone());
        let outcome = match certificate::check(
            self.system,
            &mut *self.rules,
            &written,
            self.request.lengths,
            self.request.limits,
            self.budget.clone(),
            self.request.cancel,
            goal_value.as_ref(),
        ) {
            Ok(outcome) => outcome,
            Err(stop) => return self.stopped(stop),
        };
        let report = CertificateReport {
            kind,
            entries,
            outcome: outcome.clone(),
        };
        let accepted = outcome == CertificateOutcome::Accepted;
        let Some(best) = best else {
            if accepted {
                return Ok(PlanResult {
                    status: PlanStatus::Infeasible,
                    plan: None,
                    objective: None,
                    bound: None,
                    certificate: Some(report),
                    certified: true,
                    explored: self.explored,
                    cause: None,
                    negative_step: self.negative_step,
                });
            }
            let CertificateOutcome::Rejected { rule, entry } = outcome else {
                unreachable!("an unaccepted certificate is rejected");
            };
            return Ok(PlanResult {
                status: PlanStatus::Incomplete,
                plan: None,
                objective: None,
                bound: None,
                certificate: Some(report),
                certified: false,
                explored: self.explored,
                cause: Some(PlanStopCause::CertificateRejected { rule, entry }),
                negative_step: self.negative_step,
            });
        };
        let (plan, value) = match self.replayed(best) {
            Ok(replayed) => replayed,
            // FSpec FR-801: a stop is `incomplete`, never a method failure.
            Err(PlanSearchError::RuleStopped(stop)) => {
                return Ok(PlanResult {
                    status: PlanStatus::Incomplete,
                    plan: None,
                    objective: None,
                    bound: None,
                    certificate: Some(report),
                    certified: false,
                    explored: self.explored,
                    cause: Some(stop_cause(stop)),
                    negative_step: self.negative_step,
                });
            }
            Err(PlanSearchError::InvariantUndetermined(invariant)) => {
                return self.stopped(PlanStopCause::InvariantUndetermined {
                    invariant,
                    state: Vec::new(),
                });
            }
            Err(error) => return Err(error),
        };
        let objective = Some(value);
        let plan_bound = self.rules.objective_bound(&plan.view());
        let unattained = plan_bound.as_ref().is_some_and(|(bound, attained)| {
            self.rules.direction() == Direction::Minimize
                && !attained
                && objective.as_ref().is_some_and(|value| bound < value)
        });
        let bound = unattained.then(|| {
            let (value, attained) = plan_bound.expect("unattained plan has a bound");
            PlanBound { value, attained }
        });
        Ok(PlanResult {
            status: if unattained {
                PlanStatus::Feasible
            } else if accepted {
                PlanStatus::Optimal
            } else {
                PlanStatus::Feasible
            },
            plan: Some(plan),
            objective,
            bound,
            certificate: (!unattained).then_some(report),
            certified: accepted && !unattained,
            explored: self.explored,
            cause: None,
            negative_step: self.negative_step,
        })
    }
}

pub(crate) fn prefix_of<K>(
    nodes: &[Node<K>],
    mut index: usize,
) -> (Vec<ModelSimState>, Vec<PlanStep>) {
    let mut states = vec![nodes[index].state.clone()];
    let mut steps = Vec::new();
    while let Some((parent, step)) = &nodes[index].parent {
        steps.push(step.clone());
        index = *parent;
        states.push(nodes[index].state.clone());
    }
    states.reverse();
    steps.reverse();
    (states, steps)
}

pub(crate) fn zero() -> Rational {
    Rational::from_integer(filament_exact::Integer::from(0_i64))
}

pub(crate) fn limit_reached(limit: PlanLimit, value: u64) -> PlanStopCause {
    PlanStopCause::LimitReached {
        limit: limit.member(),
        value,
        setting: limit.setting().to_owned(),
    }
}

/// An expansion stop: an evaluation-meter denial names its counter; any
/// other stop is a failure of the model system.
fn expansion_stop(stop: ExpansionStop, system: &ModelSystem<'_>) -> Stop {
    match stop.limit {
        Some(ExpansionLimit::EvaluationMeter(kind)) => {
            let counter = kind.as_str();
            let value = accounting_limit(system, kind);
            Stop::Cause(PlanStopCause::LimitReached {
                limit: counter,
                value,
                setting: format!("accounting.{counter}"),
            })
        }
        // A legacy native-model candidate ceiling is not a plan work unit.
        // Source search/replay/checking use the gated cursor instead.
        Some(ExpansionLimit::MaxCandidates) => Stop::Error(PlanSearchError::Expansion(stop)),
        None => Stop::Error(PlanSearchError::Expansion(stop)),
    }
}

/// The actual request-session bound, including overrides installed after
/// the native system was admitted.
pub(crate) fn accounting_limit(system: &ModelSystem<'_>, kind: LimitKind) -> u64 {
    let limits = system.meter_limits();
    match kind {
        LimitKind::IntegerBits => limits.integer_bits,
        LimitKind::DecimalDigits => limits.decimal_digits,
        LimitKind::ScaleExpansion => limits.scale_expansion,
        LimitKind::TextInputBytes => limits.text_input_bytes,
        LimitKind::TextScalars => limits.text_scalars,
        LimitKind::NormalizedScalars => limits.normalized_scalars,
        LimitKind::UnitEdges => limits.unit_edges,
        LimitKind::ValueOccurrences => limits.value_occurrences,
        LimitKind::WorkUnits => limits.work_units,
        LimitKind::ResultUnits => limits.result_units,
        LimitKind::ProjectionBytes => limits.projection_bytes,
        // A session high-water limit with no request setting.
        LimitKind::LiveOccurrences => u64::MAX,
    }
}
