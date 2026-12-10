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
//! ([`replay`]). The checked-package implementation of [`PlanRules`] is
//! [`fsl_replay::plan_certificate::CheckedPlanReader`]. It dispatches each
//! written certificate through the independent replay checker.

pub mod certificate;
mod distribution;
pub mod replay;

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, LimitKind, Rational};
use fsl_eval::simulation::model::{
    Action, ModelFinding, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionLimit, ExpansionStop, TransitionSystem};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use ix_trace_rs::implements;

pub use certificate::{Certificate, CertificateKind, CertificateOutcome, CertificateRule};
pub use certificate::CheckedPackagePlanCertificateChecker;

pub use fsl_replay::plan_certificate::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanLengths, PlanLimit,
    PlanOutcome, PlanRules, PlanScenario, PlanSearchLimits, PlanStep, PlanView,
    RetainedPlanSemanticIncomplete, RuleStop, StepTotal,
};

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

/// The rank-3 dispatch boundary from the certificate writer to an independent
/// checker. Production callers use [`CheckedPackagePlanCertificateChecker`];
/// test-only implementations must be selected explicitly.
pub trait PlanCertificateChecker {
    /// Check the neutral transport produced from `certificate`.
    fn check<R: PlanRules>(
        &mut self,
        system: &ModelSystem<'_>,
        rules: &mut R,
        certificate: &Certificate,
        lengths: PlanLengths,
        limits: PlanSearchLimits,
        transport: &fsl_replay::plan_certificate_transport::PlanCertificateTransport,
        budget: Budget,
        cancel: &Cancel,
        plan_value: Option<&Rational>,
    ) -> Result<CertificateOutcome, PlanStopCause>;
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
    /// The independent checker could not read the checked-package request.
    #[error("plan certificate checker input failed: {0}")]
    CertificateCheckerInput(String),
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
pub(crate) struct Search<'s, 'a, R: PlanRules, C: PlanCertificateChecker> {
    pub(crate) system: &'s ModelSystem<'a>,
    pub(crate) rules: &'s mut R,
    pub(crate) checker: &'s mut C,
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

fn checker_stop_cause(stop: fsl_replay::PlanCertificateCheckStop) -> PlanStopCause {
    use fsl_replay::{PlanCertificateCheckFailure as Failure, PlanCertificateCheckStop as Stop};

    match stop {
        Stop::NativeFailure(failure) => PlanStopCause::NativeFailure(match failure {
            Failure::Expansion(stop) => PlanSearchError::Expansion(stop),
            Failure::NativeEvaluation(outcome) => PlanSearchError::NativeEvaluation(outcome),
            Failure::RetainedNativeEvaluation(outcome) => {
                PlanSearchError::RetainedNativeEvaluation(outcome)
            }
            Failure::CheckerInput(message) => PlanSearchError::CertificateCheckerInput(message),
        }),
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
        Stop::FamilySemanticIncomplete(cause) => PlanStopCause::FamilySemanticIncomplete(cause),
        Stop::RetainedFamilySemanticIncomplete(source) => {
            match RetainedPlanSemanticIncomplete::new(source) {
                Ok(retained) => PlanStopCause::RetainedFamilySemanticIncomplete(retained),
                Err(source) => PlanStopCause::NativeFailure(
                    PlanSearchError::RetainedNativeEvaluation(source),
                ),
            }
        }
        Stop::MeterIncomplete(incomplete) => PlanStopCause::MeterIncomplete(incomplete),
    }
}

fn certificate_outcome(
    outcome: fsl_replay::PlanCertificateOutcome,
) -> CertificateOutcome {
    match outcome {
        fsl_replay::PlanCertificateOutcome::Accepted => CertificateOutcome::Accepted,
        fsl_replay::PlanCertificateOutcome::Rejected { rule, entry } => {
            CertificateOutcome::Rejected {
                rule: match rule {
                    fsl_replay::PlanCertificateRule::Closure => CertificateRule::Closure,
                    fsl_replay::PlanCertificateRule::Descent => CertificateRule::Descent,
                    fsl_replay::PlanCertificateRule::Goal => CertificateRule::Goal,
                    fsl_replay::PlanCertificateRule::Initial => CertificateRule::Initial,
                    fsl_replay::PlanCertificateRule::Improvement => {
                        CertificateRule::Improvement
                    }
                    fsl_replay::PlanCertificateRule::GoalFree => CertificateRule::GoalFree,
                },
                entry,
            }
        }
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
pub fn search<R: PlanRules, C: PlanCertificateChecker>(
    system: &ModelSystem<'_>,
    rules: &mut R,
    checker: &mut C,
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
            checker: &mut *checker,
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

impl<R: PlanRules, C: PlanCertificateChecker> Search<'_, '_, R, C> {
    /// FSpec FR-801 "Charge order" step 5: grant one `limit` unit or deny.
    fn charge(&mut self, limit: PlanLimit) -> Result<(), Stop> {
        let count = match limit {
            PlanLimit::MaxStates => &mut self.explored.states,
            PlanLimit::MaxWork => &mut self.explored.work,
            PlanLimit::MaxCertificateEntries
            | PlanLimit::MaxCheckWork
            | PlanLimit::MaxStateKeyBytes => {
                return Ok(());
            }
        };
        let bound = self.request.limits.get(limit);
        if let Err(stop) = self.budget.charge(setting_for(limit), 1) {
            return Err(Stop::Cause(match stop {
                BudgetStop::Cancelled(cause) => PlanStopCause::Cancelled(cause),
                BudgetStop::Limit(_) | BudgetStop::Accounting(_) => limit_reached(limit, bound),
            }));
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
        if u64::try_from(key.len()).map_or(true, |length| length > bound) {
            return Err(Stop::Cause(limit_reached(
                PlanLimit::MaxStateKeyBytes,
                bound,
            )));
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
        let transport = certificate::transport(&written, self.request.lengths, self.request.limits);
        let outcome = match self.checker.check(
            self.system,
            &mut *self.rules,
            &written,
            self.request.lengths,
            self.request.limits,
            &transport,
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

fn setting_for(limit: PlanLimit) -> Setting {
    match limit {
        PlanLimit::MaxStates => Setting::PlanSearchMaxStates,
        PlanLimit::MaxWork => Setting::PlanSearchMaxWork,
        PlanLimit::MaxCertificateEntries => Setting::PlanSearchMaxCertificateEntries,
        PlanLimit::MaxCheckWork => Setting::PlanSearchMaxCheckWork,
        PlanLimit::MaxStateKeyBytes => Setting::PlanSearchMaxStateKeyBytes,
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
