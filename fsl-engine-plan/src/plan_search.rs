// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-650 and FR-800 to FR-804: bounded, certified plan
//! search over a native state model (FR-755, FR-1011, FR-1012).
//!
//! The search is separate from `fsl-replay`'s proof-composition planner and
//! from the verification planner. It enumerates operation plans over
//! [`ModelSystem`] up to the declared plan length in FSpec FR-801's
//! canonical sequential exploration, keys every search node by the
//! canonical state key, the policy monitor states and the step count, and
//! hands the caller-evaluated goal, objective and policy rules to the
//! caller-supplied operations. Every reported plan is replayed natively.

pub mod certificate;
mod dense_policies;
mod dense_tail;
mod distribution;
mod plan_matrix;
pub mod replay;
mod timed_regions;
mod weighted_timed;

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause, Rational, RationalArithmetic, Stop as KernelStop};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    Action, ModelFinding, ModelSimState, ModelSystem, ScheduledIdentity, SharedClauseOutcome,
};
use fsl_eval::simulation::{ExpansionStop, StateKeyError, TransitionSystem};
use fsl_foundation::budget::{Budget, BudgetStop};
use fsl_foundation::setting::Setting;
use fsl_replay_base::plan_certificate_transport::CertificateKind;
use ix_trace_rs::implements;

use crate::plan_source::{PlanOperations, PlanPrefix};
use crate::{copy, route};
pub use certificate::CheckedPackagePlanCertificateChecker;
pub use certificate::{Certificate, CertificateOutcome, CertificateRule};
use fsl_eval::automaton::{PolicyStateError, StepPolicy};

pub use fsl_replay_base::limits::plan_search::{PlanLimit, PlanSearchLimits};
pub use fsl_replay_base::plan_certificate::types::vocabulary::{
    Direction, MonitorStep, ObjectiveEvaluation, ObjectiveKind, PlanLengths, PlanOutcome,
    PlanScenario, StepTotal,
};

/// FR-755's two library test seams, never reachable from a request.
#[derive(Debug, Eq, PartialEq)]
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
pub enum PlanStopCause<E: std::fmt::Debug, T> {
    /// An original native failure prevented the next evaluation or model state.
    NativeFailure(Box<PlanSearchError<E>>),
    /// The requested policy set contains a policy with no admitted instance.
    Inconclusive(Box<fsl_replay_base::proof_result::InconclusiveCause>),
    /// A planner limit, a kernel value limit or a storage bound refused a step.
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
        dwell_grid: Box<Rational>,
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
    FamilySemanticIncomplete(Box<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The original family cause retained in its native shared storage.
    SharedFamilySemanticIncomplete(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    /// The original semantic cause retained in its native conjunction table.
    RetainedFamilySemanticIncomplete(T),
}

/// Where a search stood when it stopped: the node being expanded, its plan
/// depth, and the candidate visit within that expansion. Diagnostic only.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PlanPosition {
    /// The index of the search node being expanded.
    pub state: usize,
    /// The node's plan depth: the number of steps taken to reach it.
    pub step: u64,
    /// The zero-based candidate visit within the node's expansion.
    pub candidate: u64,
}

/// The search and objective-exclusion counts (FSpec FR-801, FR-802).
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct PlanExplored {
    /// Search nodes admitted.
    pub states: u64,
    /// Plans excluded for a NaN objective.
    pub nan_objectives: u64,
    /// Plans excluded for an undefined objective.
    pub undefined_objectives: u64,
}

/// A natively replayed plan.
#[derive(Debug)]
pub struct ReportedPlan<S> {
    /// The initial state followed by every post-state.
    pub states: Vec<ModelSimState>,
    /// The exact support and weights at the end of each adversarial scenario.
    pub scenarios: Vec<PlanScenario>,
    /// The steps, in plan order.
    pub steps: Vec<S>,
}

impl<S> ReportedPlan<S> {
    /// Borrow the plan as producer search input.
    pub fn view(&self) -> PlanPrefix<'_, S> {
        PlanPrefix {
            states: &self.states,
            steps: &self.steps,
            scenarios: &self.scenarios,
            probability: None,
        }
    }
}

/// One plan search's result (FSpec FR-650 "Result").
#[derive(Debug)]
pub struct PlanResult<S, E: std::fmt::Debug, T> {
    /// The result kind.
    pub status: PlanStatus,
    /// The reported plan, replayed natively; none when no admissible plan
    /// is reported.
    pub plan: Option<ReportedPlan<S>>,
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
    pub cause: Option<PlanStopCause<E, T>>,
    /// The search position of an `incomplete` result's stop.
    pub stopped_at: Option<PlanPosition>,
    /// The index of the first negative step cost, which reclassified a
    /// per-step sum as general for this run (FSpec FR-802).
    pub negative_step: Option<usize>,
}

/// An exact lower bound whose minimum is not attained by the reported plan.
#[derive(Debug, Eq, PartialEq)]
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

/// Dispatch from the certificate writer to a caller-selected independent checker.
/// Production callers bind their checker through [`CheckedPackagePlanCertificateChecker`];
/// test-only implementations must be selected explicitly.
pub trait PlanCertificateChecker<E: std::fmt::Debug, T> {
    /// Check a moved, neutral transport produced by the certificate writer.
    fn check(
        &mut self,
        transport: fsl_replay_base::plan_certificate_transport::PlanCertificateTransport,
        budget: Budget,
        plan_value: Option<&Rational>,
        exec: &mut EvalContext<'_>,
    ) -> Result<CertificateOutcome, PlanStopCause<E, T>>;
}

/// A plan search that could not produce a result.
#[derive(Debug, thiserror::Error)]
pub enum PlanSearchError<E: std::fmt::Debug> {
    /// Native package preparation refused this plan read.
    #[error(transparent)]
    PackageInput(Box<fsl_eval::simulation::model::PendingPackageForm>),
    /// A native package policy's selected occurrence refused preparation.
    #[error(transparent)]
    PackagePolicy(Box<fsl_eval::simulation::model::PendingClauseForm>),
    /// The original plan evaluator's contract fault.
    #[error("native plan evaluation fault in {} ({})", .0.stage(), .0.invariant())]
    Fault(filament_semantic_value::catalog::InternalFault),
    /// The request owner refused projected fields or path materialization.
    #[error("plan output materialization stopped: {0}")]
    Output(#[from] fsl_replay_base::result::CauseCodecError),
    /// The original native clause failed, retaining its request and point.
    #[error("native clause evaluation failed: {0:?}")]
    NativeEvaluation(Box<fsl_eval::simulation::model::ClauseOutcome>),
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
    /// The original canonical encoder stopped under this operation's allowance.
    #[error(transparent)]
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    /// A transition key could not be encoded.
    #[error("a transition key could not be encoded")]
    TransitionKey,
    /// Native expansion broke an invariant of the model system.
    #[error("native model expansion failed: {}/{}", .0.cause.code(), .0.cause.cause())]
    Expansion(Box<ExpansionStop>),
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
    /// A kernel operation failed outside any limit: a semantic refusal or a
    /// physical allocation failure.
    #[error("a kernel operation failed: {0:?}")]
    Kernel(Box<KernelStop>),
    /// An evaluation the replay asked for was stopped by a limit or a
    /// cancellation. Never a method failure: the run settles `incomplete`.
    #[error("plan replay was stopped: {0:?}")]
    RuleStopped(Box<E>),
    /// A plan passes through a state whose invariant cannot be decided: it
    /// is not admissible evidence, and the run settles `incomplete`.
    #[error("plan replay reached a state whose invariant `{0}` is undetermined")]
    InvariantUndetermined(String),
}

impl<E: std::fmt::Debug> PlanSearchError<E> {
    fn expansion(stop: ExpansionStop) -> Self {
        Self::Expansion(Box::new(stop))
    }

    fn rule_stopped(stop: E) -> Self {
        Self::RuleStopped(Box::new(stop))
    }
}

/// A search node's identity (FSpec FR-801 "Search nodes").
#[derive(Debug, Eq, PartialEq)]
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
    pub(crate) fn with_monitors(
        &self,
        monitors: Vec<Vec<u8>>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, PolicyStateError> {
        Ok(Self {
            state: self.state.clone(),
            monitors,
            depth: self.depth,
            accumulated: copy::optional_rational(self.accumulated.as_ref(), ctx)?,
            prefix: self.prefix,
        })
    }
}

/// The model part of a product key. Monitor bytes are compared explicitly
/// within this key's bucket so comparison can return the caller's refusal.
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
pub(crate) struct ModelNodeKey {
    state: Vec<u8>,
    depth: u64,
    /// The accumulated cost in its canonical `numerator/denominator` text.
    accumulated: Option<String>,
    prefix: Option<usize>,
}

impl NodeKey {
    fn model_key(&self, ctx: &EvalContext<'_>) -> Result<ModelNodeKey, KernelStop> {
        let route = route::RouteParts::of(ctx);
        Ok(ModelNodeKey {
            state: self.state.clone(),
            depth: self.depth,
            accumulated: match &self.accumulated {
                Some(value) => Some(route::rational_text(value, &route)?),
                None => None,
            },
            prefix: self.prefix,
        })
    }
}

/// One admitted search node.
#[derive(Debug)]
pub(crate) struct Node<K, S> {
    pub(crate) key: NodeKey,
    pub(crate) state: ModelSimState,
    pub(crate) scenarios: Vec<PlanScenario>,
    pub(crate) depth: u64,
    /// The representative prefix's accumulated per-step cost.
    pub(crate) accumulated: StepTotal,
    /// The representative prefix: parent node and step.
    pub(crate) parent: Option<(usize, S)>,
    /// The representative prefix's FR-804 step keys.
    pub(crate) prefix: Vec<(K, Option<u64>)>,
    /// The node's goal verdict and objective value, when it was evaluated
    /// and holds.
    pub(crate) goal: Option<Rational>,
    timed_witness: Option<TimedWitness<K, S>>,
    timed_cells: Vec<fsl_replay_base::plan_certificate_transport::TimedCertificateCell>,
    dense_regions: Option<timed_regions::Regions>,
    weighted: Option<std::sync::Arc<weighted_timed::Cell>>,
    weighted_evidence: Option<fsl_replay_base::plan_certificate_transport::TimedCertificateCell>,
    /// Successor records in step order: step, successor node index and the
    /// step's cost (zero for a general objective).
    pub(crate) successors: Vec<(S, usize, Rational)>,
    pub(crate) expanded: bool,
}

#[derive(Debug)]
struct TimedWitness<K, S> {
    steps: Vec<S>,
    keys: Vec<(K, Option<u64>)>,
    objective_bound: Rational,
    attained: bool,
}

/// The search's internal state, shared with the certificate writer.
pub(crate) struct Search<
    's,
    'a,
    'e,
    R,
    O: PlanOperations<R>,
    C: PlanCertificateChecker<O::Stop, O::Retained>,
> {
    pub(crate) system: &'s ModelSystem<'a>,
    /// The route's execution context, created at the route root.
    pub(crate) ctx: &'s mut EvalContext<'e>,
    pub(crate) rules: &'s mut R,
    pub(crate) ops: &'s O,
    pub(crate) checker: &'s mut C,
    pub(crate) request: PlanSearchRequest<'s>,
    pub(crate) kind: ObjectiveKind,
    pub(crate) dominance: bool,
    pub(crate) nodes: Vec<Node<O::StepKey, O::Step>>,
    pub(crate) index: BTreeMap<ModelNodeKey, Vec<usize>>,
    pub(crate) explored: PlanExplored,
    pub(crate) budget: Budget,
    pub(crate) position: PlanPosition,
    pub(crate) negative_step: Option<usize>,
    /// The first state pruned for an undetermined invariant: its canonical
    /// key and the invariant's name.
    pub(crate) undecided: Option<(Vec<u8>, String)>,
    /// The first state whose expansion evaluated a contract conjunction with
    /// no value: its canonical key and the clause's name (ADR-018 UE-6).
    pub(crate) undefined: Option<(Vec<u8>, String)>,
    weighted_timing: Option<weighted_timed::Timing>,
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
    ctx: &mut EvalContext<'_>,
) -> Result<Admission, ExpansionStop> {
    let mut undetermined = None;
    for finding in system.invariant_findings_at(state, ctx)? {
        ctx.bounds().poll().map_err(ExpansionStop::from)?;
        match finding {
            ModelFinding::InvariantUndetermined {
                clause, evaluation, ..
            } => {
                if let fsl_eval::simulation::model::ClauseOutcome::KernelStopped(stop) =
                    evaluation.as_ref()
                {
                    return Err(ExpansionStop::from(stop.clone()));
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
struct Candidate<K, S> {
    key: (K, Option<u64>),
    step: S,
    post: Option<ModelSimState>,
}

fn compare_key_prefix<R, O: PlanOperations<R>>(
    ops: &O,
    rules: &mut R,
    ctx: &mut EvalContext<'_>,
    left: &[(O::StepKey, Option<u64>)],
    right: &[(O::StepKey, Option<u64>)],
) -> Result<std::cmp::Ordering, O::Stop> {
    for ((left_key, left_ordinal), (right_key, right_ordinal)) in left.iter().zip(right.iter()) {
        ctx.bounds()
            .poll()
            .map_err(|stop| O::Stop::from(PolicyStateError::Stopped(stop)))?;
        let order = ops
            .compare_step_keys(rules, ctx, left_key, right_key)?
            .then_with(|| left_ordinal.cmp(right_ordinal));
        if !order.is_eq() {
            return Ok(order);
        }
    }
    Ok(left.len().cmp(&right.len()))
}

fn copy_key_prefix<R, O: PlanOperations<R>>(
    ops: &O,
    rules: &R,
    ctx: &EvalContext<'_>,
    keys: &[(O::StepKey, Option<u64>)],
) -> Result<Vec<(O::StepKey, Option<u64>)>, O::Stop> {
    let mut copied = Vec::new();
    fsl_eval::automaton::grow_policy_storage(&mut copied, keys.len(), ctx)?;
    for (key, ordinal) in keys {
        ctx.bounds()
            .poll()
            .map_err(|stop| O::Stop::from(PolicyStateError::Stopped(stop)))?;
        copied.push((ops.copy_step_key(rules, ctx, key)?, *ordinal));
    }
    Ok(copied)
}

/// One native candidate event, kept past the walk that read it because the
/// walk holds the route's context.
enum Walked {
    Completed {
        transition: filament_semantic_value::model_transition::ModelTransition,
        receiver: filament_exact::ObjectReference,
        arguments: Vec<filament_exact::Value>,
        post: Box<ModelSimState>,
        outcome: Option<u64>,
    },
    Undetermined {
        clause: String,
        outcome: SharedClauseOutcome,
    },
}

/// What stopped a native walk.
enum WalkEnd {
    Charge(ChargeFailure),
    Walk(fsl_eval::simulation::model::NativeCandidateError),
    Copy(PolicyStateError),
    Malformed,
}

/// The events of one native walk and what ended it, when it ended early.
struct Walk {
    events: Vec<Walked>,
    ended: Option<WalkEnd>,
}

type PlanSearchResult<S, E, T> = Result<PlanResult<S, E, T>, PlanSearchError<E>>;
type NativeReplayResult<S, E> = Result<(ReportedPlan<S>, Rational), PlanSearchError<E>>;
type CandidateEvaluation<K, S, E, T> = Result<Vec<Candidate<K, S>>, Stop<E, T>>;
type StepEvaluation<V, E, T> = Result<V, Stop<E, T>>;

/// A charge or an evaluation stopped the search.
enum Stop<E: std::fmt::Debug, T> {
    Cause(PlanStopCause<E, T>),
    /// A negative per-step cost reclassifies the objective (FSpec FR-802).
    Negative(usize),
    Error(PlanSearchError<E>),
}

fn certificate_outcome(
    outcome: fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateOutcome,
) -> CertificateOutcome {
    match outcome {
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateOutcome::Accepted => CertificateOutcome::Accepted,
        fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateOutcome::Rejected { rule, entry } => {
            CertificateOutcome::Rejected {
                rule: match rule {
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::Closure => CertificateRule::Closure,
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::Descent => CertificateRule::Descent,
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::Goal => CertificateRule::Goal,
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::Initial => CertificateRule::Initial,
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::Improvement => CertificateRule::Improvement,
                    fsl_replay_base::certificate::plan::checker::vocabulary::PlanCertificateRule::GoalFree => CertificateRule::GoalFree,
                },
                entry,
            }
        }
    }
}

impl<E: std::fmt::Debug, T> From<PlanSearchError<E>> for Stop<E, T> {
    fn from(error: PlanSearchError<E>) -> Self {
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
pub fn search<R, O: PlanOperations<R>, C: PlanCertificateChecker<O::Stop, O::Retained>>(
    system: &ModelSystem<'_>,
    ctx: &mut EvalContext<'_>,
    rules: &mut R,
    ops: &O,
    checker: &mut C,
    request: PlanSearchRequest<'_>,
) -> PlanSearchResult<O::Step, O::Stop, O::Retained> {
    let initial = match system.try_initial(ctx) {
        Ok(initial) => initial,
        Err(stop) => {
            return match expansion_stop::<O::Stop, O::Retained>(stop, ctx) {
                Stop::Cause(cause) => Ok(incomplete(cause)),
                Stop::Error(error) => Err(error),
                Stop::Negative(_) => unreachable!("an expansion stop is never a step cost"),
            };
        }
    };
    if initial.len() != 1 {
        return Err(PlanSearchError::InitialStates(initial.len()));
    }
    match ops.has_empty_policy_instance(rules, ctx) {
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
                    fsl_replay_base::proof_result::InconclusiveCause::NoInstance,
                ))),
                stopped_at: None,
                negative_step: None,
            });
        }
        Ok(false) => {}
        Err(stop) => return Ok(incomplete(ops.stop_cause(stop, ctx))),
    }
    let kind = ops.objective_kind(rules);
    let mut dominance = kind == ObjectiveKind::StepSum && ops.merges_prefixes(rules);
    let mut negative_step = None;
    loop {
        let mut search = Search {
            system,
            ctx: &mut *ctx,
            rules: &mut *rules,
            ops,
            checker: &mut *checker,
            request,
            budget: Budget::from_settings(&request.limits, request.cancel),
            position: PlanPosition::default(),
            kind,
            dominance,
            nodes: Vec::new(),
            index: BTreeMap::new(),
            explored: PlanExplored::default(),
            negative_step,
            undecided: None,
            undefined: None,
            weighted_timing: None,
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

/// Why a stage charge was refused, before the context settles it into a stop.
enum ChargeFailure {
    Limit(PlanLimit, u64),
    Cancelled(CancelCause),
    Kernel(KernelStop),
}

impl ChargeFailure {
    fn into_stop<E: std::fmt::Debug, T>(self, ctx: &EvalContext<'_>) -> Stop<E, T> {
        match self {
            Self::Limit(limit, bound) => Stop::Cause(limit_reached(limit, bound)),
            Self::Cancelled(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
            Self::Kernel(stop) => kernel_stop(ctx, stop),
        }
    }
}

/// The search's discrete stage counts, borrowed apart from the context so a
/// native walk can charge candidates while it holds the context.
struct Charger<'c> {
    budget: &'c Budget,
    explored: &'c mut PlanExplored,
    position: &'c mut PlanPosition,
    limits: PlanSearchLimits,
}

impl Charger<'_> {
    /// FSpec FR-801 "Charge order" step 5: grant one `limit` unit or deny.
    fn charge(&mut self, limit: PlanLimit) -> Result<(), ChargeFailure> {
        let count = match limit {
            PlanLimit::MaxStates => &mut self.explored.states,
            PlanLimit::MaxCertificateEntries | PlanLimit::MaxStateKeyBytes => {
                return Ok(());
            }
        };
        if let Err(stop) = self.budget.charge(setting_for(limit), 1) {
            return Err(match stop {
                BudgetStop::Cancelled(cause) => ChargeFailure::Cancelled(cause),
                BudgetStop::Kernel(stop) => ChargeFailure::Kernel(stop),
                BudgetStop::Limit(_) | BudgetStop::NotHeld(_) => {
                    ChargeFailure::Limit(limit, self.limits.get(limit))
                }
            });
        }
        *count += 1;
        Ok(())
    }

    fn poll(&mut self, bounds: &filament_exact::Bounds) -> Result<(), ChargeFailure> {
        bounds.poll().map_err(ChargeFailure::Kernel)?;
        self.position.candidate += 1;
        Ok(())
    }
}

/// A search that stopped before any node was explored.
fn incomplete<S, E: std::fmt::Debug, T>(cause: PlanStopCause<E, T>) -> PlanResult<S, E, T> {
    PlanResult {
        status: PlanStatus::Incomplete,
        plan: None,
        objective: None,
        bound: None,
        certificate: None,
        certified: false,
        explored: PlanExplored::default(),
        cause: Some(cause),
        stopped_at: None,
        negative_step: None,
    }
}

impl<R, O: PlanOperations<R>, C: PlanCertificateChecker<O::Stop, O::Retained>>
    Search<'_, '_, '_, R, O, C>
{
    /// The stop of a policy or copy refusal, as the caller's own stop.
    fn policy_stop(&self, error: PolicyStateError) -> Stop<O::Stop, O::Retained> {
        Stop::Cause(self.ops.stop_cause(O::Stop::from(error), self.ctx))
    }

    /// The rational zero under the route's bounds.
    fn zero(&self) -> Result<Rational, Stop<O::Stop, O::Retained>> {
        zero(self.ctx).map_err(|stop| kernel_stop(self.ctx, stop))
    }

    /// The rational one under the route's bounds.
    fn unit(&self) -> Result<Rational, Stop<O::Stop, O::Retained>> {
        route::one(&route::RouteParts::of(self.ctx)).map_err(|stop| kernel_stop(self.ctx, stop))
    }

    /// FSpec FR-801 "Charge order" step 5: grant one `limit` unit or deny.
    fn charge(&mut self, limit: PlanLimit) -> Result<(), Stop<O::Stop, O::Retained>> {
        let mut charger = Charger {
            budget: &self.budget,
            explored: &mut self.explored,
            position: &mut self.position,
            limits: self.request.limits,
        };
        charger
            .charge(limit)
            .map_err(|failure| failure.into_stop(self.ctx))
    }

    fn poll(&mut self) -> Result<(), Stop<O::Stop, O::Retained>> {
        self.ctx
            .bounds()
            .poll()
            .map_err(|stop| kernel_stop(self.ctx, stop))
    }

    fn poll_cause(&self) -> Result<(), PlanStopCause<O::Stop, O::Retained>> {
        self.ctx.bounds().poll().map_err(|stop| {
            kernel_stop_cause(self.ctx, stop)
                .unwrap_or_else(|error| PlanStopCause::NativeFailure(Box::new(error)))
        })
    }

    #[implements("FR-259-AC-7")]
    fn state_key(&self, state: &ModelSimState) -> Result<Vec<u8>, Stop<O::Stop, O::Retained>> {
        let (key, _) = self
            .system
            .state_key(state, self.system.identity_limits(), self.ctx)
            .map_err(|original| match original {
                StateKeyError::Encoding(original) => {
                    Stop::Error(PlanSearchError::Encoding(original))
                }
                StateKeyError::Stopped(stop) => kernel_stop(self.ctx, stop),
            })?;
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
    #[implements("FR-259-AC-7")]
    fn distribution_key(
        &self,
        scenarios: &[PlanScenario],
    ) -> Result<Vec<u8>, Stop<O::Stop, O::Retained>> {
        let bound = self.request.limits.get(PlanLimit::MaxStateKeyBytes);
        distribution::key(self.system, scenarios, Some(bound), self.ctx).map_err(
            |error| match error {
                distribution::DistributionKeyError::Encoding(original) => {
                    Stop::Error(PlanSearchError::Encoding(original))
                }
                distribution::DistributionKeyError::Capacity { requested } => Stop::Error(
                    PlanSearchError::Kernel(Box::new(route::capacity(requested))),
                ),
                distribution::DistributionKeyError::Limit => {
                    Stop::Cause(limit_reached(PlanLimit::MaxStateKeyBytes, bound))
                }
                distribution::DistributionKeyError::Stopped(stop) => kernel_stop(self.ctx, stop),
            },
        )
    }

    /// Keep the established single-state identity for ordinary plans; only
    /// probabilistic nodes include support weights and outcome monitors.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn node_state_key(
        &self,
        state: &ModelSimState,
        scenarios: &[PlanScenario],
    ) -> Result<Vec<u8>, Stop<O::Stop, O::Retained>> {
        if self.ops.probabilistic(self.rules) {
            self.distribution_key(scenarios)
        } else {
            self.state_key(state)
        }
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-10")]
    fn explore(&mut self) -> Result<(), Stop<O::Stop, O::Retained>> {
        let Some(start) = self
            .system
            .try_initial(self.ctx)
            .map_err(|stop| expansion_stop(stop, self.ctx))?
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
        let mut monitors = self
            .ops
            .policy_states(self.rules, self.ctx)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        for policy in 0..self.ops.policy_count(self.rules) {
            self.poll()?;
            if self.ops.is_dense_policy(self.rules, policy) {
                let states = std::slice::from_ref(&start);
                let Some(regions) = self.native_word_regions(states, &[], &[])? else {
                    return Ok(());
                };
                if !self.dense_prefix_viable(&regions, &[vec![&start]], Some(policy))? {
                    return Ok(());
                }
            }
            match self
                .ops
                .policy_start(self.rules, self.ctx, policy, &start)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
            {
                MonitorStep::Continue(state) => monitors.push(state),
                // The initial state breaks a safety policy: no plan is
                // admissible and the space is empty.
                MonitorStep::Reject => return Ok(()),
            }
        }
        let outcome_monitors =
            StepPolicy::copy_states(&monitors, self.ctx).map_err(|stop| self.policy_stop(stop))?;
        let initial_scenario = PlanScenario {
            outcomes: vec![PlanOutcome {
                state: start.clone(),
                probability: self.unit()?,
                monitors: outcome_monitors,
            }],
        };
        let key = NodeKey {
            state: self.node_state_key(&start, std::slice::from_ref(&initial_scenario))?,
            monitors,
            depth: 0,
            accumulated: if !self.dominance && self.kind == ObjectiveKind::StepSum {
                Some(self.zero()?)
            } else {
                None
            },
            prefix: (!self.ops.merges_prefixes(self.rules)).then_some(0),
        };
        let model_key = key
            .model_key(self.ctx)
            .map_err(|stop| kernel_stop(self.ctx, stop))?;
        self.ops
            .push_policy_index(
                self.rules,
                self.ctx,
                self.index.entry(model_key).or_default(),
                0,
            )
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let (weighted, weighted_evidence) = self.begin_weighted_timing(&start)?;
        let accumulated = StepTotal::from_rational(self.zero()?);
        self.nodes.push(Node {
            key,
            state: start.clone(),
            scenarios: vec![initial_scenario],
            depth: 0,
            accumulated,
            parent: None,
            prefix: Vec::new(),
            goal: None,
            timed_witness: None,
            timed_cells: Vec::new(),
            dense_regions: None,
            weighted,
            weighted_evidence,
            successors: Vec::new(),
            expanded: false,
        });
        self.evaluate_goal(0)?;
        let mut layer = vec![0];
        for _ in 0..self.request.lengths.max() {
            self.poll()?;
            self.order_layer(&mut layer).map_err(Stop::Cause)?;
            let mut next = Vec::new();
            for &node in &layer {
                self.poll()?;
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
    pub(crate) fn order_layer(
        &mut self,
        layer: &mut [usize],
    ) -> Result<(), PlanStopCause<O::Stop, O::Retained>> {
        let direction = self.ops.direction(self.rules);
        let sum = self.kind == ObjectiveKind::StepSum;
        let route = route::RouteParts::of(self.ctx);
        for index in 1..layer.len() {
            self.poll_cause()?;
            let mut cursor = index;
            while cursor > 0 {
                self.poll_cause()?;
                let left_index = layer[cursor];
                let right_index = layer[cursor - 1];
                let by_value = if sum {
                    let (first, second) = match direction {
                        Direction::Minimize => (
                            &self.nodes[left_index].accumulated.value,
                            &self.nodes[right_index].accumulated.value,
                        ),
                        Direction::Maximize => (
                            &self.nodes[right_index].accumulated.value,
                            &self.nodes[left_index].accumulated.value,
                        ),
                    };
                    route::compare(first, second, &route).map_err(|stop| {
                        kernel_stop_cause(self.ctx, stop)
                            .unwrap_or_else(|error| PlanStopCause::NativeFailure(Box::new(error)))
                    })?
                } else {
                    std::cmp::Ordering::Equal
                };
                let order = if by_value.is_eq() {
                    compare_key_prefix(
                        self.ops,
                        self.rules,
                        self.ctx,
                        &self.nodes[left_index].prefix,
                        &self.nodes[right_index].prefix,
                    )
                    .map_err(|stop| self.ops.stop_cause(stop, self.ctx))?
                } else {
                    by_value
                };
                if !order.is_lt() {
                    break;
                }
                layer.swap(cursor, cursor - 1);
                cursor -= 1;
            }
        }
        Ok(())
    }

    /// Whether `state` is admissible (FSpec FR-650): every state clause and
    /// invariant of the model holds. A violated invariant makes it
    /// inadmissible. An invariant that cannot be decided is not a
    /// violation: the state is not expanded, the first such prune is
    /// recorded, and the run can then only settle `incomplete`.
    fn admissible(&mut self, state: &ModelSimState) -> Result<bool, Stop<O::Stop, O::Retained>> {
        match admission(self.system, state, self.ctx).map_err(|stop| {
            match self.request.cancel.cause() {
                Some(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
                None => expansion_stop(stop, self.ctx),
            }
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
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        if self.undefined.is_none() {
            for finding in findings {
                self.poll()?;
                if let Some(contract) = ModelFinding::undefined_contract(finding) {
                    let key = self.state_key(state)?;
                    self.undefined = Some((key, contract.clause));
                    break;
                }
            }
        }
        Ok(())
    }

    /// Every candidate invocation of `state`, enabled or not, in FSpec
    /// FR-804's step order.
    fn candidates(
        &mut self,
        state: &ModelSimState,
    ) -> CandidateEvaluation<O::StepKey, O::Step, O::Stop, O::Retained> {
        let expansion = self
            .system
            .successors(state, self.ctx)
            .map_err(|stop| expansion_stop(stop, self.ctx))?;
        self.note_undefined_contract(state, &expansion.findings)?;
        let identities = self
            .system
            .transition_identities(state, self.ctx)
            .map_err(|stop| expansion_stop(stop, self.ctx))?;
        let mut candidates = Vec::new();
        for (step, post) in expansion.successors {
            self.poll()?;
            let step = self
                .ops
                .wrap_transition(step, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let key = self
                .ops
                .step_key(self.rules, self.ctx, &step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            candidates.push(Candidate {
                key: (key, None),
                step,
                post: Some(post),
            });
        }
        let mut enabled: Vec<(usize, Vec<O::Step>)> = Vec::new();
        for (candidate_index, candidate) in candidates.iter().enumerate() {
            self.poll()?;
            let mut matching = None;
            for (index, (enabled_index, _)) in enabled.iter().enumerate() {
                self.poll()?;
                if self
                    .ops
                    .compare_step_keys(
                        self.rules,
                        self.ctx,
                        &candidate.key.0,
                        &candidates[*enabled_index].key.0,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                    .is_eq()
                {
                    matching = Some(index);
                    break;
                }
            }
            let copy = self
                .ops
                .copy_step(self.ctx, &candidate.step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            if let Some(index) = matching {
                enabled[index].1.push(copy);
            } else {
                enabled.push((candidate_index, vec![copy]));
            }
        }
        for step in identities {
            self.poll()?;
            let step = self
                .ops
                .wrap_transition(step, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let key = self
                .ops
                .step_key(self.rules, self.ctx, &step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let mut already_enabled = false;
            for (enabled_index, steps) in &enabled {
                self.poll()?;
                let same_key = self
                    .ops
                    .compare_step_keys(
                        self.rules,
                        self.ctx,
                        &key,
                        &candidates[*enabled_index].key.0,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                    .is_eq();
                let mut same_step = false;
                if same_key {
                    for kept in steps {
                        self.poll()?;
                        if self.ops.same_step(kept, &step) {
                            same_step = true;
                            break;
                        }
                    }
                }
                if same_key && same_step {
                    already_enabled = true;
                    break;
                }
            }
            if !already_enabled {
                candidates.push(Candidate {
                    key: (key, None),
                    step,
                    post: None,
                });
            }
        }
        for index in 1..candidates.len() {
            self.poll()?;
            let mut cursor = index;
            while cursor > 0 {
                self.poll()?;
                let order = self
                    .ops
                    .compare_step_keys(
                        self.rules,
                        self.ctx,
                        &candidates[cursor].key.0,
                        &candidates[cursor - 1].key.0,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                    .then_with(|| candidates[cursor].key.1.cmp(&candidates[cursor - 1].key.1));
                if !order.is_lt() {
                    break;
                }
                candidates.swap(cursor, cursor - 1);
                cursor -= 1;
            }
        }
        Ok(candidates)
    }

    #[implements("FSpec-FR-808-AC-1", "FSpec-FR-808-AC-2", "FSpec-FR-808-AC-3")]
    #[implements("FR-262-AC-14")]
    #[implements("FR-090-AC-27")]
    fn expand(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        self.position = PlanPosition {
            state: parent,
            step: self.nodes[parent].depth,
            candidate: 0,
        };
        if self.ops.probabilistic(self.rules) {
            return self.expand_probabilistic(parent, next);
        }
        if let Some(operations) = self.ops.native_operations(self.rules) {
            let state = self.nodes[parent].state.clone();
            let timed_guards = self.ops.native_timed_guards(self.rules);
            let walk = self.walk_candidates(&state, &operations, timed_guards.as_deref());
            for walked in walk.events {
                self.poll()?;
                match walked {
                    Walked::Completed {
                        transition,
                        receiver,
                        arguments,
                        post,
                        outcome,
                    } => {
                        let step = self
                            .ops
                            .retain_native_step(
                                transition,
                                outcome,
                                &receiver,
                                &arguments,
                                self.system,
                                self.ctx,
                            )
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                        let (states, steps) = self
                            .prefix_of(parent)
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                        let prefix = PlanPrefix {
                            states: &states,
                            steps: &steps,
                            scenarios: &[],
                            probability: None,
                        };
                        let prepared = self
                            .ops
                            .prepare_step(self.rules, self.ctx, prefix, &step, &post)
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                        let Some(step) = prepared else {
                            continue;
                        };
                        let key = self
                            .ops
                            .step_key(self.rules, self.ctx, &step)
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                        self.admit_candidate(parent, next, (key, outcome), step, Some(*post))?;
                    }
                    Walked::Undetermined { clause, outcome } => {
                        self.settle_undetermined(&state, clause, outcome, false)?;
                    }
                }
            }
            if let Some(end) = walk.ended {
                return Err(self.end_stop(end));
            }
            self.nodes[parent].expanded = true;
            return Ok(());
        }
        let state = self.nodes[parent].state.clone();
        let candidates = self.candidates(&state)?;
        self.nodes[parent].expanded = true;
        for Candidate { key, step, post } in candidates {
            self.poll()?;
            self.admit_candidate(parent, next, key, step, post)?;
        }
        Ok(())
    }

    /// Expand one open-loop action across the complete support of every
    /// adversarial scenario at this node.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    fn expand_probabilistic(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        if self.weighted_timing.is_some() {
            return self.expand_weighted_timed(parent, next);
        }
        let parent_scenarios =
            copy::scenarios(&self.nodes[parent].scenarios, self.system, self.ctx)
                .map_err(|stop| self.policy_stop(stop))?;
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
            self.poll()?;
            for outcome in &scenario.outcomes {
                self.poll()?;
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
            self.poll()?;
            let mut present_everywhere = true;
            for actions in &action_sets {
                self.poll()?;
                let mut present = false;
                for candidate in actions {
                    self.poll()?;
                    if candidate.identity == action.identity {
                        present = true;
                        break;
                    }
                }
                if !present {
                    present_everywhere = false;
                    break;
                }
            }
            if present_everywhere {
                action_candidates.push(action);
            }
        }

        self.nodes[parent].expanded = true;
        for action in action_candidates {
            self.poll()?;
            let mut scenarios = Vec::new();
            let mut enabled = true;
            for parent_scenario in &parent_scenarios {
                self.poll()?;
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
            let step = self
                .ops
                .retain_action_step(action, draw, self.system, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let (states, steps) = self
                .prefix_of(parent)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let prefix = PlanPrefix {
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
                .ops
                .prepare_step(self.rules, self.ctx, prefix, &step, representative)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
            else {
                continue;
            };
            let key = self
                .ops
                .step_key(self.rules, self.ctx, &step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            self.admit_scenarios(parent, next, (key, None), step, scenarios, (None, None))?;
        }
        Ok(())
    }

    /// Walk the native candidates of `state`, charging each invocation and
    /// keeping what the walk reports until it releases the context. A stop
    /// ends the walk; the events read before it are still returned.
    fn walk_candidates(
        &mut self,
        state: &ModelSimState,
        operations: &[(filament_exact::EffectiveId, String)],
        guards: Option<&[(filament_exact::EffectiveId, String, String)]>,
    ) -> Walk {
        use fsl_eval::simulation::model::{
            ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
        };
        let system = self.system;
        let route = route::RouteParts::of(self.ctx);
        let mut charger = Charger {
            budget: &self.budget,
            explored: &mut self.explored,
            position: &mut self.position,
            limits: self.request.limits,
        };
        let mut events = Vec::new();
        let mut ended = None;
        let mut visit = |event: Event<'_>| match event {
            Event::Begin(_) => match charger.poll(route.bounds()) {
                Ok(()) => Control::Continue,
                Err(failure) => {
                    ended = Some(WalkEnd::Charge(failure));
                    Control::Stop
                }
            },
            Event::Completed {
                transition,
                receiver,
                arguments,
                state,
                outcome,
            } => {
                if let Err(stop) = route::growth(&mut events, 1, &route) {
                    ended = Some(WalkEnd::Charge(ChargeFailure::Kernel(stop)));
                    return Control::Stop;
                }
                let arguments = match copy::values(arguments, &route) {
                    Ok(arguments) => arguments,
                    Err(stop) => {
                        ended = Some(WalkEnd::Charge(ChargeFailure::Kernel(stop)));
                        return Control::Stop;
                    }
                };
                match system.clone_state_within(
                    state,
                    system.identity_limits(),
                    route.bounds(),
                    route.storage(),
                ) {
                    Ok(post) => {
                        events.push(Walked::Completed {
                            transition: transition.clone(),
                            receiver: receiver.clone(),
                            arguments,
                            post: Box::new(post),
                            outcome,
                        });
                        Control::Continue
                    }
                    Err(error) => {
                        ended = Some(WalkEnd::Copy(PolicyStateError::NativeKey(error)));
                        Control::Stop
                    }
                }
            }
            Event::Disabled(_) => Control::Continue,
            Event::Undetermined {
                clause, outcome, ..
            } => {
                if let Err(stop) = route::growth(&mut events, 1, &route) {
                    ended = Some(WalkEnd::Charge(ChargeFailure::Kernel(stop)));
                    return Control::Stop;
                }
                let undefined = matches!(
                    &*outcome,
                    ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_)
                );
                events.push(Walked::Undetermined {
                    clause: clause.to_owned(),
                    outcome,
                });
                if undefined {
                    Control::Continue
                } else {
                    Control::Stop
                }
            }
        };
        let visited = match guards {
            Some(guards) => {
                system.visit_timed_plan_candidates(state, operations, guards, &mut visit, self.ctx)
            }
            None => system.visit_plan_candidates(state, operations, &mut visit, self.ctx),
        };
        if ended.is_none() {
            if let Err(original) = visited {
                ended = Some(WalkEnd::Walk(original));
            }
        }
        Walk { events, ended }
    }

    /// Settle one undetermined contract clause the walk reported: a clause
    /// with no value is no disabled invocation (ADR-018 UE-6) and is noted;
    /// every other undetermined outcome ends the search. `retained` keeps a
    /// refused or non-Boolean outcome as the evaluation the search retains.
    fn settle_undetermined(
        &mut self,
        state: &ModelSimState,
        clause: String,
        outcome: SharedClauseOutcome,
        retained: bool,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        use fsl_eval::simulation::model::ClauseOutcome;
        match &*outcome {
            ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
                if self.undefined.is_none() {
                    let key = self.state_key(state)?;
                    self.undefined = Some((key, clause));
                }
                Ok(())
            }
            ClauseOutcome::KernelStopped(stop) => Err(kernel_stop(self.ctx, stop.clone())),
            ClauseOutcome::FamilyIncomplete(_) => Err(Stop::Cause(
                self.ops
                    .retain_semantic_incomplete(outcome)
                    .map(PlanStopCause::RetainedFamilySemanticIncomplete)
                    .expect("family-incomplete outcome maps to a semantic stop"),
            )),
            ClauseOutcome::Allocation { .. } => Err(Stop::Error(
                PlanSearchError::RetainedNativeEvaluation(outcome),
            )),
            ClauseOutcome::KernelRefused(_)
            | ClauseOutcome::FamilyRefused(_)
            | ClauseOutcome::NotBoolean
            | ClauseOutcome::Stopped(_) => Err(Stop::Error(if retained {
                PlanSearchError::RetainedNativeEvaluation(outcome)
            } else {
                PlanSearchError::ReplayRejected(
                    "a native operation did not produce a defined runtime outcome",
                )
            })),
        }
    }

    /// The search stop a walk ended with.
    fn end_stop(&self, end: WalkEnd) -> Stop<O::Stop, O::Retained> {
        match end {
            WalkEnd::Charge(failure) => failure.into_stop(self.ctx),
            WalkEnd::Walk(original) => self.candidate_stop(original),
            WalkEnd::Copy(original) => self.policy_stop(original),
            WalkEnd::Malformed => Stop::Error(PlanSearchError::ReplayRejected(
                "a native random value is absent from its checked support",
            )),
        }
    }

    #[implements("FR-262-AC-14")]
    #[implements("FR-090-AC-27")]
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    #[implements("FR-1012-AC-19")]
    fn actions_at(
        &mut self,
        state: &ModelSimState,
    ) -> StepEvaluation<Option<Vec<Action>>, O::Stop, O::Retained> {
        use fsl_eval::simulation::model::{
            ClauseOutcome, NativeCandidateControl as Control, NativeCandidateEvent as Event,
        };
        let Some(operations) = self.ops.native_operations(self.rules) else {
            return Err(Stop::Error(PlanSearchError::ReplayRejected(
                "probabilistic search requires native operation identities",
            )));
        };
        let guards = self
            .weighted_timing
            .as_ref()
            .and_then(|_| self.ops.native_timed_guards(self.rules));
        let system = self.system;
        let route = route::RouteParts::of(self.ctx);
        let mut charger = Charger {
            budget: &self.budget,
            explored: &mut self.explored,
            position: &mut self.position,
            limits: self.request.limits,
        };
        let mut actions: Vec<Action> = Vec::new();
        let mut undetermined = Vec::new();
        let mut ended = None;
        let mut visit = |event: Event<'_>| match event {
            Event::Begin(_) => match charger.poll(route.bounds()) {
                Ok(()) => Control::Continue,
                Err(failure) => {
                    ended = Some(WalkEnd::Charge(failure));
                    Control::Stop
                }
            },
            Event::Completed {
                transition,
                receiver,
                arguments,
                state,
                ..
            } => match distribution::derive_action(
                system, transition, receiver, arguments, state, &route,
            ) {
                Ok(action) => {
                    distribution::group_action(&mut actions, action);
                    Control::Continue
                }
                Err(distribution::ActionDerivationError::Malformed) => {
                    ended = Some(WalkEnd::Malformed);
                    Control::Stop
                }
                Err(distribution::ActionDerivationError::Stopped(stop)) => {
                    ended = Some(WalkEnd::Copy(stop));
                    Control::Stop
                }
            },
            Event::Disabled(_) => Control::Continue,
            Event::Undetermined {
                clause, outcome, ..
            } => {
                if let Err(stop) = route::growth(&mut undetermined, 1, &route) {
                    ended = Some(WalkEnd::Charge(ChargeFailure::Kernel(stop)));
                    return Control::Stop;
                }
                let undefined = matches!(
                    &*outcome,
                    ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_)
                );
                undetermined.push((clause.to_owned(), outcome));
                if undefined {
                    Control::Continue
                } else {
                    Control::Stop
                }
            }
        };
        let visited = match guards {
            Some(guards) => system.visit_timed_plan_candidates(
                state,
                &operations,
                &guards,
                &mut visit,
                self.ctx,
            ),
            None => system.visit_plan_candidates(state, &operations, &mut visit, self.ctx),
        };
        for (clause, outcome) in undetermined {
            self.poll()?;
            self.settle_undetermined(state, clause, outcome, true)?;
        }
        if let Some(end) = ended {
            return Err(self.end_stop(end));
        }
        visited.map_err(|original| self.candidate_stop(original))?;
        fsl_eval::automaton::retain_complete_plan_actions(self.ctx, actions)
            .map(Some)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop.into(), self.ctx)))
    }

    #[implements("FR-1012-AC-19")]
    fn candidate_stop(
        &self,
        original: fsl_eval::simulation::model::NativeCandidateError,
    ) -> Stop<O::Stop, O::Retained> {
        use fsl_eval::simulation::model::NativeCandidateError;
        match original {
            NativeCandidateError::Preparation(original) => {
                Stop::Error(PlanSearchError::PackageInput(Box::new(original)))
            }
            NativeCandidateError::Identity(original) => {
                Stop::Cause(self.ops.stop_cause(original.into(), self.ctx))
            }
            NativeCandidateError::ContractStopped(stop) => kernel_stop(self.ctx, stop),
            NativeCandidateError::Cancelled(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
            NativeCandidateError::Expansion(stop) => match self.request.cancel.cause() {
                Some(cause) => Stop::Cause(PlanStopCause::Cancelled(cause)),
                None => expansion_stop(stop, self.ctx),
            },
        }
    }

    /// Apply an action to one prior scenario. A draw's probability is shared
    /// by each of its adversarial successors; those alternatives become
    /// separate scenarios instead of splitting or summing their mass.
    fn scenario_variants(
        &mut self,
        scenario: &PlanScenario,
        identity: &ScheduledIdentity,
    ) -> StepEvaluation<Option<Vec<PlanScenario>>, O::Stop, O::Retained> {
        let mut partials = vec![PlanScenario {
            outcomes: Vec::new(),
        }];
        for prior in &scenario.outcomes {
            self.poll()?;
            let Some(actions) = self.actions_at(&prior.state)? else {
                return Ok(None);
            };
            let mut matched = None;
            for action in actions {
                self.poll()?;
                if action.identity == *identity {
                    matched = Some(action);
                    break;
                }
            }
            let Some(action) = matched else {
                return Ok(None);
            };
            let mut per_prior = vec![PlanScenario {
                outcomes: Vec::new(),
            }];
            for draw in action.draws {
                self.poll()?;
                if draw.successors.is_empty() {
                    return Ok(None);
                }
                let weight = route::rational(
                    RationalArithmetic::Multiply(&prior.probability, &draw.probability),
                    &route::RouteParts::of(self.ctx),
                )
                .map_err(|stop| kernel_stop(self.ctx, stop))?;
                let mut extended = Vec::new();
                for partial in &per_prior {
                    for (_, successor) in &draw.successors {
                        self.poll()?;
                        let mut support = copy::scenario(partial, self.system, self.ctx)
                            .map_err(|stop| self.policy_stop(stop))?;
                        support.outcomes.push(PlanOutcome {
                            state: self
                                .system
                                .clone_state_with_budget(
                                    successor,
                                    self.system.identity_limits(),
                                    self.ctx,
                                )
                                .map_err(|stop| {
                                    self.policy_stop(PolicyStateError::NativeKey(stop))
                                })?,
                            probability: copy::rational(&weight, self.ctx)
                                .map_err(|stop| self.policy_stop(stop))?,
                            monitors: StepPolicy::copy_states(&prior.monitors, self.ctx)
                                .map_err(|stop| self.policy_stop(stop))?,
                        });
                        extended.push(support);
                    }
                }
                per_prior = extended;
            }
            let mut combined = Vec::new();
            for partial in &partials {
                self.poll()?;
                for support in &per_prior {
                    self.poll()?;
                    let mut scenario = copy::scenario(partial, self.system, self.ctx)
                        .map_err(|stop| self.policy_stop(stop))?;
                    for outcome in &support.outcomes {
                        self.poll()?;
                        scenario.outcomes.push(
                            copy::outcome(outcome, self.system, self.ctx)
                                .map_err(|stop| self.policy_stop(stop))?,
                        );
                    }
                    combined.push(scenario);
                }
            }
            partials = combined;
        }
        for scenario in &mut partials {
            self.poll()?;
            self.canonicalize_scenario(scenario)?;
        }
        Ok(Some(partials))
    }

    fn canonicalize_scenario(
        &mut self,
        scenario: &mut PlanScenario,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        let mut keyed = Vec::new();
        for outcome in scenario.outcomes.drain(..) {
            self.poll()?;
            keyed.push((self.state_key(&outcome.state)?, outcome));
        }
        for index in 1..keyed.len() {
            self.poll()?;
            let mut cursor = index;
            while cursor > 0 {
                self.poll()?;
                let order = keyed[cursor]
                    .0
                    .cmp(&keyed[cursor - 1].0)
                    .then_with(|| keyed[cursor].1.monitors.cmp(&keyed[cursor - 1].1.monitors));
                if !order.is_lt() {
                    break;
                }
                keyed.swap(cursor, cursor - 1);
                cursor -= 1;
            }
        }
        for (state_key, outcome) in keyed {
            self.poll()?;
            if let Some(previous) = scenario.outcomes.last_mut() {
                if self.state_key(&previous.state)? == state_key
                    && previous.monitors == outcome.monitors
                {
                    let route = route::RouteParts::of(self.ctx);
                    previous.probability = route::rational(
                        RationalArithmetic::Add(&previous.probability, &outcome.probability),
                        &route,
                    )
                    .map_err(|stop| kernel_stop(self.ctx, stop))?;
                    continue;
                }
            }
            scenario.outcomes.push(outcome);
        }
        Ok(())
    }

    /// Process a native outcome under its invocation's already granted apply.
    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    #[implements("FR-1012-AC-9", "FR-1012-AC-19")]
    fn admit_candidate(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
        step_key: (O::StepKey, Option<u64>),
        step: O::Step,
        post: Option<ModelSimState>,
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        let Some(state) = post else {
            return Ok(());
        };
        let dense_regions = if self.ops.dense_timed_system(self.rules).is_some() {
            let (states, steps) = self
                .prefix_with(parent, &step, &state)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let bounds = self
                .ops
                .timed_goal_bounds(self.rules, self.ctx)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let Some(regions) = self.native_word_regions(&states, &steps, &bounds)? else {
                return Ok(());
            };
            if self.has_dense_policies()? {
                let parent = dense_policies::history(self.ctx, states[..states.len() - 1].iter())
                    .map_err(|original| {
                    Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                })?;
                if !self.dense_prefix_viable(&regions, &[parent], None)? {
                    return Ok(());
                }
            }
            Some(regions)
        } else {
            None
        };
        let outcome = PlanOutcome {
            state,
            probability: self.unit()?,
            monitors: StepPolicy::copy_states(&self.nodes[parent].key.monitors, self.ctx)
                .map_err(|stop| self.policy_stop(stop))?,
        };
        self.admit_scenarios(
            parent,
            next,
            step_key,
            step,
            vec![PlanScenario {
                outcomes: vec![outcome],
            }],
            (None, dense_regions),
        )
    }

    /// Admit a fixed action sequence's complete probabilistic support.
    #[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2")]
    #[implements("FSpec-FR-808-AC-1")]
    fn admit_scenarios(
        &mut self,
        parent: usize,
        next: &mut Vec<usize>,
        step_key: (O::StepKey, Option<u64>),
        step: O::Step,
        mut scenarios: Vec<PlanScenario>,
        (weighted, dense_regions): (
            Option<(
                weighted_timed::Cell,
                fsl_replay_base::plan_certificate_transport::TimedCertificateCell,
            )>,
            Option<timed_regions::Regions>,
        ),
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        let depth = self.nodes[parent].depth + 1;
        let Some(state) = scenarios
            .first()
            .and_then(|scenario| scenario.outcomes.first())
            .map(|outcome| outcome.state.clone())
        else {
            return Ok(());
        };
        let mut viable = None;
        let mut weighted_regions = None;
        let mut histories = None;
        let states = std::cell::OnceCell::new();
        let mut next_dense = 0;
        for scenario in &mut scenarios {
            self.poll()?;
            for outcome in &mut scenario.outcomes {
                self.poll()?;
                if !self.admissible(&outcome.state)? {
                    return Ok(());
                }
                for policy in 0..self.ops.policy_count(self.rules) {
                    self.poll()?;
                    if policy >= next_dense && self.ops.is_dense_policy(self.rules, policy) {
                        if histories.is_none() && weighted_regions.is_none() {
                            if let Some((cell, _)) = &weighted {
                                let timing = self.weighted_timing.as_ref().ok_or_else(|| {
                                    Stop::Cause(self.ops.timed_region_stop(
                                        fsl_eval::automaton::PolicyStateError::Invalid.into(),
                                        self.ctx,
                                    ))
                                })?;
                                let regions =
                                    timing.goal_regions(self.ctx, cell).map_err(|original| {
                                        Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                                    })?;
                                let words =
                                    dense_policies::weighted_histories(&cell.support, self.ctx)
                                        .map_err(|original| {
                                            Stop::Cause(
                                                self.ops.timed_region_stop(original, self.ctx),
                                            )
                                        })?;
                                weighted_regions = Some((regions, words));
                            } else if dense_regions.is_some() {
                                if states.get().is_none() {
                                    let prefix = self.prefix_states(parent).map_err(|stop| {
                                        Stop::Cause(self.ops.stop_cause(stop, self.ctx))
                                    })?;
                                    let _ = states.set(prefix);
                                }
                                let prefix =
                                    states.get().expect("representative prefix was cached");
                                histories =
                                    Some([dense_policies::history(self.ctx, prefix.iter())
                                        .map_err(|original| {
                                            Stop::Cause(
                                                self.ops.timed_region_stop(original, self.ctx),
                                            )
                                        })?]);
                            }
                        }
                        let region = dense_regions
                            .as_ref()
                            .zip(histories.as_ref().map(|words| words.as_slice()))
                            .or_else(|| {
                                weighted_regions
                                    .as_ref()
                                    .map(|(regions, words)| (regions, words.as_slice()))
                            });
                        if let Some((regions, words)) = region {
                            let mut owner = timed_regions::PlanZones {
                                exec: route::RouteParts::of(self.ctx),
                                scale: &regions.scale,
                                cut: regions.cut,
                            };
                            let cells = match viable.take() {
                                Some(cells) => cells,
                                None => dense_policies::prefix_cells(&mut owner, &regions.phases)
                                    .map_err(|original| {
                                    Stop::Cause(self.ops.timed_region_stop(original, self.ctx))
                                })?,
                            };
                            let (cells, _) = dense_policies::partition(
                                &mut owner,
                                self.ops,
                                (&mut *self.rules, &mut *self.ctx),
                                cells,
                                words,
                                self.request.limits.get(PlanLimit::MaxStates),
                                Some(policy),
                            )
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                            if cells.is_empty() {
                                return Ok(());
                            }
                            viable = Some(cells);
                            next_dense = policy + 1;
                        }
                    }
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
                        .ops
                        .policy_advance(
                            self.rules,
                            self.ctx,
                            policy,
                            previous,
                            &step,
                            &outcome.state,
                        )
                        .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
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
        let mut prefix =
            copy_key_prefix::<R, O>(self.ops, &*self.rules, self.ctx, &self.nodes[parent].prefix)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        prefix.push(step_key);
        let (accumulated, cost) = if self.kind == ObjectiveKind::StepSum {
            let (states, steps) = self
                .prefix_with(parent, &step, &state)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            let view = PlanPrefix {
                states: &states,
                steps: &steps,
                scenarios: &scenarios,
                probability: None,
            };
            let Some(cost) = self
                .ops
                .step_cost_typed(self.rules, self.ctx, view, steps.len() - 1)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
            else {
                self.explored.undefined_objectives += 1;
                return Ok(());
            };
            let zero = self.zero()?;
            let negative = route::compare(&cost.value, &zero, &route::RouteParts::of(self.ctx))
                .map_err(|stop| kernel_stop(self.ctx, stop))?
                .is_lt();
            if negative && self.negative_step.is_none() {
                return Err(Stop::Negative(steps.len() - 1));
            }
            let Some(total) = self
                .ops
                .extend_step_sum(
                    self.rules,
                    self.ctx,
                    view,
                    &self.nodes[parent].accumulated,
                    &cost,
                )
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
            else {
                self.explored.undefined_objectives += 1;
                return Ok(());
            };
            (total, cost.value)
        } else {
            (StepTotal::from_rational(self.zero()?), self.zero()?)
        };
        let key = NodeKey {
            state: self.node_state_key(&state, &scenarios)?,
            monitors,
            depth,
            accumulated: if !self.dominance && self.kind == ObjectiveKind::StepSum {
                Some(
                    copy::rational(&accumulated.value, self.ctx)
                        .map_err(|stop| self.policy_stop(stop))?,
                )
            } else {
                None
            },
            prefix: (!self.ops.merges_prefixes(self.rules)).then_some(self.nodes.len()),
        };
        let model_key = key
            .model_key(self.ctx)
            .map_err(|stop| kernel_stop(self.ctx, stop))?;
        let mut existing = None;
        if let Some(bucket) = self.index.get(&model_key) {
            for &candidate in bucket {
                self.ctx
                    .bounds()
                    .poll()
                    .map_err(|stop| kernel_stop(self.ctx, stop))?;
                if self
                    .ops
                    .compare_policy_states(
                        self.rules,
                        self.ctx,
                        &self.nodes[candidate].key.monitors,
                        &key.monitors,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                    == std::cmp::Ordering::Equal
                {
                    existing = Some(candidate);
                    break;
                }
            }
        }
        if let Some(existing) = existing {
            // Frontier comparison with the admitted node.
            self.poll()?;
            let better = self.dominance
                && self.better(&accumulated.value, &self.nodes[existing].accumulated.value)?;
            // The goal depends on the node alone, so only a goal node's
            // per-step sum value changes. Evaluate it for the new prefix
            // before anything is written: a denial leaves the previous
            // representative, its edge and its goal value as they were.
            let replacement_goal = if better && self.nodes[existing].goal.is_some() {
                let (states, steps) = self
                    .prefix_with(parent, &step, &state)
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                let scenarios =
                    copy::scenarios(&self.nodes[existing].scenarios, self.system, self.ctx)
                        .map_err(|stop| self.policy_stop(stop))?;
                let replacement = self
                    .ops
                    .step_sum_objective(
                        self.rules,
                        self.ctx,
                        PlanPrefix {
                            states: &states,
                            steps: &steps,
                            scenarios: &scenarios,
                            probability: None,
                        },
                        &accumulated.value,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                Some(self.completed_value(
                    replacement.map_or(ObjectiveEvaluation::Undefined, ObjectiveEvaluation::Value),
                ))
            } else {
                None
            };
            let successor_step = self
                .ops
                .copy_step(self.ctx, &step)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
            self.nodes[parent]
                .successors
                .push((successor_step, existing, cost));
            if better {
                // Cost dominance: the strictly better prefix becomes the
                // representative.
                let node = &mut self.nodes[existing];
                node.accumulated = accumulated;
                node.parent = Some((parent, step));
                node.prefix = prefix;
                if let Some(goal) = replacement_goal {
                    node.goal = goal;
                }
            }
            return Ok(());
        }
        self.charge(PlanLimit::MaxStates)?;
        let index = self.nodes.len();
        self.ops
            .push_policy_index(
                self.rules,
                self.ctx,
                self.index.entry(model_key).or_default(),
                index,
            )
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let (weighted, weighted_evidence) = weighted.map_or((None, None), |(cell, claim)| {
            (Some(std::sync::Arc::new(cell)), Some(claim))
        });
        self.nodes.push(Node {
            key,
            state: state.clone(),
            scenarios,
            depth,
            accumulated,
            parent: Some((
                parent,
                self.ops
                    .copy_step(self.ctx, &step)
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?,
            )),
            prefix,
            goal: None,
            timed_witness: None,
            timed_cells: Vec::new(),
            dense_regions: dense_regions.filter(|_| self.request.lengths.contains(depth)),
            weighted,
            weighted_evidence,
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

    fn better(
        &self,
        candidate: &Rational,
        kept: &Rational,
    ) -> Result<bool, Stop<O::Stop, O::Retained>> {
        let order = route::compare(candidate, kept, &route::RouteParts::of(self.ctx))
            .map_err(|stop| kernel_stop(self.ctx, stop))?;
        Ok(match self.ops.direction(self.rules) {
            Direction::Minimize => order.is_lt(),
            Direction::Maximize => order.is_gt(),
        })
    }

    /// The representative prefix of `parent` extended by one step.
    fn prefix_with(
        &self,
        parent: usize,
        step: &O::Step,
        state: &ModelSimState,
    ) -> Result<(Vec<ModelSimState>, Vec<O::Step>), O::Stop> {
        let (mut states, mut steps) = self.prefix_of(parent)?;
        states.push(state.clone());
        steps.push(self.ops.copy_step(self.ctx, step)?);
        Ok((states, steps))
    }

    /// The representative prefix that admitted node `index`.
    fn prefix_states(&self, mut index: usize) -> Result<Vec<ModelSimState>, O::Stop> {
        let mut states = vec![self.nodes[index].state.clone()];
        while let Some((parent, _)) = &self.nodes[index].parent {
            self.ctx
                .bounds()
                .poll()
                .map_err(|stop| O::Stop::from(PolicyStateError::Stopped(stop)))?;
            index = *parent;
            states.push(self.nodes[index].state.clone());
        }
        states.reverse();
        Ok(states)
    }

    /// The representative prefix that admitted node `index`.
    pub(crate) fn prefix_of(
        &self,
        mut index: usize,
    ) -> Result<(Vec<ModelSimState>, Vec<O::Step>), O::Stop> {
        let states = self.prefix_states(index)?;
        let mut steps = Vec::new();
        while let Some((parent, step)) = &self.nodes[index].parent {
            self.ctx
                .bounds()
                .poll()
                .map_err(|stop| O::Stop::from(PolicyStateError::Stopped(stop)))?;
            steps.push(self.ops.copy_step(self.ctx, step)?);
            index = *parent;
        }
        steps.reverse();
        Ok((states, steps))
    }

    /// The goal evaluation of a node whose step count is in `D`, and its
    /// objective evaluation when the goal holds.
    fn evaluate_goal(&mut self, index: usize) -> Result<(), Stop<O::Stop, O::Retained>> {
        if !self.request.lengths.contains(self.nodes[index].depth) {
            return Ok(());
        }
        self.poll()?;
        if self.ops.dense_timed_system(self.rules).is_some() {
            return self.evaluate_timed_goal(index);
        }
        if !self.goal_holds(index)? {
            return Ok(());
        }
        self.poll()?;
        self.evaluate_goal_value(index)
    }

    #[implements("FR-1011-AC-2", "FR-1012-AC-1")]
    fn goal_holds(&mut self, index: usize) -> Result<bool, Stop<O::Stop, O::Retained>> {
        let (states, steps) = self
            .prefix_of(index)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let scenarios = std::mem::take(&mut self.nodes[index].scenarios);
        let holds = self.goal_holds_for(&states, &steps, &scenarios);
        self.nodes[index].scenarios = scenarios;
        holds
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-809-AC-2")]
    fn goal_holds_for(
        &mut self,
        states: &[ModelSimState],
        steps: &[O::Step],
        scenarios: &[PlanScenario],
    ) -> Result<bool, Stop<O::Stop, O::Retained>> {
        let view = PlanPrefix {
            states,
            steps,
            scenarios,
            probability: None,
        };
        if !self
            .ops
            .goal(self.rules, self.ctx, view)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
        {
            return Ok(false);
        }
        for scenario in scenarios {
            self.poll()?;
            for outcome in &scenario.outcomes {
                self.poll()?;
                for (policy, monitor) in outcome.monitors.iter().enumerate() {
                    self.poll()?;
                    if self.ops.is_dense_policy(self.rules, policy) {
                        continue;
                    }
                    if !self
                        .ops
                        .policy_accepts(self.rules, self.ctx, policy, monitor, view, &outcome.state)
                        .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                    {
                        return Ok(false);
                    }
                }
            }
        }
        Ok(true)
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-3")]
    fn evaluate_timed_goal(&mut self, index: usize) -> Result<(), Stop<O::Stop, O::Retained>> {
        let scenarios = std::mem::take(&mut self.nodes[index].scenarios);
        let evaluated = self.evaluate_timed_goal_over(index, &scenarios);
        self.nodes[index].scenarios = scenarios;
        evaluated
    }

    fn evaluate_timed_goal_over(
        &mut self,
        index: usize,
        scenarios: &[PlanScenario],
    ) -> Result<(), Stop<O::Stop, O::Retained>> {
        use fsl_eval::automaton::{grow_policy_storage, AutomatonError};
        let (states, steps) = self
            .prefix_of(index)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let weighted = self.nodes[index].weighted.clone();
        let states = match &weighted {
            Some(cell) => weighted_timed::representative_states(self.system, cell, self.ctx)
                .map_err(|failure| Stop::Cause(self.ops.timed_region_stop(failure, self.ctx)))?,
            None => states,
        };
        let bounds = self
            .ops
            .timed_goal_bounds(self.rules, self.ctx)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        if bounds.is_empty()
            && !self
                .ops
                .goal(
                    self.rules,
                    self.ctx,
                    PlanPrefix {
                        states: &states,
                        steps: &steps,
                        scenarios,
                        probability: None,
                    },
                )
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
        {
            return Ok(());
        }
        let minimizes_elapsed = self.ops.minimizes_elapsed(self.rules);
        let mut dense_policy = false;
        for index in 0..self.ops.policy_count(self.rules) {
            self.poll()?;
            if self.ops.is_dense_policy(self.rules, index) {
                dense_policy = true;
                break;
            }
        }
        let state_limit = self.request.limits.get(PlanLimit::MaxStates);
        let (schedules, cells) = match &weighted {
            Some(cell) => {
                let timing = self.weighted_timing.as_ref().ok_or_else(|| {
                    Stop::Cause(
                        self.ops.timed_region_stop(
                            AutomatonError::Invariant {
                                invariant: "dense-plan-word-retains-original-native-invocations",
                            }
                            .into(),
                            self.ctx,
                        ),
                    )
                })?;
                if dense_policy {
                    let histories = dense_policies::weighted_histories(&cell.support, self.ctx)
                        .map_err(|failure| {
                            Stop::Cause(self.ops.timed_region_stop(failure, self.ctx))
                        })?;
                    let regions = timing.goal_regions(self.ctx, cell).map_err(|failure| {
                        Stop::Cause(self.ops.timed_region_stop(failure, self.ctx))
                    })?;
                    dense_policies::schedules(
                        self.ctx,
                        self.ops,
                        self.rules,
                        regions,
                        &histories,
                        state_limit,
                        minimizes_elapsed,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                } else {
                    timing
                        .schedules(self.ctx, cell, minimizes_elapsed)
                        .map_err(|failure| {
                            Stop::Cause(self.ops.timed_region_stop(failure, self.ctx))
                        })?
                }
            }
            None => {
                let regions = if self.nodes[index].depth == 0 {
                    self.native_word_regions(&states, &steps, &bounds)?
                } else {
                    self.nodes[index].dense_regions.take()
                };
                let Some(regions) = regions else {
                    return Ok(());
                };
                if dense_policy {
                    let history =
                        dense_policies::history(self.ctx, states.iter()).map_err(|failure| {
                            Stop::Cause(self.ops.timed_region_stop(failure, self.ctx))
                        })?;
                    dense_policies::schedules(
                        self.ctx,
                        self.ops,
                        self.rules,
                        regions,
                        &[history],
                        state_limit,
                        minimizes_elapsed,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                } else {
                    timed_regions::schedules(self.ctx, regions, minimizes_elapsed).map_err(
                        |failure| Stop::Cause(self.ops.timed_region_stop(failure, self.ctx)),
                    )?
                }
            }
        };
        self.nodes[index].timed_cells = cells;
        for (delays, elapsed, attained) in schedules {
            self.poll()?;
            let mut retained = Vec::new();
            grow_policy_storage(&mut retained, steps.len(), self.ctx).map_err(|original| {
                Stop::Cause(self.ops.timed_region_stop(original.into(), self.ctx))
            })?;
            for (step, delay) in steps.iter().zip(delays) {
                self.poll()?;
                let step = self
                    .ops
                    .with_delay(self.ctx, step, delay)
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                retained.push(step);
            }
            if !self.goal_holds_for(&states, &retained, scenarios)? {
                continue;
            }
            self.poll()?;
            let value = self.goal_value(index, &states, &retained, scenarios)?;
            let Some(value) = self.completed_value(value) else {
                continue;
            };
            let objective_bound = if minimizes_elapsed {
                self.ops
                    .objective_at_elapsed(
                        self.rules,
                        self.ctx,
                        PlanPrefix {
                            states: &states,
                            steps: &retained,
                            scenarios,
                            probability: None,
                        },
                        &elapsed,
                    )
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
            } else {
                elapsed
            };
            let mut keys = Vec::new();
            grow_policy_storage(&mut keys, retained.len(), self.ctx).map_err(|original| {
                Stop::Cause(self.ops.timed_region_stop(original.into(), self.ctx))
            })?;
            for step in &retained {
                self.poll()?;
                let key = self
                    .ops
                    .step_key(self.rules, self.ctx, step)
                    .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
                keys.push((key, self.ops.outcome_ordinal(step)));
            }
            let node = &self.nodes[index];
            let keep = match (&node.goal, &node.timed_witness) {
                (Some(goal), Some(witness)) => {
                    if minimizes_elapsed && objective_bound != witness.objective_bound {
                        route::compare(
                            &objective_bound,
                            &witness.objective_bound,
                            &route::RouteParts::of(self.ctx),
                        )
                        .map_err(|stop| kernel_stop(self.ctx, stop))?
                        .is_lt()
                    } else if minimizes_elapsed && attained != witness.attained {
                        attained
                    } else if &value != goal {
                        self.better(&value, goal)?
                    } else {
                        compare_key_prefix(self.ops, self.rules, self.ctx, &keys, &witness.keys)
                            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                            .is_lt()
                    }
                }
                _ => true,
            };
            if keep {
                self.nodes[index].goal = Some(value);
                self.nodes[index].timed_witness = Some(TimedWitness {
                    steps: retained,
                    keys,
                    objective_bound,
                    attained,
                });
            }
        }
        Ok(())
    }

    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-1", "FSpec-FR-808-AC-3")]
    fn has_dense_policies(&mut self) -> Result<bool, Stop<O::Stop, O::Retained>> {
        for policy in 0..self.ops.policy_count(self.rules) {
            self.poll()?;
            if self.ops.is_dense_policy(self.rules, policy) {
                return Ok(true);
            }
        }
        Ok(false)
    }

    fn dense_prefix_viable(
        &mut self,
        regions: &timed_regions::Regions,
        words: &[Vec<&ModelSimState>],
        policy: Option<usize>,
    ) -> Result<bool, Stop<O::Stop, O::Retained>> {
        let mut owner = timed_regions::PlanZones {
            exec: route::RouteParts::of(self.ctx),
            scale: &regions.scale,
            cut: regions.cut,
        };
        dense_policies::viable_prefix(
            &mut owner,
            self.ops,
            (&mut *self.rules, &mut *self.ctx),
            &regions.phases,
            words,
            self.request.limits.get(PlanLimit::MaxStates),
            policy,
        )
        .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))
    }

    fn native_word_regions(
        &mut self,
        states: &[ModelSimState],
        steps: &[O::Step],
        bounds: &[(bool, Rational)],
    ) -> Result<Option<timed_regions::Regions>, Stop<O::Stop, O::Retained>> {
        use fsl_eval::automaton::{grow_policy_storage, AutomatonError};
        let timed = self.ops.dense_timed_system(self.rules).ok_or_else(|| {
            Stop::Cause(
                self.ops.timed_region_stop(
                    AutomatonError::Invariant {
                        invariant: "dense-plan-word-retains-original-native-invocations",
                    }
                    .into(),
                    self.ctx,
                ),
            )
        })?;
        let mut calls = Vec::new();
        grow_policy_storage(&mut calls, steps.len(), self.ctx).map_err(|original| {
            Stop::Cause(self.ops.timed_region_stop(original.into(), self.ctx))
        })?;
        for step in steps {
            self.ctx
                .bounds()
                .poll()
                .map_err(|stop| kernel_stop(self.ctx, stop))?;
            let (receiver, arguments) = self.ops.native_values(step).ok_or_else(|| {
                Stop::Cause(
                    self.ops.timed_region_stop(
                        AutomatonError::Invariant {
                            invariant: "dense-plan-word-retains-original-native-invocations",
                        }
                        .into(),
                        self.ctx,
                    ),
                )
            })?;
            calls.push((self.ops.invocation(step), receiver, arguments));
        }
        timed_regions::native_regions(
            self.system,
            self.ctx,
            timed,
            states.iter(),
            calls.into_iter(),
            bounds,
            self.ops.dense_policy_bounds(self.rules),
        )
        .map_err(|failure| Stop::Cause(self.ops.timed_region_stop(failure, self.ctx)))
    }

    fn evaluate_goal_value(&mut self, index: usize) -> Result<(), Stop<O::Stop, O::Retained>> {
        let (states, steps) = self
            .prefix_of(index)
            .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?;
        let scenarios = std::mem::take(&mut self.nodes[index].scenarios);
        let value = self.goal_value(index, &states, &steps, &scenarios);
        self.nodes[index].scenarios = scenarios;
        let value = value?;
        self.nodes[index].goal = self.completed_value(value);
        Ok(())
    }

    fn goal_value(
        &mut self,
        index: usize,
        states: &[ModelSimState],
        steps: &[O::Step],
        scenarios: &[PlanScenario],
    ) -> Result<ObjectiveEvaluation, Stop<O::Stop, O::Retained>> {
        let view = PlanPrefix {
            states,
            steps,
            scenarios,
            probability: None,
        };
        Ok(match self.kind {
            ObjectiveKind::StepSum => self
                .ops
                .step_sum_objective(
                    self.rules,
                    self.ctx,
                    view,
                    &self.nodes[index].accumulated.value,
                )
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?
                .map_or(ObjectiveEvaluation::Undefined, ObjectiveEvaluation::Value),
            ObjectiveKind::General => self
                .ops
                .objective_evaluation(self.rules, self.ctx, view)
                .map_err(|stop| Stop::Cause(self.ops.stop_cause(stop, self.ctx)))?,
        })
    }

    fn completed_value(&mut self, value: ObjectiveEvaluation) -> Option<Rational> {
        match value {
            ObjectiveEvaluation::Value(value) => return Some(value),
            ObjectiveEvaluation::Undefined => self.explored.undefined_objectives += 1,
            ObjectiveEvaluation::NaN => self.explored.nan_objectives += 1,
        }
        None
    }

    /// The best goal node in FSpec FR-804's plan order: objective, then
    /// length, then the steps.
    pub(crate) fn best(&mut self) -> Result<Option<usize>, PlanSearchError<O::Stop>> {
        let mut best: Option<usize> = None;
        for index in 0..self.nodes.len() {
            self.ctx
                .bounds()
                .poll()
                .map_err(|stop| PlanSearchError::Kernel(Box::new(stop)))?;
            if self.nodes[index].goal.is_none() {
                continue;
            }
            best = match best {
                Some(kept) => match self.plan_order(index, kept)? {
                    Some(order) if order.is_ge() => Some(kept),
                    Some(_) => Some(index),
                    None => return Ok(None),
                },
                _ => Some(index),
            };
        }
        Ok(best)
    }

    /// How node `left` orders against node `right` in the plan order.
    fn plan_order(
        &mut self,
        left: usize,
        right: usize,
    ) -> Result<Option<std::cmp::Ordering>, PlanSearchError<O::Stop>> {
        let route = route::RouteParts::of(self.ctx);
        let (left, right) = (&self.nodes[left], &self.nodes[right]);
        if let (Some(left), Some(right)) = (&left.timed_witness, &right.timed_witness) {
            if self.ops.minimizes_elapsed(self.rules) {
                let bound = route::compare(&left.objective_bound, &right.objective_bound, &route)
                    .map_err(|stop| PlanSearchError::Kernel(Box::new(stop)))?
                    .then_with(|| right.attained.cmp(&left.attained));
                if !bound.is_eq() {
                    return Ok(Some(bound));
                }
            }
        }
        let by_value = match (&left.goal, &right.goal) {
            (Some(left), Some(right)) => match self.ops.direction(self.rules) {
                Direction::Minimize => route::compare(left, right, &route)
                    .map_err(|stop| PlanSearchError::Kernel(Box::new(stop)))?,
                Direction::Maximize => route::compare(right, left, &route)
                    .map_err(|stop| PlanSearchError::Kernel(Box::new(stop)))?,
            },
            (None, None) => std::cmp::Ordering::Equal,
            (None, Some(_)) => match self.ops.direction(self.rules) {
                Direction::Minimize => std::cmp::Ordering::Less,
                Direction::Maximize => std::cmp::Ordering::Greater,
            },
            (Some(_), None) => match self.ops.direction(self.rules) {
                Direction::Minimize => std::cmp::Ordering::Greater,
                Direction::Maximize => std::cmp::Ordering::Less,
            },
        };
        let by_depth = by_value.then_with(|| left.depth.cmp(&right.depth));
        if !by_depth.is_eq() {
            return Ok(Some(by_depth));
        }
        let left_keys = left
            .timed_witness
            .as_ref()
            .map_or(&left.prefix, |witness| &witness.keys);
        let right_keys = right
            .timed_witness
            .as_ref()
            .map_or(&right.prefix, |witness| &witness.keys);
        compare_key_prefix(self.ops, self.rules, self.ctx, left_keys, right_keys)
            .map(Some)
            .map_err(PlanSearchError::rule_stopped)
    }

    /// The best plan found so far, replayed, for an `incomplete` result.
    #[implements("FR-262-AC-14", "FR-1012-AC-19")]
    fn stopped(
        mut self,
        cause: PlanStopCause<O::Stop, O::Retained>,
    ) -> PlanSearchResult<O::Step, O::Stop, O::Retained> {
        if let PlanStopCause::NativeFailure(original) = cause {
            return Err(*original);
        }
        // A stop while ordering the candidates leaves the stop already in
        // hand as the cause; no best plan is then reported.
        let best = self.best()?;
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
            stopped_at: Some(self.position),
            negative_step: self.negative_step,
        })
    }

    /// Replay the plan of node `index`, or the substituted plan.
    ///
    /// The replay runs on the search's own execution context and recomputes
    /// the plan's objective; a value that differs from the one the search
    /// found for the node is a method failure.
    #[implements("FR-1012-AC-19", "FSpec-FR-808-AC-2")]
    #[implements("FSpec-FR-801-AC-3", "FR-1011-AC-2")]
    fn replayed(&mut self, index: usize) -> NativeReplayResult<O::Step, O::Stop> {
        let lengths = self.request.lengths;
        let (plan, value) = match self.request.fault {
            Some(PlanFault::ReportPlan(operations)) => replay::substitute(
                self.system,
                &mut *self.ctx,
                self.ops,
                &mut *self.rules,
                operations,
                lengths,
                self.kind,
            )?,
            _ => {
                let (states, steps) = self
                    .prefix_of(index)
                    .map_err(PlanSearchError::rule_stopped)?;
                let states = if let Some(cell) = &self.nodes[index].weighted {
                    weighted_timed::representative_states(self.system, cell, self.ctx).map_err(
                        |original| {
                            PlanSearchError::rule_stopped(self.ops.timed_read_stop(original))
                        },
                    )?
                } else {
                    states
                };
                let steps = if let Some(witness) = self.nodes[index].timed_witness.as_ref() {
                    let mut copied = Vec::new();
                    fsl_eval::automaton::grow_policy_storage(
                        &mut copied,
                        witness.steps.len(),
                        self.ctx,
                    )
                    .map_err(|original| PlanSearchError::rule_stopped(O::Stop::from(original)))?;
                    for step in &witness.steps {
                        self.ctx.bounds().poll().map_err(|stop| {
                            PlanSearchError::rule_stopped(O::Stop::from(PolicyStateError::Stopped(
                                stop,
                            )))
                        })?;
                        copied.push(
                            self.ops
                                .copy_step(self.ctx, step)
                                .map_err(PlanSearchError::rule_stopped)?,
                        );
                    }
                    copied
                } else {
                    steps
                };
                let plan = ReportedPlan {
                    states,
                    scenarios: copy::scenarios(&self.nodes[index].scenarios, self.system, self.ctx)
                        .map_err(|stop| PlanSearchError::rule_stopped(O::Stop::from(stop)))?,
                    steps,
                };
                let value = replay::replay_with_state_limit(
                    self.system,
                    &mut *self.ctx,
                    self.ops,
                    &mut *self.rules,
                    &plan,
                    (lengths, self.kind),
                    self.request.limits.get(PlanLimit::MaxStates),
                )?;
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
    #[implements("FR-1011-AC-2")]
    fn settle(mut self) -> PlanSearchResult<O::Step, O::Stop, O::Retained> {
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
        let best = match self.best() {
            Ok(best) => best,
            Err(stop) => {
                return match stop {
                    PlanSearchError::Kernel(stop) => match kernel_stop_cause(self.ctx, *stop) {
                        Ok(cause) => self.stopped(cause),
                        Err(error) => Err(error),
                    },
                    rule @ PlanSearchError::RuleStopped(_) => Err(rule),
                    error => Err(error),
                };
            }
        };
        let potential = self.kind == ObjectiveKind::StepSum
            && self.ops.direction(self.rules) == Direction::Minimize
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
                match copy::rational(value, self.ctx) {
                    Ok(value) => written.forge_accumulated(*entry, value),
                    Err(error) => {
                        let cause = self.ops.stop_cause(O::Stop::from(error), self.ctx);
                        return self.stopped(cause);
                    }
                }
            }
            Some(PlanFault::ForgePolicyStates { entry, source }) => {
                if let Err(stop) = written.forge_policy_states(
                    *entry,
                    *source,
                    &mut *self.rules,
                    &mut *self.ctx,
                    self.ops,
                ) {
                    let cause = self.ops.stop_cause(stop, self.ctx);
                    return self.stopped(cause);
                }
            }
            Some(PlanFault::ForgeInitialValue { value }) => match copy::rational(value, self.ctx) {
                Ok(value) => written.forge_initial_value(value),
                Err(error) => {
                    let cause = self.ops.stop_cause(O::Stop::from(error), self.ctx);
                    return self.stopped(cause);
                }
            },
            Some(PlanFault::ReportPlan(_)) | None => {}
        }
        let entries = written.entries();
        let goal_source = best.and_then(|index| {
            let node = &self.nodes[index];
            if self.ops.minimizes_elapsed(self.rules) {
                if let Some(witness) = &node.timed_witness {
                    return Some(&witness.objective_bound);
                }
            }
            node.goal.as_ref()
        });
        let goal_value = match copy::optional_rational(goal_source, self.ctx) {
            Ok(value) => value,
            Err(error) => {
                let cause = self.ops.stop_cause(O::Stop::from(error), self.ctx);
                return self.stopped(cause);
            }
        };
        let transport = certificate::transport::<R, O>(
            self.ops,
            written,
            self.request.lengths,
            self.request.limits,
        );
        let outcome = match self.checker.check(
            transport,
            self.budget.clone(),
            goal_value.as_ref(),
            self.ctx,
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
                    stopped_at: None,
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
                stopped_at: None,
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
                    cause: Some(self.ops.stop_cause(*stop, self.ctx)),
                    stopped_at: Some(self.position),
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
        let independently_bounded =
            self.ops.minimizes_elapsed(self.rules) && self.nodes[best].timed_witness.is_some();
        let plan_bound = if independently_bounded {
            match self.nodes[best].timed_witness.as_ref() {
                Some(witness) => Some((
                    copy::rational(&witness.objective_bound, self.ctx)
                        .map_err(|error| PlanSearchError::rule_stopped(O::Stop::from(error)))?,
                    witness.attained,
                )),
                None => None,
            }
        } else {
            self.ops
                .objective_bound(self.rules, self.ctx, plan.view())
                .map_err(PlanSearchError::rule_stopped)?
        };
        let mut unattained = false;
        if let (Some((bound, false)), Some(value)) = (&plan_bound, &objective) {
            if self.ops.direction(self.rules) == Direction::Minimize {
                match route::compare(bound, value, &route::RouteParts::of(self.ctx)) {
                    Ok(order) => unattained = order.is_lt(),
                    Err(stop) => {
                        return match kernel_stop_cause(self.ctx, stop) {
                            Ok(cause) => self.stopped(cause),
                            Err(error) => Err(error),
                        };
                    }
                }
            }
        }
        let bound = (unattained && (!independently_bounded || accepted)).then(|| {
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
            certificate: (!unattained || independently_bounded).then_some(report),
            certified: accepted && !unattained,
            explored: self.explored,
            cause: None,
            stopped_at: None,
            negative_step: self.negative_step,
        })
    }
}

/// The rational zero, built under the context's bounds.
pub(crate) fn zero(ctx: &EvalContext<'_>) -> Result<Rational, KernelStop> {
    Rational::from_parts(
        &filament_exact::Integer::zero(),
        &filament_exact::Integer::one(),
        ctx.bounds(),
        ctx.builder(),
    )
}

pub(crate) fn limit_reached<E: std::fmt::Debug, T>(
    limit: PlanLimit,
    value: u64,
) -> PlanStopCause<E, T> {
    PlanStopCause::LimitReached {
        limit: limit.member(),
        value,
        setting: limit.setting().to_owned(),
    }
}

fn setting_for(limit: PlanLimit) -> Setting {
    match limit {
        PlanLimit::MaxStates => Setting::PlanSearchMaxStates,
        PlanLimit::MaxCertificateEntries => Setting::PlanSearchMaxCertificateEntries,
        PlanLimit::MaxStateKeyBytes => Setting::PlanSearchMaxStateKeyBytes,
    }
}

/// An expansion stop: a kernel stop keeps its own cause; any other stop is a
/// failure of the model system.
fn expansion_stop<E: std::fmt::Debug, T>(stop: ExpansionStop, ctx: &EvalContext<'_>) -> Stop<E, T> {
    match stop.into_kernel_stop() {
        Ok(kernel) => kernel_stop(ctx, kernel),
        // A native-model candidate ceiling is not a plan work unit. Source
        // search/replay/checking use the gated cursor instead.
        Err(stop) => Stop::Error(PlanSearchError::expansion(stop)),
    }
}

/// The search stop for a refused kernel operation: cancellation and each
/// value or storage bound keep their own cause; a semantic or allocation
/// failure is a method failure.
fn kernel_stop<E: std::fmt::Debug, T>(ctx: &EvalContext<'_>, stop: KernelStop) -> Stop<E, T> {
    match kernel_stop_cause(ctx, stop) {
        Ok(cause) => Stop::Cause(cause),
        Err(error) => Stop::Error(error),
    }
}

/// [`kernel_stop`] as a stop cause, for callers that report a cause directly.
pub(crate) fn kernel_stop_cause<E: std::fmt::Debug, T>(
    ctx: &EvalContext<'_>,
    stop: KernelStop,
) -> Result<PlanStopCause<E, T>, PlanSearchError<E>> {
    match stop {
        KernelStop::Cancelled { cause } => Ok(PlanStopCause::Cancelled(cause)),
        other => match ctx.portable_stop(other, None) {
            Ok(record) => Ok(PlanStopCause::LimitReached {
                limit: record.cause.as_str(),
                value: record.bound.unwrap_or_default(),
                setting: record.setting.unwrap_or_default().to_owned(),
            }),
            Err(fsl_foundation::stop_record::NotAStop(refused)) => {
                Err(PlanSearchError::Kernel(Box::new(refused)))
            }
        },
    }
}
