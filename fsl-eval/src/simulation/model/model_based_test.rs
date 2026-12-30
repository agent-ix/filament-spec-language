// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-752 model-based run results and native state-invariant execution.

use ix_trace_rs::implements;
use std::cell::RefCell;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};
use std::ops::Deref;

use filament_checked::model::temporal::CheckedTemporalClauseNode;
use filament_eval::{CallFailure, FamilyOutcome, FamilyResult};
use filament_exact::{
    Bounds, EffectiveId, Integer, IntegerArithmetic, IntegerInterval, LimitKind, NodeKey,
    ObjectReference, Outcome, SemanticStop, Stop, StorageBox, StorageBudget, StorageClass, Value,
    ValueType,
};
use filament_semantic_value::catalog::Category;
use filament_semantic_value::model_transition::ModelTransition;
use filament_semantic_value::provenance::OccurrenceKey;
use filament_semantic_value::selection::DefinitionRef;
use fsl_foundation::Setting;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use serde::{Deserialize, Serialize};

mod capture_storage;
mod concrete_coverage;
mod graph_reads;
mod plan_clause;
mod proposals;
pub use concrete_coverage::{
    assess_bounded_model_coverage, run_guided_model_suite, run_guided_model_suite_with_timings,
    run_guided_model_suite_with_walk_backend, BoundedCoverageClosure, BoundedCoverageError,
    BoundedCoverageLimits, BoundedCoverageReport, BoundedCoverageStop, ConcreteModelEdge,
    ConcreteModelPair, CoverageReplayPath, GuidedCoverageCase, GuidedModelSuite,
    GuidedSuiteRequest, GuidedSuiteStop, GuidedSuiteTimings, GuidedWalkProbeFailure,
    GuidedWalkProbeLimits, GuidedWalkProbeReport,
};
pub use plan_clause::{read_clause, read_prepared_plan_clause, read_prepared_tick_plan_clause};
pub(super) use proposals::ProposalRun;
pub use proposals::{SeededProposalLimits, SeededProposalStats};
mod value_target;
use value_target::ValueTarget;
mod temporal_target;
use temporal_target::TemporalTarget;
mod input_failure;
mod source_input;
mod value_bound;
use source_input::source_owner;
use value_bound::install_value_bits;
pub use value_bound::{model_based_test_types_need_value_bits, ModelBasedTestValueBits};
pub(in crate::simulation::model) mod preparation;
use graph_reads::{function_name, state_clause_of};

use crate::context::EvalContext;
use crate::simulation::order::Expanded;
use crate::simulation::{
    expansion::{ExpansionFailure, ExpansionLimit},
    trace::{SimulationTraceStep, StopReason, Trace},
    ExplorationLimits,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_foundation::stop_record::{limit_setting, StopCause, StopRecord};

use super::domain::{admit_text_value, Domain};
use super::{
    model_operation_coverage, sample_model_with_omitted_clause,
    shrink_model_trace_with_omitted_clause, ModelBoundaryPartition, ModelCheckInput,
    ModelEnabledAt, ModelFinding, ModelOperation, ModelOperationCase, ModelOperationCoverageEntry,
    ModelOperationCoverageLimit, ModelOperationCoverageReason, ModelOperationCoverageReasonKind,
    ModelOperationCoverageSummaryStatus, ModelPartitionStatus, ModelPartitionUncoveredReason,
    ModelRunView, ModelSampleError, ModelShrinkError, ModelSimState, ModelSimulationRequest,
    ModelStoppedBy, ModelSystem, ModelTrace,
};
use super::{
    AdmissionFailure, ClauseOutcome, ContractClause, ContractClauseKind, NoClaimInstances,
};
use crate::simulation::choice::ChoicePoint;
use crate::simulation::trace::SampleProvenance;
use crate::simulation::NotSimulated;
use crate::value::{expression_locus, CheckedPackageEvaluation};
use fsl_foundation::QualifiedName;

/// The number of model-based cases evaluated by the run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelBasedTestCounts {
    /// Cases drawn, including cases later discarded.
    pub generated: u64,
    /// Cases that passed native evaluation.
    pub passing: u64,
    /// Cases that failed native evaluation.
    pub failing: u64,
    /// Cases discarded by a domain or precondition.
    pub discarded: u64,
}

/// Why a generated case did not reach a decided claim check.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd, Serialize, Deserialize)]
#[serde(rename_all = "kebab-case")]
pub enum ModelBasedTestDiscardReason {
    /// A partition value was refused by native domain admission.
    DomainRefusal,
    /// A generated operation's precondition was false for a postcondition
    /// check.
    PreconditionFalse,
    /// An invariant premise was false at the check point.
    InvariantFalse,
    /// No applicable check point was reached by the generated case.
    NoCheckPoint,
}

/// Count and first occurrence of one model-based discard reason.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedTestDiscardCount {
    /// Number of discarded cases with this reason.
    pub count: u64,
    /// First zero-based generated case with this reason; written as `null`
    /// when none.
    #[serde(deserialize_with = "fsl_foundation::serde_object::required_nullable")]
    pub first_case: Option<u64>,
}

/// Check points evaluated or skipped under the clause's premises.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedTestChecks {
    /// Check points evaluated, including failing points.
    pub evaluated: u64,
    /// Skipped points, grouped by the false premise.
    pub skipped: BTreeMap<ModelBasedTestDiscardReason, u64>,
}

impl Default for ModelBasedTestChecks {
    fn default() -> Self {
        Self {
            evaluated: 0,
            skipped: BTreeMap::from([
                (ModelBasedTestDiscardReason::PreconditionFalse, 0),
                (ModelBasedTestDiscardReason::InvariantFalse, 0),
            ]),
        }
    }
}

/// Summary of the root partitions exercised by the suite.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedPartitionCoverage {
    /// Complete when every partition was covered or refused.
    pub status: ModelOperationCoverageSummaryStatus,
    /// Number of uncovered partitions grouped by their reason.
    pub uncovered: BTreeMap<String, u64>,
}

/// Runtime limits retained with the generated evidence.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct ModelBasedRunLimits {
    /// Value limits applied to native evaluation and Text preparation.
    pub values: filament_exact::ValueLimits,
    /// Candidate bound applied by the model transition system.
    pub expansion: super::ExpansionLimits,
    /// State and transition limits of the coverage exploration.
    pub exploration: ExplorationLimits,
    /// Position limit of a sampled trace.
    pub positions: u64,
}

impl ModelBasedRunLimits {
    fn for_run(
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        positions: u64,
        exploration: ExplorationLimits,
    ) -> Self {
        Self {
            values: *ctx.bounds().limits(),
            expansion: system.limits,
            exploration,
            positions,
        }
    }
}

/// Per-case draw provenance, including the value-size bound used to admit the
/// generated roots.
#[derive(Clone, Debug)]
pub struct ModelBasedCaseProvenance {
    /// The seeded trace draw.
    pub sample: Option<SampleProvenance>,
    /// The typed parameter assignment for a value or pure-Boolean case.
    pub assignment: Option<StorageBox<Vec<Value>>>,
    /// The requested size bound for otherwise-unbounded integer roots.
    pub max_value_bits: Option<u64>,
}

impl PartialEq for ModelBasedCaseProvenance {
    fn eq(&self, other: &Self) -> bool {
        self.sample == other.sample
            && match (&self.assignment, &other.assignment) {
                (Some(left), Some(right)) => super::probabilistic::same_values(left, right),
                (None, None) => true,
                _ => false,
            }
            && self.max_value_bits == other.max_value_bits
    }
}

impl Eq for ModelBasedCaseProvenance {}

/// One root admitted from the size-bounded domain for an otherwise-unbounded
/// integer.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedSizeBoundedRoot {
    /// The structural root declaration identity.
    pub node: NodeKey,
    /// FR-331 child path to the root.
    pub path: Vec<u32>,
    /// The root type's unbounded measures, its row of FR-190's "Size
    /// measure" table.
    pub measures: Vec<&'static str>,
    /// The number of values in the size-bounded domain.
    pub values: String,
}

/// FSpec FR-190 "Size measure": the unbounded measures of a class S root's
/// type, in the table's order. The runner admits `Integer` as its only class
/// S type, whose one measure is the value.
fn size_measures(value_type: &ValueType) -> Vec<&'static str> {
    match value_type {
        ValueType::Integer => vec!["value"],
        _ => Vec::new(),
    }
}

/// A value-bound cut observed while constructing operation successors.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedValueBoundCut {
    /// The operation declaration identity.
    pub operation: String,
    /// The state key at which an enabled invocation had no admitted result.
    pub state: String,
}

/// What FSpec FR-364 writes of a retained test trace beyond its steps.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedTraceEvidence {
    /// The index of the trace's initial state in the subject's ordered list
    /// of initial states.
    pub initial_state: usize,
    /// The typed reference the clause's `over` parameter is bound to;
    /// `None` for a clause with no `over` parameter.
    pub over: Option<ObjectReference>,
    /// Whether the refutation is the lasso whose loop is the one terminal
    /// stutter step (the trace ended at a terminal state and the clause is
    /// false on that lasso).
    pub terminal_stutter: bool,
    /// The FR-485 execution a refuted contract clause names; `None` for a
    /// state or temporal clause.
    pub contract: Option<ModelBasedContractEvidence>,
}

/// What FSpec FR-485 "Counterexample" writes of one refuted operation
/// contract clause with no implementation binding, whose obligation is
/// `definedness`: its one execution, the states already spelled as FR-181
/// typed `record` values.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedContractEvidence {
    /// The operation's declaring type and name.
    pub operation: (EffectiveId, String),
    /// The operation's `state`/`operation_anchor` node, set by the entry
    /// point that holds the checked package.
    pub operation_anchor: Option<NodeKey>,
    /// The clause's `claim` occurrence origin, the one the contract checker
    /// writes in `violated`, set with the anchor.
    pub claim: Option<filament_exact::Origin>,
    /// The FR-181 `reference` of the context object: the receiver the
    /// operation was applied to, `null` for an operation with none.
    pub context_object: Option<serde_json::Value>,
    /// The pre-state's typed `record`.
    pub pre_state: serde_json::Value,
    /// One `(parameter declaration identity text, typed value)` per
    /// parameter in order.
    pub arguments: Vec<(String, serde_json::Value)>,
    /// The typed result, `None` for an operation with no result.
    pub result: Option<serde_json::Value>,
    /// The post-state's typed `record`; `None` for a precondition, whose
    /// obligation reads none.
    pub post_state: Option<serde_json::Value>,
}

/// The first value-bound cut: the shortest enabled prefix, in canonical step
/// order, to the application that was cut (FSpec FR-190).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedFirstValueBoundCut {
    /// The index of the prefix's initial state in the ordered initial states.
    pub initial_state: usize,
    /// The canonical FR-181 transition identity of each prefix step.
    pub prefix: Vec<String>,
    /// The canonical FR-181 transition identity of the cut application.
    pub transition: String,
}

/// Value-bound cut provenance and its total count.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct ModelBasedValueBoundCuts {
    /// Number of value-bound cuts observed.
    pub count: u64,
    /// The first cut, `None` exactly when `count` is 0.
    pub first: Option<ModelBasedFirstValueBoundCut>,
    /// The operation/state pairs that caused those cuts.
    pub entries: Vec<ModelBasedValueBoundCut>,
}

/// The provenance of one completed model-based run.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedProvenance {
    /// The requested size bound, if the run has an unbounded integer root.
    pub max_value_bits: Option<u64>,
    /// One entry per size-bounded integer root.
    pub size_bounded: Vec<ModelBasedSizeBoundedRoot>,
    /// Value-bound cuts observed during model expansion.
    pub value_bound_cuts: ModelBasedValueBoundCuts,
    /// Provenance for each generated case.
    pub cases: Vec<ModelBasedCaseProvenance>,
}

impl Deref for ModelBasedProvenance {
    type Target = [ModelBasedCaseProvenance];

    fn deref(&self) -> &Self::Target {
        &self.cases
    }
}

/// The retained native counterexample, either a replayable model trace or a
/// value assignment.
#[derive(Clone, Debug)]
pub enum ModelBasedCounterexample {
    /// A shrunk trace replayable against the model system.
    Trace(Box<ModelTrace>),
    /// A typed assignment replayable against the checked value function.
    ValueAssignment(StorageBox<Vec<Value>>),
}

/// The evidence produced by a model-based test run.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(rename_all = "lowercase")]
pub enum ModelBasedTestEvidence {
    /// No generated case failed; this settles no verdict.
    Tested,
    /// A failing case was shrunk and replayed.
    Refuted,
    /// Every generated case was discarded, so no case was evaluated.
    Inconclusive,
    /// A resource limit stopped generation before completion.
    Incomplete,
    /// The generator or shrinker disagreed with native admission or replay.
    Failed,
    /// The clause has no reading under the selected native contract route.
    Unsupported,
}

impl ModelBasedTestEvidence {
    /// FR-301 exit category for the clause evidence.
    #[must_use]
    pub const fn exit_code(self) -> u8 {
        match self {
            Self::Tested => Category::Success.exit_code(),
            Self::Refuted => Category::Violation.exit_code(),
            Self::Inconclusive => Category::Inconclusive.exit_code(),
            Self::Incomplete => Category::Incomplete.exit_code(),
            Self::Failed => Category::InternalFailure.exit_code(),
            Self::Unsupported => Category::Unsupported.exit_code(),
        }
    }
}

/// FR-190's completed-run cause when every generated case is discarded.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelBasedTestCause {
    /// No generated case reached an evaluated check point.
    NoEvaluatedCase,
    /// The accounting budget could not cover the run's work, or a model
    /// expansion reached its candidate bound.
    LimitReached {
        /// The limit reached.
        limit: ExpansionLimit,
        /// Configured limit, rather than the denied charge.
        value: u64,
        /// Setting that raises the reached limit.
        setting: String,
    },
    /// Initial closure needed for a canonical counterexample ordinal exceeded its bound.
    InitialStateLimit {
        /// Configured `explore.states`.
        value: u64,
    },
    /// The step setting, below the requested trace length, cut a temporal
    /// clause's trace, and no counterexample stands.
    TraceStepLimit {
        /// Configured `simulation.max_steps`.
        value: u64,
    },
    /// A generator or shrinker defect invalidated the run.
    ToolFailure {
        /// The failed native-oracle consistency check.
        defect: ModelBasedTestDefect,
    },
    /// A frame clause needs an implementation binding to have a contract reading.
    NoContractLevelReading,
    /// A bound postcondition needs an implementation engine this runner does
    /// not have.
    NoImplementationEngine,
}

/// Closed native-oracle failures named by the model-based testing contract.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelBasedTestDefect {
    /// Native admission accepted a value the generator classified as a refusal.
    OracleDisagreement,
    /// A retained shrink left its domain or changed the failing clause.
    InvalidShrink,
}

/// The operation-coverage summary in an FR-190 run record.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct ModelBasedCoverage {
    /// Complete when every operation was covered, partial otherwise.
    pub status: ModelOperationCoverageSummaryStatus,
    /// Counts of uncovered operations by reason.
    pub uncovered: BTreeMap<ModelOperationCoverageReasonKind, usize>,
}

/// The failing disposition every accepted shrink step preserved: the
/// `disposition` of FR-190's `retained` member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ModelBasedRetainedDisposition {
    /// A value clause or pure Boolean predicate is false.
    PredicateFalse,
    /// A state clause is false at a state of the trace.
    InvariantViolated,
    /// The failing case evaluated undefined.
    UndefinedEvaluation,
    /// A temporal clause fails on the trace, or a contract clause fails at a
    /// check point.
    ModelCheckFailed,
}

/// Why a case fails; a shrink step is accepted only when it fails the same
/// way.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum CaseFailure {
    ValueFalse,
    UndefinedEvaluation,
    InvariantViolated,
    UndefinedPrecondition,
    UndefinedPostcondition,
    TemporalViolated,
    TemporalUndefined,
    TemporalViolation,
}

impl CaseFailure {
    /// The disposition FR-190's `retained` member names.
    fn retained(self) -> ModelBasedRetainedDisposition {
        match self {
            Self::ValueFalse => ModelBasedRetainedDisposition::PredicateFalse,
            Self::UndefinedEvaluation => ModelBasedRetainedDisposition::UndefinedEvaluation,
            Self::InvariantViolated => ModelBasedRetainedDisposition::InvariantViolated,
            Self::UndefinedPrecondition
            | Self::UndefinedPostcondition
            | Self::TemporalViolated
            | Self::TemporalUndefined
            | Self::TemporalViolation => ModelBasedRetainedDisposition::ModelCheckFailed,
        }
    }
}

/// Where the retained value counterexample has no value, and why.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedUndefined {
    /// The innermost undefined expression.
    pub locus: OccurrenceKey,
    /// Why it has no value.
    pub cause: crate::temporal::UndefinedCause,
}

/// One parameter of a retained value assignment, in FR-331's `Assignments`
/// form: the parameter's node and its FR-181 typed value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ModelBasedAssignedValue {
    /// The parameter's node in the checked package.
    pub parameter: NodeKey,
    /// The value in FR-181 typed canonical form.
    pub value: serde_json::Value,
}

/// The FR-190 result record for a run over a checked clause.
#[derive(Clone, Debug)]
pub struct ModelBasedTestResult {
    /// Whether the clause is over a state model (a state clause, an
    /// operation contract or a temporal clause), the clauses whose record
    /// carries `operations`, `coverage`, `value_bound_cuts` and
    /// `max_trace_length` (FR-190 "Result record").
    pub state_model: bool,
    /// The retained value counterexample as `Assignments` members, one per
    /// parameter in declaration order; `Some` exactly when `counterexample`
    /// is a [`ModelBasedCounterexample::ValueAssignment`].
    pub assignment: Option<Vec<ModelBasedAssignedValue>>,
    /// The selected clause's node identity, set by [`run_model_based_test`],
    /// which selects the clause by it; `None` for a run entered below it.
    pub clause_node: Option<NodeKey>,
    /// What the retained counterexample's shrink preserved; `Some` exactly
    /// with `counterexample`.
    pub retained: Option<ModelBasedRetainedDisposition>,
    /// What the FR-364 test-trace counterexample adds to the trace's steps;
    /// `Some` for a retained state-clause or temporal-clause trace.
    pub trace_evidence: Option<ModelBasedTraceEvidence>,
    /// Of a value clause refuted because it has no value: where and why.
    pub undefined: Option<ModelBasedUndefined>,
    /// Runtime resource bounds that produced this evidence.
    pub limits: ModelBasedRunLimits,
    /// The checked clause selected by the run.
    pub clause: String,
    /// The selected generation profile.
    pub profile: DefinitionRef,
    /// The generator seed.
    pub seed: u64,
    /// The requested maximum number of cases.
    pub max_cases: u64,
    /// The requested maximum trace length.
    pub max_trace_length: usize,
    /// Maximum integer value size used to bound unbounded roots.
    pub max_value_bits: Option<u64>,
    /// Passing, failing and discarded case counts.
    pub counts: ModelBasedTestCounts,
    /// Discarded cases grouped by reason, with their first case index.
    pub discarded_by: BTreeMap<ModelBasedTestDiscardReason, ModelBasedTestDiscardCount>,
    /// Native clause check-point accounting, excluding shrink replays.
    pub checks: ModelBasedTestChecks,
    /// The model's boundary partitions.
    pub partitions: Vec<ModelBoundaryPartition>,
    /// Coverage of the declared root partitions.
    pub partition_coverage: ModelBasedPartitionCoverage,
    /// Sampling provenance for every generated case, including discards.
    pub provenance: ModelBasedProvenance,
    /// One entry per declared operation.
    pub operations: Option<Vec<ModelOperationCoverageEntry>>,
    /// Operation coverage summary.
    pub coverage: Option<ModelBasedCoverage>,
    /// The FR-331 settlement of the selected clause.
    pub result: ModelBasedTestEvidence,
    /// The typed settlement cause, when one applies.
    pub cause: Option<ModelBasedTestCause>,
    /// The optional failing trace, shrunk and replayable against its model.
    pub counterexample: Option<ModelBasedCounterexample>,
    /// The evidence kind.
    pub evidence: ModelBasedTestEvidence,
}

/// Inputs for the single FR-752 model-based test entry.
#[derive(Clone)]
pub struct ModelBasedTestRequest<'a> {
    /// The selected checked clause. `None` is a request refusal.
    pub clause: Option<NodeKey>,
    /// Generator profile.
    pub profile: DefinitionRef,
    /// Deterministic generator seed.
    pub seed: u64,
    /// Maximum generated cases.
    pub max_cases: u64,
    /// Maximum generated trace length; required for a state clause.
    pub max_trace_length: Option<u64>,
    /// The `simulation.max_steps` in force, which cuts a longer trace length.
    pub max_steps: u64,
    /// Bound for roots without a finite declared domain.
    pub max_value_bits: Option<u64>,
    /// FR-120 model subject inputs; absent for a value clause.
    pub subject: Option<ModelBasedTestSubject<'a>>,
    /// Candidate bound for each model expansion.
    pub expansion: super::ExpansionLimits,
    /// Value normalization limits.
    pub normalization: fsl_semantics::model::accounting::ModelNormalizationLimits,
    /// Snapshot observation limits.
    pub observation: fsl_semantics::model::observation::ObservationLimits,
    /// Package emission limits.
    pub emit: fsl_package_base::EmitLimits,
    /// Reachability limits used by operation coverage.
    pub exploration: ExplorationLimits,
    /// Maximum positions in a generated trace.
    pub position_limit: u64,
}

/// FR-120 inputs for a clause over a state model.
#[derive(Clone)]
pub struct ModelBasedTestSubject<'a> {
    /// Selected domain packages.
    pub packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// Snapshot documents.
    pub snapshots: &'a fsl_semantics::model::observation::DocumentProvision,
    /// Initial snapshots.
    pub initial: Vec<fsl_semantics::model::observation::DocumentRef>,
    /// Finite population universes.
    pub universes: Vec<super::PopulationUniverse>,
}

/// Admission policy for each generated root (FR-752 "Partitions").
pub trait RootAdmission {
    /// Whether a value is admitted at a parameter root.
    ///
    /// # Errors
    /// The caller's bounds or storage stop the admission check.
    fn parameter(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop>;

    /// Whether a value is admitted at a field or initial-state root.
    ///
    /// # Errors
    /// The caller's bounds or storage stop the admission check.
    fn value(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop>;
}

/// The production admission policy for model-based test roots.
#[derive(Clone, Copy, Debug, Default)]
pub struct NativeAdmission;

impl RootAdmission for NativeAdmission {
    fn parameter(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        value_type.admits(value, bounds, storage)
    }

    fn value(
        &self,
        value_type: &ValueType,
        value: &Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<bool, Stop> {
        value_type.admits(value, bounds, storage)
    }
}

/// A whole-request refusal from the FR-752 entry, before any case runs.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("invalid model-based test request member {member}: {cause}")]
pub struct ModelBasedTestRefusal {
    /// The request member at fault.
    pub member: &'static str,
    /// Catalog code of the refusal.
    pub code: &'static str,
    /// Catalog cause under `code`.
    pub cause: &'static str,
    /// Original unbounded roots, when admission requires finite universes.
    pub details: Option<crate::simulation::RequiresBound>,
}

const INVALID_RUNTIME_INPUT: &str = "invalid_runtime_input";

fn refuse(member: &'static str, cause: &'static str) -> ModelBasedTestRefusal {
    ModelBasedTestRefusal {
        member,
        code: INVALID_RUNTIME_INPUT,
        cause,
        details: None,
    }
}

fn request_error(original: ModelBasedTestRefusal) -> ModelBasedTestError {
    ModelBasedTestError::RequestRefused(Box::new(original))
}

/// The error of a kernel stop that is not a reached bound: a cancellation
/// keeps its observed cause, and any other stop is kept as it is.
fn settled_stop(stop: Stop) -> ModelBasedTestError {
    match stop {
        Stop::Cancelled { cause } => request_error(cancelled(cause)),
        other => ModelBasedTestError::Stopped(Box::new(other)),
    }
}

/// A temporal evaluation's stop as the run's error: an interruption refuses the
/// request, a bound keeps its record for the run to settle `incomplete`.
fn settled_record(record: Box<StopRecord>) -> ModelBasedTestError {
    match record.cause {
        StopCause::Cancelled => request_error(cancelled(filament_exact::CancelCause::Requested)),
        StopCause::Deadline => request_error(cancelled(filament_exact::CancelCause::Deadline)),
        StopCause::ValueLimit
        | StopCause::StorageLimit
        | StopCause::SearchLimit
        | StopCause::LiveFrames
        | StopCause::InputLimit => {
            ModelBasedTestError::TemporalLetters(crate::temporal::LetterStop::Incomplete(record))
        }
    }
}

/// The empty-domain and unadmitted-subject refusals name `invalid_model_binding`.
fn refuse_binding(member: &'static str) -> ModelBasedTestRefusal {
    ModelBasedTestRefusal {
        member,
        code: "invalid_model_binding",
        cause: "malformed-declaration",
        details: None,
    }
}

#[implements("FR-752-AC-12")]
#[implements("FR-752-AC-25")]
fn entry_error(error: ModelBasedTestError) -> ModelBasedTestError {
    let refusal = match error {
        original @ ModelBasedTestError::RequestRefused(_) => return original,
        ModelBasedTestError::NotSimulated(crate::simulation::NotSimulated::RequiresBound(
            bounds,
        ))
        | ModelBasedTestError::Sample(ModelSampleError::NotSimulated(
            crate::simulation::NotSimulated::RequiresBound(bounds),
        )) => ModelBasedTestRefusal {
            member: "subject",
            code: "requires_bound",
            cause: "requires-bound",
            details: Some(bounds),
        },
        ModelBasedTestError::InvalidClause { .. } => refuse("clause", "unknown-member"),
        ModelBasedTestError::InvalidLimit { member } => refuse(member, "invalid-value"),
        ModelBasedTestError::MissingValueBits => refuse("max_value_bits", "missing-member"),
        ModelBasedTestError::UnknownValueBits => refuse("max_value_bits", "unknown-member"),
        ModelBasedTestError::ValueDomain { .. } => refuse_binding("clause"),
        ModelBasedTestError::NotSimulated(crate::simulation::NotSimulated::Extent(
            fsl_semantics::family::ClassifyFailure::Fault(original),
        ))
        | ModelBasedTestError::Sample(ModelSampleError::NotSimulated(
            crate::simulation::NotSimulated::Extent(fsl_semantics::family::ClassifyFailure::Fault(
                original,
            )),
        )) => return ModelBasedTestError::Fault(original),
        original => return original,
    };
    request_error(refusal)
}

/// FR-752's result record.
pub type ModelBasedTestRecord = ModelBasedTestResult;

/// The largest `max_cases`: FSpec FR-331's `Count`, 2^53 - 1, the range the
/// record writes it in (FR-190 "Refusals", FR-190-AC-9).
pub const MAX_CASES_COUNT: u64 = (1 << 53) - 1;

/// The admitted owner of the facts used by the single model-based entry.
#[derive(Clone)]
pub enum ModelBasedTestInput<'a> {
    /// An S4 source package.
    Source(Box<ModelCheckInput<'a>>),
    /// A model input prepared from admitted package facts and original supply.
    Package(&'a super::PackageModelInput<'a>),
}

impl ModelBasedTestInput<'_> {
    fn input(&self) -> ModelCheckInput<'_> {
        match self {
            Self::Source(input) => ModelCheckInput::clone(input),
            Self::Package(package) => package.input(),
        }
    }
}

/// FR-752's single public model-based test entry.
#[implements(
    "FSpec-FR-190-AC-9",
    "FSpec-FR-190-AC-29",
    "FSpec-FR-190-AC-37",
    "FR-752-AC-12"
)]
#[implements("FR-752-AC-23", "FR-752-AC-24", "FR-752-AC-25", "FR-752-AC-26")]
pub fn run_model_based_test(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    admission: &dyn RootAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestRecord, ModelBasedTestError> {
    run_model_based_test_with_evidence_mode(
        package,
        request,
        fsl_foundation::evidence::EvidenceMode::Checked,
        admission,
        ctx,
    )
}

/// Run the native tester with request-controlled exportable contract detail.
///
/// The concrete trace finding and its settlement are always retained. `Off`
/// skips only the additional contract execution detail.
#[implements("FR-752-AC-27")]
pub fn run_model_based_test_with_evidence_mode(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    admission: &dyn RootAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestRecord, ModelBasedTestError> {
    run_model_based_test_with_model(
        package,
        request,
        None,
        admission,
        None,
        evidence_mode.is_checked(),
        ctx,
    )
}

/// Run the native tester with opt-in CPU proposals for covered source subjects.
///
/// The returned proposal statistics describe scratch work. The test record,
/// including its coverage and counterexample, is settled by the native owner.
/// # Errors
/// Returns the same typed native admission or execution failures as
/// [`run_model_based_test`].
#[implements("FR-1074-AC-1", "FR-1074-AC-3")]
pub fn run_model_based_test_with_cpu_proposals(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    admission: &dyn RootAdmission,
    limits: SeededProposalLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelBasedTestRecord, SeededProposalStats), ModelBasedTestError> {
    run_model_based_test_with_proposals(package, request, admission, ProposalRun::new(limits), ctx)
}

/// Test the native proposer while observing successful scratch draws before release.
///
/// # Errors
/// Returns the native tester's typed failure, as the ordinary proposal entry does.
#[cfg(feature = "test-support")]
pub fn run_model_based_test_with_observed_proposals(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    admission: &dyn RootAdmission,
    limits: SeededProposalLimits,
    observer: std::sync::Arc<dyn Fn(u64) + Send + Sync>,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelBasedTestRecord, SeededProposalStats), ModelBasedTestError> {
    run_model_based_test_with_proposals(
        package,
        request,
        admission,
        ProposalRun::new(limits).with_observer(observer),
        ctx,
    )
}

fn run_model_based_test_with_proposals(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    admission: &dyn RootAdmission,
    proposals: ProposalRun,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelBasedTestRecord, SeededProposalStats), ModelBasedTestError> {
    let proposals = std::sync::Arc::new(proposals);
    let record = run_model_based_test_with_model(
        package,
        request,
        None,
        admission,
        Some(&proposals),
        true,
        ctx,
    )?;
    Ok((record, proposals.stats()))
}

/// Run the model-based test over the plan step's selected domain model.
///
/// # Errors
/// Preserves the selected model's admission failures and native tester errors.
#[implements("FR-753-AC-5", "FR-752-AC-12")]
pub fn run_model_based_test_in_model(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    model: &str,
    admission: &dyn RootAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestRecord, ModelBasedTestError> {
    run_model_based_test_with_model(package, request, Some(model), admission, None, true, ctx)
}

fn run_model_based_test_with_model(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    model: Option<&str>,
    admission: &dyn RootAdmission,
    proposals: Option<&std::sync::Arc<ProposalRun>>,
    include_contract_evidence: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestRecord, ModelBasedTestError> {
    run_model_based_test_with_model_and_guided(
        package,
        request,
        model,
        admission,
        proposals,
        include_contract_evidence,
        None,
        ctx,
    )
    .map(|(record, _)| record)
}

/// Run the ordinary model-based entry and, when requested, its guided suite on
/// the same admitted native model system.
#[implements("FR-1074-AC-6")]
pub fn run_model_based_test_with_guided(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
    admission: &dyn RootAdmission,
    guided: GuidedSuiteRequest<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        ModelBasedTestRecord,
        Option<Result<GuidedModelSuite, BoundedCoverageError>>,
    ),
    ModelBasedTestError,
> {
    run_model_based_test_with_model_and_guided(
        package,
        request,
        None,
        admission,
        None,
        evidence_mode.is_checked(),
        Some(&guided),
        ctx,
    )
}

fn run_model_based_test_with_model_and_guided(
    package: ModelBasedTestInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    model: Option<&str>,
    admission: &dyn RootAdmission,
    proposals: Option<&std::sync::Arc<ProposalRun>>,
    include_contract_evidence: bool,
    guided: Option<&GuidedSuiteRequest<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        ModelBasedTestRecord,
        Option<Result<GuidedModelSuite, BoundedCoverageError>>,
    ),
    ModelBasedTestError,
> {
    let (mut record, guided_result) = match &package {
        ModelBasedTestInput::Source(input) => {
            let source = source_owner(input).map_err(request_error)?;
            run_selected_clause(
                source,
                ModelCheckInput::clone(input),
                request,
                model,
                admission,
                proposals,
                include_contract_evidence,
                guided,
                ctx,
            )?
        }
        ModelBasedTestInput::Package(input) => {
            run_selected_package_clause(
                input,
                request,
                model,
                admission,
                include_contract_evidence,
                guided,
                ctx,
            )?
        }
    };
    record.clause_node.clone_from(&request.clause);
    let clause_node = record.clause_node.clone();
    if let Some(contract) = record
        .trace_evidence
        .as_mut()
        .and_then(|evidence| evidence.contract.as_mut())
    {
        let (declaring, name) = &contract.operation;
        let input = package.input();
        contract.claim = input
            .state_clauses
            .iter()
            .find(|clause| Some(&clause.identity) == clause_node.as_ref())
            .map(|clause| clause.claim.clone());
        contract.operation_anchor = input
            .contract_operation(declaring, name, ctx.bounds(), ctx.builder())
            .map_err(subject_error)?
            .map(|(anchor, _)| anchor);
    }
    Ok((record, guided_result))
}

fn request_identity<'r>(
    request: &'r ModelBasedTestRequest<'_>,
) -> Result<&'r NodeKey, ModelBasedTestRefusal> {
    let identity = request
        .clause
        .as_ref()
        .ok_or_else(|| refuse("clause", "missing-member"))?;
    if request.max_cases == 0 || request.max_cases > MAX_CASES_COUNT {
        return Err(refuse("max_cases", "invalid-value"));
    }
    if request
        .max_value_bits
        .is_some_and(|bits| !(1..=64).contains(&bits))
    {
        return Err(refuse("max_value_bits", "invalid-value"));
    }
    if request.max_trace_length == Some(0) {
        return Err(refuse("max_trace_length", "invalid-value"));
    }
    Ok(identity)
}

fn run_selected_package_clause(
    package: &super::PackageModelInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    model: Option<&str>,
    admission: &dyn RootAdmission,
    include_contract_evidence: bool,
    guided: Option<&GuidedSuiteRequest<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        ModelBasedTestRecord,
        Option<Result<GuidedModelSuite, BoundedCoverageError>>,
    ),
    ModelBasedTestError,
> {
    let selected = preparation::select(package, request, ctx.bounds(), ctx.builder())?;
    let prepared =
        package.prepared_model_based_target(request, &selected, ctx.bounds(), ctx.builder())?;
    let identity = request_identity(request).map_err(request_error)?;
    if let preparation::PreparedTarget::Value(target) = prepared {
        if request.subject.is_some() {
            return Err(request_error(refuse("subject", "unknown-member")));
        }
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(request_error(cancelled(cause)));
        }
        return run_model_based_value_function_entry(
            &target,
            identity,
            &request.profile,
            request.seed,
            request.max_cases,
            request
                .max_trace_length
                .map(|length| length.min(request.max_steps)),
            request.max_value_bits,
            request.expansion,
            request.exploration,
            request.position_limit,
            admission,
            ctx,
        )
        .map_err(entry_error)
        .map(|record| (record, None));
    }
    let frame = match selected {
        preparation::Selection::State { frame, .. } => frame,
        _ => None,
    };
    run_model_subject(
        package.input(),
        request,
        identity,
        frame,
        model,
        admission,
        None,
        include_contract_evidence,
        guided,
        ctx,
    )
}

#[implements("FR-752-AC-12")]
fn run_selected_clause(
    package: &fsl_package_base::CheckedPackage,
    input: ModelCheckInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    model: Option<&str>,
    admission: &dyn RootAdmission,
    proposals: Option<&std::sync::Arc<ProposalRun>>,
    include_contract_evidence: bool,
    guided: Option<&GuidedSuiteRequest<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        ModelBasedTestRecord,
        Option<Result<GuidedModelSuite, BoundedCoverageError>>,
    ),
    ModelBasedTestError,
> {
    let identity = request_identity(request).map_err(request_error)?;
    let declaring_packages =
        std::iter::once(package).chain(package.dependencies().values().map(std::sync::Arc::as_ref));
    // FSpec FR-190 selects the FR-322 state/frame identity. An operation
    // anchor is separate evidence, not this entry's clause selector.
    let frame = declaring_packages
        .clone()
        .find_map(|declaring| declaring.checked().operation_frame_by_identity(identity))
        .map(|frame| frame.operation())
        .filter(|operation| !operation.declaration().effect().is_empty());
    let is_state = frame.is_some()
        || declaring_packages.clone().any(|declaring| {
            state_clause_of(declaring.checked(), identity).is_some()
                || declaring
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .any(|clause| *clause.identity() == *identity)
        });
    // A value clause of a directly imported package runs over the package
    // that declares it.
    let value_package = std::iter::once(package)
        .chain(package.dependencies().values().map(|library| &**library))
        .find(|declaring| {
            declaring
                .checked()
                .functions()
                .callable_by_identity(identity)
                .is_some()
        });
    let is_value = value_package.is_some();
    if !is_state && !is_value {
        return Err(request_error(refuse("clause", "unknown-member")));
    }
    if is_state && request.max_trace_length.is_none() {
        return Err(request_error(refuse("max_trace_length", "missing-member")));
    }
    if is_state && request.subject.is_none() {
        return Err(request_error(refuse("subject", "missing-member")));
    }
    if !is_state && request.subject.is_some() {
        return Err(request_error(refuse("subject", "unknown-member")));
    }
    if request.max_trace_length == Some(0) {
        return Err(request_error(refuse("max_trace_length", "invalid-value")));
    }

    let max_trace_length = request
        .max_trace_length
        .map(|length| length.min(request.max_steps));
    if let Some(declaring) = value_package {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(request_error(cancelled(cause)));
        }
        let target = ValueTarget::source(declaring, identity, ctx.bounds(), ctx.builder())?
            .ok_or_else(|| request_error(refuse("clause", "unknown-member")))?;
        return run_model_based_value_function_entry(
            &target,
            identity,
            &request.profile,
            request.seed,
            request.max_cases,
            max_trace_length,
            request.max_value_bits,
            request.expansion,
            request.exploration,
            request.position_limit,
            admission,
            ctx,
        )
        .map_err(entry_error)
        .map(|record| (record, None));
    }

    run_model_subject(
        input,
        request,
        identity,
        frame.map(|operation| {
            (
                operation.declaring().clone(),
                operation.declaration().name().to_owned(),
            )
        }),
        model,
        admission,
        proposals,
        include_contract_evidence,
        guided,
        ctx,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "The source and package routes share their native admission and optional proposal execution."
)]
fn run_model_subject(
    input: ModelCheckInput<'_>,
    request: &ModelBasedTestRequest<'_>,
    identity: &NodeKey,
    frame: Option<(EffectiveId, String)>,
    model: Option<&str>,
    admission: &dyn RootAdmission,
    proposals: Option<&std::sync::Arc<ProposalRun>>,
    include_contract_evidence: bool,
    guided: Option<&GuidedSuiteRequest<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<
    (
        ModelBasedTestRecord,
        Option<Result<GuidedModelSuite, BoundedCoverageError>>,
    ),
    ModelBasedTestError,
> {
    let max_trace_length = request
        .max_trace_length
        .map(|length| length.min(request.max_steps));
    let step_cut = request
        .max_trace_length
        .is_some_and(|length| length > request.max_steps)
        .then_some(request.max_steps);
    let subject = request.subject.as_ref();
    let Some(subject) = subject else {
        return Err(request_error(refuse("subject", "missing-member")));
    };
    let simulation = ModelSimulationRequest {
        input,
        packages: subject.packages,
        snapshots: subject.snapshots,
        initial: subject.initial.clone(),
        universes: subject.universes.clone(),
        limits: crate::simulation::model::SubjectRunLimits {
            normalization: request.normalization,
            observation: request.observation,
            expansion: request.expansion,
            emit: request.emit,
        },
    };
    let mut system = match (model, subject.initial.is_empty()) {
        (Some(model), _) => ModelSystem::for_model_based_test_in_model(simulation, model, ctx),
        (None, true) => ModelSystem::new_for_initial_domain(simulation, ctx),
        (None, false) => ModelSystem::new(simulation, ctx),
    }
    .map_err(subject_error)?;
    if model.is_none() && !subject.initial.is_empty() && request.max_value_bits.is_none() {
        system.seeded_proposals = proposals.cloned();
    }
    let _initial_bits = if subject.initial.is_empty() {
        Some(
            install_value_bits(&system, request.max_value_bits, &[], true, ctx)
                .map_err(entry_error)?,
        )
    } else {
        None
    };
    if subject.initial.is_empty() {
        super::check_model_bounds(&system, request.position_limit, ctx)
            .map_err(|error| entry_error(ModelBasedTestError::NotSimulated(error)))?;
    }
    if let Some(cause) = ctx.bounds().cancel().cause() {
        return Err(request_error(cancelled(cause)));
    }
    if guided.is_some()
        && !concrete_coverage::supports_guided_subject(&system, ctx)
            .map_err(ModelBasedTestError::from)?
    {
        return Err(request_error(refuse("guided", "unsupported-subject")));
    }
    // A `frame` clause with no implementation binding has no contract-level
    // reading; a bound one is not selectable. A bound `postcondition` has no
    // implementation engine. Both settle before any case.
    let caseless = match frame {
        Some((declaring, name)) => {
            if system
                .input()
                .contract_operation(&declaring, &name, ctx.bounds(), ctx.builder())
                .map_err(subject_error)?
                .is_some_and(|(_, bound)| bound)
            {
                return Err(request_error(refuse("clause", "unknown-member")));
            }
            Some((name, ModelBasedTestCause::NoContractLevelReading))
        }
        None if bound_postcondition(&system, identity, ctx).map_err(subject_error)? => {
            let Some(name) = clause_name(&system, identity, ctx)? else {
                return Err(request_error(refuse("clause", "unknown-member")));
            };
            Some((name, ModelBasedTestCause::NoImplementationEngine))
        }
        None => None,
    };
    if let Some((name, cause)) = caseless {
        let max_trace_length = usize::try_from(max_trace_length.unwrap_or(1))
            .map_err(|_| request_error(refuse("max_trace_length", "invalid-value")))?;
        return Ok((
            caseless_record(
                ModelBasedRunLimits::for_run(
                    &system,
                    ctx,
                    request.position_limit,
                    request.exploration,
                ),
                name,
                &request.profile,
                request.seed,
                request.max_cases,
                max_trace_length,
                request.max_value_bits,
                ModelBasedTestEvidence::Unsupported,
                cause,
            ),
            None,
        ));
    }
    let guided_result = guided.map(|guided| {
        let candidate_cases = usize::try_from(request.max_cases)
            .map_err(|_| BoundedCoverageError::SuitePathLimit)?;
        run_guided_model_suite(
            &system,
            GuidedSuiteRequest {
                sampler: &request.profile,
                seed: request.seed,
                candidate_cases,
                window_cases: guided.window_cases,
                walk_horizon: guided.walk_horizon,
                coverage: guided.coverage,
                proposals: guided.proposals,
            },
            ctx,
        )
    });
    let guided_models = guided_result.as_ref().and_then(|suite| {
        suite
            .as_ref()
            .ok()
            .map(|suite| suite.selected_models.clone())
    });
    let result = run_model_based_test_with_system_and_admission(
        &system,
        identity,
        &request.profile,
        request.seed,
        request.max_cases,
        usize::try_from(max_trace_length.unwrap_or(1))
            .map_err(|_| request_error(refuse("max_trace_length", "invalid-value")))?,
        request.max_value_bits,
        request.position_limit,
        request.exploration,
        admission,
        step_cut,
        include_contract_evidence,
        guided_models,
        ctx,
    )
    .map_err(entry_error)?;
    Ok((result, guided_result))
}

/// Settle a selected generated walk through the ordinary effects path without
/// running the separate trace-replay checker.
#[implements("FR-1074-AC-4")]
pub(super) fn finish_selected_model_sample(
    system: &ModelSystem<'_>,
    view: ModelRunView<'_, '_>,
    trace: Trace<ModelTransition, ModelFinding>,
    omitted_clause: Option<NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelSampleError> {
    let effects = super::effects_of_with_omitted_clause(
        system,
        &trace,
        omitted_clause.as_ref(),
        view.initial_override.as_ref(),
        ctx,
    )?;
    let boundary_partitions = system
        .boundary_partitions(ctx)
        .map_err(NotSimulated::from)?;
    let initial_context = super::TraceInitial {
        root: view.initial_override.clone().map(std::sync::Arc::new),
        draw: trace
            .provenance
            .as_ref()
            .filter(|_| view.initial_override.is_some())
            .map(|p| (p.sampler.clone(), p.seed, p.trace)),
        max_states: None,
    };
    Ok(ModelTrace {
        initial_context,
        trace,
        effects,
        attempted: None,
        boundary_partitions,
    })
}

/// Whether `clause` is a `postcondition` of an operation with an FSpec
/// FR-353 implementation binding. Its goal reads the implementation's
/// outcomes, which this runner cannot produce, so it settles `unsupported`
/// and is not tested against the contract relation.
#[implements("FR-752-AC-25")]
fn bound_postcondition(
    system: &ModelSystem<'_>,
    clause: &NodeKey,
    ctx: &EvalContext<'_>,
) -> Result<bool, AdmissionFailure> {
    for (declaring, name) in system
        .contract_clauses()
        .into_iter()
        .filter(|found| {
            found.identity == *clause && found.kind == ContractClauseKind::Postcondition
        })
        .filter_map(|found| found.operation)
    {
        if system
            .input()
            .contract_operation(&declaring, &name, ctx.bounds(), ctx.builder())?
            .is_some_and(|(_, bound)| bound)
        {
            return Ok(true);
        }
    }
    Ok(false)
}

fn cancelled(source: filament_exact::CancelCause) -> ModelBasedTestRefusal {
    ModelBasedTestRefusal {
        member: "cancel",
        code: "cancelled",
        cause: match source {
            filament_exact::CancelCause::Deadline => "deadline",
            filament_exact::CancelCause::Requested => "cancelled",
        },
        details: None,
    }
}

/// FR-120's admission refusal for a subject the model system does not admit.
#[implements("FR-752-AC-25")]
fn subject_error(failure: AdmissionFailure) -> ModelBasedTestError {
    match failure {
        AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
            request_error(ModelBasedTestRefusal {
                member: "subject",
                code: record.catalog.code(),
                cause: record.catalog.cause(),
                details: None,
            })
        }
        AdmissionFailure::Fault(original) => ModelBasedTestError::Fault(original),
        AdmissionFailure::Stopped(stop) => settled_stop(stop),
        AdmissionFailure::Recorded(record) => match record.cause {
            StopCause::Cancelled => {
                request_error(cancelled(filament_exact::CancelCause::Requested))
            }
            StopCause::Deadline => request_error(cancelled(filament_exact::CancelCause::Deadline)),
            _ => record.into(),
        },
    }
}

impl ModelBasedTestResult {
    /// FR-301 process exit for the method result.
    #[must_use]
    pub const fn exit_code(&self) -> u8 {
        self.evidence.exit_code()
    }
}

/// A model-based run could not complete.
#[derive(Debug, thiserror::Error)]
pub enum ModelBasedTestError {
    /// The original authority, cache or evidence-construction invariant failed.
    #[error("model-based invariant failed: {0:?}")]
    Fault(filament_semantic_value::catalog::InternalFault),
    /// Request validation at the admitted native preparation boundary.
    #[error(transparent)]
    RequestRefused(Box<ModelBasedTestRefusal>),
    /// Original package temporal preparation failed before the trace oracle.
    #[error("package temporal clause {node}: {failure}", node = fsl_foundation::identity_text::node_for_message(&.node))]
    PackageClause {
        /// The selected clause's original identity.
        node: NodeKey,
        /// The original preparation refusal.
        failure: Box<super::PendingClauseForm>,
    },
    /// The selected temporal atom's original consuming-use projection refused.
    #[error("package temporal projection {node}: {failure}", node = fsl_foundation::identity_text::node_for_message(&.node))]
    PackageProjection {
        /// The selected clause's original identity.
        node: NodeKey,
        /// The original consuming-use refusal.
        failure: Box<fsl_package_read::BareUseProjectionRefusal>,
    },
    /// Original selected value-world preparation stopped.
    #[error("package value clause {node}: {failure}", node = fsl_foundation::identity_text::node_for_message(&.node))]
    PackageValueInput {
        /// The selected function's original identity.
        node: NodeKey,
        /// The original world preparation refusal.
        failure: Box<super::PendingPackageForm>,
    },
    /// Admission of the complete initial domain stopped.
    #[error(transparent)]
    InitialStates(#[from] crate::simulation::InitialStateRefusal),
    /// Trace generation or replay failed.
    #[error(transparent)]
    Sample(#[from] ModelSampleError),
    /// Counterexample shrinking or replay failed.
    #[error(transparent)]
    Shrink(#[from] ModelShrinkError),
    /// Reachability could not encode a model state.
    #[error(transparent)]
    Key(#[from] EncodingRefusal),
    /// Native evaluation of the target invariant was undetermined.
    #[error("the target invariant could not be decided")]
    InvariantUndetermined {
        /// The checked invariant name.
        clause: String,
    },
    /// The model could not evaluate the target invariant at a sampled state.
    #[error("native model expansion stopped while evaluating the target invariant")]
    Expansion(ExpansionFailure),
    /// Coverage input did not match the declared model operations.
    #[error("operation coverage input was inconsistent")]
    Coverage,
    /// Native evaluation of a checked value function failed before it
    /// produced an outcome.
    #[error(transparent)]
    ValueCall(#[from] CallFailure),
    /// A checked parameter has no finite generation domain under this run's
    /// size bound.
    #[error("the value clause parameter has no finite generation domain: {parameter}")]
    ValueDomain {
        /// The parameter name.
        parameter: String,
    },
    /// A model boundary partition's declared refusal value was admitted by
    /// the checked domain.
    #[error("native admission accepted a generated refusal partition for {parameter}")]
    OracleDisagreement {
        /// The parameter name.
        parameter: String,
    },
    /// The selected clause is absent or is not a state invariant.
    #[error("the selected clause is not a state invariant: {clause}")]
    InvalidClause {
        /// The requested clause name.
        clause: String,
    },
    /// A required unsigned request limit is outside its domain.
    #[error("the model-based request has an invalid limit: {member}")]
    InvalidLimit {
        /// The invalid request member.
        member: &'static str,
    },
    /// The request omitted the size bound required by an unbounded integer
    /// root.
    #[error("the model-based request is missing max_value_bits")]
    MissingValueBits,
    /// The request supplied a size bound but has no unbounded integer root.
    #[error("max_value_bits does not bound a generation root")]
    UnknownValueBits,
    /// The native generator cannot enumerate this class S root.
    #[error("size-bounded generation is unavailable for {node} at {path:?}", node = fsl_foundation::identity_text::node_for_message(&.node))]
    UnsupportedValueBound {
        /// Declaring node of the unavailable generation root.
        node: NodeKey,
        /// The root's FR-331 domain path within the declaration.
        path: Vec<u32>,
    },
    /// The checked clause is valid, but its native model-based semantics are
    /// awaiting the FR-752 contract/value ruling.
    #[error(
        "the checked clause kind is not supported by the model-based runner: {clause} ({kind})"
    )]
    UnsupportedClause {
        /// The checked clause name.
        clause: String,
        /// The checked clause kind.
        kind: String,
    },
    /// A retained value has no FR-181 typed form.
    #[error("a retained counterexample value has no typed canonical form")]
    Unspelled,
    /// A temporal clause could not be read through the model's native letters.
    #[error("the temporal clause could not be evaluated: {0}")]
    Temporal(#[from] crate::temporal::TemporalRefusal),
    /// The model could not construct native letters for the temporal clause.
    #[error("the temporal clause's native model letters could not be constructed: {0}")]
    ClauseLetters(#[from] super::LettersRefusal),
    /// A temporal clause could not be evaluated for the generated model trace.
    #[error("the temporal clause's native model letters stopped: {0:?}")]
    TemporalLetters(crate::temporal::LetterStop),
    /// A value or storage bound stopped a clause evaluation. The run settles
    /// `incomplete` at the reached bound.
    #[error("a bound stopped a clause evaluation: {0:?}")]
    Stopped(Box<Stop>),
    /// A checked clause returned an inconclusive outcome for a generated case.
    #[error("the selected clause was not decided for a generated case: {outcome}")]
    ClauseUndetermined {
        /// The selected clause name.
        clause: String,
        /// The typed outcome that did not decide the clause.
        outcome: String,
    },
    /// The model system could not derive the clause's model instances.
    #[error(transparent)]
    NotSimulated(#[from] crate::simulation::NotSimulated),
}

impl From<StopRecord> for ModelBasedTestError {
    fn from(record: StopRecord) -> Self {
        Self::Expansion(ExpansionFailure::Stopped(record))
    }
}

impl From<ExpansionFailure> for ModelBasedTestError {
    fn from(stop: ExpansionFailure) -> Self {
        Self::Expansion(stop)
    }
}

impl From<Stop> for ModelBasedTestError {
    fn from(stop: Stop) -> Self {
        Self::Stopped(Box::new(stop))
    }
}

/// A key or domain expansion failure as the run's error: a kernel stop stays
/// the stop; any other failure is the simulation refusal it already reads as.
impl From<super::ModelKeyExpansionError> for ModelBasedTestError {
    fn from(error: super::ModelKeyExpansionError) -> Self {
        match crate::simulation::NotSimulated::from(error) {
            crate::simulation::NotSimulated::Stopped(stop) => {
                Self::Expansion(ExpansionFailure::Stopped(stop))
            }
            other => Self::NotSimulated(other),
        }
    }
}

/// The package input failure of `node`; a preparation stop stays the run's stop.
fn package_input(node: &NodeKey, failure: super::PendingPackageForm) -> ModelBasedTestError {
    match failure {
        super::PendingPackageForm::Preparation(original) => match *original {
            fsl_package_read::input_preparation::InputPreparationFailure::Stop(stop) => stop.into(),
            original => ModelBasedTestError::PackageValueInput {
                node: node.clone(),
                failure: Box::new(super::PendingPackageForm::Preparation(Box::new(original))),
            },
        },
        failure => ModelBasedTestError::PackageValueInput {
            node: node.clone(),
            failure: Box::new(failure),
        },
    }
}

/// A bounded copy of a typed assignment.
fn copied_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<Vec<Value>, Stop> {
    values
        .iter()
        .map(|value| value.checked_copy(ctx.bounds(), ctx.builder()))
        .collect()
}

/// A bounded copy of a typed assignment, held under the run's storage.
fn boxed_values(values: &[Value], ctx: &EvalContext<'_>) -> Result<StorageBox<Vec<Value>>, Stop> {
    StorageBox::admitted(copied_values(values, ctx)?, ctx.bounds(), ctx.builder())
}

impl ModelBasedTestError {
    /// The FR-331 tool-failure defect this stop settles as, when it is one:
    /// FR-190 "Refusals" writes a run stopped by it as `failed`, never as a
    /// refusal of the request. State-model and value-clause runs share it.
    fn tool_failure_defect(&self) -> Option<ModelBasedTestDefect> {
        match self {
            Self::Shrink(ModelShrinkError::NotCounterexample) => {
                Some(ModelBasedTestDefect::InvalidShrink)
            }
            Self::OracleDisagreement { .. } => Some(ModelBasedTestDefect::OracleDisagreement),
            _ => None,
        }
    }
}

/// Run seeded model-based cases for the invariant named by clause.
///
/// The model expansion evaluates invariant bodies through FR-181. A failing
/// trace is minimized by the native model shrinker and every accepted
/// candidate is replayed before it is retained. The same model graph is
/// explored for operation reachability, independently of the sampled cases.
///
/// # Errors
///
/// Returns an error when sampling, native evaluation, replay, shrinking or
/// operation reachability cannot complete.
#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
pub fn run_model_based_state_invariant(
    system: &ModelSystem<'_>,
    clause: &str,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    run_model_based_state_invariant_with_value_bits(
        system,
        clause,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        None,
        position_limit,
        reachability_limits,
        ctx,
    )
}

/// Run an invariant model test with FR-190's optional size bound for
/// unbounded integer roots.
#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
pub fn run_model_based_state_invariant_with_value_bits(
    system: &ModelSystem<'_>,
    clause: &str,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    run_model_based_state_invariant_with_selected(
        system,
        clause,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        None,
        ctx,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "the model-based request also carries its optional guided selection"
)]
fn run_model_based_state_invariant_with_selected(
    system: &ModelSystem<'_>,
    clause: &str,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    selected: Option<Vec<ModelTrace>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    validate_limits(max_cases, max_trace_length)?;
    let _value_bits = install_value_bits(system, max_value_bits, &[], true, ctx)?;
    let valid_invariant = system
        .input()
        .state_clauses
        .iter()
        .any(|checked| checked.name == clause && checked.invariant);
    if !valid_invariant {
        return Err(ModelBasedTestError::InvalidClause {
            clause: clause.to_owned(),
        });
    }

    system.reset_value_bound_cuts();
    let detail = RefCell::new(None);
    run_model_based_with_oracle(
        system,
        clause,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        None,
        None,
        None,
        selected,
        &RunStops::default(),
        &detail,
        |trace, _, ctx| invariant_result(system, trace, clause, &detail, ctx),
        ctx,
    )
}

/// Run seeded model-based cases for one checked clause identity, selecting
/// the native state or temporal evaluator from the checked graph.
#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
pub fn run_model_based_test_with_system(
    system: &ModelSystem<'_>,
    identity: &NodeKey,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    run_model_based_test_with_value_bits(
        system,
        identity,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        None,
        position_limit,
        reachability_limits,
        ctx,
    )
}

/// Run a checked model clause with FR-190's optional unbounded-integer size
/// bound.
#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
pub fn run_model_based_test_with_value_bits(
    system: &ModelSystem<'_>,
    identity: &NodeKey,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    run_model_based_test_with_system_and_admission(
        system,
        identity,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        &NativeAdmission,
        None,
        true,
        None,
        ctx,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "the checked-system compatibility entry feeds the one FR-752 entry"
)]
#[implements("FR-752-AC-15")]
fn run_model_based_test_with_system_and_admission(
    system: &ModelSystem<'_>,
    identity: &NodeKey,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    admission: &dyn RootAdmission,
    step_cut: Option<u64>,
    include_contract_evidence: bool,
    guided_models: Option<Vec<ModelTrace>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let outcome = dispatch_model_based_test(
        system,
        identity,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        admission,
        step_cut,
        include_contract_evidence,
        guided_models,
        ctx,
    );
    if outcome.is_err() {
        if let Some(cause) = ctx.bounds().cancel().cause() {
            return Err(request_error(cancelled(cause)));
        }
    }
    let reached = match &outcome {
        Err(ModelBasedTestError::Expansion(stop)) => ReachedBound::of_expansion(ctx, system, stop),
        Err(ModelBasedTestError::Stopped(stop)) => ReachedBound::of_stop(ctx, stop),
        Err(ModelBasedTestError::TemporalLetters(crate::temporal::LetterStop::Incomplete(
            record,
        ))) => ReachedBound::of_record(record),
        _ => None,
    };
    if let Some(reached) = reached {
        if let Some(name) = clause_name(system, identity, ctx)? {
            return limit_record(
                Some(system),
                ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
                name,
                sampler,
                seed,
                max_cases,
                max_trace_length,
                max_value_bits,
                reached,
                ctx,
            );
        }
    }
    let Some(defect) = outcome
        .as_ref()
        .err()
        .and_then(ModelBasedTestError::tool_failure_defect)
    else {
        return outcome;
    };
    let Some(name) = clause_name(system, identity, ctx)? else {
        return outcome;
    };
    tool_failure_record(
        system,
        &name,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        defect,
        ctx,
    )
}

/// A bound a run reached: the limit, its configured value, the setting that
/// raises it and the cause an operation-coverage entry names for it.
struct ReachedBound {
    limit: ExpansionLimit,
    /// The name of the reached counter.
    counter: &'static str,
    value: u64,
    setting: String,
    stopped_by: ModelStoppedBy,
}

impl ReachedBound {
    /// The candidate bound of a model expansion.
    fn candidates(system: &ModelSystem<'_>) -> Self {
        let value = system.limits.max_candidates;
        Self {
            limit: ExpansionLimit::MaxCandidates,
            counter: "max_candidates",
            value,
            setting: Setting::ExpansionMaxCandidates.name().to_owned(),
            stopped_by: ModelOperationCoverageLimit::Candidates.stopped_by(u128::from(value)),
        }
    }

    /// The value or storage bound a kernel `stop` reached. `None` for a
    /// cancellation or a stop that is not a bound.
    fn of_stop(ctx: &EvalContext<'_>, stop: &filament_exact::Stop) -> Option<Self> {
        let record = ctx.portable_stop(stop.clone(), None).ok()?;
        Self::at(&record, ExpansionFailure::from_stop(stop.clone()).limit()?)
    }

    /// The value or storage bound a portable stop `record` names. `None` for an
    /// interruption or a stop whose setting names no such bound.
    fn of_record(record: &StopRecord) -> Option<Self> {
        Self::at(record, limit_of_setting(record.setting?)?)
    }

    fn at(record: &StopRecord, limit: ExpansionLimit) -> Option<Self> {
        let (setting, value) = (record.setting?, record.bound?);
        let name = match limit {
            ExpansionLimit::ValueLimit(kind) => kind.as_str(),
            ExpansionLimit::Storage(_) | ExpansionLimit::MaxCandidates => setting,
        };
        Some(Self {
            limit,
            counter: name,
            value,
            setting: setting.to_owned(),
            stopped_by: ModelStoppedBy::LimitReached {
                limit: name.to_owned(),
                value: u128::from(value),
                setting: setting.to_owned(),
            },
        })
    }

    /// The bound a stopped expansion reached; `None` when it stopped for
    /// another reason.
    fn of_expansion(
        ctx: &EvalContext<'_>,
        system: &ModelSystem<'_>,
        stop: &ExpansionFailure,
    ) -> Option<Self> {
        let _ = ctx;
        match stop.limit()? {
            ExpansionLimit::MaxCandidates => Some(Self::candidates(system)),
            ExpansionLimit::ValueLimit(_) | ExpansionLimit::Storage(_) => {
                Self::of_record(stop.stop_record()?)
            }
        }
    }
}

/// The value or storage bound that the setting `setting` raises.
fn limit_of_setting(setting: &str) -> Option<ExpansionLimit> {
    const KINDS: [LimitKind; 9] = [
        LimitKind::IntegerBits,
        LimitKind::DecimalDigits,
        LimitKind::ScaleExpansion,
        LimitKind::TextInputBytes,
        LimitKind::TextScalars,
        LimitKind::NormalizedScalars,
        LimitKind::UnitEdges,
        LimitKind::ValueOccurrences,
        LimitKind::LiveOccurrences,
    ];
    const CLASSES: [StorageClass; 5] = [
        StorageClass::Workspace,
        StorageClass::Builder,
        StorageClass::Pending,
        StorageClass::Retained,
        StorageClass::Cache,
    ];
    KINDS
        .into_iter()
        .find(|kind| limit_setting(*kind) == setting)
        .map(ExpansionLimit::ValueLimit)
        .or_else(|| {
            CLASSES
                .into_iter()
                .map(ExpansionLimit::Storage)
                .find(|limit| limit.limit_name() == setting)
        })
}

/// The checked name of the clause or value function `identity` selects.
fn clause_name(
    system: &ModelSystem<'_>,
    identity: &NodeKey,
    ctx: &EvalContext<'_>,
) -> Result<Option<String>, Stop> {
    if let Some(clause) = system
        .input()
        .state_clauses
        .iter()
        .find(|clause| clause.identity == *identity)
    {
        return Ok(Some(clause.name.clone()));
    }
    if let Some(package) = system.input().package_owner() {
        use fsl_package_read::analysis_view::AnalysisView;
        for row in package.package().clause_names() {
            let key = package
                .package()
                .node_key(&row.declaration, ctx.bounds(), ctx.builder())?;
            if key.as_ref() == Some(identity) {
                return Ok(Some(row.name.to_string()));
            }
        }
    }
    let Some(package) = system.source_package() else {
        return Ok(None);
    };
    let graph = package.checked();
    Ok(state_clause_of(graph, identity)
        .map(|clause| clause.name().to_owned())
        .or_else(|| {
            graph
                .temporal_clauses()
                .iter()
                .find(|clause| *clause.identity() == *identity)
                .map(|clause| clause.clause().name().to_owned())
        })
        .or_else(|| {
            graph
                .functions()
                .function_by_identity(identity)
                .map(|function| function.name().to_owned())
        }))
}

#[allow(
    clippy::too_many_arguments,
    reason = "the checked-system compatibility entry feeds the one FR-752 entry"
)]
fn dispatch_model_based_test(
    system: &ModelSystem<'_>,
    identity: &NodeKey,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    admission: &dyn RootAdmission,
    step_cut: Option<u64>,
    include_contract_evidence: bool,
    guided_models: Option<Vec<ModelTrace>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    if let Some(checked) = system
        .input()
        .state_clauses
        .iter()
        .find(|clause| clause.identity == *identity)
    {
        validate_limits(max_cases, max_trace_length)?;
        if checked.invariant {
            return run_model_based_state_invariant_with_selected(
                system,
                &checked.name,
                sampler,
                seed,
                max_cases,
                max_trace_length,
                max_value_bits,
                position_limit,
                reachability_limits,
                guided_models,
                ctx,
            );
        }
        let contract = system
            .contract_clauses()
            .into_iter()
            .find(|contract| contract.identity == *identity)
            .ok_or_else(|| ModelBasedTestError::InvalidClause {
                clause: checked.name.clone(),
            })?;
        let _value_bits = install_value_bits(system, max_value_bits, &[], true, ctx)?;
        return run_model_based_contract_clause(
            system,
            &contract,
            sampler,
            seed,
            max_cases,
            max_trace_length,
            max_value_bits,
            position_limit,
            reachability_limits,
            admission,
            include_contract_evidence,
            guided_models,
            ctx,
        );
    }
    let temporal = if let Some(package) = system.input().package_owner() {
        package.prepared_temporal_target(identity, position_limit, ctx.bounds(), ctx.builder())?
    } else {
        system
            .source_package()
            .and_then(|package| {
                package
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .find(|clause| *clause.identity() == *identity)
            })
            .map(TemporalTarget::Source)
    };
    if let Some(clause) = temporal {
        validate_limits(max_cases, max_trace_length)?;
        let _value_bits = install_value_bits(system, max_value_bits, &[], true, ctx)?;
        return run_model_based_temporal_clause(
            system,
            &clause,
            sampler,
            seed,
            max_cases,
            max_trace_length,
            max_value_bits,
            position_limit,
            reachability_limits,
            step_cut,
            guided_models,
            ctx,
        );
    }
    let package = system
        .source_package()
        .ok_or_else(|| ModelBasedTestError::InvalidClause {
            clause: format!("{identity:?}"),
        })?;
    if let Some(function) = ValueTarget::source(package, identity, ctx.bounds(), ctx.builder())? {
        validate_case_limit(max_cases)?;
        let parameter_types = function
            .parameters()
            .map(|(_, value_type)| value_type.checked_copy(ctx.bounds(), ctx.builder()))
            .collect::<Result<Vec<_>, Stop>>()?;
        let _value_bits = install_value_bits(system, max_value_bits, &parameter_types, false, ctx)?;
        return run_model_based_value_function(
            identity,
            &function,
            sampler,
            seed,
            max_cases,
            max_trace_length,
            max_value_bits,
            ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
            admission,
            ctx,
        );
    }
    Err(ModelBasedTestError::InvalidClause {
        clause: format!("{identity:?}"),
    })
}

fn validate_limits(max_cases: u64, max_trace_length: usize) -> Result<(), ModelBasedTestError> {
    validate_case_limit(max_cases)?;
    if max_trace_length == 0 {
        return Err(ModelBasedTestError::InvalidLimit {
            member: "max_trace_length",
        });
    }
    Ok(())
}

fn validate_case_limit(max_cases: u64) -> Result<(), ModelBasedTestError> {
    if max_cases == 0 || max_cases > MAX_CASES_COUNT {
        return Err(ModelBasedTestError::InvalidLimit {
            member: "max_cases",
        });
    }
    Ok(())
}

/// `2^bits - 1`, saturating at `u128::MAX`.
fn size_magnitude(bits: u64) -> u128 {
    u32::try_from(bits)
        .ok()
        .and_then(|shift| 1_u128.checked_shl(shift))
        .map_or(u128::MAX, |power| power - 1)
}

/// The number of integers of at most `bits` magnitude bits and a sign.
fn size_domain_count(bits: u64) -> u128 {
    size_magnitude(bits.saturating_add(1))
}

fn discard_counts() -> BTreeMap<ModelBasedTestDiscardReason, ModelBasedTestDiscardCount> {
    [
        ModelBasedTestDiscardReason::DomainRefusal,
        ModelBasedTestDiscardReason::PreconditionFalse,
        ModelBasedTestDiscardReason::InvariantFalse,
        ModelBasedTestDiscardReason::NoCheckPoint,
    ]
    .into_iter()
    .map(|reason| (reason, ModelBasedTestDiscardCount::default()))
    .collect()
}

fn partition_coverage(partitions: &[ModelBoundaryPartition]) -> ModelBasedPartitionCoverage {
    let mut uncovered = BTreeMap::new();
    for partition in partitions {
        let reason = match &partition.status {
            Some(ModelPartitionStatus::Covered { .. } | ModelPartitionStatus::Refused { .. }) => {
                continue;
            }
            Some(ModelPartitionStatus::Uncovered { reason, .. }) => match reason {
                ModelPartitionUncoveredReason::PreconditionFalse => "precondition-false",
                ModelPartitionUncoveredReason::Unreachable => "unreachable",
                ModelPartitionUncoveredReason::UnreachableWithinBound => "unreachable-within-bound",
                ModelPartitionUncoveredReason::NotGenerated => "not-generated",
                ModelPartitionUncoveredReason::Undetermined { .. } => "undetermined",
            },
            None => "not-generated",
        };
        *uncovered.entry(reason.to_owned()).or_insert(0) += 1;
    }
    ModelBasedPartitionCoverage {
        status: if uncovered.is_empty() {
            ModelOperationCoverageSummaryStatus::Complete
        } else {
            ModelOperationCoverageSummaryStatus::Partial
        },
        uncovered,
    }
}

/// Admit the longest boundary string of each text root against the normalized
/// scalar bound before any of them is built, including the refusal value, and
/// poll cancellation.
fn prepare_text_roots<'a>(
    roots: impl IntoIterator<Item = &'a ValueType>,
    ctx: &EvalContext<'_>,
) -> Result<(), Stop> {
    for root in roots {
        if let ValueType::Text(text) = root {
            ctx.bounds().poll()?;
            let needed = text.max().saturating_add(1);
            let bound = ctx.bounds().limits().normalized_scalars;
            if needed > bound {
                return Err(Stop::ValueLimit {
                    limit: filament_exact::LimitKind::NormalizedScalars,
                    bound,
                    needed: filament_exact::Needed::Exact(needed),
                });
            }
        }
    }
    Ok(())
}

/// The record of a run that settles `incomplete` at a reached limit: no case
/// counts, and every operation's coverage undetermined by that limit.
#[allow(
    clippy::too_many_arguments,
    reason = "the existing internal run inputs"
)]
#[implements("FR-752-AC-13")]
fn limit_record(
    model: Option<&ModelSystem<'_>>,
    limits: ModelBasedRunLimits,
    clause: String,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    reached: ReachedBound,
    ctx: &EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let ReachedBound {
        limit,
        value,
        setting,
        stopped_by,
        ..
    } = reached;
    let cause = ModelBasedTestCause::LimitReached {
        limit,
        value,
        setting,
    };
    let record = caseless_record(
        limits,
        clause,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        ModelBasedTestEvidence::Incomplete,
        cause,
    );
    undetermined_coverage(record, model, stopped_by, ctx)
}

#[implements("FR-752-AC-13", "FR-752-AC-22")]
fn undetermined_coverage(
    mut record: ModelBasedTestResult,
    model: Option<&ModelSystem<'_>>,
    stopped_by: ModelStoppedBy,
    ctx: &EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let operations = model.map(|system| {
        system
            .operations()
            .into_iter()
            .map(|(_, name, identity)| ModelOperationCoverageEntry {
                operation: ModelOperation {
                    identity: identity.to_owned(),
                    name: name.to_owned(),
                },
                status: super::ModelOperationCoverageStatus::NotCovered {
                    reason: ModelOperationCoverageReason::Undetermined {
                        stopped_by: stopped_by.clone(),
                    },
                },
            })
            .collect::<Vec<_>>()
    });
    let coverage = operations.as_ref().map(|entries| ModelBasedCoverage {
        status: if entries.is_empty() {
            ModelOperationCoverageSummaryStatus::Complete
        } else {
            ModelOperationCoverageSummaryStatus::Partial
        },
        uncovered: if entries.is_empty() {
            BTreeMap::new()
        } else {
            BTreeMap::from([(
                ModelOperationCoverageReasonKind::Undetermined,
                entries.len(),
            )])
        },
    });
    record.state_model = model.is_some();
    record.provenance.size_bounded = match model {
        Some(system) => model_size_bounded_roots(system, record.max_value_bits, ctx)?,
        None => Vec::new(),
    };
    record.operations = operations;
    record.coverage = coverage;
    Ok(record)
}

/// A record that settles with no case: zero counts, empty arrays and no
/// coverage exploration. It is a state model's.
#[allow(
    clippy::too_many_arguments,
    reason = "the existing internal run inputs"
)]
fn caseless_record(
    limits: ModelBasedRunLimits,
    clause: String,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    result: ModelBasedTestEvidence,
    cause: ModelBasedTestCause,
) -> ModelBasedTestResult {
    ModelBasedTestResult {
        state_model: true,
        assignment: None,
        clause_node: None,
        retained: None,
        trace_evidence: None,
        undefined: None,
        limits,
        clause,
        profile: sampler.clone(),
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        counts: ModelBasedTestCounts::default(),
        discarded_by: discard_counts(),
        checks: ModelBasedTestChecks::default(),
        partition_coverage: partition_coverage(&[]),
        partitions: Vec::new(),
        provenance: ModelBasedProvenance {
            max_value_bits,
            size_bounded: Vec::new(),
            value_bound_cuts: ModelBasedValueBoundCuts::default(),
            cases: Vec::new(),
        },
        operations: None,
        coverage: None,
        result,
        evidence: result,
        cause: Some(cause),
        counterexample: None,
    }
}

/// The record of a value-clause run a tool defect stopped: `failed` with the
/// `tool-failure` cause, and no case.
#[allow(
    clippy::too_many_arguments,
    reason = "the tool-failure record preserves the exact request limits"
)]
#[implements("FSpec-FR-190-AC-35")]
fn value_tool_failure_record(
    limits: ModelBasedRunLimits,
    clause: String,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    defect: ModelBasedTestDefect,
) -> ModelBasedTestResult {
    let mut record = caseless_record(
        limits,
        clause,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        ModelBasedTestEvidence::Failed,
        ModelBasedTestCause::ToolFailure { defect },
    );
    record.state_model = false;
    record
}

fn model_size_bounded_roots(
    system: &ModelSystem<'_>,
    max_value_bits: Option<u64>,
    ctx: &EvalContext<'_>,
) -> Result<Vec<ModelBasedSizeBoundedRoot>, super::ModelKeyExpansionError> {
    let Some(bits) = max_value_bits else {
        return Ok(Vec::new());
    };
    Ok(system
        .member_domains(super::MemberDomainView::ModelBasedTest, ctx)?
        .into_iter()
        .filter(|(_, _, value_type)| matches!(value_type, ValueType::Integer))
        .map(|(node, path, value_type)| ModelBasedSizeBoundedRoot {
            node,
            path,
            measures: size_measures(&value_type),
            values: size_domain_count(bits).to_string(),
        })
        .collect())
}

fn validate_value_bound<'a>(
    parameters: impl Iterator<Item = &'a ValueType>,
    max_value_bits: Option<u64>,
) -> Result<(), ModelBasedTestError> {
    let requires = parameters
        .into_iter()
        .any(|ty| matches!(ty, ValueType::Integer));
    match (requires, max_value_bits) {
        (true, None) => Err(ModelBasedTestError::MissingValueBits),
        (false, Some(_)) => Err(ModelBasedTestError::UnknownValueBits),
        (_, Some(bits)) if !(1..=64).contains(&bits) => Err(ModelBasedTestError::InvalidLimit {
            member: "max_value_bits",
        }),
        _ => Ok(()),
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
#[implements("FR-752-AC-15", "FR-752-AC-9", "FR-752-AC-10")]
#[implements("FR-1039-AC-20")]
fn run_model_based_value_function_entry(
    function: &ValueTarget<'_>,
    identity: &NodeKey,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: Option<u64>,
    max_value_bits: Option<u64>,
    expansion: super::ExpansionLimits,
    exploration: ExplorationLimits,
    position_limit: u64,
    admission: &dyn RootAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestRecord, ModelBasedTestError> {
    validate_case_limit(max_cases)?;
    let name = function.name().to_owned();
    validate_value_bound(function.parameters().map(|(_, ty)| ty), max_value_bits)?;
    let limits = ModelBasedRunLimits {
        values: *ctx.bounds().limits(),
        expansion,
        exploration,
        positions: position_limit,
    };
    let trace_length = usize::try_from(max_trace_length.unwrap_or(0)).map_err(|_| {
        ModelBasedTestError::InvalidLimit {
            member: "max_trace_length",
        }
    })?;
    if let Err(stop) = prepare_text_roots(function.parameters().map(|(_, ty)| ty), ctx) {
        return match ReachedBound::of_stop(ctx, &stop) {
            Some(reached) => limit_record(
                None,
                limits,
                name,
                sampler,
                seed,
                max_cases,
                trace_length,
                max_value_bits,
                reached,
                ctx,
            ),
            None => Err(settled_stop(stop)),
        };
    }
    match run_model_based_value_function(
        identity,
        function,
        sampler,
        seed,
        max_cases,
        trace_length,
        max_value_bits,
        limits,
        admission,
        ctx,
    ) {
        Err(ModelBasedTestError::Stopped(stop)) => match ReachedBound::of_stop(ctx, &stop) {
            Some(reached) => limit_record(
                None,
                limits,
                name,
                sampler,
                seed,
                max_cases,
                trace_length,
                max_value_bits,
                reached,
                ctx,
            ),
            None => Err(settled_stop(*stop)),
        },
        Err(error) => match error.tool_failure_defect() {
            Some(defect) => Ok(value_tool_failure_record(
                limits,
                name,
                sampler,
                seed,
                max_cases,
                trace_length,
                max_value_bits,
                defect,
            )),
            None => Err(error),
        },
        result => result,
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the model-based value-function run threads the model, checked package, function and its run parameters"
)]
#[implements("FR-752-AC-9", "FR-752-AC-10")]
fn run_model_based_value_function(
    identity: &NodeKey,
    function: &ValueTarget<'_>,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    run_limits: ModelBasedRunLimits,
    admission: &dyn RootAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let name = function.name().to_owned();
    let qualified_name = QualifiedName::unqualified(name.clone(), ctx.bounds(), ctx.builder())
        .map_err(|error| match error {
            fsl_foundation::QualifiedNameError::Stopped(stop) => stop.into(),
            fsl_foundation::QualifiedNameError::Invalid(_) => ModelBasedTestError::InvalidClause {
                clause: name.clone(),
            },
        })?;
    let mut domains = Vec::with_capacity(function.parameter_count());
    let mut text_cache = super::domain::TextCache::default();
    let types = function.types();
    let orders = BTreeMap::new();
    let mut partitions = Vec::new();
    for (index, (parameter, value_type)) in function.parameters().enumerate() {
        let bits = max_value_bits.and_then(|bits| u8::try_from(bits).ok());
        // A Clock reference is a place of an admitted object: a bare function
        // parameter has no population or declaration table to range it over,
        // and `&[]` would enumerate only its absence, so it is refused.
        if !super::domain::clock_reference_paths(value_type, types, ctx)?.is_empty() {
            return Err(ModelBasedTestError::ValueDomain {
                parameter: parameter.clone(),
            });
        }
        let value_domain = || ModelBasedTestError::ValueDomain {
            parameter: parameter.clone(),
        };
        let domain = Domain::of_bounded(value_type, &[], types, &orders, bits, ctx)?
            .ok_or_else(value_domain)?;
        if domain.len_with_cache(&mut text_cache, ctx)? == 0 {
            return Err(value_domain());
        }
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let path = vec![u32::try_from(index).map_err(|_| value_domain())?];
        let boundaries: Vec<_> = if let ValueType::Int(interval) = value_type {
            let one = Integer::one();
            let bound =
                StorageBox::admitted(interval.checked_copy(bounds, storage)?, bounds, storage)?;
            let (lower, upper) = (interval.lower(), interval.upper());
            let values = [
                (
                    super::ModelBoundaryKind::LowerRefusal,
                    super::integer_arithmetic(IntegerArithmetic::Subtract(lower, &one), ctx)?,
                ),
                (
                    super::ModelBoundaryKind::LowerEndpoint,
                    lower.checked_copy(bounds, storage)?,
                ),
                (
                    super::ModelBoundaryKind::UpperEndpoint,
                    upper.checked_copy(bounds, storage)?,
                ),
                (
                    super::ModelBoundaryKind::UpperRefusal,
                    super::integer_arithmetic(IntegerArithmetic::Add(upper, &one), ctx)?,
                ),
            ];
            values
                .into_iter()
                .map(|(kind, value)| (kind, value, None, None, bound.clone()))
                .collect()
        } else if matches!(value_type, ValueType::Integer) {
            let bits = max_value_bits.ok_or(ModelBasedTestError::MissingValueBits)?;
            let magnitude = i128::try_from(size_magnitude(bits)).map_err(|_| {
                ModelBasedTestError::InvalidLimit {
                    member: "max_value_bits",
                }
            })?;
            let magnitude = Integer::from(magnitude);
            let lower = super::integer_arithmetic(IntegerArithmetic::Negate(&magnitude), ctx)?;
            let bound = StorageBox::admitted(
                IntegerInterval::construct(
                    lower.checked_copy(bounds, storage)?,
                    magnitude.checked_copy(bounds, storage)?,
                    bounds,
                    storage,
                )?,
                bounds,
                storage,
            )?;
            [
                (super::ModelBoundaryKind::SizeLeast, Integer::zero()),
                (super::ModelBoundaryKind::SizeUnit, Integer::from(-1_i64)),
                (super::ModelBoundaryKind::SizeUnit, Integer::one()),
                (super::ModelBoundaryKind::SizeExtremeLow, lower),
                (super::ModelBoundaryKind::SizeExtremeHigh, magnitude),
            ]
            .into_iter()
            .map(|(kind, value)| (kind, value, None, None, bound.clone()))
            .collect()
        } else if let ValueType::Text(text_type) = value_type {
            let bound = StorageBox::admitted(
                IntegerInterval::construct(
                    Integer::from(text_type.min()),
                    Integer::from(text_type.max()),
                    bounds,
                    storage,
                )?,
                bounds,
                storage,
            )?;
            super::text_boundary_specs(text_type, bounds, storage)?
                .into_iter()
                .map(|(kind, length, text)| {
                    let profile = Some(text_type.profile());
                    (
                        kind,
                        Integer::from(length),
                        Some(text),
                        profile,
                        bound.clone(),
                    )
                })
                .collect()
        } else {
            Vec::new()
        };
        for (kind, value, text_value, text_profile, bound) in boundaries {
            partitions.push((
                index,
                parameter.clone(),
                value_type.checked_copy(bounds, storage)?,
                ModelBoundaryPartition {
                    node: identity.clone(),
                    path: path.clone(),
                    domain: bound,
                    kind,
                    value: StorageBox::admitted(value, bounds, storage)?,
                    text_value,
                    text_profile,
                    status: None,
                },
            ));
        }
        domains.push(domain);
    }

    let mut counts = ModelBasedTestCounts::default();
    let mut discarded_by = discard_counts();
    let mut checks = ModelBasedTestChecks::default();
    let mut provenance = Vec::new();
    let mut generated_partitions: Vec<_> = partitions
        .iter()
        .map(|(_, _, _, partition)| {
            let mut partition = partition.clone();
            partition.status = Some(ModelPartitionStatus::Uncovered {
                reason: ModelPartitionUncoveredReason::NotGenerated,
                bounds: Vec::new(),
            });
            partition
        })
        .collect();
    let mut counterexample = None;
    let mut counterexample_disposition: Option<CaseFailure> = None;
    let mut case_index = 0_u64;

    for (partition_index, (parameter_index, parameter, value_type, partition)) in
        partitions.iter().enumerate()
    {
        if case_index >= max_cases {
            break;
        }
        let refusal = matches!(
            partition.kind,
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal
        );
        let mut assignment = domains
            .iter()
            .map(|domain| {
                domain
                    .nth_with_cache(0, &mut text_cache, ctx)?
                    .ok_or_else(|| ModelBasedTestError::ValueDomain {
                        parameter: parameter.clone(),
                    })
            })
            .collect::<Result<Vec<_>, _>>()?;
        let partition_value = if refusal {
            Some(value_partition_refusal(partition, ctx)?.ok_or_else(|| {
                ModelBasedTestError::ValueDomain {
                    parameter: parameter.clone(),
                }
            })?)
        } else {
            Some(value_partition_native(partition, ctx)?.ok_or_else(|| {
                ModelBasedTestError::ValueDomain {
                    parameter: parameter.clone(),
                }
            })?)
        };
        if let Some(value) = &partition_value {
            assignment[*parameter_index] = value.checked_copy(ctx.bounds(), ctx.builder())?;
        }
        counts.generated = counts.generated.saturating_add(1);
        provenance.push(ModelBasedCaseProvenance {
            sample: None,
            assignment: partition_value
                .as_ref()
                .map(|_| boxed_values(&assignment, ctx))
                .transpose()?,
            max_value_bits,
        });

        let admitted = match &partition_value {
            Some(value) => admission.parameter(value_type, value, ctx.bounds(), ctx.builder())?,
            None => false,
        };
        match partition.kind {
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal => {
                if admitted {
                    return Err(ModelBasedTestError::OracleDisagreement {
                        parameter: parameter.clone(),
                    });
                }
                record_discard(
                    &mut counts,
                    &mut discarded_by,
                    ModelBasedTestDiscardReason::DomainRefusal,
                    case_index,
                );
                generated_partitions[partition_index].status =
                    Some(ModelPartitionStatus::Refused {
                        first_case: case_index,
                    });
            }
            super::ModelBoundaryKind::LowerEndpoint
            | super::ModelBoundaryKind::UpperEndpoint
            | super::ModelBoundaryKind::SizeLeast
            | super::ModelBoundaryKind::SizeUnit
            | super::ModelBoundaryKind::SizeExtremeLow
            | super::ModelBoundaryKind::SizeExtremeHigh
            | super::ModelBoundaryKind::Empty
            | super::ModelBoundaryKind::Singleton
            | super::ModelBoundaryKind::Normalization => {
                if !admitted {
                    return Err(ModelBasedTestError::OracleDisagreement {
                        parameter: parameter.clone(),
                    });
                }
                let outcome = value_function_result(function, &qualified_name, &assignment, ctx)?;
                checks.evaluated += 1;
                if matches!(outcome, CaseResult::Pass | CaseResult::Fail(_)) {
                    cover_value_partitions(
                        ctx,
                        &assignment,
                        &mut generated_partitions,
                        case_index,
                    )?;
                }
                match outcome {
                    CaseResult::Pass => counts.passing = counts.passing.saturating_add(1),
                    CaseResult::Discard(reason) => {
                        record_discard(&mut counts, &mut discarded_by, reason, case_index)
                    }
                    CaseResult::Fail(disposition) => {
                        counts.failing = counts.failing.saturating_add(1);
                        counterexample_disposition = Some(disposition);
                        let shrunk = shrink_value_assignment(
                            function,
                            &qualified_name,
                            &domains,
                            &assignment,
                            &mut text_cache,
                            ctx,
                        )?;
                        counterexample = Some(ModelBasedCounterexample::ValueAssignment(
                            StorageBox::admitted(shrunk, ctx.bounds(), ctx.builder())?,
                        ));
                        case_index = case_index.saturating_add(1);
                        break;
                    }
                }
            }
        }
        case_index = case_index.saturating_add(1);
    }

    while case_index < max_cases && counterexample.is_none() {
        let mut assignment = Vec::with_capacity(domains.len());
        for (parameter_index, ((parameter, _), domain)) in
            function.parameters().zip(&domains).enumerate()
        {
            let count = domain
                .exact_len_with_cache(&mut text_cache, ctx)?
                .ok_or_else(|| ModelBasedTestError::ValueDomain {
                    parameter: parameter.clone(),
                })?;
            let (index, _) = crate::simulation::choice::choose_integer(
                ChoicePoint {
                    seed,
                    trace: case_index,
                    step: 0,
                    choice: u32::try_from(parameter_index).unwrap_or(u32::MAX),
                },
                &count,
                ctx.bounds(),
                ctx.builder(),
            )?
            .ok_or_else(|| ModelBasedTestError::ValueDomain {
                parameter: parameter.clone(),
            })?;
            assignment.push(
                domain
                    .nth_exact_with_cache(&index, &mut text_cache, ctx)?
                    .ok_or_else(|| ModelBasedTestError::ValueDomain {
                        parameter: parameter.clone(),
                    })?,
            );
        }
        counts.generated = counts.generated.saturating_add(1);
        provenance.push(ModelBasedCaseProvenance {
            sample: None,
            assignment: Some(boxed_values(&assignment, ctx)?),
            max_value_bits,
        });
        let outcome = value_function_result(function, &qualified_name, &assignment, ctx)?;
        if matches!(outcome, CaseResult::Pass | CaseResult::Fail(_)) {
            cover_value_partitions(ctx, &assignment, &mut generated_partitions, case_index)?;
        }
        match outcome {
            CaseResult::Pass => counts.passing = counts.passing.saturating_add(1),
            CaseResult::Discard(reason) => {
                record_discard(&mut counts, &mut discarded_by, reason, case_index)
            }
            CaseResult::Fail(disposition) => {
                counts.failing = counts.failing.saturating_add(1);
                counterexample_disposition = Some(disposition);
                let shrunk = shrink_value_assignment(
                    function,
                    &qualified_name,
                    &domains,
                    &assignment,
                    &mut text_cache,
                    ctx,
                )?;
                counterexample = Some(ModelBasedCounterexample::ValueAssignment(
                    StorageBox::admitted(shrunk, ctx.bounds(), ctx.builder())?,
                ));
            }
        }
        checks.evaluated += 1;
        case_index = case_index.saturating_add(1);
    }

    let evidence = if counterexample.is_some() {
        ModelBasedTestEvidence::Refuted
    } else if counts.passing == 0 {
        ModelBasedTestEvidence::Inconclusive
    } else {
        ModelBasedTestEvidence::Tested
    };
    let cause = (evidence == ModelBasedTestEvidence::Inconclusive)
        .then_some(ModelBasedTestCause::NoEvaluatedCase);
    let size_bounded = function
        .parameters()
        .enumerate()
        .filter_map(|(index, (_, value_type))| {
            if !matches!(value_type, ValueType::Integer) {
                return None;
            }
            Some(ModelBasedSizeBoundedRoot {
                node: identity.clone(),
                path: vec![u32::try_from(index).ok()?],
                measures: size_measures(value_type),
                values: size_domain_count(max_value_bits?).to_string(),
            })
        })
        .collect();
    let undefined = match &counterexample {
        Some(ModelBasedCounterexample::ValueAssignment(values))
            if counterexample_disposition == Some(CaseFailure::UndefinedEvaluation) =>
        {
            Some(value_undefined(function, &qualified_name, values, ctx)?)
        }
        _ => None,
    };
    let assignment = match &counterexample {
        Some(ModelBasedCounterexample::ValueAssignment(values)) => {
            Some(function.typed_assignment(values)?)
        }
        _ => None,
    };
    Ok(ModelBasedTestResult {
        state_model: false,
        assignment,
        clause_node: None,
        retained: counterexample_disposition.map(CaseFailure::retained),
        trace_evidence: None,
        undefined,
        limits: run_limits,
        clause: name,
        profile: sampler.clone(),
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        counts,
        discarded_by,
        checks,
        partition_coverage: partition_coverage(&generated_partitions),
        partitions: generated_partitions,
        provenance: ModelBasedProvenance {
            max_value_bits,
            size_bounded,
            value_bound_cuts: ModelBasedValueBoundCuts::default(),
            cases: provenance,
        },
        operations: None,
        coverage: None,
        result: evidence,
        cause,
        counterexample,
        evidence,
    })
}

fn record_discard(
    counts: &mut ModelBasedTestCounts,
    discarded_by: &mut BTreeMap<ModelBasedTestDiscardReason, ModelBasedTestDiscardCount>,
    reason: ModelBasedTestDiscardReason,
    case_index: u64,
) {
    counts.discarded = counts.discarded.saturating_add(1);
    let entry = discarded_by.entry(reason).or_default();
    entry.count = entry.count.saturating_add(1);
    entry.first_case.get_or_insert(case_index);
}

fn value_function_result(
    target: &ValueTarget<'_>,
    function: &QualifiedName,
    assignment: &[Value],
    ctx: &mut EvalContext<'_>,
) -> Result<CaseResult, ModelBasedTestError> {
    let evaluation = target.evaluate(function, assignment, ctx)?;
    Ok(match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true))) => CaseResult::Pass,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(false))) => {
            CaseResult::Fail(CaseFailure::ValueFalse)
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(_))))
        | FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(_)) => {
            CaseResult::Fail(CaseFailure::UndefinedEvaluation)
        }
        FamilyOutcome::Evaluated(Outcome::Stopped(
            stop @ (Stop::ValueLimit { .. } | Stop::Cancelled { .. } | Stop::Physical(_)),
        )) => return Err(settled_stop(stop)),
        outcome => {
            return Err(ModelBasedTestError::ClauseUndetermined {
                clause: function.render_double_colon(),
                outcome: format!("{outcome:?}"),
            });
        }
    })
}

/// Where `function` has no value at `assignment`, and why.
fn value_undefined(
    target: &ValueTarget<'_>,
    function: &QualifiedName,
    assignment: &[Value],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedUndefined, ModelBasedTestError> {
    let evaluation = target.evaluate(function, assignment, ctx)?;
    let cause = match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
            reason,
        )))) => crate::temporal::UndefinedCause::Kernel(reason),
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
            crate::temporal::UndefinedCause::Family(cause.undefined_record())
        }
        _ => return Err(ModelBasedTestError::Unspelled),
    };
    Ok(ModelBasedUndefined {
        locus: evaluation
            .location
            .as_ref()
            .and_then(|location| target.locus(location))
            .ok_or(ModelBasedTestError::Unspelled)?,
        cause,
    })
}

#[implements("FR-752-AC-9", "FR-752-AC-10")]
fn shrink_value_assignment(
    target: &ValueTarget<'_>,
    function: &QualifiedName,
    domains: &[Domain],
    assignment: &[Value],
    text_cache: &mut super::domain::TextCache,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<Value>, ModelBasedTestError> {
    let CaseResult::Fail(disposition) = value_function_result(target, function, assignment, ctx)?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    let mut minimized = copied_values(assignment, ctx)?;
    loop {
        let mut changed = false;
        for (parameter, domain) in domains.iter().enumerate() {
            while let Some(current) =
                domain.index_of_with_cache(&minimized[parameter], text_cache, ctx)?
            {
                if current == 0 {
                    break;
                }
                let candidate = domain
                    .nth_with_cache(current - 1, text_cache, ctx)?
                    .ok_or_else(|| ModelBasedTestError::ValueDomain {
                        parameter: parameter.to_string(),
                    })?;
                let mut reduced = copied_values(&minimized, ctx)?;
                reduced[parameter] = candidate;
                match value_function_result(target, function, &reduced, ctx)? {
                    CaseResult::Fail(candidate_disposition)
                        if candidate_disposition == disposition =>
                    {
                        minimized = reduced;
                        changed = true;
                    }
                    CaseResult::Fail(_) | CaseResult::Pass | CaseResult::Discard(_) => break,
                }
            }
        }
        if !changed {
            break;
        }
    }
    Ok(minimized)
}

#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
#[implements("FR-1039-AC-20")]
fn run_model_based_temporal_clause(
    system: &ModelSystem<'_>,
    clause: &TemporalTarget<'_>,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    step_cut: Option<u64>,
    selected: Option<Vec<ModelTrace>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    system.reset_value_bound_cuts();
    let detail = RefCell::new(None);
    run_model_based_with_oracle(
        system,
        clause.clause().name(),
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        None,
        None,
        step_cut,
        selected,
        &RunStops::default(),
        &detail,
        |trace, truncated, ctx| temporal_result(system, clause, trace, truncated, &detail, ctx),
        ctx,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
fn run_model_based_contract_clause(
    system: &ModelSystem<'_>,
    clause: &ContractClause,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    admission: &dyn RootAdmission,
    include_contract_evidence: bool,
    selected: Option<Vec<ModelTrace>>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let identity = clause.identity.clone();
    system.reset_value_bound_cuts();
    if let Err(stop) =
        prepare_text_roots(system.rooted_domains(ctx)?.iter().map(|(_, _, ty)| ty), ctx)
    {
        let Some(reached) = ReachedBound::of_stop(ctx, &stop) else {
            return Err(settled_stop(stop));
        };
        return limit_record(
            Some(system),
            ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
            clause.name.clone(),
            sampler,
            seed,
            max_cases,
            max_trace_length,
            max_value_bits,
            reached,
            ctx,
        );
    }
    let stops = RunStops::default();
    let detail = RefCell::new(None);
    let partitions = match contract_partition_cases(
        system,
        clause,
        max_trace_length,
        reachability_limits,
        admission,
        &stops,
        ctx,
    ) {
        Ok(partitions) => partitions,
        Err(error) => match error.tool_failure_defect() {
            Some(defect) => {
                return tool_failure_record(
                    system,
                    &clause.name,
                    sampler,
                    seed,
                    max_cases,
                    max_trace_length,
                    max_value_bits,
                    position_limit,
                    reachability_limits,
                    defect,
                    ctx,
                );
            }
            None => return Err(error),
        },
    };
    run_model_based_with_oracle(
        system,
        &clause.name,
        sampler,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        position_limit,
        reachability_limits,
        Some(identity.clone()),
        Some(partitions),
        None,
        selected,
        &stops,
        &detail,
        |trace, _, ctx| {
            contract_result(
                system,
                clause,
                &identity,
                trace,
                &stops,
                &detail,
                include_contract_evidence,
                ctx,
            )
        },
        ctx,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "these are the model-based request inputs"
)]
#[implements(
    "FR-752-AC-13",
    "FR-752-AC-17",
    "FR-752-AC-18",
    "FR-752-AC-19",
    "FR-752-AC-20"
)]
#[implements("FR-752-AC-22")]
fn run_model_based_with_oracle<F>(
    system: &ModelSystem<'_>,
    clause: &str,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    omitted_clause: Option<NodeKey>,
    partition_cases: Option<Vec<PartitionRunCase>>,
    step_cut: Option<u64>,
    selected_traces: Option<Vec<ModelTrace>>,
    stops: &RunStops,
    detail: &RefCell<Option<ModelBasedTraceEvidence>>,
    mut oracle: F,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError>
where
    F: FnMut(&ModelTrace, bool, &mut EvalContext<'_>) -> Result<CaseResult, ModelBasedTestError>,
{
    let outcome = (|| {
        if let Err(stop) =
            prepare_text_roots(system.rooted_domains(ctx)?.iter().map(|(_, _, ty)| ty), ctx)
        {
            let Some(reached) = ReachedBound::of_stop(ctx, &stop) else {
                return Err(settled_stop(stop));
            };
            return limit_record(
                Some(system),
                ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
                clause.to_owned(),
                sampler,
                seed,
                max_cases,
                max_trace_length,
                max_value_bits,
                reached,
                ctx,
            );
        }
        let mut generated_cases = Vec::new();
        let mut partitions = match partition_cases.as_ref() {
            Some(cases) => cases.iter().map(|case| case.partition.clone()).collect(),
            None => system.boundary_partitions(ctx)?,
        };
        let mut provenance = Vec::new();
        let mut counts = ModelBasedTestCounts::default();
        let mut checks = ModelBasedTestChecks::default();
        let mut discarded_by = discard_counts();
        let mut counterexample = None;
        let mut counterexample_disposition: Option<CaseFailure> = None;
        let mut trace_evidence = None;
        let mut cut_by_steps = None;

        let mut case_index = 0_u64;
        for mut partition_case in partition_cases.unwrap_or_default() {
            if partition_case.trace.is_none() && partition_case.discard.is_none() {
                record_partition(&mut partitions, partition_case.partition);
                continue;
            }
            if case_index >= max_cases {
                partition_case.partition.status = Some(ModelPartitionStatus::Uncovered {
                    reason: ModelPartitionUncoveredReason::NotGenerated,
                    bounds: Vec::new(),
                });
                record_partition(&mut partitions, partition_case.partition);
                continue;
            }
            let current_case = case_index;
            case_index = case_index.saturating_add(1);
            counts.generated = counts.generated.saturating_add(1);
            provenance.push(ModelBasedCaseProvenance {
                sample: None,
                assignment: None,
                max_value_bits,
            });
            if let Some(reason) = partition_case.discard {
                if reason == ModelBasedTestDiscardReason::DomainRefusal {
                    partition_case.partition.status = Some(ModelPartitionStatus::Refused {
                        first_case: current_case,
                    });
                }
                record_discard(&mut counts, &mut discarded_by, reason, current_case);
                record_partition(&mut partitions, partition_case.partition);
                continue;
            }
            if let Some(trace) = partition_case.trace {
                add_trace_checks(
                    system,
                    clause,
                    &trace,
                    omitted_clause.as_ref(),
                    &mut checks,
                    stops,
                    ctx,
                )?;
                // A partition trace belongs to a contract clause, whose checks
                // each read one step, so it is never read as truncated.
                let result = oracle(&trace, false, ctx)?;
                if matches!(result, CaseResult::Pass | CaseResult::Fail(_)) {
                    cover_trace_partitions(
                        system,
                        &trace,
                        &mut partitions,
                        current_case,
                        omitted_clause.as_ref(),
                        ctx,
                    )?;
                }
                partition_case.partition.status = match result {
                    CaseResult::Pass | CaseResult::Fail(_) => Some(ModelPartitionStatus::Covered {
                        first_case: current_case,
                    }),
                    CaseResult::Discard(ModelBasedTestDiscardReason::PreconditionFalse) => {
                        Some(ModelPartitionStatus::Uncovered {
                            reason: ModelPartitionUncoveredReason::PreconditionFalse,
                            bounds: Vec::new(),
                        })
                    }
                    CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint) => {
                        Some(ModelPartitionStatus::Uncovered {
                            reason: ModelPartitionUncoveredReason::NotGenerated,
                            bounds: Vec::new(),
                        })
                    }
                    CaseResult::Discard(_) => partition_case.partition.status.clone(),
                };
                match result {
                    CaseResult::Pass => {
                        generated_cases.push(case_for(&trace, current_case));
                        counts.passing = counts.passing.saturating_add(1);
                    }
                    CaseResult::Discard(reason) => {
                        record_discard(&mut counts, &mut discarded_by, reason, current_case);
                    }
                    CaseResult::Fail(disposition) => {
                        generated_cases.push(case_for(&trace, current_case));
                        counts.failing = counts.failing.saturating_add(1);
                        let mut error = None;
                        let minimized = shrink_model_trace_with_omitted_clause(
                            system,
                            &trace,
                            omitted_clause.clone(),
                            |candidate, ctx| match oracle(candidate, false, ctx) {
                                Ok(CaseResult::Fail(candidate_disposition)) => {
                                    candidate_disposition == disposition
                                }
                                Ok(CaseResult::Pass | CaseResult::Discard(_)) => false,
                                Err(run_error) => {
                                    error = Some(run_error);
                                    false
                                }
                            },
                            ctx,
                        )?;
                        if let Some(run_error) = error {
                            return Err(run_error);
                        }
                        oracle(&minimized, false, ctx)?;
                        trace_evidence = detail.take();
                        counterexample_disposition = Some(disposition);
                        counterexample = Some(ModelBasedCounterexample::Trace(Box::new(minimized)));
                    }
                }
                record_partition(&mut partitions, partition_case.partition);
            } else {
                record_partition(&mut partitions, partition_case.partition);
            }
        }

        let first_sampled_case = case_index;
        let guided_candidates = selected_traces.is_some();
        let mut selected_traces = selected_traces.map(std::collections::VecDeque::from);
        let mut proposals = proposals::ProposalCursor::new(
            system,
            sampler,
            seed,
            position_limit,
            max_trace_length,
            omitted_clause.as_ref(),
        );
        while case_index < max_cases && counterexample.is_none() {
            let selected_trace = match selected_traces.as_mut() {
                Some(selected) => selected.pop_front(),
                None => None,
            };
            if guided_candidates && selected_trace.is_none() {
                break;
            }
            let current_case = selected_trace
                .as_ref()
                .and_then(|trace| trace.trace.provenance.as_ref())
                .map_or(case_index, |provenance| provenance.trace);
            let proposal =
                (!guided_candidates).then(|| proposals.next(current_case, max_cases, ctx));
            case_index = case_index.saturating_add(1);
            counts.generated = counts.generated.saturating_add(1);
            let mut trace = match selected_trace {
                Some(trace) => trace,
                None => sample_model_with_omitted_clause(
                    system,
                    position_limit,
                    sampler,
                    (seed, current_case),
                    max_trace_length,
                    omitted_clause.clone(),
                    ctx,
                )?,
            };
            if let Some(proposal) = proposal {
                proposals.confirm(proposal, &trace.trace);
            }
            trace.initial_context.max_states = Some(reachability_limits.max_states);
            if let Some(sample) = &trace.trace.provenance {
                provenance.push(ModelBasedCaseProvenance {
                    sample: Some(sample.clone()),
                    assignment: None,
                    max_value_bits,
                });
            }
            for partition in &trace.boundary_partitions {
                if !partitions.iter().any(|existing: &ModelBoundaryPartition| {
                    existing.node == partition.node
                        && existing.path == partition.path
                        && existing.kind == partition.kind
                        && existing.value == partition.value
                        && existing.text_value == partition.text_value
                }) {
                    partitions.push(partition.clone());
                }
            }
            let truncated = sampled_truncation(
                system,
                &trace,
                omitted_clause.as_ref(),
                max_trace_length,
                step_cut.is_some(),
                stops,
                ctx,
            )?;
            if truncated && trace.trace.steps.len() >= max_trace_length {
                cut_by_steps = step_cut;
            }
            add_trace_checks(
                system,
                clause,
                &trace,
                omitted_clause.as_ref(),
                &mut checks,
                stops,
                ctx,
            )?;
            let outcome = oracle(&trace, truncated, ctx)?;
            if matches!(outcome, CaseResult::Pass | CaseResult::Fail(_)) {
                cover_trace_partitions(
                    system,
                    &trace,
                    &mut partitions,
                    current_case,
                    omitted_clause.as_ref(),
                    ctx,
                )?;
            }
            match outcome {
                CaseResult::Pass => {
                    generated_cases.push(case_for(&trace, current_case));
                    counts.passing = counts.passing.saturating_add(1);
                }
                CaseResult::Discard(reason) => {
                    counts.discarded = counts.discarded.saturating_add(1);
                    let entry = discarded_by.entry(reason).or_default();
                    entry.count = entry.count.saturating_add(1);
                    entry.first_case.get_or_insert(current_case);
                }
                CaseResult::Fail(disposition) => {
                    generated_cases.push(case_for(&trace, current_case));
                    counts.failing = counts.failing.saturating_add(1);
                    let mut error = None;
                    let minimized = shrink_model_trace_with_omitted_clause(
                        system,
                        &trace,
                        omitted_clause.clone(),
                        |candidate, ctx| match oracle(
                            candidate,
                            truncated || stopped_short(candidate, max_trace_length),
                            ctx,
                        ) {
                            Ok(CaseResult::Fail(candidate_disposition)) => {
                                candidate_disposition == disposition
                            }
                            Ok(CaseResult::Pass | CaseResult::Discard(_)) => false,
                            Err(run_error) => {
                                error = Some(run_error);
                                false
                            }
                        },
                        ctx,
                    )?;
                    if let Some(run_error) = error {
                        return Err(run_error);
                    }
                    oracle(
                        &minimized,
                        truncated || stopped_short(&minimized, max_trace_length),
                        ctx,
                    )?;
                    trace_evidence = detail.take();
                    counterexample_disposition = Some(disposition);
                    counterexample = Some(ModelBasedCounterexample::Trace(Box::new(minimized)));
                    break;
                }
            }
        }

        let declared: Vec<ModelOperation> = system
            .operations()
            .into_iter()
            .map(|(_, name, identity)| ModelOperation {
                identity: identity.to_owned(),
                name: name.to_owned(),
            })
            .collect();
        let (reachability, coverage_stop) =
            operation_reachability(system, max_trace_length, reachability_limits, ctx)?;
        // A retained counterexample stands on its own replay; without one, a run
        // that reached a bound has not tested the clause.
        if counterexample.is_none() {
            if let Some(stop) = stops.reached.borrow().clone().or(coverage_stop) {
                return Err(ModelBasedTestError::Expansion(stop));
            }
        }
        let operation_coverage =
            model_operation_coverage(&declared, &generated_cases, &reachability)
                .ok_or(ModelBasedTestError::Coverage)?;
        let (evidence, cause) = if counterexample.is_some() {
            (ModelBasedTestEvidence::Refuted, None)
        } else if let Some(value) = cut_by_steps {
            (
                ModelBasedTestEvidence::Incomplete,
                Some(ModelBasedTestCause::TraceStepLimit { value }),
            )
        } else if counts.passing == 0 {
            (
                ModelBasedTestEvidence::Inconclusive,
                Some(ModelBasedTestCause::NoEvaluatedCase),
            )
        } else {
            (ModelBasedTestEvidence::Tested, None)
        };
        // Read before the search for `first`, which expands states again and
        // may meet states the run never did.
        let value_bound_cuts = system.value_bound_cuts();
        let first_cut = first_value_bound_cut(
            system,
            max_trace_length,
            reachability_limits,
            Some(&SampledCases {
                max_states: reachability_limits.max_states,
                sampler,
                seed,
                cases: first_sampled_case..counts.generated,
                position_limit,
                omitted_clause: omitted_clause.as_ref(),
            }),
            ctx,
        )?;

        Ok(ModelBasedTestResult {
            state_model: true,
            assignment: None,
            clause_node: None,
            retained: counterexample_disposition.map(CaseFailure::retained),
            trace_evidence,
            undefined: None,
            limits: ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
            clause: clause.to_owned(),
            profile: sampler.clone(),
            seed,
            max_cases,
            max_trace_length,
            max_value_bits,
            counts,
            discarded_by,
            checks,
            partition_coverage: partition_coverage(&partitions),
            partitions,
            provenance: ModelBasedProvenance {
                max_value_bits,
                size_bounded: model_size_bounded_roots(system, max_value_bits, ctx)?,
                value_bound_cuts: ModelBasedValueBoundCuts {
                    count: u64::try_from(value_bound_cuts.len()).unwrap_or(u64::MAX),
                    first: first_cut,
                    entries: value_bound_cuts,
                },
                cases: provenance,
            },
            operations: Some(operation_coverage.operations.clone()),
            coverage: Some(ModelBasedCoverage {
                status: operation_coverage.status,
                uncovered: operation_coverage.uncovered,
            }),
            evidence,
            result: evidence,
            cause,
            counterexample,
        })
    })();
    match outcome {
        Err(ModelBasedTestError::InitialStates(
            crate::simulation::InitialStateRefusal::OverBudget(value),
        )) => undetermined_coverage(
            caseless_record(
                ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
                clause.to_owned(),
                sampler,
                seed,
                max_cases,
                max_trace_length,
                max_value_bits,
                ModelBasedTestEvidence::Incomplete,
                ModelBasedTestCause::InitialStateLimit {
                    value: u64::try_from(value).unwrap_or(u64::MAX),
                },
            ),
            Some(system),
            ModelOperationCoverageLimit::States
                .stopped_by(u128::try_from(value).unwrap_or(u128::MAX)),
            ctx,
        ),
        other => other,
    }
}

fn cover_value_partitions(
    ctx: &EvalContext<'_>,
    assignment: &[Value],
    partitions: &mut [ModelBoundaryPartition],
    case: u64,
) -> Result<(), Stop> {
    for partition in partitions {
        if matches!(
            partition.status,
            Some(ModelPartitionStatus::Covered { .. } | ModelPartitionStatus::Refused { .. })
        ) || matches!(
            partition.kind,
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal
        ) {
            continue;
        }
        let [position] = partition.path.as_slice() else {
            continue;
        };
        let Some(value) = usize::try_from(*position)
            .ok()
            .and_then(|position| assignment.get(position))
        else {
            continue;
        };
        if value_partition_has_value(ctx, partition, value)? {
            partition.status = Some(ModelPartitionStatus::Covered { first_case: case });
        }
    }
    Ok(())
}

fn record_partition(
    partitions: &mut Vec<ModelBoundaryPartition>,
    partition: ModelBoundaryPartition,
) {
    if let Some(existing) = partitions.iter_mut().find(|existing| {
        existing.node == partition.node
            && existing.path == partition.path
            && existing.kind == partition.kind
            && existing.value == partition.value
            && existing.text_value == partition.text_value
    }) {
        if !matches!(existing.status, Some(ModelPartitionStatus::Covered { .. })) {
            *existing = partition;
        }
    } else {
        partitions.push(partition);
    }
}

#[implements("FR-752-AC-22")]
fn cover_trace_partitions(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    partitions: &mut [ModelBoundaryPartition],
    case: u64,
    omitted: Option<&NodeKey>,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ModelBasedTestError> {
    for partition in partitions.iter_mut() {
        if matches!(
            partition.status,
            Some(ModelPartitionStatus::Covered { .. } | ModelPartitionStatus::Refused { .. })
        ) || matches!(
            partition.kind,
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal
        ) {
            continue;
        }
        let Some((operation, parameter)) = partition_operation(system, partition, ctx)? else {
            continue;
        };
        let Some(expected) =
            value_partition_native(partition, ctx)?.and_then(|value| super::value_json(&value))
        else {
            continue;
        };
        if trace.trace.steps.iter().any(|step| {
            step.transition.operation() == operation
                && step
                    .transition
                    .arguments()
                    .get(parameter)
                    .and_then(|argument| serde_json::from_str::<serde_json::Value>(argument).ok())
                    .is_some_and(|value| value == expected)
        }) {
            partition.status = Some(ModelPartitionStatus::Covered { first_case: case });
        }
    }
    let mut candidates = Vec::new();
    for (index, partition) in partitions.iter().enumerate() {
        if matches!(
            partition.status,
            Some(ModelPartitionStatus::Covered { .. } | ModelPartitionStatus::Refused { .. })
        ) || matches!(
            partition.kind,
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal
        ) {
            continue;
        }
        if let Some(field) = partition_field_key(system, partition, ctx)? {
            candidates.push((index, field));
        }
    }
    if candidates.is_empty() {
        return Ok(());
    }
    let Some((_, states)) = super::rebuild_model_trace(
        system,
        &trace.trace.initial,
        &trace.trace.steps,
        trace.trace.provenance.as_ref(),
        omitted,
        &trace.initial_context,
        ctx,
    )?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    for (index, field) in candidates {
        for state in &states {
            if state_has_field_value(ctx, state, &field, &partitions[index])? {
                partitions[index].status = Some(ModelPartitionStatus::Covered { first_case: case });
                break;
            }
        }
    }
    Ok(())
}

#[implements("FR-752-AC-22")]
fn add_trace_checks(
    system: &ModelSystem<'_>,
    clause: &str,
    trace: &ModelTrace,
    identity: Option<&NodeKey>,
    checks: &mut ModelBasedTestChecks,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<(), ModelBasedTestError> {
    let Some(identity) = identity else {
        let invariant = system
            .input()
            .state_clauses
            .iter()
            .any(|selected| selected.name == clause && selected.invariant);
        checks.evaluated += if invariant {
            u64::try_from(trace.trace.steps.len())
                .unwrap_or(u64::MAX)
                .saturating_add(1)
        } else {
            1
        };
        return Ok(());
    };
    let contract = system
        .contract_clauses()
        .into_iter()
        .find(|contract| contract.identity == *identity)
        .ok_or_else(|| ModelBasedTestError::InvalidClause {
            clause: clause.to_owned(),
        })?;
    let Some((_, states)) = super::rebuild_model_trace(
        system,
        &trace.trace.initial,
        &trace.trace.steps,
        trace.trace.provenance.as_ref(),
        Some(identity),
        &trace.initial_context,
        ctx,
    )?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    let Some((declaring, name)) = &contract.operation else {
        return Err(ModelBasedTestError::InvalidClause {
            clause: clause.to_owned(),
        });
    };
    let operation = system
        .operation_text(declaring.clone(), name)
        .ok_or_else(|| ModelBasedTestError::InvalidClause {
            clause: clause.to_owned(),
        })?;
    for (index, state) in states.iter().enumerate() {
        let points = match contract.kind {
            ContractClauseKind::Precondition => stops
                .within(system.precondition_cases(state, identity.clone(), ctx))?
                .map_or(0, |cases| cases.len()),
            ContractClauseKind::Postcondition => usize::from(
                trace
                    .trace
                    .steps
                    .get(index)
                    .is_some_and(|step| step.transition.operation() == operation),
            ),
            ContractClauseKind::Invariant => 1,
        };
        let points = u64::try_from(points).unwrap_or(u64::MAX);
        if points == 0 {
            continue;
        }
        if has_false_invariant(system, state, ctx)? {
            *checks
                .skipped
                .entry(ModelBasedTestDiscardReason::InvariantFalse)
                .or_default() += points;
        } else {
            checks.evaluated += points;
        }
    }
    Ok(())
}

#[implements("FR-752-AC-20", "FSpec-FR-485-AC-4")]
#[implements("FR-752-AC-22")]
fn contract_result(
    system: &ModelSystem<'_>,
    clause: &ContractClause,
    identity: &NodeKey,
    trace: &ModelTrace,
    stops: &RunStops,
    detail: &RefCell<Option<ModelBasedTraceEvidence>>,
    include_contract_evidence: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<CaseResult, ModelBasedTestError> {
    detail.replace(None);
    let Some((_, states)) = super::rebuild_model_trace(
        system,
        &trace.trace.initial,
        &trace.trace.steps,
        trace.trace.provenance.as_ref(),
        Some(identity),
        &trace.initial_context,
        ctx,
    )?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    let (declaring, operation) =
        clause
            .operation
            .as_ref()
            .ok_or_else(|| ModelBasedTestError::InvalidClause {
                clause: clause.name.clone(),
            })?;
    let operation_text = system
        .operation_text(declaring.clone(), operation)
        .ok_or_else(|| ModelBasedTestError::InvalidClause {
            clause: clause.name.clone(),
        })?;
    if clause.kind == ContractClauseKind::Precondition {
        let mut evaluated = false;
        let mut skipped = false;
        let mut undefined = false;
        for state in &states {
            let Some(cases) =
                stops.within(system.precondition_cases(state, identity.clone(), ctx))?
            else {
                continue;
            };
            if has_false_invariant(system, state, ctx)? {
                skipped |= !cases.is_empty();
                continue;
            }
            for case in cases {
                evaluated = true;
                if case.undecided.is_some() {
                    if !undefined {
                        let evidence = if include_contract_evidence {
                            contract_evidence(
                                system,
                                ContractSite {
                                    identity,
                                    context: &clause.context,
                                    declaring,
                                    operation,
                                },
                                trace,
                                &case.transition,
                                state,
                                None,
                                ctx,
                            )?
                        } else {
                            minimal_trace_evidence(system, trace, ctx)?
                        };
                        detail.replace(Some(evidence));
                    }
                    undefined = true;
                }
            }
        }
        return Ok(if undefined {
            CaseResult::Fail(CaseFailure::UndefinedPrecondition)
        } else if evaluated {
            CaseResult::Pass
        } else {
            CaseResult::Discard(if skipped {
                ModelBasedTestDiscardReason::InvariantFalse
            } else {
                ModelBasedTestDiscardReason::NoCheckPoint
            })
        });
    }
    if let Some(attempted) = &trace.attempted {
        if attempted.operation() != operation_text {
            return Ok(match clause.kind {
                ContractClauseKind::Postcondition
                    if attempted_precondition_satisfied(
                        system, &states, attempted, stops, ctx,
                    )? == Some(false) =>
                {
                    CaseResult::Discard(ModelBasedTestDiscardReason::PreconditionFalse)
                }
                _ => CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint),
            });
        }
        return match clause.kind {
            ContractClauseKind::Precondition => {
                let Some(state) = states.first() else {
                    return Ok(CaseResult::Discard(
                        ModelBasedTestDiscardReason::NoCheckPoint,
                    ));
                };
                let cases = stops
                    .within(system.precondition_cases(state, identity.clone(), ctx))?
                    .unwrap_or_default();
                let Some(case) = cases.iter().find(|case| case.transition == *attempted) else {
                    return Ok(CaseResult::Discard(
                        ModelBasedTestDiscardReason::NoCheckPoint,
                    ));
                };
                Ok(if case.undecided.is_some() {
                    CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint)
                } else {
                    CaseResult::Pass
                })
            }
            ContractClauseKind::Postcondition => Ok(
                match attempted_precondition_satisfied(system, &states, attempted, stops, ctx)? {
                    Some(false) => {
                        CaseResult::Discard(ModelBasedTestDiscardReason::PreconditionFalse)
                    }
                    _ => CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint),
                },
            ),
            ContractClauseKind::Invariant => Err(ModelBasedTestError::InvalidClause {
                clause: clause.name.clone(),
            }),
        };
    }
    let mut checked = false;
    let mut skipped = false;
    let mut failure = None;
    for (index, step) in trace.trace.steps.iter().enumerate() {
        if step.transition.operation() != operation_text {
            continue;
        }
        if has_false_invariant(system, &states[index], ctx)? {
            skipped = true;
            continue;
        }
        match clause.kind {
            ContractClauseKind::Precondition => {
                let Some(cases) = stops.within(system.precondition_cases(
                    &states[index],
                    identity.clone(),
                    ctx,
                ))?
                else {
                    continue;
                };
                checked = true;
                let Some(case) = cases.iter().find(|case| case.transition == step.transition)
                else {
                    return Ok(CaseResult::Discard(
                        ModelBasedTestDiscardReason::NoCheckPoint,
                    ));
                };
                if case.undecided.is_some() {
                    return Ok(CaseResult::Discard(
                        ModelBasedTestDiscardReason::NoCheckPoint,
                    ));
                }
            }
            ContractClauseKind::Postcondition => {
                let operation_identity = (declaring.clone(), operation.clone());
                let selected: Vec<NodeKey> = system
                    .contract_clauses()
                    .into_iter()
                    .filter(|candidate| candidate.operation.as_ref() == Some(&operation_identity))
                    .map(|candidate| candidate.identity)
                    .collect();
                let Some(cases) = stops.within(system.operation_cases(
                    &states[index],
                    declaring.clone(),
                    operation,
                    clause.context.clone(),
                    &|candidate| selected.contains(&candidate),
                    ctx,
                ))?
                else {
                    continue;
                };
                checked = true;
                // FSpec FR-485 "Clause": with no implementation binding the
                // goal is that the clause is defined at the applied step, so
                // a defined false value is not a failure.
                let post_key = system
                    .state_key(
                        &states[index + 1],
                        filament_semantic_value::identity_limits::IdentityLimits::default(),
                        &*ctx,
                    )?
                    .1;
                let mut undefined_here = false;
                for undecided in &cases.undecided {
                    if undecided.transition != step.transition || undecided.clause != clause.name {
                        continue;
                    }
                    undefined_here |= match &undecided.post {
                        Some((post, _)) => system.state_key_of(post, &*ctx)?.1 == post_key,
                        None => true,
                    };
                }
                if undefined_here {
                    if failure.is_none() {
                        let evidence = if include_contract_evidence {
                            contract_evidence(
                                system,
                                ContractSite {
                                    identity,
                                    context: &clause.context,
                                    declaring,
                                    operation,
                                },
                                trace,
                                &step.transition,
                                &states[index],
                                Some(&states[index + 1]),
                                ctx,
                            )?
                        } else {
                            minimal_trace_evidence(system, trace, ctx)?
                        };
                        detail.replace(Some(evidence));
                    }
                    failure.get_or_insert(CaseFailure::UndefinedPostcondition);
                }
            }
            ContractClauseKind::Invariant => {
                return Err(ModelBasedTestError::InvalidClause {
                    clause: clause.name.clone(),
                });
            }
        }
    }
    Ok(if let Some(disposition) = failure {
        CaseResult::Fail(disposition)
    } else if checked {
        CaseResult::Pass
    } else if skipped {
        CaseResult::Discard(ModelBasedTestDiscardReason::InvariantFalse)
    } else {
        CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint)
    })
}

/// A contract clause: its identity, and where it is declared: the context
/// object type and the operation (declaring type and name) it constrains.
struct ContractSite<'a> {
    identity: &'a NodeKey,
    context: &'a EffectiveId,
    declaring: &'a EffectiveId,
    operation: &'a str,
}

/// A contract state that could not be spelled: a kernel stop stays the stop;
/// any other cause leaves the evidence unspelled.
fn contract_state_failure(failure: super::ContractStateError) -> ModelBasedTestError {
    match failure {
        super::ContractStateError::Stopped(stop) => stop.into(),
        _ => ModelBasedTestError::Unspelled,
    }
}

/// FSpec FR-485 "Counterexample" for the clause undefined at `pre`, applying
/// `transition`: the states as FR-181 typed `record` values, the arguments
/// beside their parameter declarations, and the typed result when a
/// `post`-state was read.
fn minimal_trace_evidence(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTraceEvidence, ModelBasedTestError> {
    Ok(ModelBasedTraceEvidence {
        initial_state: initial_state_index(system, trace, ctx)?,
        over: None,
        terminal_stutter: false,
        contract: None,
    })
}

fn contract_evidence(
    system: &ModelSystem<'_>,
    site: ContractSite<'_>,
    trace: &ModelTrace,
    transition: &ModelTransition,
    pre: &ModelSimState,
    post: Option<&ModelSimState>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTraceEvidence, ModelBasedTestError> {
    let ContractSite {
        identity,
        context,
        declaring,
        operation,
    } = site;
    let receiver = ModelSystem::transition_receiver(transition, ctx.bounds(), ctx.builder())?;
    let context = system
        .declaration_key_of_type(context)
        .ok_or(ModelBasedTestError::Unspelled)?;
    let parameters = system
        .operation_parameter_identities(declaring, operation)
        .ok_or(ModelBasedTestError::Unspelled)?;
    let arguments = parameters
        .into_iter()
        .zip(transition.arguments())
        .map(|(parameter, text)| {
            serde_json::from_str(text)
                .map(|value| (parameter, value))
                .map_err(|_| ModelBasedTestError::Unspelled)
        })
        .collect::<Result<Vec<_>, _>>()?;
    let result = post
        .and_then(ModelSimState::reached_by)
        .and_then(|effect| effect.result.as_deref())
        .map(serde_json::from_str)
        .transpose()
        .map_err(|_| ModelBasedTestError::Unspelled)?;
    // The one assembly of the FR-485 execution, shared with the contract
    // checker's document.
    let parts = system
        .contract_execution(
            super::ContractExecutionSource {
                context: &context,
                receiver: receiver.as_ref(),
                pre_state: pre.state(),
                post_state: post.map(ModelSimState::state),
                arguments,
                result,
                abstract_arguments: None,
                reads: &system
                    .contract_clause_reads(identity, ctx)
                    .map_err(contract_state_failure)?,
            },
            ctx,
        )
        .map_err(contract_state_failure)?;
    let contract = ModelBasedContractEvidence {
        operation: (declaring.clone(), operation.to_owned()),
        operation_anchor: None,
        claim: None,
        context_object: parts.context_object,
        pre_state: parts.pre_state,
        arguments: parts.arguments,
        result: parts.result,
        post_state: parts.post_state,
    };
    Ok(ModelBasedTraceEvidence {
        initial_state: initial_state_index(system, trace, ctx)?,
        over: None,
        terminal_stutter: false,
        contract: Some(contract),
    })
}

fn attempted_precondition_satisfied(
    system: &ModelSystem<'_>,
    states: &[ModelSimState],
    attempted: &filament_semantic_value::model_transition::ModelTransition,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<bool>, ModelBasedTestError> {
    let Some(state) = states.first() else {
        return Ok(None);
    };
    let Some((declaring, name, _)) = system
        .operations()
        .into_iter()
        .find(|(_, _, text)| *text == attempted.operation())
    else {
        return Ok(None);
    };
    let operation = (declaring, name.to_owned());
    for clause in system.contract_clauses().into_iter().filter(|clause| {
        clause.kind == ContractClauseKind::Precondition
            && clause.operation.as_ref() == Some(&operation)
    }) {
        let Some(cases) = stops.within(system.precondition_cases(state, clause.identity, ctx))?
        else {
            continue;
        };
        if let Some(case) = cases.iter().find(|case| case.transition == *attempted) {
            return Ok(case.undecided.is_none().then_some(case.satisfied));
        }
    }
    Ok(None)
}

#[implements("FR-752-AC-22")]
fn has_false_invariant(
    system: &ModelSystem<'_>,
    state: &super::ModelSimState,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ModelBasedTestError> {
    if system.initial_domain {
        let mut failed = false;
        for (_, reading) in system
            .invariant_values(state, None, ctx)
            .map_err(ModelBasedTestError::Expansion)?
        {
            match reading {
                super::contracts::ClauseEvaluationVerdict::False => failed = true,
                super::contracts::ClauseEvaluationVerdict::Undecided(
                    ClauseOutcome::KernelStopped(stop),
                ) => return Err(settled_record(Box::new(stop.clone()))),
                _ => {}
            }
        }
        return Ok(failed);
    }
    let findings = system
        .invariant_findings_at(state, ctx)
        .map_err(ModelBasedTestError::Expansion)?;
    for finding in &findings {
        if let ModelFinding::InvariantUndetermined { evaluation, .. } = finding {
            if let ClauseOutcome::KernelStopped(stop) = evaluation.as_ref() {
                return Err(settled_record(Box::new(stop.clone())));
            }
        }
    }
    Ok(findings
        .iter()
        .any(|finding| matches!(finding, ModelFinding::InvariantViolated { .. })))
}

#[derive(Clone, Debug, Eq, PartialEq)]
enum CaseResult {
    Pass,
    Fail(CaseFailure),
    Discard(ModelBasedTestDiscardReason),
}

fn case_for(trace: &ModelTrace, case_index: u64) -> ModelOperationCase {
    ModelOperationCase {
        case_index,
        operations: trace
            .trace
            .steps
            .iter()
            .map(|step| step.transition.operation().to_owned())
            .collect(),
    }
}

struct PartitionRunCase {
    partition: ModelBoundaryPartition,
    trace: Option<ModelTrace>,
    discard: Option<ModelBasedTestDiscardReason>,
}

struct PartitionPath {
    initial_context: super::TraceInitial,
    state: ModelSimState,
    initial: crate::simulation::StateKey,
    steps: Vec<SimulationTraceStep<filament_semantic_value::model_transition::ModelTransition>>,
    findings: Vec<crate::simulation::expansion::StateFindings<ModelFinding>>,
    depth: usize,
}

fn contract_partition_cases(
    system: &ModelSystem<'_>,
    clause: &ContractClause,
    max_trace_length: usize,
    limits: ExplorationLimits,
    admission: &dyn RootAdmission,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<PartitionRunCase>, ModelBasedTestError> {
    let identity = &clause.identity;
    let mut cases = Vec::new();
    for mut partition in system.boundary_partitions(ctx)? {
        let refusal = matches!(
            partition.kind,
            super::ModelBoundaryKind::LowerRefusal | super::ModelBoundaryKind::UpperRefusal
        );
        if refusal {
            let parameter = partition_parameter_name(system, &partition, ctx)?
                .unwrap_or_else(|| format!("{:?}", partition.node));
            let admitted = match value_partition_refusal(&partition, ctx)?
                .zip(partition_value_type(system, &partition, ctx)?)
            {
                Some((value, value_type)) if partition.path.first() == Some(&1) => {
                    admission.parameter(&value_type, &value, ctx.bounds(), ctx.builder())?
                }
                Some((value, value_type)) => {
                    admission.value(&value_type, &value, ctx.bounds(), ctx.builder())?
                }
                None => false,
            };
            require_refusal(admitted, parameter)?;
            cases.push(PartitionRunCase {
                partition,
                trace: None,
                discard: Some(ModelBasedTestDiscardReason::DomainRefusal),
            });
            continue;
        }
        match partition.path.first().copied() {
            Some(0) => {
                let Some(field) = partition_field_key(system, &partition, ctx)? else {
                    partition.status = Some(ModelPartitionStatus::Uncovered {
                        reason: ModelPartitionUncoveredReason::NotGenerated,
                        bounds: Vec::new(),
                    });
                    cases.push(PartitionRunCase {
                        partition,
                        trace: None,
                        discard: None,
                    });
                    continue;
                };
                match shortest_partition_path(
                    system,
                    identity,
                    &partition,
                    max_trace_length,
                    limits,
                    |state, ctx| Ok(state_has_field_value(ctx, state, &field, &partition)?),
                    None,
                    stops,
                    ctx,
                )? {
                    PathSearch::Found(trace) => cases.push(PartitionRunCase {
                        partition,
                        trace: Some(trace),
                        discard: None,
                    }),
                    PathSearch::Attempted(_) => unreachable!("field search does not attempt"),
                    PathSearch::Unreachable { bounds } => {
                        partition.status = Some(ModelPartitionStatus::Uncovered {
                            reason: if bounds.is_empty() {
                                ModelPartitionUncoveredReason::Unreachable
                            } else {
                                ModelPartitionUncoveredReason::UnreachableWithinBound
                            },
                            bounds,
                        });
                        cases.push(PartitionRunCase {
                            partition,
                            trace: None,
                            discard: None,
                        });
                    }
                    PathSearch::Undetermined(stopped_by) => {
                        partition.status = Some(ModelPartitionStatus::Uncovered {
                            reason: ModelPartitionUncoveredReason::Undetermined { stopped_by },
                            bounds: Vec::new(),
                        });
                        cases.push(PartitionRunCase {
                            partition,
                            trace: None,
                            discard: None,
                        });
                    }
                }
            }
            Some(1) => {
                let Some((operation, parameter)) = partition_operation(system, &partition, ctx)?
                else {
                    partition.status = Some(ModelPartitionStatus::Uncovered {
                        reason: ModelPartitionUncoveredReason::NotGenerated,
                        bounds: Vec::new(),
                    });
                    cases.push(PartitionRunCase {
                        partition,
                        trace: None,
                        discard: None,
                    });
                    continue;
                };
                let attempt = |state: &ModelSimState, ctx: &mut EvalContext<'_>| {
                    partition_attempt(
                        system,
                        state,
                        identity,
                        (&operation, parameter),
                        &partition,
                        stops,
                        ctx,
                    )
                };
                let result = if clause.kind == ContractClauseKind::Precondition {
                    first_partition_attempt(
                        system, identity, &partition, limits, attempt, stops, ctx,
                    )?
                } else {
                    shortest_partition_path(
                        system,
                        identity,
                        &partition,
                        max_trace_length,
                        limits,
                        |_, _| Ok(false),
                        Some(&attempt),
                        stops,
                        ctx,
                    )?
                };
                match result {
                    PathSearch::Found(trace) => cases.push(PartitionRunCase {
                        partition,
                        trace: Some(trace),
                        discard: None,
                    }),
                    PathSearch::Attempted(trace) => cases.push(PartitionRunCase {
                        partition,
                        trace: Some(trace),
                        discard: None,
                    }),
                    PathSearch::Unreachable { .. } => {
                        partition.status = Some(ModelPartitionStatus::Uncovered {
                            reason: ModelPartitionUncoveredReason::PreconditionFalse,
                            bounds: Vec::new(),
                        });
                        cases.push(PartitionRunCase {
                            partition,
                            trace: None,
                            discard: Some(ModelBasedTestDiscardReason::PreconditionFalse),
                        });
                    }
                    PathSearch::Undetermined(stopped_by) => {
                        partition.status = Some(ModelPartitionStatus::Uncovered {
                            reason: ModelPartitionUncoveredReason::Undetermined { stopped_by },
                            bounds: Vec::new(),
                        });
                        cases.push(PartitionRunCase {
                            partition,
                            trace: None,
                            discard: None,
                        });
                    }
                }
            }
            _ => {}
        }
    }
    Ok(cases)
}

fn partition_value_type(
    system: &ModelSystem<'_>,
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<ValueType>, super::ModelKeyExpansionError> {
    Ok(system
        .rooted_domains(ctx)?
        .into_iter()
        .find(|(node, path, _)| node == &partition.node && path == &partition.path)
        .map(|(_, _, value_type)| value_type))
}

fn partition_parameter_name(
    system: &ModelSystem<'_>,
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<String>, super::ModelKeyExpansionError> {
    Ok(system
        .rooted_domains(ctx)?
        .into_iter()
        .find(|(node, path, _)| node == &partition.node && path == &partition.path)
        .and_then(|(_, path, _)| {
            (path.first() == Some(&1))
                .then(|| path.get(2).copied())
                .flatten()
                .map(|parameter| format!("parameter[{parameter}]"))
        }))
}

/// The value a refusal partition supplies, admitted under a type widened to
/// hold it; `None` when the partition names no admissible text.
///
/// # Errors
/// The kernel stop of the copy or text admission.
fn value_partition_refusal(
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, filament_exact::Stop> {
    if let Some(text) = &partition.text_value {
        let Some(profile) = partition.text_profile else {
            return Ok(None);
        };
        let length = profile.length(text, ctx.bounds(), ctx.builder())?;
        let Ok(widened) = filament_exact::TextType::new(0, length.max(1), profile) else {
            return Ok(None);
        };
        return admit_text_value(&widened, text, ctx.bounds(), ctx.builder());
    }
    partition
        .value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map(|value| Some(Value::Integer(value)))
}

/// The native value of an admitted partition; `Ok(None)` for a partition
/// its type refuses (a refusal boundary).
///
/// # Errors
/// The stop of building the value under `ctx`; a semantic refusal of the
/// partition's own text is not a stop.
fn value_partition_native(
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<Value>, filament_exact::Stop> {
    if let Some(text) = &partition.text_value {
        let (Some(lower), Some(upper), Some(profile)) = (
            partition.domain.lower().to_u64(),
            partition.domain.upper().to_u64(),
            partition.text_profile,
        ) else {
            return Ok(None);
        };
        let Ok(text_type) = filament_exact::TextType::new(lower, upper, profile) else {
            return Ok(None);
        };
        let payload =
            filament_exact::TextPayload::construct(text, None, ctx.bounds(), ctx.builder())?;
        let admitted =
            filament_exact::admit_text(&payload, &text_type, ctx.bounds(), ctx.builder());
        return match admitted {
            Outcome::Completed(value) => Ok(Some(Value::Text(value))),
            Outcome::Stopped(filament_exact::Stop::Semantic(_)) => Ok(None),
            Outcome::Stopped(stop) => Err(stop),
        };
    }
    partition
        .value
        .checked_copy(ctx.bounds(), ctx.builder())
        .map(|value| Some(Value::Integer(value)))
}

fn require_refusal(admitted: bool, parameter: String) -> Result<(), ModelBasedTestError> {
    if admitted {
        Err(ModelBasedTestError::OracleDisagreement { parameter })
    } else {
        Ok(())
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "the tool-failure record preserves the exact request limits"
)]
fn tool_failure_record(
    system: &ModelSystem<'_>,
    clause: &str,
    sampler: &DefinitionRef,
    seed: u64,
    max_cases: u64,
    max_trace_length: usize,
    max_value_bits: Option<u64>,
    position_limit: u64,
    reachability_limits: ExplorationLimits,
    defect: ModelBasedTestDefect,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelBasedTestResult, ModelBasedTestError> {
    let partitions = system.boundary_partitions(ctx)?;
    let declared: Vec<ModelOperation> = system
        .operations()
        .into_iter()
        .map(|(_, name, identity)| ModelOperation {
            identity: identity.to_owned(),
            name: name.to_owned(),
        })
        .collect();
    let (reachability, _) =
        operation_reachability(system, max_trace_length, reachability_limits, ctx)?;
    let operation_coverage = model_operation_coverage(&declared, &[], &reachability)
        .ok_or(ModelBasedTestError::Coverage)?;
    let mut value_bound_cuts = system.value_bound_cuts();
    // No case is recorded to sample again, so a cut whose first prefix the
    // exploration limits hide is not counted, and the failure still settles.
    let first_cut =
        match first_value_bound_cut(system, max_trace_length, reachability_limits, None, ctx) {
            Ok(first) => first,
            Err(ModelBasedTestError::Coverage) => {
                value_bound_cuts.clear();
                None
            }
            Err(error) => return Err(error),
        };
    let evidence = ModelBasedTestEvidence::Failed;
    Ok(ModelBasedTestResult {
        state_model: true,
        assignment: None,
        clause_node: None,
        retained: None,
        trace_evidence: None,
        undefined: None,
        limits: ModelBasedRunLimits::for_run(system, ctx, position_limit, reachability_limits),
        clause: clause.to_owned(),
        profile: sampler.clone(),
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        counts: ModelBasedTestCounts::default(),
        discarded_by: discard_counts(),
        checks: ModelBasedTestChecks::default(),
        partition_coverage: partition_coverage(&partitions),
        partitions,
        provenance: ModelBasedProvenance {
            max_value_bits,
            size_bounded: model_size_bounded_roots(system, max_value_bits, ctx)?,
            value_bound_cuts: ModelBasedValueBoundCuts {
                count: u64::try_from(value_bound_cuts.len()).unwrap_or(u64::MAX),
                first: first_cut,
                entries: value_bound_cuts,
            },
            cases: Vec::new(),
        },
        operations: Some(operation_coverage.operations.clone()),
        coverage: Some(ModelBasedCoverage {
            status: operation_coverage.status,
            uncovered: operation_coverage.uncovered,
        }),
        result: evidence,
        cause: Some(ModelBasedTestCause::ToolFailure { defect }),
        counterexample: None,
        evidence,
    })
}

enum PathSearch {
    Found(ModelTrace),
    Attempted(ModelTrace),
    Unreachable { bounds: Vec<String> },
    Undetermined(ModelStoppedBy),
}

#[implements("FR-752-AC-22")]
fn first_partition_attempt(
    system: &ModelSystem<'_>,
    clause: &NodeKey,
    partition: &ModelBoundaryPartition,
    limits: ExplorationLimits,
    attempt: impl Fn(
        &ModelSimState,
        &mut EvalContext<'_>,
    ) -> Result<Option<ModelTransition>, ModelBasedTestError>,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<PathSearch, ModelBasedTestError> {
    let initial = match ordered_initial_states(system, limits.max_states, ctx) {
        Ok(initial) => initial,
        Err(error) => {
            return initial_limit(&error)
                .map(PathSearch::Undetermined)
                .map(Ok)
                .unwrap_or(Err(error))
        }
    };
    for initial in initial {
        if let Some(attempted) = attempt(&initial.state, ctx)? {
            return build_partition_trace(
                system,
                clause,
                PartitionPath {
                    initial_context: directed_initial(&initial.state, limits.max_states),
                    initial: initial.key,
                    steps: Vec::new(),
                    findings: Vec::new(),
                    state: initial.state,
                    depth: 0,
                },
                Some(attempted),
                partition,
                stops,
                ctx,
            )
            .map(PathSearch::Attempted);
        }
    }
    Ok(PathSearch::Unreachable { bounds: Vec::new() })
}

type PartitionAttempt<'a> = &'a dyn Fn(
    &ModelSimState,
    &mut EvalContext<'_>,
) -> Result<Option<ModelTransition>, ModelBasedTestError>;

#[allow(
    clippy::too_many_arguments,
    reason = "these are the search inputs and the run stops"
)]
#[implements("FR-752-AC-22")]
fn shortest_partition_path(
    system: &ModelSystem<'_>,
    clause: &NodeKey,
    partition: &ModelBoundaryPartition,
    max_depth: usize,
    limits: ExplorationLimits,
    target: impl Fn(&ModelSimState, &EvalContext<'_>) -> Result<bool, ModelBasedTestError>,
    attempt: Option<PartitionAttempt<'_>>,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<PathSearch, ModelBasedTestError> {
    let view = super::ModelRunView::new(system, Some(clause.clone()));
    let initial = match ordered_initial_states(system, limits.max_states, ctx) {
        Ok(initial) => initial,
        Err(error) => {
            return initial_limit(&error)
                .map(PathSearch::Undetermined)
                .map(Ok)
                .unwrap_or(Err(error))
        }
    };
    let mut queue = VecDeque::new();

    let mut visited = crate::simulation::key::StateKeySet::default();
    for item in initial {
        if visited.insert(item.key.clone()) {
            queue.push_back(PartitionPath {
                initial_context: directed_initial(&item.state, limits.max_states),
                state: item.state,
                initial: item.key,
                steps: Vec::new(),
                findings: Vec::new(),
                depth: 0,
            });
        }
    }
    let first_initial = queue.front().map(|path| {
        (
            path.state.clone(),
            path.initial.clone(),
            path.initial_context.clone(),
        )
    });
    let mut first_attempt = None;
    let mut transitions = 0_usize;
    let mut bounded = false;
    while let Some(mut current) = queue.pop_front() {
        let expanded = match crate::simulation::order::expand(
            &view,
            &current.state,
            super::identity_limits(),
            ctx,
        ) {
            Ok(Expanded::Successors {
                successors,
                findings,
            }) => {
                if let Ok(findings) = fsl_foundation::NonEmptyVec::try_from_vec(findings) {
                    current
                        .findings
                        .push(crate::simulation::expansion::StateFindings {
                        state: system
                            .state_key(
                                &current.state,
                                filament_semantic_value::identity_limits::IdentityLimits::default(),
                                &*ctx,
                            )?
                            .1,
                        depth: current.depth,
                        findings,
                    });
                }
                successors
            }
            Ok(Expanded::Stopped(stop)) => {
                let Some(reached) = ReachedBound::of_expansion(ctx, system, &stop) else {
                    return Err(ModelBasedTestError::Expansion(stop));
                };
                if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) {
                    stops.note(stop);
                }
                return Ok(PathSearch::Undetermined(reached.stopped_by));
            }
            Err(error) => return Err(ModelBasedTestError::Key(error)),
        };
        if target(&current.state, ctx)? {
            return build_partition_trace(system, clause, current, None, partition, stops, ctx)
                .map(PathSearch::Found);
        }
        if let Some(attempt) = attempt {
            if let Some(attempted) = attempt(&current.state, ctx)? {
                if expanded
                    .iter()
                    .any(|successor| successor.transition == attempted)
                {
                    let Some(successor) = expanded
                        .iter()
                        .find(|successor| successor.transition == attempted)
                    else {
                        continue;
                    };
                    let mut steps = current.steps.clone();
                    let ordinal = expanded
                        .iter()
                        .take_while(|candidate| candidate.transition != attempted)
                        .filter(|candidate| candidate.transition == attempted)
                        .count();
                    steps.push(SimulationTraceStep {
                        transition: attempted,
                        ordinal,
                        key: successor.key.clone(),
                    });
                    return build_partition_trace(
                        system,
                        clause,
                        PartitionPath {
                            initial_context: current.initial_context.clone(),
                            initial: current.initial,
                            steps,
                            findings: current.findings,
                            state: successor.state.clone(),
                            depth: current.depth.saturating_add(1),
                        },
                        None,
                        partition,
                        stops,
                        ctx,
                    )
                    .map(PathSearch::Found);
                }
                if first_attempt.is_none() {
                    first_attempt = Some((
                        current.state.clone(),
                        current.initial.clone(),
                        current.steps.clone(),
                        current.findings.clone(),
                        current.initial_context.clone(),
                        attempted,
                    ));
                }
            }
        }
        if current.depth >= max_depth {
            bounded |= !expanded.is_empty();
            continue;
        }
        for (successor_index, successor) in expanded.iter().enumerate() {
            transitions = transitions.saturating_add(1);
            if transitions > limits.max_transitions {
                return Ok(PathSearch::Undetermined(
                    ModelOperationCoverageLimit::Transitions
                        .stopped_by(u128::try_from(limits.max_transitions).unwrap_or(u128::MAX)),
                ));
            }
            if !visited.contains(&successor.key) {
                if visited.len() >= limits.max_states {
                    return Ok(PathSearch::Undetermined(
                        ModelOperationCoverageLimit::States
                            .stopped_by(u128::try_from(limits.max_states).unwrap_or(u128::MAX)),
                    ));
                }
                visited.insert(successor.key.clone());
                let mut steps = current.steps.clone();
                let ordinal = expanded[..successor_index]
                    .iter()
                    .filter(|previous| previous.transition == successor.transition)
                    .count();
                steps.push(SimulationTraceStep {
                    transition: successor.transition.clone(),
                    ordinal,
                    key: successor.key.clone(),
                });
                queue.push_back(PartitionPath {
                    initial_context: current.initial_context.clone(),
                    state: successor.state.clone(),
                    initial: current.initial.clone(),
                    steps,
                    findings: current.findings.clone(),
                    depth: current.depth.saturating_add(1),
                });
            }
        }
    }
    if let Some((state, initial, steps, findings, initial_context, attempted)) = first_attempt {
        return build_partition_trace(
            system,
            clause,
            PartitionPath {
                initial_context,
                initial,
                depth: steps.len(),
                steps,
                findings,
                state,
            },
            Some(attempted),
            partition,
            stops,
            ctx,
        )
        .map(PathSearch::Attempted);
    }
    if let (Some(attempt), Some((state, initial, initial_context))) = (attempt, first_initial) {
        if let Some(attempted) = attempt(&state, ctx)? {
            return build_partition_trace(
                system,
                clause,
                PartitionPath {
                    initial_context,
                    initial,
                    steps: Vec::new(),
                    findings: Vec::new(),
                    state,
                    depth: 0,
                },
                Some(attempted),
                partition,
                stops,
                ctx,
            )
            .map(PathSearch::Attempted);
        }
    }
    let mut bounds = Vec::new();
    if bounded {
        bounds.push("max_trace_length".to_owned());
    }
    Ok(PathSearch::Unreachable { bounds })
}

#[implements("FR-752-AC-22")]
fn directed_initial(state: &ModelSimState, max_states: usize) -> super::TraceInitial {
    super::TraceInitial {
        root: Some(std::sync::Arc::new(state.clone())),
        draw: None,
        max_states: Some(max_states),
    }
}

#[implements("FR-752-AC-22")]
fn ordered_initial_states(
    system: &ModelSystem<'_>,
    max_states: usize,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<crate::simulation::order::InitialState<ModelSimState>>, ModelBasedTestError> {
    let mut admitted = system.generated_initial_for_check(max_states, None);
    let mut states = Vec::new();
    while let Some(state) = admitted.pull(ctx) {
        let state = state.map_err(|error| match error {
            crate::simulation::InitialStateRefusal::Encoding(error) => {
                ModelBasedTestError::Key(error)
            }
            crate::simulation::InitialStateRefusal::Expansion(error) => {
                ModelBasedTestError::Expansion(error)
            }
            other => ModelBasedTestError::InitialStates(other),
        })?;
        super::timed::initial_nested::funded(ctx, |policy| {
            super::key_budget::reserve(Some(policy), &mut states, 1)
        })
        .map_err(ModelBasedTestError::Expansion)?;
        states.push(state);
    }
    crate::simulation::order::sort_initial(system, super::identity_limits(), states, ctx)
        .map_err(ModelBasedTestError::from)
}

#[implements("FR-752-AC-22")]
fn initial_limit(error: &ModelBasedTestError) -> Option<ModelStoppedBy> {
    match error {
        ModelBasedTestError::InitialStates(crate::simulation::InitialStateRefusal::OverBudget(
            n,
        )) => Some(
            ModelOperationCoverageLimit::States.stopped_by(u128::try_from(*n).unwrap_or(u128::MAX)),
        ),
        _ => None,
    }
}

#[implements("FR-752-AC-22")]
fn build_partition_trace(
    system: &ModelSystem<'_>,
    clause: &NodeKey,
    path: PartitionPath,
    attempted: Option<filament_semantic_value::model_transition::ModelTransition>,
    partition: &ModelBoundaryPartition,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelTrace, ModelBasedTestError> {
    let PartitionPath {
        initial_context,
        initial,
        steps,
        mut findings,
        state: final_state,
        ..
    } = path;
    let view = super::ModelRunView::new(system, Some(clause.clone()));
    let final_findings =
        match crate::simulation::order::expand(&view, &final_state, super::identity_limits(), ctx)
            .map_err(ModelBasedTestError::Key)?
        {
            Expanded::Successors { findings, .. } => findings,
            // The path to the final state is complete; only its findings are
            // unread.
            Expanded::Stopped(stop)
                if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) =>
            {
                stops.note(stop);
                Vec::new()
            }
            Expanded::Stopped(stop) if stop.limit().is_some() => {
                return Err(ModelBasedTestError::Expansion(stop));
            }
            Expanded::Stopped(_) => {
                return Err(ModelBasedTestError::ClauseUndetermined {
                    clause: format!("{clause:?}"),
                    outcome: "a partition trace stopped before its final state".to_owned(),
                });
            }
        };
    if let Ok(final_findings) = fsl_foundation::NonEmptyVec::try_from_vec(final_findings) {
        findings.push(crate::simulation::expansion::StateFindings {
            state: system
                .state_key(
                    &final_state,
                    filament_semantic_value::identity_limits::IdentityLimits::default(),
                    &*ctx,
                )?
                .1,
            depth: steps.len(),
            findings: final_findings,
        });
    }
    let trace = Trace {
        initial,
        steps,
        findings,
        provenance: None,
    };
    let effects = super::effects_of_with_omitted_clause(
        system,
        &trace,
        Some(clause),
        initial_context.root.as_deref(),
        ctx,
    )
    .map_err(ModelBasedTestError::Sample)?;
    Ok(ModelTrace {
        initial_context,
        trace,
        effects,
        attempted,
        boundary_partitions: vec![partition.clone()],
    })
}

#[implements("FSpec-FR-331-AC-50")]
fn partition_field_key(
    system: &ModelSystem<'_>,
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<filament_checked::key::DeclarationKey>, Stop> {
    let [0, wanted_ordinal] = partition.path.as_slice() else {
        return Ok(None);
    };
    for declaration in system.types.object_types() {
        let Some(type_key) = system.model.type_key(declaration.key()) else {
            continue;
        };
        let (Some(fields), Some(attributes)) = (
            system.fields.get(type_key),
            system.types.attributes(declaration.key()),
        ) else {
            continue;
        };
        for field in fields.iter() {
            let Some(attribute) = attributes
                .iter()
                .find(|attribute| attribute.field().name() == field.name)
            else {
                return Ok(None);
            };
            let owner = attribute.owner();
            let original = owner.original();
            let node = fsl_semantics::model::key::model_node_key(
                original.package(),
                "model",
                "object_type",
                original.node(),
                ctx.bounds(),
                ctx.builder(),
            )?;
            let Some(ordinal) = system
                .own_field_ordinal(&owner, attribute.field().name())
                .and_then(|ordinal| u32::try_from(ordinal).ok())
            else {
                return Ok(None);
            };
            if node == partition.node && ordinal == *wanted_ordinal {
                return Ok(Some(field.key.clone()));
            }
        }
    }
    Ok(None)
}

fn state_has_field_value(
    ctx: &EvalContext<'_>,
    state: &ModelSimState,
    field: &filament_checked::key::DeclarationKey,
    partition: &ModelBoundaryPartition,
) -> Result<bool, Stop> {
    let candidates = state
        .state()
        .populations
        .values()
        .flat_map(|objects| objects.values())
        .filter_map(|object| object.fields.get(field));
    for candidate in candidates {
        if value_partition_has_value(ctx, partition, candidate)? {
            return Ok(true);
        }
    }
    Ok(false)
}

fn partition_operation(
    system: &ModelSystem<'_>,
    partition: &ModelBoundaryPartition,
    ctx: &EvalContext<'_>,
) -> Result<Option<(String, usize)>, Stop> {
    let [1, wanted_operation, parameter] = partition.path.as_slice() else {
        return Ok(None);
    };
    let mut by_type: BTreeMap<NodeKey, Vec<(String, String)>> = BTreeMap::new();
    for (declaring, name, text) in system.operations() {
        let original = declaring.original();
        let node = fsl_semantics::model::key::model_node_key(
            original.package(),
            "model",
            "object_type",
            original.node(),
            ctx.bounds(),
            ctx.builder(),
        )?;
        by_type
            .entry(node)
            .or_default()
            .push((name.to_owned(), text.to_owned()));
    }
    let Some(operations) = by_type.get_mut(&partition.node) else {
        return Ok(None);
    };
    operations.sort_by(|left, right| left.0.as_bytes().cmp(right.0.as_bytes()));
    let Some((_, text)) = operations.get(*wanted_operation as usize) else {
        return Ok(None);
    };
    Ok(Some((text.clone(), *parameter as usize)))
}

fn partition_attempt(
    system: &ModelSystem<'_>,
    state: &ModelSimState,
    clause: &NodeKey,
    (operation, parameter): (&str, usize),
    partition: &ModelBoundaryPartition,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ModelTransition>, ModelBasedTestError> {
    let Some(expected) =
        value_partition_native(partition, ctx)?.and_then(|value| super::value_json(&value))
    else {
        return Ok(None);
    };
    let clauses = system.contract_clauses();
    let Some(selected) = clauses
        .iter()
        .find(|candidate| candidate.identity == *clause)
    else {
        return Ok(None);
    };
    let Some((declaring, _, _)) = system
        .operations()
        .into_iter()
        .find(|(_, _, text)| *text == operation)
    else {
        return Ok(None);
    };
    let operation_identity = (declaring, operation.to_owned());
    let preconditions: Vec<_> = clauses
        .iter()
        .filter(|candidate| {
            candidate.kind == ContractClauseKind::Precondition
                && candidate.operation.as_ref() == Some(&operation_identity)
        })
        .collect();
    let candidates = if selected.kind == ContractClauseKind::Precondition
        && selected.operation.as_ref() == Some(&operation_identity)
    {
        match stops.noted(system.precondition_cases(state, clause.clone(), ctx))? {
            Some(candidates) => candidates,
            None => return Ok(None),
        }
    } else if preconditions.is_empty() {
        let Some(transitions) = stops.noted(system.transition_identities(state, ctx))? else {
            return Ok(None);
        };
        return Ok(transitions.into_iter().find(|transition| {
            transition.operation() == operation
                && transition
                    .arguments()
                    .get(parameter)
                    .and_then(|argument| serde_json::from_str::<serde_json::Value>(argument).ok())
                    .is_some_and(|argument| argument == expected)
        }));
    } else {
        let mut candidates = Vec::new();
        for precondition in preconditions {
            let Some(cases) = stops.noted(system.precondition_cases(
                state,
                precondition.identity.clone(),
                ctx,
            ))?
            else {
                return Ok(None);
            };
            candidates.extend(cases);
        }
        candidates
    };
    for case in candidates {
        if case.transition.operation() != operation {
            continue;
        }
        let Some(value) = case.arguments.get(parameter) else {
            continue;
        };
        if value_partition_has_value(ctx, partition, value)? {
            return Ok(Some(case.transition));
        }
    }
    Ok(None)
}

fn value_partition_has_value(
    ctx: &EvalContext<'_>,
    partition: &ModelBoundaryPartition,
    value: &Value,
) -> Result<bool, Stop> {
    Ok(value_partition_native(partition, ctx)?
        .is_some_and(|expected| super::probabilistic::same_value(&expected, value)))
}

#[implements("FR-752-AC-22")]
fn invariant_result(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    clause: &str,
    detail: &RefCell<Option<ModelBasedTraceEvidence>>,
    ctx: &mut EvalContext<'_>,
) -> Result<CaseResult, ModelBasedTestError> {
    enum InvariantReading {
        Evaluated(super::contracts::ClauseEvaluationVerdict),
        Shared(std::sync::Arc<ClauseOutcome>),
    }
    detail.replace(None);
    let Some((_, states)) = super::rebuild_model_trace(
        system,
        &trace.trace.initial,
        &trace.trace.steps,
        trace.trace.provenance.as_ref(),
        None,
        &trace.initial_context,
        ctx,
    )?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    let mut failed = false;
    let mut over = None;
    for state in &states {
        let values: Vec<(ObjectReference, InvariantReading)> = if system.initial_domain {
            system
                .invariant_values(state, Some(clause), ctx)
                .map_err(ModelBasedTestError::Expansion)?
                .into_iter()
                .map(|(reference, reading)| (reference, InvariantReading::Evaluated(reading)))
                .collect()
        } else {
            system
                .invariant_finding_alone(state, clause, ctx)
                .map_err(ModelBasedTestError::Expansion)?
                .into_iter()
                .filter_map(|finding| match finding {
                    ModelFinding::InvariantViolated {
                        clause: found,
                        self_object,
                        ..
                    } if found == clause => Some((
                        self_object,
                        InvariantReading::Evaluated(
                            super::contracts::ClauseEvaluationVerdict::False,
                        ),
                    )),
                    ModelFinding::InvariantUndetermined {
                        clause: found,
                        self_object,
                        evaluation,
                        ..
                    } if found == clause => {
                        Some((self_object, InvariantReading::Shared(evaluation)))
                    }
                    _ => None,
                })
                .collect()
        };
        for (reference, reading) in values {
            match reading {
                InvariantReading::Evaluated(super::contracts::ClauseEvaluationVerdict::True) => {}
                InvariantReading::Evaluated(super::contracts::ClauseEvaluationVerdict::False) => {
                    failed = true;
                    over.get_or_insert(reference);
                }
                InvariantReading::Evaluated(
                    super::contracts::ClauseEvaluationVerdict::Undecided(
                        ClauseOutcome::KernelStopped(stop),
                    ),
                ) => return Err(settled_record(Box::new(stop.clone()))),
                InvariantReading::Shared(outcome)
                    if matches!(outcome.as_ref(), ClauseOutcome::KernelStopped(_)) =>
                {
                    let ClauseOutcome::KernelStopped(stop) = outcome.as_ref() else {
                        unreachable!()
                    };
                    return Err(settled_record(Box::new(stop.clone())));
                }
                InvariantReading::Evaluated(
                    super::contracts::ClauseEvaluationVerdict::Undecided(_),
                )
                | InvariantReading::Shared(_) => {
                    return Err(ModelBasedTestError::InvariantUndetermined {
                        clause: clause.to_owned(),
                    })
                }
            }
        }
    }
    if failed {
        detail.replace(Some(ModelBasedTraceEvidence {
            initial_state: initial_state_index(system, trace, ctx)?,
            over,
            terminal_stutter: false,
            contract: None,
        }));
    }
    Ok(if failed {
        CaseResult::Fail(CaseFailure::InvariantViolated)
    } else {
        CaseResult::Pass
    })
}

/// The index of `trace`'s initial state in the subject's ordered initial
/// states (FSpec FR-364 `initial_state`).
#[implements("FR-752-AC-22")]
fn initial_state_index(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    ctx: &mut EvalContext<'_>,
) -> Result<usize, ModelBasedTestError> {
    let initial = if system.initial_domain {
        ordered_initial_states(
            system,
            trace.initial_context.max_states.unwrap_or(usize::MAX),
            ctx,
        )?
    } else {
        crate::simulation::order::sorted_initial(system, super::identity_limits(), ctx)?
    };
    initial
        .iter()
        .position(|initial| initial.key == trace.trace.initial)
        .ok_or(ModelBasedTestError::Coverage)
}

/// What `node` says of `trace`: under closed finite-trace semantics, or,
/// for a `truncated` trace, as a prefix of an unknown continuation, which
/// fails only when every continuation violates the clause.
#[implements("FR-752-AC-18", "FR-752-AC-19")]
#[implements("FR-752-AC-22")]
fn temporal_result(
    system: &ModelSystem<'_>,
    node: &TemporalTarget<'_>,
    trace: &ModelTrace,
    truncated: bool,
    detail: &RefCell<Option<ModelBasedTraceEvidence>>,
    ctx: &mut EvalContext<'_>,
) -> Result<CaseResult, ModelBasedTestError> {
    detail.replace(None);
    let Some((_, states)) = super::rebuild_model_trace(
        system,
        &trace.trace.initial,
        &trace.trace.steps,
        trace.trace.provenance.as_ref(),
        None,
        &trace.initial_context,
        ctx,
    )?
    else {
        return Err(ModelBasedTestError::Shrink(
            ModelShrinkError::NotCounterexample,
        ));
    };
    // FR-125-AC-13: the typed empty claim names its outcome.
    let over = &node.clause().over().1;
    let instances = match system.claim_instances(over, ctx.bounds(), ctx.builder()) {
        Ok(instances) => instances.as_slice().to_vec(),
        Err(NoClaimInstances::NotSimulated(error)) => return Err(error.into()),
        Err(empty) => {
            return Err(ModelBasedTestError::ClauseUndetermined {
                clause: node.clause().name().to_owned(),
                outcome: empty.to_string(),
            })
        }
    };
    let len = u64::try_from(states.len()).map_err(|_| ModelBasedTestError::ClauseUndetermined {
        clause: node.clause().name().to_owned(),
        outcome: "trace length exceeds u64".to_owned(),
    })?;
    let mut failing = None;
    let mut discarded = false;
    let infinite = node.clause().profile()
        == filament_checked::model::temporal::TemporalProfile::InfiniteTrace;
    // An infinite-trace clause reads a trace that ends at a terminal state as
    // the lasso whose loop is the one terminal stutter step, and a trace cut
    // at a state with successors as a prefix of an unknown continuation.
    let terminal = infinite
        && !truncated
        && match states.last() {
            Some(last) => matches!(
                crate::simulation::order::expand(&super::ModelRunView::new(system, None), last, super::identity_limits(), ctx)?,
                Expanded::Successors { ref successors, .. } if successors.is_empty()
            ),
            None => false,
        };
    let open = truncated || (infinite && !terminal);
    for instance in instances {
        let mut letters = node.letters(system, ctx)?;
        let mut temporal_letters = ModelTemporalLetters {
            letters: &mut letters,
            instance: instance.clone(),
            states: &states,
            node,
            capture_values: BTreeMap::new(),
            selected_activation: None,
        };
        let outcome = if open {
            crate::temporal::evaluate_open_prefix(node.clause(), len, &mut temporal_letters, ctx)?
        } else if terminal {
            crate::temporal::evaluate(
                node.clause(),
                crate::temporal::TemporalTrace::Lasso {
                    prefix: len.saturating_sub(1),
                    loop_len: 1,
                },
                &mut temporal_letters,
                ctx,
            )?
        } else {
            crate::temporal::evaluate(
                node.clause(),
                crate::temporal::TemporalTrace::Finite { len },
                &mut temporal_letters,
                ctx,
            )?
        };
        let outcome = match outcome {
            crate::temporal::TemporalOutcome::Incomplete(record) => {
                return Err(settled_record(record));
            }
            outcome => outcome,
        };
        match outcome.category() {
            Category::Success => {}
            Category::Violation => {
                let disposition = match outcome {
                    crate::temporal::TemporalOutcome::Violated { .. } => {
                        CaseFailure::TemporalViolated
                    }
                    crate::temporal::TemporalOutcome::Undefined(_) => {
                        CaseFailure::TemporalUndefined
                    }
                    _ => CaseFailure::TemporalViolation,
                };
                failing = Some(disposition);
                let over = match &node.clause().over().1 {
                    ValueType::Reference(parameter) => Some(
                        system
                            .written_reference(
                                parameter.clone(),
                                &instance,
                                ctx.bounds(),
                                ctx.builder(),
                            )?
                            .map_err(|_| ModelBasedTestError::Coverage)?,
                    ),
                    _ => None,
                };
                detail.replace(Some(ModelBasedTraceEvidence {
                    initial_state: initial_state_index(system, trace, ctx)?,
                    over,
                    terminal_stutter: terminal,
                    contract: None,
                }));
                break;
            }
            // FSpec FR-190 infinite-trace clause: a trace cut at a
            // non-terminal state leaves the verdict unknown, never false,
            // and the evaluated case passes.
            Category::Pending | Category::Indeterminate | Category::Inconclusive
                if infinite && !terminal => {}
            Category::Undefined
            | Category::Pending
            | Category::Indeterminate
            | Category::Inconclusive => discarded = true,
            Category::Unsupported | Category::Refusal | Category::InternalFailure => {
                return Err(ModelBasedTestError::ClauseUndetermined {
                    clause: node.clause().name().to_owned(),
                    outcome: format!("{outcome:?}"),
                });
            }
            Category::Incomplete => {
                return Err(ModelBasedTestError::ClauseUndetermined {
                    clause: node.clause().name().to_owned(),
                    outcome: format!("{outcome:?}"),
                });
            }
        }
    }
    Ok(failing.map_or_else(
        || {
            if discarded {
                CaseResult::Discard(ModelBasedTestDiscardReason::NoCheckPoint)
            } else {
                CaseResult::Pass
            }
        },
        CaseResult::Fail,
    ))
}

/// What a temporal clause says of a run of model states (FSpec FR-803).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseReading {
    /// Every instance holds.
    Holds,
    /// Some instance is violated.
    Violated,
    /// An instance settles neither way.
    Undecided,
    /// A value or storage bound stopped the evaluation.
    Incomplete {
        /// The exhausted accounting counter.
        counter: &'static str,
        /// The counter's configured limit.
        value: u64,
    },
}

fn read_temporal_target(
    system: &ModelSystem<'_>,
    node: &TemporalTarget<'_>,
    states: &[super::ModelSimState],
    closed: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseReading, ModelBasedTestError> {
    let undetermined = |outcome: String| ModelBasedTestError::ClauseUndetermined {
        clause: node.clause().name().to_owned(),
        outcome,
    };
    let len = u64::try_from(states.len()).map_err(|_| undetermined("trace length".to_owned()))?;
    let instances = system.instances(&node.clause().over().1, ctx.bounds(), ctx.builder())?;
    let mut reading = ClauseReading::Holds;
    for instance in instances {
        let mut letters = node.letters(system, ctx)?;
        let mut temporal_letters = ModelTemporalLetters {
            letters: &mut letters,
            instance,
            states,
            node,
            capture_values: BTreeMap::new(),
            selected_activation: None,
        };
        let outcome = if closed
            && node.clause().profile()
                == filament_checked::model::temporal::TemporalProfile::InfiniteTrace
        {
            crate::temporal::evaluate(
                node.clause(),
                crate::temporal::TemporalTrace::Lasso {
                    prefix: len.saturating_sub(1),
                    loop_len: 1,
                },
                &mut temporal_letters,
                ctx,
            )?
        } else if closed {
            crate::temporal::evaluate(
                node.clause(),
                crate::temporal::TemporalTrace::Finite { len },
                &mut temporal_letters,
                ctx,
            )?
        } else {
            crate::temporal::evaluate_open_prefix(node.clause(), len, &mut temporal_letters, ctx)?
        };
        let outcome = match outcome {
            crate::temporal::TemporalOutcome::Incomplete(record) => {
                return match ReachedBound::of_record(&record) {
                    Some(reached) => Ok(ClauseReading::Incomplete {
                        counter: reached.counter,
                        value: reached.value,
                    }),
                    None => Err(settled_record(record)),
                };
            }
            outcome => outcome,
        };
        match outcome.category() {
            Category::Success => {}
            Category::Violation => return Ok(ClauseReading::Violated),
            Category::Undefined
            | Category::Pending
            | Category::Indeterminate
            | Category::Inconclusive => reading = ClauseReading::Undecided,
            _ => return Err(undetermined(format!("{outcome:?}"))),
        }
    }
    Ok(reading)
}

struct ModelTemporalLetters<'l, 's, 'a, 'n> {
    letters: &'l mut super::ClauseLetters<'s, 'a>,
    instance: crate::model_subject::ModelInstance,
    states: &'l [super::ModelSimState],
    node: &'l TemporalTarget<'n>,
    /// Capture values fixed at each origin or activating position.
    capture_values: BTreeMap<u64, Vec<Value>>,
    /// The on-each activation whose captures subsequent atoms read.
    selected_activation: Option<u64>,
}

impl ModelTemporalLetters<'_, '_, '_, '_> {
    fn state(
        &self,
        position: crate::temporal::TemporalPosition,
    ) -> Result<&super::ModelSimState, crate::temporal::LetterStop> {
        let index = usize::try_from(position.index()).map_err(|_| {
            crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-fits-trace",
                ),
            )
        })?;
        self.states.get(index).ok_or_else(|| {
            crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "temporal-position-is-in-trace",
                ),
            )
        })
    }
}

impl crate::temporal::TemporalLetters for ModelTemporalLetters<'_, '_, '_, '_> {
    fn atom_class(&self, atom: filament_checked::model::temporal::FormulaNodeId) -> usize {
        self.letters.atom_class(atom)
    }

    fn begin_position(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &EvalContext<'_>,
    ) -> Result<(), crate::temporal::LetterStop> {
        crate::model_subject::ModelLetters::begin_temporal_position(
            self.letters,
            self.state(position)?,
            position,
            ctx,
        )
    }

    fn atom(
        &mut self,
        atom: filament_checked::model::temporal::FormulaNodeId,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        let capture_position = match self.node.clause().capture_site() {
            filament_checked::model::temporal::CaptureSite::Origin => 0,
            filament_checked::model::temporal::CaptureSite::Never => position.index(),
            filament_checked::model::temporal::CaptureSite::Activations => {
                self.selected_activation.unwrap_or_else(|| position.index())
            }
        };
        let captures = self
            .capture_values
            .get(&capture_position)
            .map_or(&[][..], Vec::as_slice);
        self.letters
            .atom_with_captures(atom, &self.instance, self.state(position)?, captures, ctx)
            .map_err(Into::into)
    }

    fn activation(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::AtomReading, crate::temporal::LetterStop> {
        crate::model_subject::ModelLetters::activation(
            self.letters,
            &self.instance,
            self.state(position)?,
            ctx,
        )
        .map_err(Into::into)
    }

    fn captures(
        &mut self,
        position: crate::temporal::TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<crate::temporal::CaptureReading, crate::temporal::LetterStop> {
        let (reading, values) = self
            .letters
            .captures_with_values(&self.instance, self.state(position)?, ctx)
            .map_err(crate::temporal::LetterStop::from)?;
        self.capture_values.insert(position.index(), values);
        Ok(reading)
    }

    #[implements("FSpec-FR-803-AC-2")]
    fn select_activation(
        &mut self,
        activation: crate::temporal::TemporalPosition,
    ) -> Result<(), crate::temporal::LetterStop> {
        let position = activation.index();
        if !self.capture_values.contains_key(&position) {
            return Err(crate::temporal::LetterStop::Fault(
                filament_semantic_value::catalog::InternalFault::new(
                    "model-based-test",
                    "captured-activation-has-retained-values",
                ),
            ));
        }
        self.selected_activation = Some(position);
        Ok(())
    }

    fn reads_captures(&self, atom: filament_checked::model::temporal::FormulaNodeId) -> bool {
        self.node.reads_captures(
            filament_checked::model::temporal::FormulaNodeId::from_arena_index(atom.index()),
        )
    }
}

/// What a run's expansions did not cover.
#[derive(Default)]
struct RunStops {
    /// The first reached bound, which a run with no counterexample reports.
    reached: RefCell<Option<ExpansionFailure>>,
}

impl RunStops {
    fn note(&self, stop: ExpansionFailure) {
        let mut reached = self.reached.borrow_mut();
        if reached.is_none() {
            *reached = Some(stop);
        }
    }

    /// The value of `expansion`, or `None` when it reached the candidate
    /// bound, which is noted so that the run goes on with its other states.
    fn within<T>(
        &self,
        expansion: Result<T, ExpansionFailure>,
    ) -> Result<Option<T>, ModelBasedTestError> {
        match expansion {
            Ok(value) => Ok(Some(value)),
            Err(stop) if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) => {
                self.note(stop);
                Ok(None)
            }
            Err(stop) => Err(ModelBasedTestError::Expansion(stop)),
        }
    }

    /// The value of `expansion`, noting the candidate bound when it stopped
    /// there: partition search passes over every stopped state.
    fn noted<T>(
        &self,
        expansion: Result<T, ExpansionFailure>,
    ) -> Result<Option<T>, ExpansionFailure> {
        match expansion {
            Ok(value) => Ok(Some(value)),
            Err(stop) if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) => {
                self.note(stop);
                Ok(None)
            }
            Err(stop) => Err(stop),
        }
    }
}

/// Whether the sampler ended `trace` at a stopped expansion before it held
/// `max_trace_length` steps.
fn stopped_short(trace: &ModelTrace, max_trace_length: usize) -> bool {
    trace.trace.steps.len() < max_trace_length
        && trace
            .trace
            .provenance
            .as_ref()
            .is_some_and(|provenance| matches!(provenance.stopped, StopReason::Stopped(_)))
}

/// Whether a sampled trace is truncated: stopped before `max_trace_length`,
/// or, when the step setting cut that length (`step_cut`), left with a
/// successor or a stopped expansion at its end. A reached bound at its final
/// state is noted in `stops`. The sampler records only a stop's catalog
/// code, so the trace's final state is expanded again to read the limit.
#[implements("FR-752-AC-13", "FR-752-AC-18", "FR-752-AC-19")]
#[implements("FR-752-AC-22")]
fn sampled_truncation(
    system: &ModelSystem<'_>,
    trace: &ModelTrace,
    omitted_clause: Option<&NodeKey>,
    max_trace_length: usize,
    step_cut: bool,
    stops: &RunStops,
    ctx: &mut EvalContext<'_>,
) -> Result<bool, ModelBasedTestError> {
    let stopped = trace
        .trace
        .provenance
        .as_ref()
        .is_some_and(|provenance| matches!(provenance.stopped, StopReason::Stopped(_)));
    let short = trace.trace.steps.len() < max_trace_length;
    let cut = step_cut && !short;
    if !stopped && !cut {
        return Ok(false);
    }
    let view = super::trace_view(
        system,
        &trace.trace,
        &trace.initial_context,
        omitted_clause.cloned(),
        &*ctx,
    )?;
    let Some(mut state) =
        crate::simulation::order::sorted_initial(&view, super::identity_limits(), ctx)?
            .into_iter()
            .find(|initial| initial.key == trace.trace.initial)
            .map(|initial| initial.state)
    else {
        return Err(ModelBasedTestError::Coverage);
    };
    let mut steps = trace.trace.steps.iter();
    loop {
        match crate::simulation::order::expand(&view, &state, super::identity_limits(), ctx)? {
            Expanded::Successors { successors, .. } => {
                let Some(step) = steps.next() else {
                    return Ok(cut && !successors.is_empty());
                };
                state = successors
                    .into_iter()
                    .find(|successor| {
                        successor.transition == step.transition && successor.key == step.key
                    })
                    .ok_or(ModelBasedTestError::Coverage)?
                    .state;
            }
            Expanded::Stopped(stop) => {
                if stop.limit().is_some() {
                    stops.note(stop);
                }
                return Ok(short || cut);
            }
        }
    }
}

/// Each operation's reachability reason, and the stop when the exploration
/// reached the candidate bound.
type OperationReachability = (
    Vec<(String, ModelOperationCoverageReason)>,
    Option<ExpansionFailure>,
);

#[implements("FR-752-AC-22")]
fn operation_reachability(
    system: &ModelSystem<'_>,
    max_depth: usize,
    limits: ExplorationLimits,
    ctx: &mut EvalContext<'_>,
) -> Result<OperationReachability, ModelBasedTestError> {
    struct Pending {
        initial_context: super::TraceInitial,
        state: super::ModelSimState,
        initial: crate::simulation::StateKey,
        initial_state: usize,
        steps: Vec<SimulationTraceStep<ModelTransition>>,
    }

    let operations = system.operations();
    if operations.is_empty() {
        return Ok((Vec::new(), None));
    }
    let initial = match ordered_initial_states(system, limits.max_states, ctx) {
        Ok(initial) => initial,
        Err(error) => {
            let Some(stopped_by) = initial_limit(&error) else {
                return Err(error);
            };
            return Ok((
                operations
                    .into_iter()
                    .map(|(_, _, identity)| {
                        (
                            identity.to_owned(),
                            ModelOperationCoverageReason::Undetermined {
                                stopped_by: stopped_by.clone(),
                            },
                        )
                    })
                    .collect(),
                None,
            ));
        }
    };
    let mut enabled = BTreeMap::<String, ModelEnabledAt>::new();
    let mut visited = HashMap::<Vec<u8>, usize>::new();
    let mut queue = VecDeque::new();
    let mut stopped = None;
    let mut candidate_stop = None;
    for (initial_state, initial) in initial.into_iter().enumerate() {
        let (key, _) = system.state_key(
            &initial.state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &*ctx,
        )?;
        if visited.contains_key(&key) {
            continue;
        }
        if visited.len() >= limits.max_states {
            stopped = Some((
                ModelOperationCoverageLimit::States,
                u128::try_from(limits.max_states).unwrap_or(u128::MAX),
            ));
            break;
        }
        visited.insert(key, 0);
        queue.push_back(Pending {
            initial_context: directed_initial(&initial.state, limits.max_states),
            state: initial.state,
            initial: initial.key,
            initial_state,
            steps: Vec::new(),
        });
    }

    let mut transitions = 0_usize;
    while let Some(current) = queue.pop_front() {
        if current.steps.len() >= max_depth {
            queue.push_front(current);
            break;
        }
        let successors = match crate::simulation::order::expand(
            &super::ModelRunView::new(system, None),
            &current.state,
            super::identity_limits(),
            ctx,
        )? {
            Expanded::Successors { successors, .. } => successors,
            Expanded::Stopped(stop)
                if matches!(stop.limit(), Some(ExpansionLimit::MaxCandidates)) =>
            {
                stopped = Some((
                    ModelOperationCoverageLimit::Candidates,
                    u128::from(system.limits.max_candidates),
                ));
                candidate_stop = Some(stop);
                break;
            }
            Expanded::Stopped(stop) => return Err(ModelBasedTestError::Expansion(stop)),
        };
        let mut previous = None;
        let mut ordinal = 0_usize;
        for successor in successors {
            if transitions >= limits.max_transitions {
                stopped = Some((
                    ModelOperationCoverageLimit::Transitions,
                    u128::try_from(limits.max_transitions).unwrap_or(u128::MAX),
                ));
                break;
            }
            transitions = transitions.saturating_add(1);
            ordinal = if previous.as_ref() == Some(&successor.transition) {
                ordinal.saturating_add(1)
            } else {
                0
            };
            previous = Some(successor.transition.clone());
            if !enabled.contains_key(successor.transition.operation()) {
                let prefix = replayed_invocation_prefix(
                    system,
                    &current.initial,
                    &current.steps,
                    &current.initial_context,
                    ctx,
                )?;
                enabled.insert(
                    successor.transition.operation().to_owned(),
                    ModelEnabledAt {
                        initial_state: current.initial_state,
                        prefix,
                    },
                );
            }
            if enabled.len() == operations.len() {
                queue.clear();
                break;
            }
            let (key, _) = system.state_key(
                &successor.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &*ctx,
            )?;
            let depth = current.steps.len().saturating_add(1);
            if visited.contains_key(&key) {
                continue;
            }
            if visited.len() >= limits.max_states {
                stopped = Some((
                    ModelOperationCoverageLimit::States,
                    u128::try_from(limits.max_states).unwrap_or(u128::MAX),
                ));
                break;
            }
            visited.insert(key, depth);
            let mut steps = current.steps.clone();
            steps.push(SimulationTraceStep {
                transition: successor.transition,
                ordinal,
                key: successor.key,
            });
            queue.push_back(Pending {
                initial_context: current.initial_context.clone(),
                state: successor.state,
                initial: current.initial.clone(),
                initial_state: current.initial_state,
                steps,
            });
        }
        if stopped.is_some() {
            break;
        }
    }

    let bounded = !queue.is_empty();
    let size_bounded = system
        .max_value_bits
        .load(std::sync::atomic::Ordering::Relaxed)
        > 0;
    let reasons = operations
        .into_iter()
        .map(|(_, _, identity)| {
            let reason = if let Some(path) = enabled.get(identity) {
                ModelOperationCoverageReason::NotGenerated {
                    enabled_at: path.clone(),
                }
            } else if let Some((limit, value)) = stopped {
                ModelOperationCoverageReason::Undetermined {
                    stopped_by: limit.stopped_by(value),
                }
            } else if bounded || size_bounded {
                let mut bounds = Vec::new();
                if bounded {
                    bounds.push("max_trace_length".to_owned());
                }
                if size_bounded {
                    bounds.push("max_value_bits".to_owned());
                }
                ModelOperationCoverageReason::UnreachableWithinBound { bounds }
            } else {
                ModelOperationCoverageReason::Unreachable
            };
            (identity.to_owned(), reason)
        })
        .collect();
    Ok((reasons, candidate_stop))
}

/// FSpec FR-190 `value_bound_cuts.first`: when the run counted a cut, the
/// shortest prefix, in canonical step order, to a state whose expansion cut
/// an application, with that application's transition identity. When the
/// exploration limits stop that search before a cut the run's sampled traces
/// met, `first` is the shortest prefix of those traces to a cut.
#[implements("FR-752-AC-22")]
fn first_value_bound_cut(
    system: &ModelSystem<'_>,
    max_depth: usize,
    limits: ExplorationLimits,
    sampled: Option<&SampledCases<'_>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ModelBasedFirstValueBoundCut>, ModelBasedTestError> {
    if system.value_bound_cuts().is_empty() {
        return Ok(None);
    }
    struct Pending {
        initial_context: super::TraceInitial,
        state: super::ModelSimState,
        initial: crate::simulation::StateKey,
        initial_state: usize,
        steps: Vec<SimulationTraceStep<ModelTransition>>,
    }
    system.forget_applications();
    let mut visited = HashSet::<Vec<u8>>::new();
    let mut queue = VecDeque::new();
    let initial = match ordered_initial_states(system, limits.max_states, ctx) {
        Ok(initial) => initial,
        Err(error) if initial_limit(&error).is_some() => {
            return match sampled {
                Some(sampled) => first_sampled_cut(system, max_depth, sampled, ctx),
                None => Ok(None),
            }
        }
        Err(error) => return Err(error),
    };
    for (initial_state, initial) in initial.into_iter().enumerate() {
        let (key, _) = system.state_key(
            &initial.state,
            filament_semantic_value::identity_limits::IdentityLimits::default(),
            &*ctx,
        )?;
        if visited.len() >= limits.max_states || !visited.insert(key) {
            continue;
        }
        queue.push_back(Pending {
            initial_context: directed_initial(&initial.state, limits.max_states),
            state: initial.state,
            initial: initial.key,
            initial_state,
            steps: Vec::new(),
        });
    }
    let mut transitions = 0_usize;
    let mut found = None;
    'search: while let Some(current) = queue.pop_front() {
        system.capture_cut_transitions(true);
        let expanded = crate::simulation::order::expand(
            &super::ModelRunView::new(system, None),
            &current.state,
            super::identity_limits(),
            ctx,
        );
        let cut = system.capture_cut_transitions(false);
        let expanded = expanded?;
        if let Some(transition) = cut.into_iter().next() {
            let prefix = replayed_invocation_prefix(
                system,
                &current.initial,
                &current.steps,
                &current.initial_context,
                ctx,
            )?;
            let transition = String::from_utf8(system.transition_key(&transition)?)
                .map_err(|_| ModelBasedTestError::Coverage)?;
            found = Some(ModelBasedFirstValueBoundCut {
                initial_state: current.initial_state,
                prefix,
                transition,
            });
            break 'search;
        }
        // A stopped expansion gives no successors; the run's record stands.
        let Expanded::Successors { successors, .. } = expanded else {
            continue;
        };
        if current.steps.len() >= max_depth {
            continue;
        }
        let mut previous = None;
        let mut ordinal = 0_usize;
        for successor in successors {
            transitions = transitions.saturating_add(1);
            if transitions > limits.max_transitions {
                break 'search;
            }
            ordinal = if previous.as_ref() == Some(&successor.transition) {
                ordinal.saturating_add(1)
            } else {
                0
            };
            previous = Some(successor.transition.clone());
            let (key, _) = system.state_key(
                &successor.state,
                filament_semantic_value::identity_limits::IdentityLimits::default(),
                &*ctx,
            )?;
            if visited.len() >= limits.max_states || !visited.insert(key) {
                continue;
            }
            let mut steps = current.steps.clone();
            steps.push(SimulationTraceStep {
                transition: successor.transition,
                ordinal,
                key: successor.key,
            });
            queue.push_back(Pending {
                initial_context: current.initial_context.clone(),
                state: successor.state,
                initial: current.initial.clone(),
                initial_state: current.initial_state,
                steps,
            });
        }
    }
    if found.is_none() {
        if let Some(sampled) = sampled {
            found = first_sampled_cut(system, max_depth, sampled, ctx)?;
        }
    }
    found.map(Some).ok_or(ModelBasedTestError::Coverage)
}

/// The seeded cases a run sampled, which sample the same traces again.
struct SampledCases<'a> {
    max_states: usize,
    sampler: &'a DefinitionRef,
    seed: u64,
    cases: std::ops::Range<u64>,
    position_limit: u64,
    omitted_clause: Option<&'a NodeKey>,
}

/// The shortest prefix of a sampled trace to a state whose expansion cuts an
/// application, the earliest case among equals.
#[implements("FR-752-AC-22")]
fn first_sampled_cut(
    system: &ModelSystem<'_>,
    max_depth: usize,
    sampled: &SampledCases<'_>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<ModelBasedFirstValueBoundCut>, ModelBasedTestError> {
    let mut found: Option<ModelBasedFirstValueBoundCut> = None;
    for case in sampled.cases.clone() {
        let mut trace = sample_model_with_omitted_clause(
            system,
            sampled.position_limit,
            sampled.sampler,
            (sampled.seed, case),
            max_depth,
            sampled.omitted_clause.cloned(),
            ctx,
        )?;
        trace.initial_context.max_states = Some(sampled.max_states);
        let Some((_, states)) = super::rebuild_model_trace(
            system,
            &trace.trace.initial,
            &trace.trace.steps,
            trace.trace.provenance.as_ref(),
            sampled.omitted_clause,
            &trace.initial_context,
            ctx,
        )?
        else {
            continue;
        };
        let shorter = found.as_ref().map_or(states.len(), |cut| cut.prefix.len());
        for (depth, state) in states.iter().enumerate().take(shorter) {
            system.forget_applications();
            system.capture_cut_transitions(true);
            let expanded = crate::simulation::order::expand(
                &super::ModelRunView::new(system, sampled.omitted_clause.cloned()),
                state,
                super::identity_limits(),
                ctx,
            );
            let cut = system.capture_cut_transitions(false);
            expanded?;
            let Some(transition) = cut.into_iter().next() else {
                continue;
            };
            let prefix = trace.trace.steps[..depth]
                .iter()
                .map(|step| {
                    String::from_utf8(system.transition_key(&step.transition)?)
                        .map_err(|_| ModelBasedTestError::Coverage)
                })
                .collect::<Result<Vec<_>, _>>()?;
            found = Some(ModelBasedFirstValueBoundCut {
                initial_state: initial_state_index(system, &trace, ctx)?,
                prefix,
                transition: String::from_utf8(system.transition_key(&transition)?)
                    .map_err(|_| ModelBasedTestError::Coverage)?,
            });
            break;
        }
    }
    Ok(found)
}

#[implements("FR-752-AC-22")]
fn replayed_invocation_prefix(
    system: &ModelSystem<'_>,
    initial: &crate::simulation::StateKey,
    steps: &[SimulationTraceStep<ModelTransition>],
    context: &super::TraceInitial,
    ctx: &mut EvalContext<'_>,
) -> Result<Vec<String>, ModelBasedTestError> {
    super::rebuild_model_trace(system, initial, steps, None, None, context, ctx)?
        .ok_or(ModelBasedTestError::Coverage)?;
    steps
        .iter()
        .map(|step| {
            let bytes = system.transition_key(&step.transition)?;
            String::from_utf8(bytes).map_err(|_| ModelBasedTestError::Coverage)
        })
        .collect()
}
include!("model_based_refusal_tests.rs");
