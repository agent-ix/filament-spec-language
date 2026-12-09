// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-109: `fsl_replay::spine::run_clause`, the spine's clause-run
//! entry beside [`super::call::run`]'s function-run entry (ADR-011 §5).
//!
//! Compiles a `1-draft` unit through the spine ([`super::compile`]),
//! resolves one state clause or one Boolean function run as a claim by
//! name, admits the supplied observations (FR-106,
//! `fsl_semantics::model::observation`), evaluates through S6a (FR-107's
//! `evaluate_clause`, or `CheckedPackage::call` for a `Function`
//! selection) and returns one [`ClauseRunReport`]: a typed disposition.
//! Reuses FR-100's outcome mapping ([`super::call::convert_outcome`]) by
//! reference, rather than restating it.

use filament_checked::node::{CheckedLiteral, Connective, NodeKind};
use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::{Cancel, Identifier, Meter, ScalarLimits, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::Source;
use fsl_foundation::source_map::NativeLanguage;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::CheckedStateClause;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_current_snapshot, admit_frame_invocation, admit_observations, population_universe_for,
    AdmissionFailure, AdmissionRecord, AdmittedInvocation, AdmittedObservations, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, DocumentRef, FrameFacts, FrameWitness,
    ObservationLimits, OperationFacts, Provisions,
};
use fsl_semantics::CheckedGraph;
use ix_trace_rs::implements;

mod checked_admission;
mod clause_state;
mod correction;
mod disposition_walk;
mod late_data;
mod ledger_wire;
pub(crate) mod model_trace;
mod native_failure;
mod package_authentication;
mod package_state;
mod progress;
mod temporal;
mod trace_refusal;
mod trace_subject;
pub use clause_state::{
    assertion_json, assertion_of, incomplete_json, incomplete_of, pending_report, AdmittedPosition,
    AdmittedValue, Advance, ClauseLimits, ClauseMark, ClauseOpen, ClauseProgress, ClauseRefusal,
    ClauseState, ClauseTraceKind, CLAUSE_STATE_FORMAT,
};
pub(crate) use correction::run_correction;
pub use correction::{
    read_evidence_ledger, settle_correction, settle_run_correction, CorrectionRecord,
    CorrectionRefusal, EvidenceLedgerFile, EvidenceLedgerReadError, RunRelation,
    EVIDENCE_LEDGER_FORMAT,
};
pub use ledger_wire::{read_ledger, write_ledger, LedgerReadError};
pub use model_trace::{run_package_behaviours, PackageBehaviours};
pub use native_failure::{IdentityEncodingRefusal, NativeConstructionFailure};
pub use package_authentication::{
    authenticate_emission, AuthenticationFailure, PackageAuthentication, PackagesStage,
};
pub use package_state::{
    package_function_claim_refusal, package_function_claim_report,
    package_function_claim_snapshot_refusal, run_package_state_clause, PackageStateClauseRequest,
};
pub use progress::{
    ContradictedDimension, LedgerBinding, ObservedPosition, ProgressAssertion, ProgressClosure,
    ProgressCompleteness, ProgressContradiction, ProgressLedger, ProgressLedgerEntry,
    ProgressLimitReached, ProgressLowerBoundary, ProgressValue,
};
use temporal::TemporalRun;
pub use temporal::SAMPLE_AUTHORITY;
pub use temporal::{
    admit_progress, authenticate_package_trace, clause_trace_binding, disposition_report,
    name_clause_atom, render_clause_atom, run_package_sampled, run_package_sampled_authenticated,
    run_package_sampled_authenticated_with_budget, run_package_snapshots, run_package_temporal,
    run_package_temporal_bounded, run_package_valuation, sample_position, AdmittedLate,
    FiniteWindowAssessment, FiniteWindowPremises, FiniteWindowReport, FiniteWindowReportView,
    FiniteWindowSupport, LateEntry, LateInputs, OverObject, PackageAtomAttributionFailure,
    PackageSampledRequest, PackageSelectionNotRead, PackageSnapshotRequest, PackageTemporalRequest,
    ProgressRefusal, RenderedClauseAtom, SharedFiniteWindowReport, SharedWindowEvaluation,
    TemporalAuthentication, TimedObservation, TimestampedCover, TimestampedMissingValuation,
    TimestampedObservation, TimestampedOrderKey, TimestampedWindow, TraceBinding, TraceInput,
    DEFAULT_MODEL_MAX_CANDIDATES,
};
pub(crate) use temporal::{trace_refusal, verdict};
pub use trace_refusal::profile_reads;
pub use trace_refusal::TraceRefusal;
pub(crate) use trace_refusal::REASONS as TRACE_REFUSAL_REASONS;
pub use trace_subject::{
    run_package_trace_subject, run_trace_subject_clause, PackageTraceSubjectRequest,
    TraceSubjectClauseRequest,
};

use super::call::{
    convert_call_failure, convert_outcome, run_compiled as run_call_compiled, select, CallSources,
};
pub(crate) use super::call::{CallOutcome, CallValue, RunRefusal};
use super::lifecycle as front_end;
use super::{CompileRefusal, DependencyInput, RequestClocks, SpineLimits};
use crate::proof_result::SettlementBasis;
use crate::result::SeparatingWitnessRecord;
use crate::witness::derive_separating_witness;
pub use fsl_foundation::consequent::{
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentObservationLimits,
    ConsequentState,
};

/// FR-109's `Function` selection argument value: FR-100's canonical
/// integer, or an object reference resolved in the selection's current
/// snapshot.
#[derive(Clone, Debug)]
pub enum ClauseArgumentValue {
    /// A canonical integer (FR-100's rule): the integer itself, or `0`/`1`
    /// for a `Boolean` parameter.
    Integer(i64),
    /// `{"reference": {population, key}}`.
    Reference {
        /// The population identity.
        population: String,
        /// The object's declared key.
        key: String,
    },
    /// Any other FR-650 run value form, read against the parameter's type.
    Form(serde_json::Value),
}

/// One `{parameter, value}` argument of a `Function` selection.
#[derive(Clone, Debug)]
pub struct ClauseArgument {
    /// The parameter's declared name.
    pub parameter: String,
    /// The argument's value.
    pub value: ClauseArgumentValue,
}

/// FR-109's selection: a state clause (FR-106's [`ClauseSelection`]), a
/// Boolean function run as a claim, (FR-115) an operation frame, or (FR-330)
/// a temporal clause over a supplied trace.
#[derive(Clone, Debug)]
pub enum ClauseRunSelection {
    /// A state clause, admitted per FR-106.
    Clause(ClauseSelection),
    /// A state clause with its selected current snapshot's caller path.
    ClauseWithPath {
        /// The selected state clause.
        selection: ClauseSelection,
        /// The caller's path for its current snapshot, when retained.
        snapshot_path: Option<String>,
    },
    /// A function, called as a claim (FR-109's own `Function` selection).
    Function {
        /// The function's name (FR-100's `function` rule; one segment,
        /// resolved by `super::call::select`).
        name: String,
        /// The call's arguments, one per parameter, in any order.
        arguments: Vec<ClauseArgument>,
        /// The current snapshot each object argument resolves against.
        snapshot: DocumentRef,
        /// The caller's path for the snapshot, when retained by its adapter.
        snapshot_path: Option<String>,
    },
    /// A public-command function claim with canonical arguments and the
    /// caller's supplied-value limits and cancellation handle.
    CanonicalFunction {
        /// The selected predicate's name.
        name: String,
        /// Canonical values exactly as the public request supplied them.
        arguments: Vec<super::WireArgument>,
        /// The caller's current snapshot, including its genuine document bytes.
        snapshot: super::SuppliedObservation,
        /// The caller's cumulative supplied-value ceilings.
        supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
        /// The handle shared by compilation, conversion and execution.
        cancel: Cancel,
    },
    /// FR-115: an operation's frame, checked over one invocation. The
    /// request carries no frame and no permission: the frame comes only from
    /// the compiled package (FSpec FR-013-AC-3).
    Frame {
        /// The operation `M::T::op`.
        operation: OperationName,
        /// The `filament.state.invocation/v1` document, with its pre and post
        /// snapshots in the provision.
        invocation: DocumentRef,
    },
    /// FR-330: a temporal clause, run over a supplied trace.
    Temporal {
        /// The temporal clause's declared name.
        name: String,
        /// The observations the clause is run over.
        trace: TraceInput,
        /// The object the clause's `over` parameter names, resolved in the
        /// observation at position 0.
        over: OverObject,
        /// FR-502: the progress ledger the caller carries from its earlier
        /// requests of this clause; `None` evaluates the trace alone.
        ledger: Option<ProgressLedger>,
    },
    /// FR-641: a temporal clause over a declared record trace subject, run over
    /// a trace of record samples. Each position of `trace` is a sample carried
    /// as [`sample_position`]; the clause's subject parameter is bound to the
    /// sample at each position and no `over` object exists.
    SampledTemporal {
        /// The temporal clause's declared name.
        name: String,
        /// The samples the clause is run over.
        trace: TraceInput,
        /// FR-502: the progress ledger carried from earlier requests.
        ledger: Option<ProgressLedger>,
    },
}

impl ClauseRunSelection {
    /// The name an FR-286 `monitor` item carries for this selection: the
    /// clause, function or temporal clause name, or the frame's operation
    /// as `M::T::op`.
    #[must_use]
    pub fn clause_name(&self) -> String {
        match self {
            Self::Clause(selection) | Self::ClauseWithPath { selection, .. } => {
                selection.name.clone()
            }
            Self::CanonicalFunction { name, .. }
            | Self::Function { name, .. }
            | Self::Temporal { name, .. }
            | Self::SampledTemporal { name, .. } => name.clone(),
            Self::Frame { operation, .. } => format!(
                "{}::{}::{}",
                operation.model.as_str(),
                operation.object.as_str(),
                operation.operation.as_str()
            ),
        }
    }

    /// FR-645: the member path, from `clause`, of the part of the request's
    /// trace that the trace refusal `reason` is about; `None` for a selection
    /// that holds no trace.
    pub fn request_pointer(&self, reason: &str) -> Option<String> {
        match self {
            Self::Temporal { trace, .. } | Self::SampledTemporal { trace, .. } => {
                Some(trace.request_pointer(reason))
            }
            Self::Clause(_)
            | Self::ClauseWithPath { .. }
            | Self::Function { .. }
            | Self::CanonicalFunction { .. }
            | Self::Frame { .. } => None,
        }
    }
}

/// FR-115: the operation a `Frame` selection names, `M::T::op`: model
/// alias `M`, object type `T` and operation `op`, as FR-104 spells a
/// clause's operation. [`CheckedGraph::resolve_operation`] resolves it once
/// against the compiled package.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationName {
    /// The model alias `M`.
    pub model: Identifier,
    /// The object type `T`.
    pub object: Identifier,
    /// The operation `op`.
    pub operation: Identifier,
}

impl std::fmt::Display for OperationName {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "{}::{}::{}",
            self.model.as_str(),
            self.object.as_str(),
            self.operation.as_str()
        )
    }
}

/// FR-109 Inputs' unit: the program source, or an I3 extracted source.
///
/// `#[non_exhaustive]`: the `Extracted` variant exists only under the
/// `filament-extraction` feature, and Cargo unifies features across a build,
/// so a downstream match must not rely on which variants it sees.
#[derive(Debug)]
#[non_exhaustive]
pub enum ClauseRunSource {
    /// The unit's source bytes and its four FR-001 labels.
    Program {
        /// The unit's four FR-001 labels.
        identity: SourceIdentity,
        /// The source's display path; only displayed, never opened.
        path: String,
        /// The unit's source bytes.
        bytes: Vec<u8>,
    },
    /// An I3 extracted source (ADR-011 I3, `fsl-source`): the verified body
    /// `fsl_source::extract` returned. Its body, with the body's own
    /// identity and path, is the unit `compile` reads. Its declared fence language
    /// must be `ix:native`, or the run reports
    /// [`ClauseDisposition::UnknownLanguage`] at stage `compile`.
    #[cfg(feature = "filament-extraction")]
    Extracted(fsl_source::ExtractedSource),
}

/// The unit a [`ClauseRunSource`] compiles, borrowed from it.
struct Unit<'a> {
    identity: &'a SourceIdentity,
    path: &'a str,
    bytes: &'a [u8],
    /// The I3 extracted clause's declared fence language; `None` for a
    /// program source, whose language is its own header's.
    language: Option<&'a str>,
}

impl ClauseRunSource {
    fn unit(&self) -> Unit<'_> {
        match self {
            Self::Program {
                identity,
                path,
                bytes,
            } => Unit {
                identity,
                path,
                bytes,
                language: None,
            },
            #[cfg(feature = "filament-extraction")]
            Self::Extracted(extracted) => {
                let map = extracted.map();
                let body = map.body();
                Unit {
                    identity: body.identity(),
                    path: body.path(),
                    bytes: body.text().as_bytes(),
                    language: Some(extracted.language()),
                }
            }
        }
    }
}

/// The number of clauses an extracted unit declares, or `None` for a program
/// source. A clause is a state clause or a temporal clause. It reads the
/// unit the front end already parsed, so a body is parsed once.
fn extracted_clause_count(unit: &Unit<'_>, parsed: &front_end::ParsedUnitSource) -> Option<usize> {
    unit.language?;
    Some(
        parsed
            .unit()
            .forms()
            .iter()
            .filter(|form| {
                matches!(
                    form.form(),
                    fsl_forms::DeclarationForm::StateClause(_)
                        | fsl_forms::DeclarationForm::Temporal(_)
                )
            })
            .count(),
    )
}

/// FR-109 Inputs: one clause-run request.
pub struct ClauseRunRequest {
    /// The unit: program source bytes, or an I3 extracted source.
    pub source: ClauseRunSource,
    /// The package manifest's top-level name; never derived from source.
    pub package_name: String,
    /// FR-056's package input.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// FR-099's dependency input.
    pub dependencies: DependencyInput,
    /// FR-106's snapshot provision.
    pub snapshots: fsl_semantics::model::observation::DocumentProvision,
    /// FR-106's invocation provision.
    pub invocations: fsl_semantics::model::observation::DocumentProvision,
    /// The selection.
    pub selection: ClauseRunSelection,
    /// The spine's stage limits.
    pub limits: SpineLimits,
    /// FR-106's observation limits.
    pub observation_limits: ObservationLimits,
    /// The evaluation meter's accounting limits (FR-100's `accounting` object).
    pub accounting: ScalarLimits,
    /// FR-640: the clock configurations of the unit's clock-bearing
    /// declarations, by clock name; empty when the request supplied none.
    pub clocks: RequestClocks,
}

/// Why [`run_clause`] returned no report: a request that cannot be formed
/// (FR-109 Outputs). Every compile, selection, admission or evaluation
/// result is a report, never this.
#[derive(Debug, thiserror::Error)]
pub enum ClauseRunRefusal {
    /// The unit's source is empty.
    #[error("the unit source is empty")]
    EmptySource,
}

/// Why a clause-run batch could not use one shared compilation.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ClauseRunBatchRefusal {
    /// The unit's source is empty.
    #[error("the unit source is empty")]
    EmptySource,
    /// The requests do not share one program, package, dependency, clock or
    /// limit input.
    #[error("the clause-run batch selects more than one compilation")]
    DifferentCompilation,
}

/// Result of FR-651's batch compile and independent selection runs.
pub enum ClauseRunBatchOutcome {
    /// The one shared compile succeeded and every request was evaluated.
    Reports(Vec<ClauseRunReport>),
    /// The shared compile refused before any selection ran.
    CompileRefusal(Box<ClauseRunReport>),
}

/// FR-109's disposition stage.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseRunStage {
    /// Compile (S1 to S4).
    Compile,
    /// Name resolution.
    Select,
    /// FR-106 admission.
    Admit,
    /// S6a evaluation.
    Evaluate,
}

/// FR-109's disposition: one record per non-`Evaluate` stage, or the S6a
/// outcome (FR-100's mapping, reused unchanged) for `Evaluate`.
pub enum ClauseDisposition {
    /// Exact source attribution or its original native owner refused.
    UseSource {
        /// The original typed refusal, without a substituted evaluator fault.
        failure: fsl_package::occurrence_source::UseSourceRefusal,
        /// The actual consuming slot, when the evaluator retained one.
        slot: Option<filament_contract_model::CheckedUseLocationSlot>,
    },
    /// An original disposition retained with its actual consuming slot.
    ConsumingSlot {
        /// The original semantic or call disposition.
        original: Box<ClauseDisposition>,
        /// The consuming slot that initiated the evaluation, never a callee root override.
        slot: filament_contract_model::CheckedUseLocationSlot,
    },
    /// Stage `compile`: the spine compile refused, naming its own cause
    /// code.
    Compile(Box<CompileRefusal>),
    /// Stage `compile`, category `refusal`, `unknown_language`: an I3
    /// extracted clause whose declared fence language is not `ix:native`
    /// Nothing is compiled.
    UnknownLanguage {
        /// The declared fence language.
        language: String,
    },
    /// Stage `compile`, category `refusal`, `extraction-clause-count`: an
    /// extracted body declares more than one clause. Nothing is compiled.
    ExtractionClauseCount {
        /// The number of clauses the body declares.
        actual: usize,
    },
    /// Stage `select`, `missing_declaration`/`missing-name`.
    MissingName {
        /// The selected name.
        name: String,
    },
    /// Stage `select`, `ill_typed`/`type-mismatch`: a `Function` selection
    /// names a function whose declared result is not `Boolean`.
    NotAPredicate {
        /// The selected name.
        name: String,
        /// The declared result type, in checker spelling.
        actual: String,
        /// The source position of the declared result type, when available.
        result_type_locus: Option<(String, fsl_foundation::LocatedSpan)>,
    },
    /// Stage `admit`: FR-106 admission's own failure, or (for a `Function`
    /// selection) the analogous snapshot-only admission failure.
    Admit(AdmissionFailure),
    /// Stage `admit`: a checked-package call's original admission failure,
    /// including its typed package, node, population, member or binder locus.
    PackageAdmission(Box<filament_eval::CallAdmissionFailure>),
    /// Stage `admit`: a current-snapshot refusal, with the selected document
    /// identity retained for FR-663's locus.
    SnapshotAdmission {
        /// The admission failure.
        failure: AdmissionFailure,
        /// The snapshot's document labels.
        document: DocumentRef,
        /// The caller's path for the snapshot, when retained by its adapter.
        path: Option<String>,
    },
    /// Stage `admit`: a `Function` selection's argument refused before any
    /// call (FR-100's own refusal, reused).
    ArgumentRefusal(Box<RunRefusal>),
    /// Stage `evaluate`: the mapped S6a outcome.
    Evaluate(CallOutcome),
    /// Stage `evaluate`, category `violation`, `truth: false` (FR-115): a
    /// `Frame` run found a change outside the frame. Carries the evaluated
    /// frame witness, whose cause is `frame_violation`/`unauthorized-change`.
    /// A verdict that evaluated, not a refusal.
    FrameViolation(Box<FrameWitness>),
    /// Stage `evaluate`, category `violation`, `truth: false` (FR-702): the
    /// operation's first false `requires` or `ensures` clause.
    OperationContractViolation(OperationContractViolation),
    /// Stage `evaluate` (FR-330): the TemporalTrace evaluator's outcome for
    /// a `Temporal` selection. Its category is the outcome's: a pending
    /// result is `inconclusive`, a missing fairness premise `unsupported`,
    /// and a false or undefined clause a `violation` at its position.
    Temporal(TemporalVerdict),
    /// Stage `evaluate`, category `refusal` (FR-330): the evaluator refused
    /// the supplied trace (a lasso with an empty loop, for one).
    TemporalRefusal(TemporalTraceRefusal),
    /// Stage `admit` or `evaluate`, category `refusal` (FR-645): a trace the
    /// clause's profile does not read, or one that holds no position, with
    /// its reason, message and the clause's locus.
    TraceRefused(Box<TraceRefusal>),
    /// Stage `evaluate`, category `refusal` (FR-502): the supplied progress
    /// contradicts what the request's ledger retains for the binding.
    ProgressContradiction(Box<ProgressRefusal>),
    /// Stage `evaluate`, category `internal-failure`: a broken S6a
    /// invariant reached outside the outcome mapping (FR-100's own
    /// internal-failure exit status).
    EvaluateFault(filament_semantic_value::catalog::InternalFault),
    /// Stage `evaluate` (FR-757 "Cross-evaluation"): a valuation run's
    /// checked clause and, over a supplied closed finite trace, every `holds`
    /// atom's reading at each position and the clause's native value at each
    /// activation position. Only [`run_temporal_valuation`] reports it.
    TemporalValuation(Box<TemporalValuation>),
}

/// The model operation clause that failed during a `frame` run (FR-702).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct OperationContractViolation {
    /// The operation's checked declaration key.
    pub operation: filament_checked::key::DeclarationKey,
    /// The operation's authored name.
    pub operation_name: String,
    /// Whether the failed clause is a `requires` or an `ensures`.
    pub kind: filament_semantic_value::location::OperationClauseKind,
    /// The failed clause's zero-based position in its list.
    pub position: usize,
    /// The kept clause's source artifact id, when its origin names one.
    pub artifact: Option<String>,
    /// The kept clause's source span, when its origin carries one.
    pub span: Option<fsl_foundation::source::LocatedSpan>,
    /// The FR-103 model-operation-clause origin.
    pub origin: filament_semantic_value::location::ExpressionOwner,
    /// The authored operation member, such as `Operation.post[0]`.
    pub member: fsl_semantics::model::refusal::MemberPath,
}

/// What a valuation run of a temporal clause reads (FR-757, FR-931): the
/// checked clause a TL lowering is built from and, when a trace was
/// supplied, the native valuation a cross-evaluation compares against.
#[derive(Debug)]
pub struct TemporalValuation {
    /// The checked clause.
    pub clause: fsl_semantics::check::CheckedTemporalClause,
    /// Actual producer keys of the formula's `holds` nodes, retained from
    /// lowering so source and package atom numbering agree under sharing.
    pub atom_identities: BTreeMap<fsl_semantics::check::FormulaNodeId, filament_exact::NodeKey>,
    /// The checked Boolean condition of each `holds` atom, keyed by the
    /// formula node whose valuation the clause report carries. These views
    /// let command adapters render a package-independent canonical label.
    pub checked_conditions: Vec<(
        fsl_semantics::check::FormulaNodeId,
        fsl_semantics::CheckedBody,
    )>,
    /// Alias-free declaration spellings referenced by the checked conditions.
    /// Structural package keys never provide surface labels by themselves.
    pub canonical_declarations: BTreeMap<filament_exact::NodeKey, String>,
    /// Alias-free identities of local functions called by checked conditions.
    pub canonical_functions: BTreeMap<usize, String>,
    /// Declared field order of record constructors in checked conditions.
    pub canonical_record_fields: BTreeMap<filament_exact::NodeKey, Vec<String>>,
    /// Declared member names, in declaration order, of the unions that checked
    /// `case` and union-value nodes in the conditions name (FR-931 "Binders").
    pub canonical_union_members: BTreeMap<filament_exact::NodeKey, Vec<String>>,
    /// The valuation over the supplied trace; `None` when the trace is an
    /// empty finite trace, which asks for the clause alone, or a lasso beside a
    /// profile that does not read one.
    pub positions: Option<crate::spine_eval_api::SpineEvalObservedValuation>,
    /// FR-931 `cross_evaluate.initial`: the valuation of every (instance,
    /// behaviour) closed trace of the model subject a snapshot builds;
    /// `None` for a supplied trace.
    pub behaviours: Option<crate::BehaviourValuations>,
}

impl TemporalValuation {
    /// Retain the checked conditions for one temporal clause alongside its
    /// valuation. The formula arena's node order is the source/package
    /// formula order, so the resulting keys are stable across both routes.
    pub(crate) fn from_node(
        node: &fsl_semantics::check::TemporalClauseNode,
        graph: &CheckedGraph,
        positions: Option<crate::spine_eval_api::SpineEvalObservedValuation>,
        behaviours: Option<crate::BehaviourValuations>,
    ) -> Self {
        let clause = node.clause();
        let mut checked_conditions = Vec::new();
        let mut atom_identities = BTreeMap::new();
        for index in 0..clause.formula().nodes().len() {
            let Some(atom) = clause.formula().node_id(index) else {
                continue;
            };
            if !matches!(
                clause.formula().nodes().get(index),
                Some(fsl_semantics::check::FormulaNode::Holds { .. })
            ) {
                continue;
            }
            if let Some((condition, _)) = node.condition(atom) {
                checked_conditions.push((atom, condition.body().clone()));
            }
            if let Some(key) = node.formula_node_key(atom) {
                atom_identities.insert(atom, key.clone());
            }
        }
        let mut roots = checked_conditions
            .iter()
            .map(|(_, body)| body.root())
            .collect::<Vec<_>>();
        for index in clause.aggregates().keys() {
            if let Some(parts) = node.aggregate_conditions(
                fsl_semantics::check::FormulaNodeId::from_arena_index(*index),
            ) {
                roots.extend(
                    [parts.value, parts.filter, parts.predicate]
                        .into_iter()
                        .flatten()
                        .map(|(root, _)| root),
                );
                roots.push(parts.threshold.0);
            }
        }
        let canonical_declarations = canonical_condition_declarations(graph, &roots);
        let canonical_functions = canonical_condition_functions(graph, &roots);
        let canonical_record_fields = canonical_condition_record_fields(graph, &roots);
        let canonical_union_members = canonical_condition_union_members(graph, &roots);
        Self {
            clause: clause.clone(),
            atom_identities,
            checked_conditions,
            canonical_declarations,
            canonical_functions,
            canonical_record_fields,
            canonical_union_members,
            positions,
            behaviours,
        }
    }
}

fn canonical_condition_record_fields(
    graph: &CheckedGraph,
    conditions: &[fsl_semantics::check::CheckedNode<'_>],
) -> BTreeMap<filament_exact::NodeKey, Vec<String>> {
    let mut records = BTreeMap::new();
    for root in conditions {
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::Record { declaration, .. } = node.kind() {
                if let Some(composite) = graph.scope().types().composite(declaration.clone()) {
                    if let filament_semantic_value::declaration::CompositeShape::Record(fields) =
                        composite.shape()
                    {
                        records.insert(
                            declaration.clone(),
                            fields.iter().map(|field| field.name().to_owned()).collect(),
                        );
                    }
                }
            }
            let mut children = Vec::new();
            let _ = node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                Clone::clone,
            );
            pending.extend(children.into_iter().map(|child| node.at(child)));
        }
    }
    records
}

fn canonical_condition_union_members(
    graph: &CheckedGraph,
    conditions: &[fsl_semantics::check::CheckedNode<'_>],
) -> BTreeMap<filament_exact::NodeKey, Vec<String>> {
    let mut unions = BTreeMap::new();
    for root in conditions {
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::Case { declaration, .. } | NodeKind::UnionValue { declaration, .. } =
                node.kind()
            {
                if let Some(composite) = graph.scope().types().composite(declaration.clone()) {
                    if let filament_semantic_value::declaration::CompositeShape::Union(members) =
                        composite.shape()
                    {
                        unions.insert(
                            declaration.clone(),
                            members
                                .iter()
                                .map(|member| member.identifier().to_owned())
                                .collect(),
                        );
                    }
                }
            }
            let mut children = Vec::new();
            let _ = node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                Clone::clone,
            );
            pending.extend(children.into_iter().map(|child| node.at(child)));
        }
    }
    unions
}

fn canonical_condition_functions(
    graph: &CheckedGraph,
    conditions: &[fsl_semantics::check::CheckedNode<'_>],
) -> BTreeMap<usize, String> {
    let mut functions = BTreeMap::new();
    for root in conditions {
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::Call { function, .. } = node.kind() {
                if let Some(identity) = graph.function_identity_at(*function) {
                    if let Some(identity) = source_function_identity(&identity) {
                        functions.insert(*function, identity);
                    }
                }
            }
            let mut children = Vec::new();
            let _ = node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                Clone::clone,
            );
            pending.extend(children.into_iter().map(|child| node.at(child)));
        }
    }
    functions
}

fn canonical_condition_declarations(
    graph: &CheckedGraph,
    conditions: &[fsl_semantics::check::CheckedNode<'_>],
) -> BTreeMap<filament_exact::NodeKey, String> {
    let mut declarations = BTreeMap::new();
    for (key, declaration) in graph.semantic_graph().source_enum_declarations() {
        declarations.insert(
            key.clone(),
            format!(
                "ix://{}/{}",
                declaration.owner.identity(),
                declaration
                    .qualified_declaration
                    .iter()
                    .map(AsRef::as_ref)
                    .collect::<Vec<_>>()
                    .join("/")
            ),
        );
    }
    for root in conditions {
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::ImportedCall { callee, .. } = node.kind() {
                if let Some(identity) = source_function_identity(callee) {
                    declarations.insert(callee.clone(), identity);
                }
            }
            if let NodeKind::Record { declaration, .. } = node.kind() {
                if let Some(identity) = source_function_identity(declaration) {
                    declarations.insert(declaration.clone(), identity);
                }
            }
            if let NodeKind::Case { declaration, .. } | NodeKind::UnionValue { declaration, .. } =
                node.kind()
            {
                if let Some(identity) = source_function_identity(declaration) {
                    declarations.insert(declaration.clone(), identity);
                } else if let Some(resolved) = graph.resolve_declaration(declaration.clone()) {
                    declarations.insert(
                        declaration.clone(),
                        format!("ix://{}/{}", resolved.package, resolved.node),
                    );
                }
            }
            let key = match node.kind() {
                NodeKind::Literal(CheckedLiteral(filament_exact::Value::Enum(member))) => {
                    Some(member.variant().owner().clone())
                }
                NodeKind::Field { field, .. } => Some(field.declaration()),
                _ => None,
            };
            if let Some(key) = key {
                if let Some(declaration) = graph.resolve_declaration(key.clone()) {
                    declarations.insert(
                        key,
                        format!("ix://{}/{}", declaration.package, declaration.node),
                    );
                }
            }
            let mut children = Vec::new();
            let _ = node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                Clone::clone,
            );
            pending.extend(children.into_iter().map(|child| node.at(child)));
        }
    }
    declarations
}

/// The source declaration identity carried by a checked function key. Its
/// package is the source owner's identity, and its text path is the
/// alias-free qualified declaration name.
fn source_function_identity(key: &filament_exact::NodeKey) -> Option<String> {
    let path = key
        .view()
        .path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => Some(text.to_owned()),
            filament_exact::PathSegmentView::Node(_) => None,
        })
        .collect::<Option<Vec<_>>>()?;
    if path.is_empty() {
        return None;
    }
    Some(format!("ix://{}/{}", key.package(), path.join("/")))
}

impl ClauseDisposition {
    /// Return the original allocation of a direct admission refusal, or
    /// return the unchanged disposition when it is a different result.
    #[implements("FR-356-AC-14")]
    #[expect(
        clippy::result_large_err,
        reason = "the consuming API returns the original disposition without reallocating its payloads"
    )]
    pub fn into_admission_refusal(mut self) -> Result<Box<AdmissionRecord>, Self> {
        if !matches!(&self, Self::Admit(AdmissionFailure::Refused(_))) {
            return Err(self);
        }
        let Some(AdmissionFailure::Refused(record)) = self.take_admission() else {
            unreachable!("the direct admission refusal was just checked");
        };
        Ok(record)
    }

    /// Consume a direct progress-contradiction disposition and return its
    /// original refusal allocation. Other variants are released normally.
    #[implements("FR-356-AC-14")]
    pub fn into_progress_refusal(mut self) -> Option<Box<ProgressRefusal>> {
        self.take_progress_refusal()
    }

    /// Consume a direct evaluation-fault disposition and return its original
    /// fault. Other variants are released normally.
    #[implements("FR-356-AC-14")]
    pub fn into_evaluation_fault(mut self) -> Option<InternalFault> {
        self.take_fault()
    }

    /// Move a call outcome out, leaving a hollow value for destruction only.
    #[implements("FR-356-AC-14")]
    pub(crate) fn take_evaluation(&mut self) -> Option<CallOutcome> {
        match self {
            Self::Evaluate(outcome) => Some(core::mem::replace(
                outcome,
                CallOutcome::Completed(CallValue::Boolean(false)),
            )),
            _ => None,
        }
    }

    /// Move a native construction failure out before discarding this disposition.
    /// The hollow replacement is destroyed only; it is never a semantic output.
    #[implements("FR-356-AC-14", "FR-643-AC-12")]
    pub(crate) fn take_native_construction(&mut self) -> Option<NativeConstructionFailure> {
        let mut current = self;
        while let Self::ConsumingSlot { original, .. } = current {
            current = original.as_mut();
        }
        match current {
            Self::TemporalRefusal(TemporalTraceRefusal::NativeConstruction(outcome)) => Some(
                core::mem::replace(outcome, NativeConstructionFailure::hollow()),
            ),
            _ => None,
        }
    }

    /// Move an admission failure out before this disposition is discarded or
    /// replaced. The hollow fault is never an emitted result.
    #[implements("FR-356-AC-14")]
    pub(crate) fn take_admission(&mut self) -> Option<AdmissionFailure> {
        match self {
            Self::Admit(failure) | Self::SnapshotAdmission { failure, .. } => {
                Some(core::mem::replace(
                    failure,
                    AdmissionFailure::Fault(InternalFault::new("clause", "taken-disposition")),
                ))
            }
            _ => None,
        }
    }

    /// Move an evaluation fault out before discarding this disposition.
    #[implements("FR-356-AC-14")]
    pub(crate) fn take_fault(&mut self) -> Option<InternalFault> {
        match self {
            Self::EvaluateFault(fault) => Some(core::mem::replace(
                fault,
                InternalFault::new("clause", "taken-disposition"),
            )),
            _ => None,
        }
    }

    /// Move the frame witness out without copying its fields or allocating.
    /// Its hollow replacement is destroyed with this disposition.
    #[implements("FR-356-AC-14")]
    pub(crate) fn take_frame_witness(&mut self) -> Option<FrameWitness> {
        match self {
            Self::FrameViolation(witness) => {
                let empty_document = || DocumentRef {
                    authority: String::new(),
                    identity: String::new(),
                };
                let empty = FrameWitness {
                    code: witness.code,
                    cause: witness.cause,
                    invocation: empty_document(),
                    pre: empty_document(),
                    post: empty_document(),
                    population: String::new(),
                    change: fsl_semantics::model::observation::FrameChange::FieldWrite {
                        object: String::new(),
                        field: String::new(),
                        modifies: Vec::new(),
                    },
                };
                Some(core::mem::replace(witness.as_mut(), empty))
            }
            _ => None,
        }
    }

    /// Move the original progress refusal allocation out before discarding
    /// this disposition. No input-sized field is copied.
    #[implements("FR-356-AC-14")]
    pub(crate) fn take_progress_refusal(&mut self) -> Option<Box<ProgressRefusal>> {
        match self {
            Self::ProgressContradiction(refusal) => {
                let empty = ProgressRefusal {
                    contradiction: ProgressContradiction {
                        dimension: refusal.contradiction.dimension,
                        clock: String::new(),
                        retained: ProgressValue::Watermark(0),
                        asserted: ProgressValue::Watermark(0),
                    },
                    record: AdmissionRecord {
                        catalog: refusal.record.catalog,
                        fields: BTreeMap::new(),
                        path: Vec::new(),
                        kernel: None,
                    },
                };
                Some(core::mem::replace(refusal, Box::new(empty)))
            }
            _ => None,
        }
    }

    /// Consume this disposition and return its compile refusal, if present.
    /// Other variants are released normally. Retained consuming-slot wrappers
    /// remain distinct from a direct compile disposition.
    #[implements("FR-356-AC-14")]
    pub fn into_compile_refusal(mut self) -> Option<CompileRefusal> {
        match &mut self {
            Self::Compile(refusal) => Some(core::mem::replace(
                refusal.as_mut(),
                CompileRefusal::Omitted(Vec::new()),
            )),
            _ => None,
        }
    }

    /// Borrow the original disposition behind retained consuming-slot metadata.
    #[implements("FR-531-AC-69")]
    pub(crate) fn semantic(&self) -> &Self {
        let mut current = self;
        while let Self::ConsumingSlot { original, .. } = current {
            current = original;
        }
        current
    }
    /// The FR-109 stage this disposition reports at.
    #[implements("FR-531-AC-69")]
    #[implements("FR-109-AC-1", "FR-109-AC-2", "FR-109-AC-3", "FR-109-AC-5")]
    #[implements("FR-356-AC-14")]
    pub fn stage(&self) -> ClauseRunStage {
        match self.semantic() {
            Self::UseSource { .. } => ClauseRunStage::Evaluate,
            Self::ConsumingSlot { .. } => unreachable!("semantic removes consuming-slot wrappers"),
            Self::Compile(_)
            | Self::UnknownLanguage { .. }
            | Self::ExtractionClauseCount { .. } => ClauseRunStage::Compile,
            Self::MissingName { .. } | Self::NotAPredicate { .. } => ClauseRunStage::Select,
            Self::Admit(_)
            | Self::PackageAdmission(_)
            | Self::SnapshotAdmission { .. }
            | Self::ArgumentRefusal(_) => ClauseRunStage::Admit,
            Self::TraceRefused(refusal) => refusal.stage,
            Self::Evaluate(_)
            | Self::Temporal(_)
            | Self::TemporalRefusal(_)
            | Self::ProgressContradiction(_)
            | Self::FrameViolation(_)
            | Self::OperationContractViolation(_)
            | Self::EvaluateFault(_)
            | Self::TemporalValuation(_) => ClauseRunStage::Evaluate,
        }
    }

    /// FR-109 Outputs' `category` (ADR-013 O-16, `fsl_foundation::
    /// filament_semantic_value::catalog::Category`). A compile refusal, an argument refusal and an
    /// admission refusal take their code's
    /// [`Code::category`](fsl_foundation::diagnostic::Code::category)
    /// (`unknown_required_feature` is unsupported); an admission
    /// `Incomplete` is incomplete and a `Fault` an internal failure. The
    /// run's exit code is this category's
    /// [`Category::exit_code`](filament_semantic_value::catalog::Category::exit_code)
    /// (FR-285). A typed undefined evaluation is a violation of the claim
    /// (FR-301), while its kernel or family reason remains the item cause; a
    /// finite-window `Temporal` verdict is `Pending` or `Indeterminate` where
    /// the catalog says so.
    #[implements("FR-531-AC-69")]
    #[implements("FR-109-AC-1", "FR-109-AC-2", "FR-109-AC-3", "FR-109-AC-5")]
    #[implements("FR-356-AC-14")]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self.semantic() {
            Self::UseSource { failure, .. } => {
                fsl_foundation::Code::from_code(failure.catalog_code().code())
                    .map_or(Category::InternalFailure, |code| code.category())
            }
            Self::ConsumingSlot { .. } => unreachable!("semantic removes consuming-slot wrappers"),
            Self::Compile(refusal) => refusal.code().category(),
            Self::ArgumentRefusal(refusal) => refusal.category(),
            Self::UnknownLanguage { .. }
            | Self::ExtractionClauseCount { .. }
            | Self::MissingName { .. }
            | Self::NotAPredicate { .. } => Category::Refusal,
            Self::Admit(AdmissionFailure::Refused(record)) => {
                fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
                    .map_or(Category::InternalFailure, |code| code.category())
            }
            Self::Admit(AdmissionFailure::Incomplete(_)) => Category::Incomplete,
            Self::PackageAdmission(failure) => match failure.as_ref() {
                filament_eval::CallAdmissionFailure::Refused(record) => {
                    fsl_foundation::diagnostic::Code::from_code(record.record.catalog.code())
                        .map_or(Category::InternalFailure, |code| code.category())
                }
                filament_eval::CallAdmissionFailure::Incomplete(_) => Category::Incomplete,
            },
            Self::SnapshotAdmission {
                failure: AdmissionFailure::Refused(record),
                ..
            } => fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
                .map_or(Category::InternalFailure, |code| code.category()),
            Self::SnapshotAdmission {
                failure: AdmissionFailure::Incomplete(_),
                ..
            } => Category::Incomplete,
            Self::SnapshotAdmission {
                failure: AdmissionFailure::Fault(_),
                ..
            } => Category::InternalFailure,
            Self::Admit(AdmissionFailure::Fault(_)) | Self::EvaluateFault(_) => {
                Category::InternalFailure
            }
            Self::FrameViolation(_) | Self::OperationContractViolation(_) => Category::Violation,
            // A valuation is a completed read of the trace, not a verdict.
            Self::TemporalValuation(_) => Category::Success,
            Self::Temporal(outcome) => outcome.category(),
            // The refusal's own catalog code decides: a malformed trace is a
            // refusal, a profile the evaluator does not read is unsupported.
            Self::TemporalRefusal(refusal) => {
                fsl_foundation::diagnostic::Code::from_code(refusal.catalog_code().code())
                    .map_or(Category::InternalFailure, |code| code.category())
            }
            Self::TraceRefused(_) => Category::Refusal,
            Self::ProgressContradiction(refusal) => {
                fsl_foundation::diagnostic::Code::from_code(refusal.record.catalog.code())
                    .map_or(Category::InternalFailure, |code| code.category())
            }
            Self::Evaluate(CallOutcome::Completed(CallValue::Boolean(false)))
            | Self::Evaluate(CallOutcome::Undefined { .. }) => Category::Violation,
            Self::Evaluate(CallOutcome::Completed(
                CallValue::Reference(_) | CallValue::Written(_),
            )) => Category::InternalFailure,
            Self::Evaluate(outcome) => outcome.category(),
        }
    }

    /// FR-109 Outputs' `truth`: only for `success` and `violation`.
    #[implements("FR-531-AC-69")]
    #[implements("FR-109-AC-1", "FR-109-AC-2", "FR-109-AC-3", "FR-109-AC-5")]
    #[implements("FR-356-AC-14")]
    pub fn truth(&self) -> Option<bool> {
        match self.semantic() {
            Self::Evaluate(CallOutcome::Completed(CallValue::Boolean(value))) => Some(*value),
            Self::Evaluate(CallOutcome::Undefined { .. }) => Some(false),
            Self::FrameViolation(_) | Self::OperationContractViolation(_) => Some(false),
            Self::Temporal(TemporalVerdict::Holds) => Some(true),
            Self::Temporal(TemporalVerdict::Violated { .. }) => Some(false),
            _ => None,
        }
    }

    /// The category label: the catalog's spelling of [`Self::category`].
    pub fn category_label(&self) -> &'static str {
        self.category().as_str()
    }

    /// FR-285's exit code: the catalog's exit of [`Self::category`].
    pub fn exit_code(&self) -> u8 {
        self.category().exit_code()
    }
}

/// The FR-285 multi-item ranking of temporal outcomes: the label and exit of
/// the most severe one under the order 30, 20, 21, 22, 10, 11, 0, each read
/// from the catalog [`Category`](filament_semantic_value::catalog::Category) of
/// [`TemporalVerdict::category`]; `None` for no outcome.
pub fn temporal_batch_outcome<'a>(
    outcomes: impl IntoIterator<Item = &'a TemporalVerdict>,
) -> Option<(&'static str, u8)> {
    let severity = |exit: u8| match exit {
        30 => 6,
        20 => 5,
        21 => 4,
        22 => 3,
        10 => 2,
        11 => 1,
        _ => 0,
    };
    outcomes
        .into_iter()
        .map(|verdict| {
            let category = verdict.category();
            (category.as_str(), category.exit_code())
        })
        .max_by_key(|(_, exit)| severity(*exit))
}

/// The exit of [`temporal_batch_outcome`]: 0 for no outcome.
pub fn temporal_batch_exit_code<'a>(outcomes: impl IntoIterator<Item = &'a TemporalVerdict>) -> u8 {
    temporal_batch_outcome(outcomes).map_or(0, |(_, exit)| exit)
}

/// The settlement of a temporal clause on one trace (FR-327 "Outputs"), as
/// the spine reports it (FR-100-AC-8: the spine's public surface owns its
/// types). Positions are zero-based trace indices.
#[derive(Debug)]
pub enum TemporalVerdict {
    /// A closed, complete trigger scope admitted no activation; no truth.
    Inactive,
    /// `Completed(true)`: every activation evaluated true. Evidence for this
    /// trace only (`tested`), never `proved` (ADR-014 section 8).
    Holds,
    /// `Completed(false)`: the first activation, in position order, that
    /// evaluated false.
    Violated {
        /// The position of that activation.
        at: u64,
    },
    /// The claim is not defined on the trace (ADR-018 UE-2); it does not
    /// hold on it.
    Undefined {
        /// The first position at which an atom the clause reads is
        /// undefined.
        at: u64,
        /// The first undefined atom at `at`, in clause-node order.
        cause: TemporalUndefinedCause,
    },
    /// A finite prefix that neither shows a bad prefix nor can show more
    /// (FR-328): O-16 inconclusive.
    Pending,
    /// A finite-window activation whose inclusive deadline is still ahead.
    PendingWindow {
        /// The activation position.
        at: u64,
        /// The first watermark tick that can establish the activation.
        deadline: u64,
    },
    /// An event-position activation that only a further observation can
    /// resolve (FR-504): its deadline is `NextEvent`, because event position
    /// does not advance in silence.
    PendingNextEvent {
        /// The activation position.
        at: u64,
    },
    /// A closed finite window whose evidence leaves the truth unresolved.
    Indeterminate {
        /// The activation position.
        at: u64,
        /// The unresolved evidence reason.
        reason: TemporalIndeterminateReason,
    },
    /// The clause has a fairness set and the trace carries no enabledness
    /// to check it against (FR-328, FR-329): O-16 unsupported.
    MissingFairnessPremise {
        /// The first constraint of the checked fairness set.
        constraint: filament_semantic_value::fairness::FairnessConstraint,
    },
    /// The work budget ran out; no truth value (ADR-014 TR-5).
    Incomplete(filament_exact::Incomplete),
    /// A family semantic-incomplete cause, distinct from meter exhaustion.
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SemanticIncomplete),
    /// The original semantic cause retained by a carried stream.
    SharedFamilyIncomplete(std::sync::Arc<fsl_foundation::semantic_incomplete::SemanticIncomplete>),
    /// The replay-owned view of the semantic incomplete cause retained by a
    /// carried window.
    SharedWindowFamilyIncomplete(std::sync::Arc<SharedWindowEvaluation>),
    /// The replay-owned view of the undefined cause retained by a carried
    /// window.
    SharedWindowUndefined(std::sync::Arc<SharedWindowEvaluation>),
    /// FR-853: the caller cancelled a stepping monitor while the clause was
    /// still open, with the handle's FR-276 cause; no truth value.
    Cancelled(filament_exact::CancelCause),
    /// An `on each` activation guard could not be established, so no
    /// temporal instance was evaluated (FR-044-AC-7); no truth value.
    ActivationIncomplete {
        /// The trace position whose activation guard was unresolved.
        at: u64,
        /// The checked source identity of the guard that could not be
        /// established.
        guard: filament_semantic_value::location::ExpressionLocation,
    },
    /// A window aggregate outgrew `max_window_values` (FR-194; ADR-018
    /// V-7); no truth value.
    WindowLimitReached {
        /// The limit's name, `max_window_values`.
        limit: &'static str,
        /// The limit's value in this run.
        value: u64,
        /// The setting that raises it, `monitor.max_window_values`.
        setting: &'static str,
    },
    /// The progress ledger's covered positions outgrew `progress.
    /// covered_positions` (FR-502); no truth value, ledger unchanged.
    ProgressLimitReached(ProgressLimitReached),
    /// A model-arm run's expansion stopped at a bound its request does not
    /// carry or at an `accounting.*` counter (FR-203, FR-255): the limit it
    /// reached and the value it ran under; no truth value.
    ExpansionLimitReached(crate::model_check::limits::ReachedLimit),
}

impl TemporalVerdict {
    /// The catalog category of this verdict (FR-285): `pending` and
    /// `indeterminate` are the catalog's own. The label and exit are the
    /// category's, and FSL keeps no table of them.
    #[implements("FR-356-AC-14")]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        use filament_semantic_value::catalog::Category;
        match self {
            Self::Holds | Self::Inactive => Category::Success,
            Self::Undefined {
                cause: TemporalUndefinedCause::InsufficientData { .. },
                ..
            } => Category::Undefined,
            Self::Violated { .. } | Self::Undefined { .. } | Self::SharedWindowUndefined(_) => {
                Category::Violation
            }
            Self::Pending | Self::PendingWindow { .. } | Self::PendingNextEvent { .. } => {
                Category::Pending
            }
            Self::Indeterminate { .. } => Category::Indeterminate,
            Self::MissingFairnessPremise { .. } => Category::Unsupported,
            Self::Incomplete(_)
            | Self::FamilyIncomplete(_)
            | Self::SharedFamilyIncomplete(_)
            | Self::SharedWindowFamilyIncomplete(_)
            | Self::Cancelled(_)
            | Self::ActivationIncomplete { .. }
            | Self::WindowLimitReached { .. }
            | Self::ProgressLimitReached(_)
            | Self::ExpansionLimitReached(_) => Category::Incomplete,
        }
    }

    /// FR-266's Temporal row: `closed-scope` for `Completed(true)`,
    /// `Completed(false)` and an `Undefined` that is a violation, `unsettled`
    /// for a pending result and a cancelled one (FR-853: the trace may still
    /// decide it), and `unavailable` for every other verdict.
    pub fn basis(&self) -> SettlementBasis {
        use filament_semantic_value::catalog::Category;
        if let Self::Cancelled(_) = self {
            return SettlementBasis::Unsettled;
        }
        match self.category() {
            Category::Success | Category::Violation => SettlementBasis::ClosedScope,
            Category::Pending => SettlementBasis::Unsettled,
            Category::Undefined
            | Category::Refusal
            | Category::Unsupported
            | Category::Incomplete
            | Category::Indeterminate
            | Category::Inconclusive
            | Category::InternalFailure => SettlementBasis::Unavailable,
        }
    }
}

impl TemporalUndefinedCause {
    /// The undefined value's FR-100 reason: the kernel's own spelling, a
    /// family record's reason, or `insufficient-data` for a window.
    pub fn reason(&self) -> &'static str {
        match self {
            Self::Kernel(undefined) => crate::spine::kernel_undefined_reason(undefined.clone()),
            Self::Family(record) => record.reason.as_str(),
            Self::InsufficientData { .. } => "insufficient-data",
        }
    }
}

/// Why closed finite-window evidence cannot determine a Boolean result.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalIndeterminateReason {
    /// A required atom valuation is absent.
    MissingValuation {
        /// Position containing the absent valuation.
        position: u64,
        /// Atom whose valuation is absent.
        atom: String,
        /// The assessed instance, set only for an instance-bound atom of an
        /// evidence call (FR-524); `None` otherwise.
        instance: Option<String>,
        /// The other instances that hold a valuation of the atom at the
        /// position; empty unless `instance` is set.
        also_held_by: Vec<String>,
    },
    /// Conflicting atom valuations were admitted at one position.
    ConflictingValuation {
        /// Position containing conflicting values.
        position: u64,
        /// Atom with conflicting values.
        atom: String,
    },
    /// The completeness assertion does not cover the established window.
    IncompleteInput,
    /// A past operator reaches before a non-authoritative history cutoff.
    MissingHistory,
    /// A counter cover straddles an interval boundary.
    StraddlesBound,
}

/// Why an atom has no value at a position (ADR-018 UE-2).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TemporalUndefinedCause {
    /// The kernel `Outcome::Undefined`, for example division by zero.
    Kernel(filament_exact::Undefined),
    /// A family's `FamilyResult::Undefined` record.
    Family(filament_semantic_value::catalog::UndefinedRecord),
    /// A window aggregate held fewer values than its `min_count` (ADR-024
    /// WA-4).
    InsufficientData {
        /// The aggregate atom's zero-based formula occurrence.
        atom: usize,
        /// The values the window held.
        count: u64,
        /// The term's `min_count`.
        min_count: u64,
    },
}

/// Why the temporal evaluator could not read the supplied trace at all.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalTraceRefusal {
    /// The original physical allocation failure, with its available expression point.
    #[error("native construction failed: {0:?}")]
    NativeConstruction(NativeConstructionFailure),
    /// Canonical identity encoding preserved the selected caller allowance.
    #[error(transparent)]
    Encoding(IdentityEncodingRefusal),
    /// A finite trace holds no observation (FR-327 "Inputs").
    #[error("a finite trace holds at least one observation")]
    EmptyTrace,
    /// A tuple whose component count differs from the hyper clause's trace
    /// variables (FR-175 "Inputs").
    #[error("the tuple holds {found} traces for {expected} trace variables")]
    TupleArity {
        /// The clause's trace variables.
        expected: usize,
        /// The components supplied.
        found: usize,
    },
    /// A hyper clause with `align skip` (HP-6, FR-178) handed to the lockstep
    /// evaluator: such a clause is read over projected prefixes, never in
    /// lockstep.
    #[error("a clause with `align skip` is read over projected prefixes, not in lockstep")]
    AlignSkipNotLockstep,
    /// A clause that is not projection-aligned (HP-6) handed to the projected
    /// prefix evaluator: a projected prefix is read for an `align skip`
    /// clause only.
    #[error("a projected prefix is read for a projection-aligned (HP-6) clause only")]
    NotProjectionAligned,
    /// A lasso with an empty loop (FR-329 "Lasso shape").
    #[error("a lasso holds at least one loop position")]
    EmptyLoop,
    /// Two equal-stamp positions used by an order-sensitive operator lack
    /// comparable keys from one authority.
    #[error("timestamped position {position} has no comparable same-stamp order key")]
    SameStampOrderUnavailable {
        /// Later admitted position where ordering became ambiguous.
        position: u64,
    },
    /// A lasso's prefix and loop together exceed `u64` positions.
    #[error("a lasso's prefix and loop exceed u64 positions")]
    TraceTooLong,
    /// A lasso under a bounded profile: only the infinite-trace profile
    /// reads one (FR-329), but for a lasso whose loop has no counted step
    /// (ADR-027 PB-3, FR-338), which never leaves a bounded horizon. Remaining
    /// work: STD-254 settles that exception against FR-329.
    #[error("a lasso is read under the infinite-trace profile only, not {profile:?}")]
    LassoUnderBoundedProfile {
        /// The clause's profile.
        profile: fsl_semantics::check::TemporalProfile,
    },
    /// The profile reads timestamped instants, which a position trace does
    /// not carry.
    #[error("{profile:?} reads timestamped instants, which this trace does not carry")]
    ProfileNotEvaluated {
        /// The clause's profile.
        profile: fsl_semantics::check::TemporalProfile,
    },
    /// A position is outside the represented trace (FR-327 "Positions").
    #[error(transparent)]
    Position(TemporalPositionRefusal),
    /// A window aggregate cannot be read on the trace.
    #[error(transparent)]
    Window(TemporalWindowRefusal),
    /// An invariant of the checked clause or the evaluator broke.
    #[error("temporal evaluation broke invariant {0:?}")]
    Fault(InternalFault),
}

impl TemporalTraceRefusal {
    /// The catalog code of this refusal: `invalid_runtime_input`/`invalid-value`
    /// for a malformed trace or position (FR-327, FR-329),
    /// `unsupported_construct`/`expression-form` for a profile or trace shape
    /// the evaluator does not read, and
    /// `runtime_invariant`/`established-invariant-broken` for a fault.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn catalog_code(&self) -> filament_semantic_value::catalog::CatalogCode {
        use filament_semantic_value::catalog::CatalogCode;
        match self {
            Self::NativeConstruction(_) => fsl_foundation::diagnostic::ALLOCATION_FAILED,
            Self::EmptyTrace
            | Self::EmptyLoop
            | Self::SameStampOrderUnavailable { .. }
            | Self::TraceTooLong
            | Self::TupleArity { .. }
            | Self::Position(_)
            | Self::Window(_) => CatalogCode::new("invalid_runtime_input", "invalid-value"),
            Self::AlignSkipNotLockstep
            | Self::NotProjectionAligned
            | Self::LassoUnderBoundedProfile { .. }
            | Self::ProfileNotEvaluated { .. } => {
                CatalogCode::new("unsupported_construct", "expression-form")
            }
            Self::Encoding(error) => error.catalog_code(),
            Self::Fault(fault) => fault.catalog_code(),
        }
    }
}

/// Why a trace position descriptor is refused (FR-327 "Positions").
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalPositionRefusal {
    /// The descriptor is empty or holds a byte that is not an ASCII digit.
    #[error("a trace position is decimal ASCII digits")]
    NotDecimal,
    /// The descriptor has a leading zero.
    #[error("a trace position has no leading zero")]
    LeadingZero,
    /// The descriptor exceeds `u64`.
    #[error("a trace position exceeds u64")]
    Overflow,
    /// The decoded position lies outside the represented trace.
    #[error("trace position TemporalPosition({position}) lies outside the represented trace")]
    OutsideTrace {
        /// The refused position.
        position: u64,
    },
}

/// Why a window aggregate cannot be read on the trace.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TemporalWindowRefusal {
    /// The position is not on the trace.
    #[error("position {position} is outside the trace")]
    OutsideTrace {
        /// The refused position.
        position: u64,
    },
    /// A position window on a timestamped trace, or a duration window on a
    /// trace without time stamps.
    #[error("the window's kind does not match the trace's profile")]
    WindowKindMismatch,
    /// Time stamps are not in non-decreasing order.
    #[error("time stamps do not decrease along a trace")]
    TimestampsDecrease,
}

/// FR-109 Outputs' usage: "the admission work and the evaluation meter
/// charges, separately" (`FR-109-run-a-state-clause-through-the-spine.
/// md:85`).
///
/// **Production-safe by construction.** `filament_exact::Meter`
/// deliberately keeps no per-charge log outside `test-support`
/// (`filament_exact::Meter`'s own doc: "a production meter holds only
/// fixed-size state... the meter never grows with the charge count"), and
/// `test-support` may only be a dev-dependency. `evaluation_charges` below is
/// therefore the meter's own fixed-size, always-available surface --
/// `admission_count()` and one `consumed(kind)` per `LimitKind::ALL` -- never
/// `Meter::admitted_charges()`'s per-event log. This still gives every
/// property AC-5 needs (equal reports on a repeated run) without adding
/// growing state to a production report.
///
/// Admission work is tracked by `ObservationLimits`' own four
/// document-shape ceilings, not `filament_exact`'s `LimitKind` (admission has
/// no analogue of `integer_bits`/`work_units`): `admission_consumed` is
/// `fsl_semantics::model::observation::AdmissionUsage`, the amount those
/// four ceilings actually consumed across every document admission read
/// (SR-751 FND-002 round 2), never pretended complete by reusing a
/// `LimitKind` that would misreport zeroes for kinds admission never
/// touches.
#[derive(Clone, Debug, Default)]
pub struct ClauseRunUsage {
    /// The admission work consumed.
    pub admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    /// How many charges the evaluation meter admitted in total.
    pub evaluation_admissions: u64,
    /// `temporal.visit` charges made by finite-window temporal evaluation.
    pub temporal_visits: u64,
    /// FR-820: the trace positions the run admitted into its finite-window
    /// trace: every position for a batch run, the new ones for a carried
    /// clause state.
    pub trace_positions: u64,
    /// FR-820: the trace positions the run checked and added to the progress
    /// ledger: every position for a batch run, the new ones for a carried
    /// clause state.
    pub ledger_positions: u64,
    /// The evaluation meter's consumed total, one pair per `LimitKind::ALL`.
    pub evaluation_consumed: Vec<(filament_exact::LimitKind, u64)>,
}

/// One checked implication's consequent at its source location, with the
/// state observed in the native clause evaluation.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ConsequentSourceEvent {
    /// Native owning occurrence when expanded observation supplies the stream.
    pub occurrence: Option<OccurrenceKey>,
    /// This actual body visit, sharing the evaluation's parent arena.
    pub context: Option<ConsequentContextRef>,
    /// The zero-based stream position. Legacy static streams have
    /// value-independent ordinals; expanded streams follow actual body visits.
    pub index: usize,
    /// The source region of the implication expression, which identifies
    /// the generated activation site.
    pub implication: fsl_foundation::source::provenance::SourceRegion,
    /// The source region of the consequent expression.
    pub consequent: fsl_foundation::source::provenance::SourceRegion,
    /// Whether native evaluation entered this consequent.
    pub state: ConsequentState,
}

/// Why a completed run reports no consequent source events: the evaluation
/// does not determine every consequent's state, so none is guessed.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ConsequentEventRefusal {
    /// The caller's separate observation byte/work allowance was exhausted.
    ObservationLimit,
    /// A reachable implication sits under a quantifier, comprehension,
    /// fold or sequence binder in the ordinary, unobserved entry.
    UnderBinder,
    /// The clause body calls or dispatches to a function whose body the
    /// events do not enumerate.
    CalledFunction,
    /// A reachable implication has no recorded decision and no enclosing
    /// recorded decision proves it unreached.
    DecisionNotRecorded,
    /// The clause is temporal; its events are not derived.
    Temporal,
    /// The checked source map has no region for an implication or its
    /// consequent.
    SourceRegionUnavailable,
}

impl ConsequentEventRefusal {
    /// The stable code of this refusal.
    #[implements("FR-109-AC-17")]
    pub const fn code(self) -> &'static str {
        match self {
            Self::ObservationLimit => "consequent-events-observation-limit",
            Self::UnderBinder => "consequent-events-under-binder",
            Self::CalledFunction => "consequent-events-called-function",
            Self::DecisionNotRecorded => "consequent-events-decision-not-recorded",
            Self::Temporal => "consequent-events-temporal-clause",
            Self::SourceRegionUnavailable => "consequent-events-source-region-unavailable",
        }
    }
}

/// The consequent source events of one run.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub enum ConsequentSourceEvents {
    /// The run completed no Boolean truth, or selected a function: none
    /// were derived.
    #[default]
    Unavailable,
    /// Complete static or expanded preorder events of the Boolean clause;
    /// empty when its evaluated bodies contain no implication occurrences.
    Produced(Vec<ConsequentSourceEvent>),
    /// The completed clause's events cannot be known from its evaluation.
    Refused(ConsequentEventRefusal),
}

impl ClauseRunUsage {
    /// The usage of a run whose meter was read as `evaluation`, or none when
    /// the run never reached evaluation.
    pub fn from_evaluation(
        evaluation: Option<&super::EvaluationUsage>,
        admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    ) -> Self {
        Self {
            admission_consumed,
            evaluation_admissions: evaluation.map_or(0, |usage| usage.admissions),
            temporal_visits: 0,
            trace_positions: 0,
            ledger_positions: 0,
            evaluation_consumed: evaluation.map_or_else(
                || {
                    filament_exact::LimitKind::ALL
                        .iter()
                        .map(|kind| (*kind, 0))
                        .collect()
                },
                |usage| usage.consumed.clone(),
            ),
        }
    }

    fn from_meter(
        meter: &Meter,
        admission_consumed: fsl_semantics::model::observation::AdmissionUsage,
    ) -> Self {
        Self {
            admission_consumed,
            evaluation_admissions: meter.admission_count(),
            temporal_visits: 0,
            trace_positions: 0,
            ledger_positions: 0,
            evaluation_consumed: filament_exact::LimitKind::ALL
                .iter()
                .map(|kind| (*kind, meter.consumed(*kind)))
                .collect(),
        }
    }
}

/// FR-109's `ClauseRunReport`: the disposition, the usage and, where compile
/// reached it.
#[derive(Debug)]
pub struct ClauseRunReport {
    /// The compiled package and driven claim of a run that compiled its unit;
    /// `None` before compile completed and for a run over a held package.
    pub binding: Option<Box<RunBinding>>,
    /// The disposition.
    pub disposition: ClauseDisposition,
    /// FR-109 Outputs' usage.
    pub usage: ClauseRunUsage,
    /// FR-266 (FSpec FR-243): the run's settlement basis, on every report.
    pub basis: SettlementBasis,
    /// FR-266 (FSpec FR-351): the separating witness record, present
    /// exactly when `basis` is decisive.
    pub witness: Option<SeparatingWitnessRecord>,
    /// FR-122's typed state-clause counterexample, retaining the selected
    /// observation with its witness for a refuted invariant or operation rule.
    pub state_clause_counterexample: Option<crate::StateClauseCounterexample>,
    /// The admitted before/after field slots for an unauthorized frame write,
    /// retained for the FR-286 outcome item's frame witness.
    pub frame_field_values: Option<(String, String)>,
    /// Per-implication consequent observations from a completed native
    /// Boolean clause evaluation, in checked expression order.
    pub consequent_source_events: ConsequentSourceEvents,
    /// FR-502, FR-330: the progress ledger of a `Temporal` request that
    /// carried one: the updated ledger when the request was accepted, the
    /// supplied ledger unchanged when it was refused. `None` when the request
    /// carried none.
    pub ledger: Option<ProgressLedger>,
    /// FR-330, FR-501 "Result report": the basis, decision support, premises
    /// and result identity of a finite-window run; `None` for every other run.
    pub finite_window: Option<FiniteWindowReportView>,
    /// FR-330 Outputs: the observed or model counterexample (FSpec FR-364) of a
    /// temporal `violation`, a `Completed(false)` or an `Undefined` that is
    /// a violation, built from what the entry ran; `None` for every other
    /// report.
    pub counterexample: Option<crate::ClauseRunCounterexample>,
    /// FR-330 Outputs, FR-283: the decisive information of a temporal
    /// violation (`Completed(false)`) whose deciding `holds` atom FR-107's
    /// evaluator decides, beside `counterexample` and never inside it;
    /// `None` for every other report. FR-267 does not write it.
    pub decisive: Option<crate::TemporalDecisive>,
    /// The exact temporal profile and clock selected by the checked package
    /// when a clock-bearing trace was authenticated.
    pub authenticated_temporal_selection: Option<AuthenticatedTemporalSelection>,
    /// FR-327 "Refused condition", FR-330: the trace position of the `holds`
    /// condition whose S6a evaluation was refused, present exactly when a
    /// temporal run stopped at that refusal, whatever the disposition maps
    /// it to (a refusal, or the internal failure of a kernel
    /// `CheckedInvariant`); `None` for every other report.
    pub refused_at: Option<u64>,
}

/// FR-050 provenance retained after a clock-bearing trace agrees with the
/// checked package's exact declaration, profile and temporal binding row.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AuthenticatedTemporalSelection {
    /// The checked package declaration identity.
    pub declaration: filament_contract_model::CheckedNodeId,
    /// The exact checked source regions joined to this declaration.
    pub source_regions: Vec<filament_contract_model::CheckedSourceRegion>,
    /// The selected profile definition identity.
    pub profile: filament_contract_model::CheckedArtifactRef,
    /// The selected temporal clock name.
    pub clock_name: Box<str>,
    /// The selected typed clock configuration.
    pub clock: filament_contract_model::ClockConfiguration,
}

/// FR-267 "Run identity wire": what a run binds its report to.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RunBinding {
    /// The compiled package's `{name, lock}` identity.
    pub package_id: filament_contract_model::ContractSourceV1,
    /// The claim occurrence of the selected state or temporal clause.
    pub claim: Option<OccurrenceKey>,
}

impl RunBinding {
    /// The binding of a run of the temporal clause `name` over the admitted
    /// `package`: its `{name, lock}` identity and, when it has a clause-name
    /// row for `name`, that row's claim. `None` when the row's declaration is
    /// no keyed clause node, which an admitted package does not hold.
    #[implements("FR-267-AC-42")]
    pub fn of_admitted(
        package: &filament_contract_model::CheckedPackageV2,
        name: &str,
    ) -> Option<Self> {
        let row = package
            .temporal_clause_names()
            .unwrap_or_default()
            .iter()
            .find(|row| *row.name == *name);
        let claim = match row {
            Some(row) => {
                let key = fsl_package::checked_views::temporal_subject(package, &row.declaration)
                    .ok()?
                    .declaration_key()?;
                Some(OccurrenceKey::new(
                    key,
                    filament_exact::Origin::new(filament_exact::Role::new("claim"), row.occurrence),
                ))
            }
            None => None,
        };
        Some(Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim,
        })
    }

    /// The binding of a run that selects no clause node (a function claim):
    /// the admitted `package`'s `{name, lock}` identity and no claim.
    #[implements("FR-267-AC-38")]
    pub fn of_admitted_package(package: &filament_contract_model::CheckedPackageV2) -> Self {
        Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim: None,
        }
    }

    /// The binding of a run of the state clause the admitted `package` names
    /// by `identity` and `claim`: its `{name, lock}` identity and that claim.
    #[implements("FR-267-AC-38")]
    pub fn of_admitted_state_clause(
        package: &filament_contract_model::CheckedPackageV2,
        identity: &filament_exact::NodeKey,
        claim: &filament_exact::Origin,
    ) -> Self {
        Self {
            package_id: filament_contract_model::ContractSourceV1 {
                name: package.name().into(),
                lock: package.lock().clone(),
            },
            claim: Some(OccurrenceKey::new(identity.clone(), claim.clone())),
        }
    }

    /// The binding of a run of `selection` over the compiled `package`,
    /// emitted as `emitted`.
    #[implements("FR-267-AC-38", "FR-267-AC-39")]
    fn of(
        package: &fsl_package::CheckedPackage,
        emitted: &fsl_package::EmittedPackage,
        selection: &ClauseRunSelection,
    ) -> Box<Self> {
        let claim = match selection {
            ClauseRunSelection::Clause(selection)
            | ClauseRunSelection::ClauseWithPath { selection, .. } => package
                .graph()
                .state_clause(&selection.name)
                .map(|clause| OccurrenceKey::new(clause.node().clone(), clause.claim().clone())),
            ClauseRunSelection::Temporal { name, .. }
            | ClauseRunSelection::SampledTemporal { name, .. } => temporal_claim(package, name),
            ClauseRunSelection::Function { .. }
            | ClauseRunSelection::CanonicalFunction { .. }
            | ClauseRunSelection::Frame { .. } => None,
        };
        Box::new(Self {
            package_id: emitted.identity().clone(),
            claim,
        })
    }
}

/// The claim occurrence of the temporal clause `name`, when `package`
/// declares one.
#[implements("FR-267-AC-38")]
fn temporal_claim(package: &fsl_package::CheckedPackage, name: &str) -> Option<OccurrenceKey> {
    package
        .graph()
        .temporal_clauses()
        .iter()
        .find(|node| node.clause().name() == name)
        .map(|node| OccurrenceKey::new(node.identity(), node.claim().clone()))
}

impl ClauseRunReport {
    /// The run's catalog category (FR-109, FR-285), read from the
    /// disposition and from nowhere else.
    #[implements("FR-356-AC-14")]
    pub fn category(&self) -> filament_semantic_value::catalog::Category {
        self.disposition.category()
    }

    /// Stable outcome category label. For temporal dispositions this returns
    /// the full temporal category set, including `pending` and `indeterminate`.
    pub fn category_label(&self) -> &'static str {
        self.disposition.category_label()
    }

    /// FR-622's four outcome axes of the assessed instance, read from the
    /// report's own fields: the activation from the disposition's stage and
    /// verdict, the execution from the finite-window assessment or whether
    /// evaluation completed, the truth from the verdict, and the settlement
    /// from `basis`. The category does not decide any of them.
    pub fn axes(&self) -> crate::OutcomeAxes {
        use crate::{ActivationAxis, ExecutionAxis, TruthAxis};
        let activation = match self.disposition.semantic() {
            ClauseDisposition::Temporal(TemporalVerdict::Inactive) => ActivationAxis::Inactive,
            ClauseDisposition::UseSource { .. }
            | ClauseDisposition::ConsumingSlot { .. }
            | ClauseDisposition::Compile(_)
            | ClauseDisposition::UnknownLanguage { .. }
            | ClauseDisposition::ExtractionClauseCount { .. }
            | ClauseDisposition::MissingName { .. }
            | ClauseDisposition::NotAPredicate { .. }
            | ClauseDisposition::Admit(_)
            | ClauseDisposition::PackageAdmission(_)
            | ClauseDisposition::SnapshotAdmission { .. }
            | ClauseDisposition::ArgumentRefusal(_)
            | ClauseDisposition::TemporalRefusal(_)
            | ClauseDisposition::TraceRefused(_)
            | ClauseDisposition::ProgressContradiction(_)
            | ClauseDisposition::EvaluateFault(_)
            | ClauseDisposition::TemporalValuation(_)
            | ClauseDisposition::Temporal(
                TemporalVerdict::Incomplete(_) | TemporalVerdict::Cancelled(_),
            ) => ActivationAxis::Unavailable,
            ClauseDisposition::Temporal(TemporalVerdict::ActivationIncomplete { .. }) => {
                ActivationAxis::Unknown
            }
            // FR-044: a finite-window scope with no activation yet that is open
            // or not complete is `unknown`, whose verdict is `Pending`.
            ClauseDisposition::Temporal(TemporalVerdict::Pending)
                if self.finite_window.is_some() =>
            {
                ActivationAxis::Unknown
            }
            ClauseDisposition::Evaluate(_)
            | ClauseDisposition::FrameViolation(_)
            | ClauseDisposition::OperationContractViolation(_)
            | ClauseDisposition::Temporal(_) => ActivationAxis::Active,
        };
        let stopped = matches!(
            &self.disposition,
            ClauseDisposition::Temporal(
                TemporalVerdict::Incomplete(_)
                    | TemporalVerdict::Cancelled(_)
                    | TemporalVerdict::WindowLimitReached { .. }
                    | TemporalVerdict::ProgressLimitReached(_)
                    | TemporalVerdict::ExpansionLimitReached(_)
                    | TemporalVerdict::ActivationIncomplete { .. }
            ) | ClauseDisposition::Evaluate(
                CallOutcome::Incomplete(_)
                    | CallOutcome::RelationshipIncomplete(_)
                    | CallOutcome::RelationshipLimit(_)
            )
        );
        let execution = match (&self.finite_window, activation) {
            (Some(window), _) => Some(match window.assessment() {
                FiniteWindowAssessment::Completed => ExecutionAxis::Completed,
                FiniteWindowAssessment::Failed => ExecutionAxis::Failed,
            }),
            (None, ActivationAxis::Unavailable) => None,
            (None, _) if stopped => Some(ExecutionAxis::Failed),
            (None, _) => Some(ExecutionAxis::Completed),
        };
        let truth = match &self.disposition {
            ClauseDisposition::Temporal(
                TemporalVerdict::Pending
                | TemporalVerdict::PendingWindow { .. }
                | TemporalVerdict::PendingNextEvent { .. },
            ) => Some(TruthAxis::Pending),
            disposition => disposition.truth().map(|holds| {
                if holds {
                    TruthAxis::True
                } else {
                    TruthAxis::False
                }
            }),
        };
        crate::OutcomeAxes {
            activation,
            execution,
            truth,
            settlement: Some(
                self.finite_window
                    .as_ref()
                    .map_or(self.basis, FiniteWindowReportView::basis),
            ),
        }
    }
}

/// FR-266: the basis of a report that derives no witness: `closed-scope`
/// for a `success` or `violation` at stage `evaluate` (a `Function` run's
/// result is decided by the whole call, a `Frame` run's witness is
/// FR-115's), `unavailable` for every other disposition.
pub(super) fn undecided_basis(disposition: &ClauseDisposition) -> SettlementBasis {
    use filament_semantic_value::catalog::Category;
    match (disposition.stage(), disposition.category()) {
        (ClauseRunStage::Evaluate, Category::Success | Category::Violation) => {
            SettlementBasis::ClosedScope
        }
        _ => SettlementBasis::Unavailable,
    }
}

/// The one document a clause selection input names.
fn clause_input_document(input: &ClauseSelectionInput) -> &DocumentRef {
    match input {
        ClauseSelectionInput::Current { snapshot, .. }
        | ClauseSelectionInput::PreCall { snapshot, .. } => snapshot,
        ClauseSelectionInput::Invocation { invocation }
        | ClauseSelectionInput::Context { invocation, .. } => invocation,
    }
}

/// Every document admission read for `input`, in FR-106 check 1's read
/// order: the current or pre-call snapshot, or the invocation and then its
/// pre snapshot and, for a postcondition, its post snapshot (a precondition
/// reads no post side).
fn admitted_documents(
    input: &ClauseSelectionInput,
    observations: &AdmittedObservations,
) -> Vec<DocumentRef> {
    let invocation = match input {
        ClauseSelectionInput::Invocation { invocation }
        | ClauseSelectionInput::Context { invocation, .. } => Some(invocation),
        ClauseSelectionInput::Current { .. } | ClauseSelectionInput::PreCall { .. } => None,
    };
    invocation
        .into_iter()
        .cloned()
        .chain(
            [&observations.current, &observations.pre, &observations.post]
                .into_iter()
                .flatten()
                .map(|observation| observation.identity.clone()),
        )
        .collect()
}

/// FR-106 admission of `selection` for `clause`, one checked state clause of
/// `graph`: [`run_clause`]'s own admission step, shared with the tests that
/// evaluate an admitted clause under a caller-supplied `Meter`.
///
/// The model -> check edge must stay empty (FR-074-AC-3):
/// `admit_observations` (FR-106) is a `model`-layer function, so this
/// caller reads the checked clause's own facts out of
/// `check::CheckedStateClause` here, into model-level
/// `ClauseFacts`/`OperationFacts`, rather than that module importing
/// `check` itself.
pub(crate) fn admit_clause_observations(
    graph: &CheckedGraph,
    clause: &CheckedStateClause,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    provisions: &Provisions<'_>,
    selection: &ClauseSelection,
    observation_limits: ObservationLimits,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let clause_facts = ClauseFacts {
        identity: clause.identity(),
        kind: clause.kind(),
        context: clause.context(),
        operation: clause.operation().map(|operation| OperationFacts {
            declaring: operation.declaring.clone(),
            declaration: operation.declaration.clone(),
        }),
        operations: graph.scope().operations().clone(),
        named_populations: clause.named_reads(),
    };
    admit_observations(
        graph.model_inputs(),
        graph.scope().types(),
        &clause_facts,
        packages,
        model_limits,
        provisions,
        selection,
        observation_limits,
    )
}

/// FR-109: `fsl_replay::spine::run_clause`. The unit's clock-bearing
/// declarations take their configurations from `request.clocks` by clock
/// name (FR-640).
pub fn run_clause(request: ClauseRunRequest) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_with_temporal_selections(request, &[])
}

/// Run the same clause pipeline with explicitly bounded native consequent
/// observation inside actual binder and called-function body occurrences.
#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
pub fn run_clause_observed(
    request: ClauseRunRequest,
    limits: ConsequentObservationLimits,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let mut binding = None;
    let mut report = run_compiling(
        request,
        &[],
        false,
        None,
        None,
        ClauseObservers {
            retain_source_map: None,
            consequent_limits: Some(limits),
        },
        &mut binding,
    )?;
    report.binding = binding;
    Ok(report)
}

/// Run one clause and retain the checked emission's source map for text output.
///
/// The returned map shares the emission's admitted entries, so requesting
/// source correspondence does not deep-clone the package map. Refusals before
/// compilation complete return no map.
pub fn run_clause_with_source_map(
    request: ClauseRunRequest,
) -> Result<
    (
        ClauseRunReport,
        Option<std::sync::Arc<fsl_foundation::source::provenance::PackageSourceMap>>,
    ),
    ClauseRunRefusal,
> {
    let mut source_map = None;
    let report = {
        let mut retain_map = |emission: &fsl_package::Emission| {
            source_map = Some(emission.source_map_shared());
        };
        run_clause_reading_with_source_map(request, &[], false, None, None, Some(&mut retain_map))?
    };
    Ok((report, source_map))
}

/// [`run_clause`] with explicit clock configurations for checked temporal
/// declarations in the selected source and its resolved libraries, keyed by
/// each declaration's exact locus. Non-empty `temporal_selections` replace
/// the configurations `request.clocks` names.
pub fn run_clause_with_temporal_selections(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package::TemporalClockSelection],
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(request, temporal_selections, false, None, None)
}

#[cfg(test)]
pub(crate) fn run_clause_with_function_modes(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    function_modes: &BTreeMap<String, filament_semantic_value::checking::CheckMode>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(
        request,
        temporal_selections,
        false,
        Some(function_modes),
        None,
    )
}

/// FR-757 "Cross-evaluation", FR-931: compile the unit as [`run_clause`]
/// does and, for a `Temporal` or `SampledTemporal` selection, report
/// [`ClauseDisposition::TemporalValuation`] in place of the verdict: the
/// checked clause and, over a non-empty closed finite trace, the native
/// valuation of its atoms and activations; a lasso is valued under the
/// infinite-trace profile only (a bounded profile reports the clause alone).
/// An empty finite trace asks for the clause alone. Every refusal before
/// evaluation is the one the clause run gives.
pub fn run_temporal_valuation(
    request: ClauseRunRequest,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(request, &[], true, None, None)
}

/// FR-931 `cross_evaluate.initial`: compile the unit as [`run_temporal_valuation`]
/// does and report [`ClauseDisposition::TemporalValuation`] holding the
/// valuation of the selected temporal clause over every behaviour of 1 to
/// `max_steps` steps of the model subject the snapshot `initial` builds, for
/// every instance of its `over` parameter ([`TemporalValuation::behaviours`]).
/// The selection names the clause; its trace is not read.
pub fn run_temporal_behaviours(
    request: ClauseRunRequest,
    initial: &DocumentRef,
    max_steps: usize,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(request, &[], true, None, Some((initial, max_steps)))
}

fn run_clause_reading(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    valuation: bool,
    function_modes: Option<&BTreeMap<String, filament_semantic_value::checking::CheckMode>>,
    behaviours: Option<(&DocumentRef, usize)>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading_with_source_map(
        request,
        temporal_selections,
        valuation,
        function_modes,
        behaviours,
        None,
    )
}

fn run_clause_reading_with_source_map(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    valuation: bool,
    function_modes: Option<&BTreeMap<String, filament_semantic_value::checking::CheckMode>>,
    behaviours: Option<(&DocumentRef, usize)>,
    retain_source_map: Option<&mut dyn FnMut(&fsl_package::Emission)>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let mut binding = None;
    let mut report = run_compiling(
        request,
        temporal_selections,
        valuation,
        function_modes,
        behaviours,
        ClauseObservers {
            retain_source_map,
            consequent_limits: None,
        },
        &mut binding,
    )?;
    report.binding = binding;
    Ok(report)
}

/// The run of one request from its unit's source; `binding` is set once the
/// unit has compiled.
struct ClauseObservers<'capture> {
    retain_source_map: Option<&'capture mut dyn FnMut(&fsl_package::Emission)>,
    consequent_limits: Option<ConsequentObservationLimits>,
}

#[ix_trace_rs::implements("NFR-141-AC-10")]
#[implements("FR-109-AC-1", "FR-109-AC-2", "FR-109-AC-3", "FR-109-AC-6")]
#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
#[implements("FR-194-AC-3")]
fn run_compiling(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package::TemporalClockSelection],
    valuation: bool,
    function_modes: Option<&BTreeMap<String, filament_semantic_value::checking::CheckMode>>,
    behaviours: Option<(&DocumentRef, usize)>,
    observers: ClauseObservers<'_>,
    binding: &mut Option<Box<RunBinding>>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let ClauseObservers {
        mut retain_source_map,
        consequent_limits,
    } = observers;
    let unit = request.source.unit();
    if unit.bytes.is_empty() {
        return Err(ClauseRunRefusal::EmptySource);
    }
    // The usage is empty until an evaluation meter has run.
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };

    if let Some(language) = unit.language {
        if NativeLanguage::of(language).is_none() {
            return Ok(report(ClauseDisposition::UnknownLanguage {
                language: language.to_owned(),
            }));
        }
    }

    let cancel = match &request.selection {
        ClauseRunSelection::CanonicalFunction { cancel, .. } => cancel.clone(),
        ClauseRunSelection::Clause(_)
        | ClauseRunSelection::ClauseWithPath { .. }
        | ClauseRunSelection::Function { .. }
        | ClauseRunSelection::Frame { .. }
        | ClauseRunSelection::Temporal { .. }
        | ClauseRunSelection::SampledTemporal { .. } => Cancel::new(),
    };
    let parser_context = fsl_cst::ParserContext::new();
    let front_end = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            request.limits.source,
            &cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let models = front_end::select(&parsed, &request.packages, request.limits.model, &cancel)?
            .into_value();
        let by_name = temporal_selections.is_empty();
        let check_selections = if by_name {
            request.clocks.check_selections(&parsed)
        } else {
            temporal_selections.to_vec()
        };
        let source_inputs = crate::spine::SourceInputs {
            refinement_internals: None,
            temporal_selections: &check_selections,
            clocks: by_name.then_some(&request.clocks),
            check_mode: None,
            integer_division: None,
        };
        let checked = if let Some(function_modes) = function_modes {
            front_end::check_with_refinement_internals_and_function_modes(
                &parsed,
                request.package_name.clone(),
                source_inputs,
                &models,
                &request.dependencies,
                request.limits,
                &cancel,
                Some(function_modes),
            )?
        } else {
            front_end::check_with_refinement_internals(
                &parsed,
                request.package_name.clone(),
                source_inputs,
                &models,
                &request.dependencies,
                request.limits,
                &cancel,
            )?
        }
        .into_value();
        let package_selections = if by_name {
            request
                .clocks
                .package_selections(&checked, &[&parsed])
                .map_err(front_end::FrontEndFailure::Refused)?
        } else {
            temporal_selections.to_vec()
        };
        let emitted = front_end::package_with_temporal_selections(
            &checked,
            &package_selections,
            request.limits.package,
            &cancel,
        )?
        .into_value();
        Ok(Ok((models, checked, emitted)))
    };
    let (models, checked, emitted) = match front_end() {
        Ok(Ok(compiled)) => compiled,
        Ok(Err(actual)) => {
            return Ok(report(ClauseDisposition::ExtractionClauseCount { actual }));
        }
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(cause)) => {
            return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                RunRefusal::Cancelled(cause),
            ))));
        }
        Err(failure) => {
            let disposition = match front_end::refusal_or_fault(failure) {
                Ok(refusal) => ClauseDisposition::Compile(refusal),
                Err(fault) => ClauseDisposition::EvaluateFault(fault),
            };
            return Ok(report(disposition));
        }
    };
    if let Some(retain_source_map) = retain_source_map.as_mut() {
        retain_source_map(emitted.emission());
    }
    let package = checked.package();
    *binding = Some(RunBinding::of(
        package,
        emitted.package(),
        &request.selection,
    ));
    // FND-016: the unit's and every resolved library's source, reused
    // exactly as the check already read them (mirroring `call::run`'s own
    // `sources` build), so a locus resolves without a second read of
    // already-admitted bytes.
    let mut sources = Vec::with_capacity(1 + checked.libraries().len());
    sources.push(checked.source().clone());
    sources.extend(checked.libraries().iter().cloned());

    let run = CompiledRun {
        consequent_limits,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &request.snapshots,
            invocations: &request.invocations,
        },
        observation_limits: request.observation_limits,
        accounting: request.accounting,
        package,
        package_name: &request.package_name,
        sources: &sources,
        progress_capacity: request.limits.progress.covered_positions,
        emit: request.limits.package.emit(),
    };
    let admitted_package = if matches!(
        &request.selection,
        ClauseRunSelection::Temporal { .. } | ClauseRunSelection::SampledTemporal { .. }
    ) {
        let evidence = match super::bind::admission_evidence(
            &models,
            &checked,
            &emitted,
            request.limits.imports,
            request.limits.package.emit(),
        ) {
            Ok(evidence) => evidence,
            Err(_) => {
                return Ok(report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "checked-package-admission-evidence-is-retained",
                    ),
                )));
            }
        };
        match checked_admission::read(
            emitted.package().bytes(),
            &evidence,
            request.limits.imports,
            emitted.emission().artifact_identity(),
        ) {
            Ok(package) => Some(package),
            Err(disposition) => return Ok(report(*disposition)),
        }
    } else {
        None
    };
    if let Some((initial, max_steps)) = behaviours {
        return Ok(run.report(match &request.selection {
            ClauseRunSelection::Temporal { name, .. }
            | ClauseRunSelection::SampledTemporal { name, .. } => {
                model_trace::run_behaviours(&run, name, initial, max_steps)
            }
            _ => ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "behaviour-valuation-selects-a-temporal-clause",
                ),
            ),
        }));
    }
    match request.selection {
        ClauseRunSelection::Clause(ref selection) => {
            let Some(clause) = package.graph().state_clause(&selection.name) else {
                return Ok(run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                }));
            };
            Ok(check_clause(&run, clause, selection))
        }
        ClauseRunSelection::ClauseWithPath {
            ref selection,
            ref snapshot_path,
        } => {
            let Some(clause) = package.graph().state_clause(&selection.name) else {
                return Ok(run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                }));
            };
            Ok(check_clause_with_path(
                &run,
                clause,
                selection,
                snapshot_path.as_deref(),
            ))
        }
        ClauseRunSelection::Function {
            ref name,
            ref arguments,
            ref snapshot,
            ref snapshot_path,
        } => run_function(
            &run,
            models.models(),
            name,
            arguments,
            snapshot,
            snapshot_path.as_deref(),
        ),
        ClauseRunSelection::CanonicalFunction {
            ref name,
            ref arguments,
            ref snapshot,
            supplied,
            ref cancel,
        } => Ok(run_canonical_function(
            &run, &models, name, arguments, snapshot, supplied, cancel,
        )),
        ClauseRunSelection::Frame {
            ref operation,
            ref invocation,
        } => Ok(run_frame(&run, operation, invocation)),
        ClauseRunSelection::SampledTemporal {
            ref name,
            ref trace,
            ref ledger,
        } => {
            let Some(admitted_package) = admitted_package.as_deref() else {
                return Ok(report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "temporal-selection-retains-strictly-admitted-package",
                    ),
                )));
            };
            Ok(temporal::run_temporal(
                &run,
                &TemporalRun {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    name,
                    trace,
                    over: None,
                    ledger: ledger.as_ref(),
                    authentication: Some(temporal::TemporalAuthentication {
                        clock_rows: emitted.temporal_binding_rows(),
                        admitted_package,
                    }),
                    cancel: None,
                    valuation,
                    tape: None,
                },
            ))
        }
        ClauseRunSelection::Temporal {
            ref name,
            ref trace,
            ref over,
            ref ledger,
        } => {
            let Some(admitted_package) = admitted_package.as_deref() else {
                return Ok(report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "temporal-selection-retains-strictly-admitted-package",
                    ),
                )));
            };
            Ok(temporal::run_temporal(
                &run,
                &TemporalRun {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    name,
                    trace,
                    over: Some(over),
                    ledger: ledger.as_ref(),
                    authentication: Some(temporal::TemporalAuthentication {
                        clock_rows: emitted.temporal_binding_rows(),
                        admitted_package,
                    }),
                    cancel: None,
                    valuation,
                    tape: None,
                },
            ))
        }
    }
}

struct CompiledClauseProgram {
    models: super::AdmittedModels,
    checked: super::CheckedUnit,
    emitted: super::EmittedUnit,
    sources: Vec<Source>,
    temporal_package: Option<Box<filament_contract_model::CheckedPackageV2>>,
    temporal_selections: std::sync::Arc<[fsl_package::TemporalClockSelection]>,
}

/// Source and compile inputs shared by a whole FR-651 `items` request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramCompilationRequest {
    /// The native program source identity.
    pub source: SourceIdentity,
    /// The program's display path.
    pub path: String,
    /// The exact admitted source bytes.
    pub bytes: Vec<u8>,
    /// The package identity the compiler assigns to the program.
    pub package_name: String,
    /// Domain package documents selected by the program's model declarations.
    pub packages: fsl_semantics::model::intake::ModelPackageInput,
    /// Supplied library closure.
    pub dependencies: DependencyInput,
    /// Front-end stage limits.
    pub limits: SpineLimits,
    /// The request's named clock configurations.
    pub clocks: RequestClocks,
}

/// Inputs to one selection in a mixed FR-651 batch.
pub enum ProgramBatchSelection {
    /// A state clause, function predicate, frame or temporal selection.
    Clause(Box<ClauseRunRequest>),
    /// FR-100's value call.
    Call {
        /// The call to execute.
        call: Box<super::Call>,
        /// Whether FR-395 call requirement members must be returned for
        /// settlement by the command layer.
        include_requirements: bool,
    },
    /// FR-652's no-clause value-invariant selection.
    ValueInvariants(Box<ValueInvariantsBatchRequest>),
}

/// FR-652 inputs needed to admit and evaluate one value-invariant selection
/// against an already compiled program.
pub struct ValueInvariantsBatchRequest {
    /// Snapshot documents supplied by the items request.
    pub snapshots: fsl_semantics::model::observation::DocumentProvision,
    /// Invocation documents supplied by the items request.
    pub invocations: fsl_semantics::model::observation::DocumentProvision,
    /// Selected current snapshot.
    pub snapshot: DocumentRef,
    /// Optional selected invocation.
    pub invocation: Option<DocumentRef>,
    /// FR-106 observation limits for this item.
    pub observation_limits: ObservationLimits,
    /// This item's independent evaluation accounting.
    pub accounting: ScalarLimits,
    /// The request's cancellation handle, which reaches the invariant walk.
    pub cancel: Cancel,
}

/// Successful FR-651 batch item results, retained in request order.
pub enum ProgramBatchItemResult {
    /// A clause-family result.
    Clause(Box<ClauseRunReport>),
    /// A value-call result or its per-item refusal.
    Call(Result<ProgramBatchCallOutcome, Box<RunRefusal>>),
    /// A value-invariant result or its per-item refusal.
    ValueInvariants(Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure>),
}

/// One call result and, when requested, its requirement items from the same
/// checked package.
pub struct ProgramBatchCallOutcome {
    /// The per-item call outcome.
    pub outcome: CallOutcome,
    /// FR-395 requirement items available for command-layer settlement.
    pub requirements: Option<crate::CallRequirements>,
}

/// Results from one whole-request compilation, including the checked unit
/// needed by command-layer settlement callbacks.
pub struct ProgramBatchOutcome {
    /// The `{name, lock}` identity of the compiled package, when the request
    /// compiled one.
    pub package_id: Option<filament_contract_model::ContractSourceV1>,
    /// Per-selection results in the same order as the request.
    pub items: Vec<ProgramBatchItemResult>,
    /// The checked unit shared by every result.
    pub checked: Option<super::CheckedUnit>,
}

/// Evaluation results of one admitted value-invariant selection.
pub struct ValueInvariantsBatchOutcome {
    /// The ordered evaluation result for each reached invariant/value pair.
    pub evaluation: crate::spine_eval_api::SpineEvalValueInvariantEvaluation,
    /// FR-106 admission usage for this selection.
    pub admission_usage: fsl_semantics::model::observation::AdmissionUsage,
}

/// A value-invariant item refusal after the whole request compiled.
pub enum ValueInvariantsBatchFailure {
    /// FR-106 admission refused or was incomplete.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// Evaluation refused or faulted.
    Evaluation(filament_eval::CallFailure),
    /// Exact typed value-path ordering could not complete under this item's
    /// request-owned output admission.
    PathComparison(fsl_foundation::runtime_value_path::RuntimeValuePathCompareFailure),
    /// The admitted package carries no type-invariant table (FR-1039-AC-21).
    TypeInvariantsUnavailable,
    /// The package route's funded read of its invariant table was denied or
    /// cancelled by the caller's original native ledger.
    Funding(fsl_package::BareFundingFailure),
    /// The program's own emission supplied no complete witness, or its
    /// native allowance denied one: the original typed cause.
    Supply(fsl_package::SourceSupplyRefusal),
    /// The supplied witnesses did not join the admitted package.
    Join(fsl_package::DependencyJoinRefusal),
    /// The admitted package holds a model form the package route does not
    /// read yet.
    ModelInput(Box<ReplayPendingPackageForm>),
    /// The strict reader refused the program's own complete emission: the
    /// reader's typed refusal.
    Read(Box<fsl_package::ImportViewRefusal>),
    /// The program's package name is no library name.
    PackageName,
}

/// The package route's typed reason that no model-check input could be built.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayPendingPackageFormKind {
    /// The package has a value form the route does not read.
    Form,
    /// The dense timed reader found more than one matching precondition.
    MultipleTimedPreconditions,
    /// The dense timed reader found more than one matching postcondition.
    MultipleTimedPostconditions,
    /// The package's declarations could not be read.
    World,
    /// The selected model packages failed admission.
    Model,
    /// The selected model packages' operations could not be typed.
    Operations,
    /// Source-object rows could not be read.
    SourceModel,
    /// The package's probabilistic nodes could not be read.
    ProbabilisticNodes,
    /// A reward node could not be projected.
    Reward,
    /// The package's probabilistic model could not be rebuilt.
    Probabilistic,
}

/// A replay-owned package-form refusal, retaining its typed kind and message.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReplayPendingPackageForm {
    /// The specific package form that stopped construction.
    pub kind: ReplayPendingPackageFormKind,
    /// The original typed refusal's display message.
    pub message: String,
}

impl ReplayPendingPackageForm {
    #[implements("FR-100-AC-8")]
    fn from_evaluator(refusal: fsl_eval::simulation::model::PendingPackageForm) -> Self {
        use fsl_eval::simulation::model::PendingPackageForm as Pending;
        let kind = match &refusal {
            Pending::Form { .. } => ReplayPendingPackageFormKind::Form,
            Pending::MultipleTimedPreconditions { .. } => {
                ReplayPendingPackageFormKind::MultipleTimedPreconditions
            }
            Pending::MultipleTimedPostconditions { .. } => {
                ReplayPendingPackageFormKind::MultipleTimedPostconditions
            }
            Pending::World(_) => ReplayPendingPackageFormKind::World,
            Pending::Model(_) => ReplayPendingPackageFormKind::Model,
            Pending::Operations(_) => ReplayPendingPackageFormKind::Operations,
            Pending::SourceModel(_) => ReplayPendingPackageFormKind::SourceModel,
            Pending::ProbabilisticNodes(_) => ReplayPendingPackageFormKind::ProbabilisticNodes,
            Pending::Reward(_) => ReplayPendingPackageFormKind::Reward,
            Pending::Probabilistic(_) => ReplayPendingPackageFormKind::Probabilistic,
        };
        Self {
            kind,
            message: refusal.to_string(),
        }
    }
}

impl std::fmt::Display for ReplayPendingPackageForm {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(&self.message)
    }
}

/// Why the mixed item batch could not use one common program compilation.
#[derive(Debug)]
pub enum ProgramBatchRefusal {
    /// The requests did not share one compile input.
    DifferentCompilation,
    /// The one compile refused before any item ran.
    Compile(Box<ClauseRunReport>),
}

struct CompiledProgramContext {
    program: CompiledClauseProgram,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    /// The strict reader's ceilings, which the value-invariant read-back runs under.
    read: fsl_package::V2ReadLimits,
    emit: fsl_package::EmitLimits,
}

/// Compile the common program once, then independently evaluate each
/// selection against that checked graph. Callers must supply requests that
/// share source, package, dependency, clock and limit inputs; only provisions,
/// accounting and selection may differ.
pub fn run_clause_batch(
    requests: Vec<ClauseRunRequest>,
) -> Result<ClauseRunBatchOutcome, ClauseRunBatchRefusal> {
    let Some(first) = requests.first() else {
        return Ok(ClauseRunBatchOutcome::Reports(Vec::new()));
    };
    if first.source.unit().bytes.is_empty() {
        return Err(ClauseRunBatchRefusal::EmptySource);
    }
    if requests
        .iter()
        .skip(1)
        .any(|request| !same_clause_compilation(first, request))
    {
        return Err(ClauseRunBatchRefusal::DifferentCompilation);
    }
    let needs_temporal = requests.iter().any(|request| {
        matches!(
            request.selection,
            ClauseRunSelection::Temporal { .. } | ClauseRunSelection::SampledTemporal { .. }
        )
    });
    let compiled = match compile_clause_program(first, needs_temporal) {
        Ok(compiled) => compiled,
        Err(report) => return Ok(ClauseRunBatchOutcome::CompileRefusal(report)),
    };
    let reports = requests
        .iter()
        .map(|request| run_compiled_clause_selection(&compiled, request))
        .collect();
    Ok(ClauseRunBatchOutcome::Reports(reports))
}

fn same_clause_compilation(left: &ClauseRunRequest, right: &ClauseRunRequest) -> bool {
    let left_unit = left.source.unit();
    let right_unit = right.source.unit();
    left_unit.identity == right_unit.identity
        && left_unit.path == right_unit.path
        && left_unit.bytes == right_unit.bytes
        && left_unit.language == right_unit.language
        && left.package_name == right.package_name
        && left.packages == right.packages
        && left.dependencies == right.dependencies
        && left.limits == right.limits
        && left.clocks == right.clocks
}

fn compile_clause_program(
    request: &ClauseRunRequest,
    needs_temporal: bool,
) -> Result<CompiledClauseProgram, Box<ClauseRunReport>> {
    compile_program_parts(
        request.source.unit(),
        request.package_name.clone(),
        &request.packages,
        &request.dependencies,
        request.limits,
        &request.clocks,
        needs_temporal,
    )
}

fn compile_program_context(
    request: &ProgramCompilationRequest,
    needs_temporal: bool,
) -> Result<CompiledProgramContext, Box<ClauseRunReport>> {
    let unit = Unit {
        identity: &request.source,
        path: &request.path,
        bytes: &request.bytes,
        language: None,
    };
    let program = compile_program_parts(
        unit,
        request.package_name.clone(),
        &request.packages,
        &request.dependencies,
        request.limits,
        &request.clocks,
        needs_temporal,
    )?;
    Ok(CompiledProgramContext {
        program,
        packages: request.packages.clone(),
        model_limits: request.limits.model,
        read: request.limits.imports,
        emit: request.limits.package.emit(),
    })
}

/// Compile the shared program once, then run every FR-651 item through the
/// same checked package while retaining each item's own inputs and budgets.
pub fn run_program_batch(
    compilation: ProgramCompilationRequest,
    selections: Vec<ProgramBatchSelection>,
) -> Result<ProgramBatchOutcome, ProgramBatchRefusal> {
    run_program_batch_with_compile(compilation, selections, compile_program_context)
}

#[implements("FR-621-AC-31")]
fn run_program_batch_with_compile(
    compilation: ProgramCompilationRequest,
    selections: Vec<ProgramBatchSelection>,
    compile: impl FnOnce(
        &ProgramCompilationRequest,
        bool,
    ) -> Result<CompiledProgramContext, Box<ClauseRunReport>>,
) -> Result<ProgramBatchOutcome, ProgramBatchRefusal> {
    if selections.iter().any(|selection| match selection {
        ProgramBatchSelection::Clause(request) => {
            !clause_matches_compilation(request, &compilation)
        }
        ProgramBatchSelection::Call { call, .. } => call.clocks != compilation.clocks,
        ProgramBatchSelection::ValueInvariants(_) => false,
    }) {
        return Err(ProgramBatchRefusal::DifferentCompilation);
    }
    if selections.is_empty() {
        return Ok(ProgramBatchOutcome {
            package_id: None,
            items: Vec::new(),
            checked: None,
        });
    }
    let needs_temporal = selections.iter().any(|selection| {
        matches!(
            selection,
            ProgramBatchSelection::Clause(request)
                if matches!(
                    request.selection,
                    ClauseRunSelection::Temporal { .. } | ClauseRunSelection::SampledTemporal { .. }
                )
        )
    });
    let compiled = compile(&compilation, needs_temporal).map_err(ProgramBatchRefusal::Compile)?;
    let items = selections
        .into_iter()
        .map(|selection| match selection {
            ProgramBatchSelection::Clause(request) => ProgramBatchItemResult::Clause(Box::new(
                run_compiled_clause_selection(&compiled.program, &request),
            )),
            ProgramBatchSelection::Call {
                call,
                include_requirements,
            } => {
                let cancel = Cancel::new();
                let result = run_call_compiled(
                    &compiled.program.checked,
                    &compiled.program.models,
                    CallSources {
                        package_name: &compilation.package_name,
                        packages: &compiled.packages,
                        model_limits: compiled.model_limits,
                    },
                    &call,
                    &compiled.program.emitted,
                    &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                    &fsl_eval::execution::SuppliedBackends::default(),
                    &fsl_eval::execution::PrepareLimits::default(),
                    &cancel,
                )
                .and_then(|outcome| {
                    let requirements = if include_requirements {
                        Some(
                            crate::call_requirements_for(&compiled.program.checked, &call)?
                                .with_temporal_selections(
                                    compiled.program.temporal_selections.clone(),
                                ),
                        )
                    } else {
                        None
                    };
                    Ok(ProgramBatchCallOutcome {
                        outcome,
                        requirements,
                    })
                });
                ProgramBatchItemResult::Call(result)
            }
            ProgramBatchSelection::ValueInvariants(request) => {
                ProgramBatchItemResult::ValueInvariants(run_compiled_value_invariants(
                    &compiled, *request,
                ))
            }
        })
        .collect();
    Ok(ProgramBatchOutcome {
        package_id: Some(compiled.program.emitted.package().identity().clone()),
        items,
        checked: Some(compiled.program.checked),
    })
}

fn clause_matches_compilation(
    request: &ClauseRunRequest,
    compilation: &ProgramCompilationRequest,
) -> bool {
    let unit = request.source.unit();
    unit.language.is_none()
        && unit.identity == &compilation.source
        && unit.path == compilation.path
        && unit.bytes == compilation.bytes
        && request.package_name == compilation.package_name
        && request.packages == compilation.packages
        && request.dependencies == compilation.dependencies
        && request.limits == compilation.limits
        && request.clocks == compilation.clocks
}

/// FR-940-AC-65: the program route runs a value-invariant item over the
/// strict read-back of its own emission, through the evaluator the package
/// route uses, under the request's own Cancel.
fn run_compiled_value_invariants(
    compiled: &CompiledProgramContext,
    request: ValueInvariantsBatchRequest,
) -> Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure> {
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: request.accounting.work_units,
            output_bytes: compiled.emit.output_bytes,
        },
    );
    let package = compiled.program.checked.package();
    // The program's emission is complete (an emission that is not stops the
    // whole batch at compilation), so its strict read-back is the item's
    // input: a reader refusal stops the item with the reader's own typed
    // cause, and the item never evaluates over the checked graph instead.
    let identity = fsl_semantics::library::LibraryName::new(package.graph().package_name())
        .map_err(|_| ValueInvariantsBatchFailure::PackageName)?;
    let read = fsl_package::read_evaluation_emission(
        package,
        compiled.program.emitted.emission(),
        identity,
        &compiled.packages,
        compiled.read,
        compiled.emit,
        fsl_package::SourceWitnessSupplier::new(compiled.program.emitted.emission()),
    )
    .map_err(|refusal| ValueInvariantsBatchFailure::Read(Box::new(refusal)))?;
    let mut budget = compiled.read.native_join_budget();
    let supply = read
        .source_supply(&mut budget)
        .map_err(ValueInvariantsBatchFailure::Supply)?;
    let bare = supply
        .bare(&read, &mut budget)
        .map_err(ValueInvariantsBatchFailure::Join)?;
    let cancel = request.cancel.clone();
    run_bare_value_invariants(
        &bare,
        &compiled.packages,
        compiled.model_limits,
        request,
        &mut budget,
        &cancel,
        &mut output_owner,
    )
}

/// FR-652, FR-940: run a value-invariant selection over a package's admitted
/// facts. The admission and accounting are [`run_value_invariants`]'s; only
/// the invariant bodies' evaluator is the package's, and the funded read of
/// its invariant table continues `budget`, the caller's one native ledger,
/// under `cancel`.
///
/// # Errors
///
/// [`ValueInvariantsBatchFailure::ModelInput`] for a model form the package
/// route does not read; otherwise as [`run_value_invariants`].
#[implements("FR-940-AC-68")]
pub fn run_bare_value_invariants(
    bare: &fsl_package::BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    request: ValueInvariantsBatchRequest,
    budget: &mut filament_contract_model::NativeJoinBudget,
    cancel: &Cancel,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure> {
    let model = fsl_eval::simulation::model::PackageModelInput::of_cancellable(
        bare,
        packages,
        model_limits,
        cancel,
        Some(&mut *budget),
    )
    .map_err(|refusal| {
        ValueInvariantsBatchFailure::ModelInput(Box::new(
            ReplayPendingPackageForm::from_evaluator(refusal),
        ))
    })?;
    let input = model.input();
    run_value_invariants(
        input.model_inputs(),
        input.types,
        input.operations,
        packages,
        model_limits,
        request,
        |observations, meter| {
            fsl_eval::value::evaluate_bare_value_invariant_selection(
                bare,
                model.refinement_world(),
                observations,
                meter,
                budget,
                cancel,
                output_owner,
            )
            .map_err(|failure| match failure {
                fsl_eval::value::BareValueInvariantFailure::Funding(failure) => {
                    ValueInvariantsBatchFailure::Funding(failure)
                }
                fsl_eval::value::BareValueInvariantFailure::TypeInvariantsUnavailable => {
                    ValueInvariantsBatchFailure::TypeInvariantsUnavailable
                }
                fsl_eval::value::BareValueInvariantFailure::Call(failure) => {
                    ValueInvariantsBatchFailure::Evaluation(failure)
                }
                fsl_eval::value::BareValueInvariantFailure::PathComparison(failure) => {
                    ValueInvariantsBatchFailure::PathComparison(failure)
                }
            })
        },
    )
}

/// FR-652, FR-940: admit one no-clause value-invariant selection against a
/// model's types and operations, then evaluate it under the item's own meter.
/// The checked-source and admitted-package routes share this selection,
/// admission and accounting; only `evaluate` differs, the one place a route
/// chooses the invariant bodies' evaluator.
///
/// # Errors
///
/// [`ValueInvariantsBatchFailure::Admission`] when FR-106 admission refuses
/// or is incomplete, otherwise whatever `evaluate` refuses with.
#[allow(clippy::too_many_arguments)]
pub fn run_value_invariants<'m>(
    model_selections: impl Into<fsl_semantics::model::observation::ModelSelections<'m>>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    operations: &fsl_semantics::model::operation::OperationTable,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    request: ValueInvariantsBatchRequest,
    evaluate: impl FnOnce(
        &fsl_semantics::model::observation::ValueInvariantObservations,
        &mut Meter,
    ) -> Result<
        crate::spine_eval_api::SpineEvalValueInvariantEvaluation,
        ValueInvariantsBatchFailure,
    >,
) -> Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure> {
    let (observations, admission_usage) =
        fsl_semantics::model::observation::admit_value_invariant_selection(
            model_selections,
            types,
            operations,
            packages,
            model_limits,
            &fsl_semantics::model::observation::Provisions {
                snapshots: &request.snapshots,
                invocations: &request.invocations,
            },
            &request.snapshot,
            request.invocation.as_ref(),
            request.observation_limits,
        )
        .map_err(ValueInvariantsBatchFailure::Admission)?;
    let mut meter = Meter::new(request.accounting);
    let evaluation = evaluate(&observations, &mut meter)?;
    Ok(ValueInvariantsBatchOutcome {
        evaluation,
        admission_usage,
    })
}

#[ix_trace_rs::implements("NFR-141-AC-10")]
#[implements("FR-621-AC-31")]
#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
fn compile_program_parts(
    unit: Unit<'_>,
    package_name: String,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &DependencyInput,
    limits: SpineLimits,
    clocks: &RequestClocks,
    needs_temporal: bool,
) -> Result<CompiledClauseProgram, Box<ClauseRunReport>> {
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    if let Some(language) = unit.language {
        if NativeLanguage::of(language).is_none() {
            return Err(Box::new(report(ClauseDisposition::UnknownLanguage {
                language: language.to_owned(),
            })));
        }
    }
    let cancel = Cancel::new();
    let parser_context = fsl_cst::ParserContext::new();
    let front_end = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            limits.source,
            &cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let models = front_end::select(&parsed, packages, limits.model, &cancel)?.into_value();
        let check_selections = clocks.check_selections(&parsed);
        let checked = front_end::check_with_refinement_internals(
            &parsed,
            package_name.clone(),
            crate::spine::SourceInputs {
                refinement_internals: None,
                temporal_selections: &check_selections,
                clocks: Some(clocks),
                check_mode: None,
                integer_division: None,
            },
            &models,
            dependencies,
            limits,
            &cancel,
        )?
        .into_value();
        let package_selections = clocks
            .package_selections(&checked, &[&parsed])
            .map_err(front_end::FrontEndFailure::Refused)?;
        let emitted = front_end::package_with_temporal_selections(
            &checked,
            &package_selections,
            limits.package,
            &cancel,
        )?
        .into_value();
        Ok(Ok((models, checked, emitted, package_selections.into())))
    };
    let (models, checked, emitted, temporal_selections) = match front_end() {
        Ok(Ok(compiled)) => compiled,
        Ok(Err(actual)) => {
            return Err(Box::new(report(ClauseDisposition::ExtractionClauseCount {
                actual,
            })));
        }
        Err(failure) => {
            let disposition = match front_end::refusal_or_fault(failure) {
                Ok(refusal) => ClauseDisposition::Compile(refusal),
                Err(fault) => ClauseDisposition::EvaluateFault(fault),
            };
            return Err(Box::new(report(disposition)));
        }
    };
    let mut sources = Vec::with_capacity(1 + checked.libraries().len());
    sources.push(checked.source().clone());
    sources.extend(checked.libraries().iter().cloned());
    let temporal_package = if needs_temporal {
        let evidence = match super::bind::admission_evidence(
            &models,
            &checked,
            &emitted,
            limits.imports,
            limits.package.emit(),
        ) {
            Ok(evidence) => evidence,
            Err(_) => {
                return Err(Box::new(report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "checked-package-admission-evidence-is-retained",
                    ),
                ))));
            }
        };
        match checked_admission::read(
            emitted.package().bytes(),
            &evidence,
            limits.imports,
            emitted.emission().artifact_identity(),
        ) {
            Ok(package) => Some(package),
            Err(disposition) => return Err(Box::new(report(*disposition))),
        }
    } else {
        None
    };
    Ok(CompiledClauseProgram {
        models,
        checked,
        emitted,
        sources,
        temporal_package,
        temporal_selections,
    })
}

#[implements("FR-267-AC-38")]
fn run_compiled_clause_selection(
    compiled: &CompiledClauseProgram,
    request: &ClauseRunRequest,
) -> ClauseRunReport {
    let mut report = evaluate_compiled_selection(compiled, request);
    report.binding = Some(RunBinding::of(
        compiled.checked.package(),
        compiled.emitted.package(),
        &request.selection,
    ));
    report
}

#[implements("FR-194-AC-3")]
fn evaluate_compiled_selection(
    compiled: &CompiledClauseProgram,
    request: &ClauseRunRequest,
) -> ClauseRunReport {
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };
    let package = compiled.checked.package();
    let run = CompiledRun {
        consequent_limits: None,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &request.snapshots,
            invocations: &request.invocations,
        },
        observation_limits: request.observation_limits,
        accounting: request.accounting,
        package,
        package_name: &request.package_name,
        sources: &compiled.sources,
        progress_capacity: request.limits.progress.covered_positions,
        emit: request.limits.package.emit(),
    };
    match &request.selection {
        ClauseRunSelection::Clause(selection) => {
            let Some(clause) = package.graph().state_clause(&selection.name) else {
                return run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                });
            };
            check_clause(&run, clause, selection)
        }
        ClauseRunSelection::ClauseWithPath {
            selection,
            snapshot_path,
        } => {
            let Some(clause) = package.graph().state_clause(&selection.name) else {
                return run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                });
            };
            check_clause_with_path(&run, clause, selection, snapshot_path.as_deref())
        }
        ClauseRunSelection::Function {
            name,
            arguments,
            snapshot,
            snapshot_path,
        } => run_function(
            &run,
            compiled.models.models(),
            name,
            arguments,
            snapshot,
            snapshot_path.as_deref(),
        )
        .unwrap_or_else(|_| {
            report(ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "FR-050",
                    "compiled-function-selection-runs",
                ),
            ))
        }),
        ClauseRunSelection::CanonicalFunction {
            name,
            arguments,
            snapshot,
            supplied,
            cancel,
        } => run_canonical_function(
            &run,
            &compiled.models,
            name,
            arguments,
            snapshot,
            *supplied,
            cancel,
        ),
        ClauseRunSelection::Frame {
            operation,
            invocation,
        } => run_frame(&run, operation, invocation),
        ClauseRunSelection::SampledTemporal {
            name,
            trace,
            ledger,
        } => {
            let Some(admitted_package) = compiled.temporal_package.as_deref() else {
                return report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "temporal-selection-retains-strictly-admitted-package",
                    ),
                ));
            };
            temporal::run_temporal(
                &run,
                &TemporalRun {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    name,
                    trace,
                    over: None,
                    ledger: ledger.as_ref(),
                    authentication: Some(temporal::TemporalAuthentication {
                        clock_rows: compiled.emitted.temporal_binding_rows(),
                        admitted_package,
                    }),
                    cancel: None,
                    valuation: false,
                    tape: None,
                },
            )
        }
        ClauseRunSelection::Temporal {
            name,
            trace,
            over,
            ledger,
        } => {
            let Some(admitted_package) = compiled.temporal_package.as_deref() else {
                return report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "temporal-selection-retains-strictly-admitted-package",
                    ),
                ));
            };
            temporal::run_temporal(
                &run,
                &TemporalRun {
                    max_window_values: fsl_eval::temporal::DEFAULT_MAX_WINDOW_VALUES,
                    name,
                    trace,
                    over: Some(over),
                    ledger: ledger.as_ref(),
                    authentication: Some(temporal::TemporalAuthentication {
                        clock_rows: compiled.emitted.temporal_binding_rows(),
                        admitted_package,
                    }),
                    cancel: None,
                    valuation: false,
                    tape: None,
                },
            )
        }
    }
}

/// What a clause run or an FR-115 frame run reads besides its selection:
/// [`run_clause`] builds it from its request, and FR-116's frame replay and
/// FR-122's state-clause replay (`crate::execute`) from the recompiled
/// package and byte provision.
pub(crate) struct CompiledRun<'a> {
    pub(crate) consequent_limits: Option<ConsequentObservationLimits>,
    /// FR-056's package input.
    pub(crate) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    /// The limits admission re-reads (`intake.input_bytes`) and
    /// re-normalizes the domain packages under.
    pub(crate) model_limits: ModelNormalizationLimits,
    /// FR-106's snapshot and invocation provisions.
    pub(crate) provisions: Provisions<'a>,
    /// FR-106's observation limits.
    pub(crate) observation_limits: ObservationLimits,
    /// The evaluation meter's accounting limits.
    pub(crate) accounting: ScalarLimits,
    /// The compiled package.
    pub(crate) package: &'a fsl_package::CheckedPackage,
    /// The package name the program was compiled as: the owner of its
    /// source-declared units (FR-650 "Unit names").
    pub(crate) package_name: &'a str,
    /// The unit's and every resolved library's source, for loci.
    pub(crate) sources: &'a [Source],
    /// The covered-position capacity for temporal progress admission.
    pub(crate) progress_capacity: u64,
    /// The ceiling on the bytes of each package emission the run makes
    /// (`emit.output_bytes`).
    pub(crate) emit: fsl_package::EmitLimits,
}

/// A report that holds `disposition` and nothing derived from it yet.
fn undecided_report(disposition: ClauseDisposition) -> ClauseRunReport {
    ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    }
}

impl CompiledRun<'_> {
    fn report(&self, disposition: ClauseDisposition) -> ClauseRunReport {
        undecided_report(disposition)
    }
}

/// FR-109's clause run over a resolved state clause: admit `selection` for
/// `clause` by FR-106, then evaluate the clause once through S6a (FR-107)
/// under a fresh meter built from `run.accounting`. `clause` is
/// `run.package`'s own state clause of `selection.name`. FR-122's replay
/// (`crate::execute`) runs this same evaluation.
pub(crate) fn check_clause(
    run: &CompiledRun<'_>,
    clause: &CheckedStateClause,
    selection: &ClauseSelection,
) -> ClauseRunReport {
    check_clause_with_path(run, clause, selection, None)
}

fn check_clause_with_path(
    run: &CompiledRun<'_>,
    clause: &CheckedStateClause,
    selection: &ClauseSelection,
    snapshot_path: Option<&str>,
) -> ClauseRunReport {
    let mut checked = check_clause_admitted(run, clause, selection);
    if matches!(&checked.report.disposition, ClauseDisposition::Admit(_)) {
        let failure = checked
            .report
            .disposition
            .take_admission()
            .expect("matched admission disposition");
        if let ClauseSelectionInput::Current { snapshot, .. } = &selection.input {
            checked.report.disposition = ClauseDisposition::SnapshotAdmission {
                failure,
                document: snapshot.clone(),
                path: snapshot_path.map(str::to_owned),
            };
        } else {
            checked.report.disposition = ClauseDisposition::Admit(failure);
        }
        checked.report.basis = undecided_basis(&checked.report.disposition);
    }
    checked.report
}

/// What the consequent-event walk does at one node, the same for a node of a
/// checked source graph and of an admitted package projection.
#[derive(Clone, Copy)]
pub(crate) enum ConsequentShape {
    /// An authored implication: it yields one event.
    Implies,
    /// A conjunction: its right operand is skipped when it decided `false`.
    And,
    /// A disjunction: its right operand is skipped when it decided `true`.
    Or,
    /// A conditional: the branch its decision did not take is skipped.
    If,
    /// A call, whose body the claim-level trail does not cover.
    Call,
    /// A quantifier, fold or sequence: nodes beneath it run per element.
    Binder,
    /// Any other node.
    Other,
}

/// The reads the consequent-event walk makes of a clause's nodes.
/// [`consequent_events_over`] is the one walk over a checked source graph
/// and an admitted package projection.
pub(crate) trait ConsequentNodes {
    /// A handle on one node.
    type Node: Copy;

    /// The clause body's root.
    fn root(&self) -> Self::Node;

    /// The node's shape; `None` when the node does not read.
    fn shape(&self, node: Self::Node) -> Option<ConsequentShape>;

    /// The decision S6a recorded at `node`.
    fn decision(&self, node: Self::Node) -> Option<bool>;

    /// The node's children, in operand order.
    fn children(&self, node: Self::Node) -> Vec<Self::Node>;

    /// The source regions of the implication at `node` and of its
    /// consequent.
    fn implication_regions(
        &self,
        node: Self::Node,
    ) -> Option<(
        fsl_foundation::source::provenance::SourceRegion,
        fsl_foundation::source::provenance::SourceRegion,
    )>;
}

/// Derive the source event for every authored implication consequent from
/// the evaluator's checked-node decision trail. The trail covers only the
/// claim's own level, so a consequent whose decision it cannot hold is
/// refused unless an enclosing recorded decision proves it unreached.
#[implements("FR-109-AC-11", "FR-109-AC-12", "FR-109-AC-17")]
pub(crate) fn consequent_events_over<W: ConsequentNodes>(nodes: &W) -> ConsequentSourceEvents {
    let mut events = Vec::new();
    // (node, provably unreached, under a binder)
    let mut pending = vec![(nodes.root(), false, false)];
    while let Some((node, unreached, binder)) = pending.pop() {
        let Some(shape) = nodes.shape(node) else {
            return ConsequentSourceEvents::Unavailable;
        };
        let decision = nodes.decision(node);
        // The operand position the node's recorded decision proves skipped.
        let skipped_child = match shape {
            ConsequentShape::Implies | ConsequentShape::And => {
                (decision == Some(false)).then_some(1)
            }
            ConsequentShape::Or => (decision == Some(true)).then_some(1),
            ConsequentShape::If => decision.map(|taken| if taken { 2 } else { 1 }),
            _ => None,
        };
        if !unreached && matches!(shape, ConsequentShape::Call) {
            return ConsequentSourceEvents::Refused(ConsequentEventRefusal::CalledFunction);
        }
        if matches!(shape, ConsequentShape::Implies) {
            let state = if unreached {
                ConsequentState::NotReached
            } else if binder {
                return ConsequentSourceEvents::Refused(ConsequentEventRefusal::UnderBinder);
            } else {
                match decision {
                    Some(true) => ConsequentState::Entered,
                    Some(false) => ConsequentState::Skipped,
                    None => {
                        return ConsequentSourceEvents::Refused(
                            ConsequentEventRefusal::DecisionNotRecorded,
                        );
                    }
                }
            };
            let Some((implication, consequent)) = nodes.implication_regions(node) else {
                return ConsequentSourceEvents::Refused(
                    ConsequentEventRefusal::SourceRegionUnavailable,
                );
            };
            events.push(ConsequentSourceEvent {
                occurrence: None,
                context: None,
                index: events.len(),
                implication,
                consequent,
                state,
            });
        }
        let child_binder = binder || matches!(shape, ConsequentShape::Binder);
        for (position, child) in nodes.children(node).into_iter().enumerate().rev() {
            pending.push((
                child,
                unreached || skipped_child == Some(position),
                child_binder,
            ));
        }
    }
    ConsequentSourceEvents::Produced(events)
}

/// A checked source graph's clause body.
struct SourceConsequentNodes<'g, 'e> {
    graph: &'g CheckedGraph,
    clause: &'g CheckedStateClause,
    evaluation: &'e fsl_eval::value::ClauseEvaluation,
}

impl<'g> ConsequentNodes for SourceConsequentNodes<'g, '_> {
    type Node = fsl_semantics::source::CheckedNode<'g>;

    fn root(&self) -> Self::Node {
        self.clause.body()
    }

    fn shape(&self, node: Self::Node) -> Option<ConsequentShape> {
        Some(match node.kind() {
            NodeKind::Connective(Connective::Implies, _, _, _) => ConsequentShape::Implies,
            NodeKind::Connective(Connective::And, _, _, _) => ConsequentShape::And,
            NodeKind::Connective(Connective::Or, _, _, _) => ConsequentShape::Or,
            NodeKind::If { .. } => ConsequentShape::If,
            NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => {
                ConsequentShape::Call
            }
            NodeKind::Query { .. } | NodeKind::Fold { .. } | NodeKind::Seq { .. } => {
                ConsequentShape::Binder
            }
            _ => ConsequentShape::Other,
        })
    }

    fn decision(&self, node: Self::Node) -> Option<bool> {
        self.evaluation.decision(node.location())
    }

    fn children(&self, node: Self::Node) -> Vec<Self::Node> {
        node.children_iter().collect()
    }

    fn implication_regions(
        &self,
        node: Self::Node,
    ) -> Option<(
        fsl_foundation::source::provenance::SourceRegion,
        fsl_foundation::source::provenance::SourceRegion,
    )> {
        let NodeKind::Connective(Connective::Implies, _, _, consequent) = node.kind() else {
            return None;
        };
        let consequent = node.at(*consequent);
        Some((
            self.graph.region(node.location())?,
            self.graph.region(consequent.location())?,
        ))
    }
}

fn derive_consequent_source_events(
    graph: &CheckedGraph,
    clause: &CheckedStateClause,
    evaluation: &fsl_eval::value::ClauseEvaluation,
) -> ConsequentSourceEvents {
    consequent_events_over(&SourceConsequentNodes {
        graph,
        clause,
        evaluation,
    })
}

#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
fn observed_source_events(
    graph: &CheckedGraph,
    mut observation: fsl_eval::value::ConsequentObservation,
) -> ConsequentSourceEvents {
    use fsl_eval::value::ConsequentObservationRefusal;
    let refusal = |failure| {
        ConsequentSourceEvents::Refused(match failure {
            ConsequentObservationRefusal::Limit => ConsequentEventRefusal::ObservationLimit,
            ConsequentObservationRefusal::Attribution => {
                ConsequentEventRefusal::SourceRegionUnavailable
            }
            ConsequentObservationRefusal::Decision => ConsequentEventRefusal::DecisionNotRecorded,
        })
    };
    let native = match observation.take_events() {
        Ok(events) => events,
        Err(failure) => return refusal(failure),
    };
    let contexts = match observation.take_contexts() {
        Ok(contexts) => contexts,
        Err(failure) => return refusal(failure),
    };
    let mut events = Vec::new();
    for event in native {
        if let Err(failure) = observation.admit_output(0, 1) {
            return refusal(failure);
        }
        let implication = observed_region(graph, &event.implication, &mut observation);
        let consequent = observed_region(graph, &event.consequent, &mut observation);
        let (implication, consequent) = match (implication, consequent) {
            (Ok(Some(implication)), Ok(Some(consequent))) => (implication, consequent),
            (Err(failure), _) | (_, Err(failure)) => return refusal(failure),
            _ => {
                return ConsequentSourceEvents::Refused(
                    ConsequentEventRefusal::SourceRegionUnavailable,
                )
            }
        };
        if let Err(failure) = observation.reserve_output(&mut events) {
            return refusal(failure);
        }
        events.push(ConsequentSourceEvent {
            index: events.len(),
            occurrence: Some(event.implication),
            context: event.context.map(|index| ConsequentContextRef {
                index,
                arena: Arc::clone(&contexts),
            }),
            implication,
            consequent,
            state: event.state,
        });
    }
    ConsequentSourceEvents::Produced(events)
}

#[implements("FR-109-AC-16", "FR-109-AC-17")]
#[ix_trace_rs::string_edge]
fn observed_region(
    graph: &CheckedGraph,
    occurrence: &OccurrenceKey,
    observation: &mut fsl_eval::value::ConsequentObservation,
) -> Result<
    Option<fsl_foundation::source::provenance::SourceRegion>,
    fsl_eval::value::ConsequentObservationRefusal,
> {
    observation.admit_output(0, 1)?;
    let mut pending = Vec::new();
    observation.reserve_output(&mut pending)?;
    pending.push(graph);
    let mut selected = None;
    while let Some(owner) = pending.pop() {
        observation.admit_output(0, 1)?;
        if owner.package_name() == occurrence.node().package() {
            let mut failure = None;
            let region = owner.occurrence_region_ref_with(
                occurrence.node(),
                occurrence.origin(),
                &mut |spans, location| match observed_span(spans, location, observation) {
                    Ok(span) => span,
                    Err(cause) => {
                        failure = Some(cause);
                        None
                    }
                },
            );
            if let Some(failure) = failure {
                return Err(failure);
            }
            if let Some(region) = region {
                if selected
                    .as_ref()
                    .is_some_and(|previous| previous != &region)
                {
                    return Ok(None);
                }
                selected = Some(region);
            }
        }
        for imported in owner.imported_graphs() {
            observation.admit_output(0, 1)?;
            observation.reserve_output(&mut pending)?;
            pending.push(imported);
        }
    }
    selected
        .map(|region| observation.copy_region(region))
        .transpose()
}

#[implements("FR-107-AC-23", "FR-109-AC-17")]
fn observed_span(
    spans: &fsl_forms::ExpressionSpans,
    location: &filament_semantic_value::location::ExpressionLocation,
    observation: &mut fsl_eval::value::ConsequentObservation,
) -> Result<Option<fsl_foundation::Span>, fsl_eval::value::ConsequentObservationRefusal> {
    use fsl_eval::value::ConsequentObservationRefusal;
    observation.admit_output(0, 1)?;
    let mut path = Vec::new();
    let mut ancestry = location.ancestry();
    for _ in 0..location.depth() {
        observation.admit_output(0, 1)?;
        let Some((_, index)) = ancestry.next() else {
            return Ok(None);
        };
        observation.reserve_output(&mut path)?;
        path.push(index);
    }
    path.reverse();
    let work = u64::try_from(path.len())
        .ok()
        .and_then(|length| length.checked_add(1))
        .ok_or(ConsequentObservationRefusal::Limit)?;
    observation.admit_output(0, work)?;
    Ok(spans.at(&path))
}

/// [`check_clause`]'s report, with the observations admission produced
/// (when it admitted) and the evaluation meter, which FR-268's separation
/// check goes on charging.
pub(crate) struct ClauseCheck {
    /// The report.
    pub(crate) report: ClauseRunReport,
    /// Every snapshot or invocation document admission read, in read order.
    pub(crate) documents: Vec<DocumentRef>,
    /// The admitted observations; `None` when admission failed.
    pub(crate) observations: Option<AdmittedObservations>,
    /// The evaluation meter, after the clause's evaluation.
    pub(crate) meter: Meter,
    /// FR-269 (TC-3121): the clause-side location of the call inside whose
    /// body the evaluation stopped; `None` when it completed or stopped on
    /// the clause's own frame.
    pub(crate) stopped_call: Option<filament_semantic_value::location::ExpressionLocation>,
}

/// [`check_frame`]'s report and the documents admission read.
pub(crate) struct FrameCheck<'a> {
    /// The report.
    pub(crate) report: ClauseRunReport,
    /// Every document admission read, in read order: the invocation, then
    /// its pre and post snapshots once admitted.
    pub(crate) documents: Vec<DocumentRef>,
    /// The admitted invocation, when observation admission succeeded.
    pub(crate) admitted: Option<AdmittedInvocation<'a>>,
    /// The meter used by the frame check, retained for ordered contract
    /// evaluation by `run_frame`.
    pub(crate) meter: Option<Meter>,
}

/// [`check_clause`], keeping the admitted observations and the meter.
#[implements(
    "FR-107-AC-4",
    "FR-107-AC-5",
    "FR-107-AC-6",
    "FR-107-AC-7",
    "FR-107-AC-8",
    "FR-107-AC-9"
)]
#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
pub(crate) fn check_clause_admitted(
    run: &CompiledRun<'_>,
    clause: &CheckedStateClause,
    selection: &ClauseSelection,
) -> ClauseCheck {
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_foundation::QualifiedName;

    let graph = run.package.graph();
    let observations = match admit_clause_observations(
        graph,
        clause,
        run.packages,
        run.model_limits,
        &run.provisions,
        selection,
        run.observation_limits,
    ) {
        Ok(observations) => observations,
        Err(failure) => {
            return ClauseCheck {
                report: run.report(ClauseDisposition::Admit(failure)),
                documents: vec![clause_input_document(&selection.input).clone()],
                observations: None,
                meter: Meter::new(run.accounting),
                stopped_call: None,
            };
        }
    };
    let documents = admitted_documents(&selection.input, &observations);
    let mut meter = Meter::new(run.accounting);
    let Ok(qualified) = QualifiedName::unqualified(&selection.name) else {
        return ClauseCheck {
            report: run.report(ClauseDisposition::MissingName {
                name: selection.name.clone(),
            }),
            documents,
            observations: Some(observations),
            meter,
            stopped_call: None,
        };
    };
    let mut derived = None;
    let mut stopped_call = None;
    let mut consequent_source_events = ConsequentSourceEvents::Unavailable;
    let disposition = match run.package.evaluate_clause_with_observation(
        &qualified,
        &observations,
        &mut meter,
        run.consequent_limits,
    ) {
        Ok(mut evaluation) => {
            stopped_call = evaluation.stopped_call().cloned();
            consequent_source_events = derive_consequent_source_events(graph, clause, &evaluation);
            if matches!(
                consequent_source_events,
                ConsequentSourceEvents::Refused(
                    ConsequentEventRefusal::UnderBinder | ConsequentEventRefusal::CalledFunction
                )
            ) {
                if let Some(observation) = evaluation.take_consequent_observation() {
                    consequent_source_events = if evaluation.completed_boolean().is_some() {
                        observed_source_events(graph, observation)
                    } else {
                        ConsequentSourceEvents::Unavailable
                    };
                }
            }
            match derive_separating_witness(graph, clause, &evaluation) {
                Err(fault) => ClauseDisposition::EvaluateFault(fault),
                Ok(witness) => {
                    derived = witness;
                    match convert_outcome(evaluation.evaluation, graph, run.sources) {
                        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
                        Err(refusal) => match *refusal {
                            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                        },
                    }
                }
            }
        }
        Err(failure) => state_clause_failure(failure),
    };
    let report = settle_state_clause_report(
        run.report(disposition),
        StateClauseSettlement {
            derived,
            consequent_source_events,
            selection,
            meter: &meter,
            admission: observations.usage,
        },
    );
    ClauseCheck {
        report,
        documents,
        observations: Some(observations),
        meter,
        stopped_call,
    }
}

/// The disposition of a state-clause evaluation the evaluator refused, shared
/// by the source route and the package route (FR-1039).
fn state_clause_failure(failure: filament_eval::CallFailure) -> ClauseDisposition {
    use filament_eval::CallFailure;
    use filament_semantic_value::call::InputRefusal;

    match failure {
        CallFailure::Input(input) => match input {
            InputRefusal::UnknownClause(name) => ClauseDisposition::MissingName { name },
            // Unreachable in this flow: `clause` was resolved by name and
            // `observations` admitted against that same clause's identity,
            // so `evaluate_clause`'s own name/identity checks can never
            // disagree with it. A broken invariant rather than a document
            // defect, never a wildcard arm (FR-090).
            InputRefusal::ObservationsMismatch => ClauseDisposition::EvaluateFault(
                InternalFault::new("call", "clause-observations-mismatch"),
            ),
            InputRefusal::UnknownFunction(_)
            | InputRefusal::Arity { .. }
            | InputRefusal::WrongValueKind { .. }
            | InputRefusal::DuplicateClause(_)
            | InputRefusal::DanglingReference { .. } => ClauseDisposition::EvaluateFault(
                InternalFault::new("call", "evaluate-clause-supplies-no-function-style-input"),
            ),
        },
        CallFailure::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
        // State-clause evaluation does not select an emitted protocol slot.
        CallFailure::Admission(_) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "call",
            "evaluate-clause-has-no-protocol-slot-admission",
        )),
        // Clause evaluation uses the checked interpreter, not the public
        // registered-body application facade.
        CallFailure::Body(_) => unreachable!("clause evaluation registers no host bodies"),
        storage @ (CallFailure::Storage { .. }
        | CallFailure::Supplied(_)
        | CallFailure::UnsupportedHelper(_)) => {
            ClauseDisposition::ArgumentRefusal(convert_call_failure(storage))
        }
        // This meter holds no `Cancel` handle, so no charge is cancelled.
        CallFailure::Cancelled(_) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "call",
            "cancelled-without-a-handle",
        )),
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        CallFailure::Unsupported(_) | CallFailure::Limit(_) => ClauseDisposition::EvaluateFault(
            InternalFault::new("call", "interpreter-returns-no-prepare-refusal"),
        ),
    }
}

/// What a state-clause evaluation derived beside its disposition.
struct StateClauseSettlement<'a> {
    derived: Option<crate::witness::Derived>,
    consequent_source_events: ConsequentSourceEvents,
    selection: &'a ClauseSelection,
    meter: &'a Meter,
    admission: fsl_semantics::model::observation::AdmissionUsage,
}

/// The report of a state-clause run: usage, FR-266's basis and witness for a
/// completed Boolean, and the counterexample of a false one. The source and
/// the package route end here.
fn settle_state_clause_report(
    mut report: ClauseRunReport,
    settlement: StateClauseSettlement<'_>,
) -> ClauseRunReport {
    let StateClauseSettlement {
        derived,
        consequent_source_events,
        selection,
        meter,
        admission,
    } = settlement;
    if report.disposition.truth().is_some() {
        report.consequent_source_events = consequent_source_events;
    }
    report.usage = ClauseRunUsage::from_meter(meter, admission);
    // FR-266: a `Clause` run that completed a Boolean takes FR-265's basis
    // and record; every other disposition keeps `unavailable`.
    if let (Some(derived), ClauseRunStage::Evaluate) = (derived, report.disposition.stage()) {
        if report.disposition.truth().is_some() {
            report.basis = derived.basis;
            report.witness = derived.record;
        }
    }
    if report.disposition.truth() == Some(false) {
        report.state_clause_counterexample = Some(crate::StateClauseCounterexample {
            observation: selection.input.clone(),
            witness: report.witness.clone(),
        });
    }
    report
}

/// FR-115: resolve `operation` to its frame, admit `invocation` by FR-106's
/// checks 1 and 3 to 10, and check it against the frame through the
/// `ProtocolClause` S6a `evaluate` arm (FR-106's check 11).
fn run_frame(
    run: &CompiledRun<'_>,
    operation: &OperationName,
    invocation: &DocumentRef,
) -> ClauseRunReport {
    let Some((context, operation_frame)) = resolve_frame(run.package.graph(), operation) else {
        return run.report(ClauseDisposition::MissingName {
            name: operation.to_string(),
        });
    };
    let mut checked = check_frame(run, context, operation_frame, invocation);
    if matches!(
        checked.report.disposition,
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)))
    ) {
        if let (Some(admitted), Some(meter)) = (checked.admitted.as_ref(), checked.meter.as_mut()) {
            if let Some(disposition) =
                evaluate_operation_contracts(run, operation_frame, admitted, meter)
            {
                checked.report.disposition = disposition;
                checked.report.usage = ClauseRunUsage::from_meter(meter, admitted.usage);
            }
        }
    }
    if let (ClauseDisposition::FrameViolation(witness), Some(admitted)) =
        (&checked.report.disposition, checked.admitted.as_ref())
    {
        if let fsl_semantics::model::observation::FrameChange::FieldWrite {
            object, field, ..
        } = &witness.change
        {
            let observations = admitted.operation_contract_observations();
            let slot = |observation: &fsl_semantics::model::observation::Observation| {
                observation
                    .environment
                    .objects()
                    .iter()
                    .find(|(reference, _)| reference.object().as_str() == object)
                    .and_then(|(reference, _)| observation.environment.objects().object(reference))
                    .and_then(|attributes| attributes.get(field))
                    .map(frame_field_value_text)
            };
            checked.report.frame_field_values =
                slot(&observations.pre).zip(slot(&observations.post));
        }
    }
    checked.report
}

fn frame_field_value_text(value: &filament_exact::FieldValue) -> String {
    use filament_exact::{FieldValue, Value};

    match value {
        FieldValue::Absent => "absent".to_owned(),
        FieldValue::Null => "null".to_owned(),
        FieldValue::Present(Value::Boolean(value)) => value.to_string(),
        FieldValue::Present(Value::Integer(value)) => value.to_string(),
        FieldValue::Present(Value::Reference(reference)) => reference.object().to_string(),
        FieldValue::Present(Value::String(value)) => value.clone(),
        FieldValue::Present(Value::Text(value)) => value.retained().to_owned(),
        other => format!("{other:?}"),
    }
}

/// FR-104's Resolution of a `Frame` selection: `M` and `T` resolve to a
/// domain package and one of its operation owners (an object type, a
/// process or a state machine), `op` names an operation of
/// that type's effective view, and the package holds its frame node only
/// when a clause or attempt names it (FR-105). `None` when any step
/// resolves nothing.
pub(crate) fn resolve_frame<'g>(
    graph: &'g CheckedGraph,
    operation: &OperationName,
) -> Option<(
    filament_exact::EffectiveId,
    &'g fsl_semantics::check::CheckedOperationFrame,
)> {
    let selection =
        graph.resolve_operation(&operation.model, &operation.object, &operation.operation)?;
    graph.operation_frame(&selection)
}

/// FR-115 over a resolved operation frame: admit `invocation` by FR-106's
/// checks 1 and 3 to 10, and check it against the frame through the
/// `ProtocolClause` S6a `evaluate` arm (FR-106's check 11). `context` and
/// `operation_frame` are [`resolve_frame`]'s answer over `run.package`.
pub(crate) fn check_frame<'a>(
    run: &'a CompiledRun<'_>,
    context: filament_exact::EffectiveId,
    operation_frame: &fsl_semantics::check::CheckedOperationFrame,
    invocation: &DocumentRef,
) -> FrameCheck<'a> {
    use filament_eval::CallFailure;
    use filament_eval::FamilyOutcome;
    use fsl_eval::value::{CheckedPackageEvaluation, FrameEvaluation};

    let graph = run.package.graph();
    let frame = operation_frame.frame();
    let facts = FrameFacts {
        context,
        frame: frame.clone(),
        operation: OperationFacts {
            declaring: operation_frame.operation().declaring.clone(),
            declaration: operation_frame.operation().declaration.clone(),
        },
    };
    let admitted = match admit_frame_invocation(
        graph.model_inputs(),
        graph.scope().types(),
        &facts,
        run.packages,
        run.model_limits,
        &run.provisions,
        invocation,
        run.observation_limits,
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return FrameCheck {
                report: run.report(ClauseDisposition::Admit(failure)),
                documents: vec![invocation.clone()],
                admitted: None,
                meter: None,
            };
        }
    };
    let documents = vec![
        admitted.invocation.clone(),
        admitted.pre.clone(),
        admitted.post.clone(),
    ];

    let mut meter = Meter::new(run.accounting);
    let disposition = match run.package.evaluate_frame(frame, &admitted, &mut meter) {
        Ok(FrameEvaluation {
            evaluation,
            witness: Some(witness),
        }) => match evaluation.outcome {
            FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(false))) => {
                ClauseDisposition::FrameViolation(witness)
            }
            _ => ClauseDisposition::EvaluateFault(InternalFault::new(
                "S6a",
                "frame-witness-without-a-false-verdict",
            )),
        },
        // FR-115: a violation always carries its witness. A false verdict
        // without one is a broken S6a invariant, never a witness-less
        // violation.
        Ok(FrameEvaluation {
            evaluation:
                filament_eval::Evaluation {
                    outcome:
                        FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(
                            false,
                        ))),
                    ..
                },
            witness: None,
        }) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "S6a",
            "frame-false-verdict-without-a-witness",
        )),
        Ok(FrameEvaluation {
            evaluation,
            witness: None,
        }) => match convert_outcome(evaluation, graph, run.sources) {
            Ok(outcome) => ClauseDisposition::Evaluate(outcome),
            Err(refusal) => match *refusal {
                RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
            },
        },
        // Unreachable in this flow: `admitted` was admitted for `frame`
        // just above, so `evaluate_frame`'s own mismatch check cannot fire.
        Err(CallFailure::Input(_)) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "call",
            "frame-invocation-mismatch",
        )),
        // Frame evaluation consumes the already admitted state invocation,
        // not a protocol-node slot or caller-supplied protocol binder set.
        Err(CallFailure::Admission(_)) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "call",
            "evaluate-frame-has-no-protocol-slot-admission",
        )),
        Err(CallFailure::Fault(fault)) => ClauseDisposition::EvaluateFault(fault),
        // Frame evaluation uses the checked interpreter, not the public
        // registered-body application facade.
        Err(CallFailure::Body(_)) => unreachable!("frame evaluation registers no host bodies"),
        Err(
            storage @ (CallFailure::Storage { .. }
            | CallFailure::Supplied(_)
            | CallFailure::UnsupportedHelper(_)),
        ) => ClauseDisposition::ArgumentRefusal(convert_call_failure(storage)),
        // This meter holds no `Cancel` handle, so no charge is cancelled.
        Err(CallFailure::Cancelled(_)) => ClauseDisposition::EvaluateFault(InternalFault::new(
            "call",
            "cancelled-without-a-handle",
        )),
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        Err(CallFailure::Unsupported(_) | CallFailure::Limit(_)) => {
            ClauseDisposition::EvaluateFault(InternalFault::new(
                "call",
                "interpreter-returns-no-prepare-refusal",
            ))
        }
    };
    let mut report = run.report(disposition);
    report.usage = ClauseRunUsage::from_meter(&meter, admitted.usage);
    FrameCheck {
        report,
        documents,
        admitted: Some(admitted),
        meter: Some(meter),
    }
}

/// FR-702: after the frame holds, evaluate each kept requires clause and
/// then each kept ensures clause for this operation in list order.
fn evaluate_operation_contracts(
    run: &CompiledRun<'_>,
    operation_frame: &fsl_semantics::check::CheckedOperationFrame,
    admitted: &AdmittedInvocation<'_>,
    meter: &mut Meter,
) -> Option<ClauseDisposition> {
    use filament_eval::FamilyOutcome;

    let graph = run.package.graph();
    let operation = operation_frame.operation();
    let mut contracts: Vec<_> = graph
        .operation_clauses()
        .iter()
        .filter(|clause| {
            clause.declaring() == &operation.declaring
                && clause.operation_name() == operation.declaration.name()
        })
        .collect();
    contracts.sort_by_key(|clause| {
        let kind = match clause.kind() {
            filament_semantic_value::location::OperationClauseKind::Requires => 0,
            filament_semantic_value::location::OperationClauseKind::Ensures => 1,
        };
        (kind, clause.position())
    });
    for clause in contracts {
        let evaluation = match fsl_eval::value::evaluate_operation_contract(
            run.package,
            &clause.evaluator_view(),
            admitted.operation_contract_observations(),
            meter,
        ) {
            Ok(evaluation) => evaluation,
            Err(fault) => return Some(ClauseDisposition::EvaluateFault(fault)),
        };
        if matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(filament_exact::Outcome::Completed(Value::Boolean(false)))
        ) {
            return Some(ClauseDisposition::OperationContractViolation(
                OperationContractViolation {
                    operation: clause.operation().clone(),
                    operation_name: clause.operation_name().to_owned(),
                    kind: clause.kind(),
                    position: clause.position(),
                    artifact: clause.artifact().map(str::to_owned),
                    span: clause.span(),
                    origin: clause.origin().clone(),
                    member: clause.member().clone(),
                },
            ));
        }
        match convert_outcome(evaluation, graph, run.sources) {
            Ok(CallOutcome::Completed(CallValue::Boolean(true))) => {}
            Ok(outcome) => return Some(ClauseDisposition::Evaluate(outcome)),
            Err(refusal) => {
                return Some(match *refusal {
                    RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                });
            }
        }
    }
    None
}

/// FR-867's function-claim policy, selected against the actual checked
/// package and the sources retained by that compilation, before admission.
fn select_function_claim<'checked>(
    run: &CompiledRun<'checked>,
    name: &str,
) -> Result<super::call::Selected<'checked>, Box<ClauseDisposition>> {
    let package = run.package;
    let sources = run.sources;
    let selected = select(package, name).map_err(|refusal| {
        Box::new(match *refusal {
            RunRefusal::MissingDeclaration { function } => {
                ClauseDisposition::MissingName { name: function }
            }
            RunRefusal::UnsupportedResult { function } => {
                let callable = package.graph().callable(&function);
                let declared = callable
                    .as_ref()
                    .and_then(|_| function_result_type_locus(sources, &function));
                ClauseDisposition::NotAPredicate {
                    actual: declared.as_ref().map_or_else(
                        || {
                            callable.as_ref().map_or_else(
                                || "unknown".to_owned(),
                                |callable| checker_type_spelling(callable.result),
                            )
                        },
                        |(_, _, spelling)| spelling.clone(),
                    ),
                    result_type_locus: declared.map(|(file, span, _)| (file, span)),
                    name: function,
                }
            }
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        })
    })?;
    if let Some(callable) = package.graph().callable(name) {
        if !matches!(callable.result, ValueType::Boolean) {
            let declared = function_result_type_locus(sources, name);
            return Err(Box::new(ClauseDisposition::NotAPredicate {
                name: name.to_owned(),
                actual: declared.as_ref().map_or_else(
                    || checker_type_spelling(callable.result),
                    |(_, _, spelling)| spelling.clone(),
                ),
                result_type_locus: declared.map(|(file, span, _)| (file, span)),
            }));
        }
    }
    Ok(selected)
}

#[allow(clippy::too_many_arguments)]
fn run_canonical_function(
    run: &CompiledRun<'_>,
    models: &super::AdmittedModels,
    name: &str,
    arguments: &[super::WireArgument],
    snapshot: &super::SuppliedObservation,
    supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    cancel: &Cancel,
) -> ClauseRunReport {
    use fsl_eval::value::CheckedPackageEvaluation;

    let selected = match select_function_claim(run, name) {
        Ok(selected) => selected,
        Err(disposition) => return run.report(*disposition),
    };
    let (environment, admission_usage) = match admit_current_snapshot(
        run.package.graph().model_inputs(),
        run.package.graph().scope().types(),
        run.packages,
        run.model_limits,
        run.provisions.snapshots,
        &snapshot.reference,
        run.observation_limits,
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return run.report(ClauseDisposition::SnapshotAdmission {
                failure,
                document: snapshot.reference.clone(),
                path: snapshot.path.clone(),
            });
        }
    };
    let mut call = super::Call::new(name.to_owned(), Vec::new(), run.accounting, supplied);
    call.canonical_values = true;
    call.wire_arguments = arguments.to_vec();
    call.snapshot = Some(super::CallSnapshot {
        observation: snapshot.clone(),
        limits: run.observation_limits,
        admission_limits: fsl_semantics::model::population::PopulationAdmissionLimits::default(),
        relationship_selection: None,
        relationship_extents: None,
        relationship_navigation: None,
    });
    let mut meter = Meter::new(run.accounting).with_cancel(cancel.clone());
    let outcome = super::call::with_admitted_call(
        run.package,
        models,
        super::call::CallSources {
            package_name: run.package_name,
            packages: run.packages,
            model_limits: run.model_limits,
        },
        &call,
        &selected,
        &environment,
        cancel,
        |_, bound, objects, supplied_run| {
            let evaluation = run
                .package
                .call_supplied(
                    &selected.name,
                    bound,
                    objects,
                    &mut meter,
                    &mut supplied_run
                        .lock()
                        .expect("conversion and execution do not unwind"),
                )
                .map_err(convert_call_failure)?;
            convert_outcome(evaluation, run.package.graph(), run.sources)
        },
    );
    let disposition = match outcome {
        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
        Err(refusal) => match *refusal {
            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        },
    };
    let mut report = run.report(disposition);
    report.usage = ClauseRunUsage::from_meter(&meter, admission_usage);
    report
}

#[implements("FR-109-AC-4")]
fn run_function(
    run: &CompiledRun<'_>,
    models: &[fsl_semantics::model::intake::SelectedModel],
    name: &str,
    arguments: &[ClauseArgument],
    snapshot: &DocumentRef,
    snapshot_path: Option<&str>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    use fsl_eval::value::CheckedPackageEvaluation;
    let packages = run.packages;
    let model_limits = run.model_limits;
    let snapshots = run.provisions.snapshots;
    let observation_limits = run.observation_limits;
    let accounting = run.accounting;
    let package = run.package;
    let package_name = run.package_name;
    let sources = run.sources;
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        disposition,
        usage: ClauseRunUsage::default(),
        consequent_source_events: ConsequentSourceEvents::Unavailable,
        finite_window: None,
        counterexample: None,
        decisive: None,
        ledger: None,
        authenticated_temporal_selection: None,
        refused_at: None,
    };

    let selected = match select_function_claim(run, name) {
        Ok(selected) => selected,
        Err(disposition) => return Ok(report(*disposition)),
    };

    let (environment, admission_usage) = match admit_current_snapshot(
        package.graph().model_inputs(),
        package.graph().scope().types(),
        packages,
        model_limits,
        snapshots,
        snapshot,
        observation_limits,
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return Ok(report(ClauseDisposition::SnapshotAdmission {
                failure,
                document: snapshot.clone(),
                path: snapshot_path.map(str::to_owned),
            }));
        }
    };

    // Bind each argument to its parameter (FR-100's own name-binding
    // refusals), then convert to a value: a canonical integer as FR-100
    // does, or an object reference resolved in `environment`.
    let mut slots: Vec<Option<&ClauseArgumentValue>> = vec![None; selected.parameters.len()];
    for argument in arguments {
        let Some(position) = selected
            .parameters
            .iter()
            .position(|(parameter, _)| *parameter == argument.parameter)
        else {
            return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                RunRefusal::UnknownParameter {
                    parameter: argument.parameter.clone(),
                },
            ))));
        };
        if slots[position].replace(&argument.value).is_some() {
            return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                RunRefusal::DuplicateArgument {
                    parameter: argument.parameter.clone(),
                },
            ))));
        }
    }
    for (position, (parameter, _)) in selected.parameters.iter().enumerate() {
        if slots[position].is_none() {
            return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                RunRefusal::UnboundParameter {
                    parameter: parameter.clone(),
                },
            ))));
        }
    }
    let mut environment = environment;
    let mut bound = Vec::with_capacity(selected.parameters.len());
    for (position, (parameter, value_type)) in selected.parameters.iter().enumerate() {
        let Some(value) = slots[position] else {
            return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                RunRefusal::UnboundParameter {
                    parameter: parameter.clone(),
                },
            ))));
        };
        if let (ValueType::Population(maximum), ClauseArgumentValue::Form(form)) =
            (value_type, value)
        {
            if let Some(population) = form.get("population").and_then(serde_json::Value::as_str) {
                environment = match super::call::bind_snapshot_population(
                    environment,
                    models,
                    population,
                    *maximum,
                    position,
                ) {
                    Ok(environment) => environment,
                    Err(refusal) => {
                        return Ok(report(ClauseDisposition::ArgumentRefusal(refusal)));
                    }
                };
            }
        }
        let converted = match (value, value_type) {
            (ClauseArgumentValue::Integer(0), ValueType::Boolean) => Value::Boolean(false),
            (ClauseArgumentValue::Integer(1), ValueType::Boolean) => Value::Boolean(true),
            (ClauseArgumentValue::Integer(value), ValueType::Integer | ValueType::Int(_)) => {
                Value::Integer(filament_exact::Integer::from(*value))
            }
            (
                ClauseArgumentValue::Reference { population, key },
                ValueType::Reference(type_identity),
            ) => {
                let universe = match population_universe_for(
                    package.graph().model_inputs(),
                    packages,
                    model_limits,
                    type_identity.clone(),
                ) {
                    Ok(universe) => universe,
                    Err(failure) => {
                        return Ok(report(ClauseDisposition::Admit(failure)));
                    }
                };
                let Some(reference) = environment.objects().find(universe, key) else {
                    let mut fields = BTreeMap::new();
                    fields.insert("population", population.clone());
                    fields.insert("object", key.clone());
                    return Ok(report(ClauseDisposition::Admit(AdmissionFailure::Refused(
                        Box::new(AdmissionRecord {
                            catalog: filament_semantic_value::catalog::CatalogCode::new(
                                fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str(),
                                "wrong-role-mapping",
                            ),
                            fields,
                            path: Vec::new(),
                            kernel: None,
                        }),
                    ))));
                };
                Value::Reference(reference.clone())
            }
            (ClauseArgumentValue::Form(form), value_type) => {
                let universe_of = |declared: &filament_exact::EffectiveId| {
                    population_universe_for(
                        package.graph().model_inputs(),
                        packages,
                        model_limits,
                        declared.clone(),
                    )
                    .ok()
                };
                let world = super::run_value::World {
                    objects: &environment,
                    universe_of: &universe_of,
                    restore_reference: None,
                };
                let forms = super::run_value::Forms::new(
                    package.graph().scope().types(),
                    package.graph().scope().enums(),
                )
                .in_world(package_name, Some(&world));
                match forms.read(form, value_type) {
                    Ok(value) => value,
                    Err(super::run_value::ReadStop::Defect(defect)) => {
                        return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                            RunRefusal::Argument { position, defect },
                        ))));
                    }
                    Err(_) => {
                        return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                            RunRefusal::UnsupportedParameter { position },
                        ))));
                    }
                }
            }
            _ => {
                return Ok(report(ClauseDisposition::ArgumentRefusal(Box::new(
                    RunRefusal::WrongValueKind { position },
                ))));
            }
        };
        bound.push(converted);
    }

    if let Err(refusal) = super::call::admit_unit_bounds(
        &fsl_semantics::model::state::CompositeBounds::of(models.iter().map(|model| &model.view)),
        package.graph().scope().types(),
        selected.parameters,
        &bound,
        None,
    ) {
        return Ok(report(ClauseDisposition::ArgumentRefusal(refusal)));
    }

    let mut meter = Meter::new(accounting);
    let disposition = match package.call(&selected.name, bound, &environment, &mut meter) {
        Ok(evaluation) => match convert_outcome(evaluation, package.graph(), sources) {
            Ok(outcome) => ClauseDisposition::Evaluate(outcome),
            Err(refusal) => match *refusal {
                RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
            },
        },
        Err(failure) => match *convert_call_failure(failure) {
            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        },
    };
    let mut result = report(disposition);
    result.usage = ClauseRunUsage::from_meter(&meter, admission_usage);
    Ok(result)
}

/// Locate the declared result type token for FR-867's select refusal. The
/// checked graph retains the type but not its authored span, so recover the
/// exact `TypeReference` span from the already admitted source CST.
fn function_result_type_locus(
    sources: &[Source],
    function: &str,
) -> Option<(String, fsl_foundation::LocatedSpan, String)> {
    let qsl3309_parser_context = fsl_cst::ParserContext::new();
    use fsl_cst::{CstElement, Production, TokenKind};

    for source in sources {
        let parsed = fsl_cst::parse(
            &qsl3309_parser_context,
            source.identity().clone(),
            source.path().to_owned(),
            source.text().as_bytes(),
            fsl_cst::Limits::default(),
        )
        .ok()?;
        let cst = parsed.cst();
        for node in cst.nodes() {
            if node.production() != Production::FunctionDeclaration {
                continue;
            }
            let mut tokens = cst.tokens().iter().filter(|token| {
                token.span().start >= node.span().start && token.span().end <= node.span().end
            });
            let is_selected = tokens
                .find(|token| token.spelling() == b"function")
                .and_then(|_| {
                    tokens
                        .find(|token| token.kind() == TokenKind::Identifier)
                        .map(|token| token.spelling() == function.as_bytes())
                })
                .unwrap_or(false);
            if !is_selected {
                continue;
            }
            let result_type = node.children().iter().find_map(|element| match element {
                CstElement::Node(index)
                    if cst.nodes()[*index].production() == Production::TypeReference =>
                {
                    Some(cst.nodes()[*index].span())
                }
                _ => None,
            })?;
            let spelling = source.slice(result_type)?.trim().to_owned();
            return source
                .locate(result_type)
                .map(|span| (source.path().to_owned(), span, spelling));
        }
    }
    None
}

fn checker_type_spelling(value_type: &ValueType) -> String {
    match value_type {
        ValueType::Boolean => "Boolean".to_owned(),
        ValueType::Integer => "Integer".to_owned(),
        ValueType::Int(interval) => {
            format!("Int[{}, {}]", interval.lower(), interval.upper())
        }
        _ => "unknown".to_owned(),
    }
}

#[cfg(test)]
pub(crate) mod tests;
