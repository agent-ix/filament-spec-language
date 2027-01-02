// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-109: `fsl_replay::spine::run_clause`, the spine's clause-run
//! entry beside [`fsl_replay_spine::spine::call::run`]'s function-run entry (ADR-011 §5).
//!
//! Compiles a `1-draft` unit through the spine ([`fsl_replay_spine::spine::compile`]),
//! resolves one state clause or one Boolean function run as a claim by
//! name, admits the supplied observations (FR-106,
//! `fsl_semantics::model::observation`), evaluates through S6a (FR-107's
//! `evaluate_clause`, or `CheckedPackage::call` for a `Function`
//! selection) and returns one [`ClauseRunReport`]: a typed disposition.
//! Reuses FR-100's outcome mapping ([`fsl_replay_spine::spine::call::convert_outcome`]) by
//! reference, rather than restating it.

use filament_checked::node::{CheckedLiteral, Connective, NodeKind};
use fsl_replay_spine::spine::call_requirements::CallRequirementsExt as _;
use fsl_replay_spine::spine::clause_request::ClauseRunSourceExt as _;
use std::collections::BTreeMap;
use std::num::NonZeroUsize;
use std::sync::Arc;

use filament_checked::model::state_clause::CheckedStateClause;
use filament_exact::{Cancel, Value, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_foundation::source::Source;
use fsl_foundation::source_map::NativeLanguage;
use fsl_foundation::SourceIdentity;
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::observation::{
    admit_current_snapshot, admit_frame_invocation, admit_observations, population_universe_for,
    AdmissionFailure, AdmissionRecord, AdmittedInvocation, AdmittedObservations, ClauseFacts,
    ClauseSelection, ClauseSelectionInput, ContextSide, DocumentRef, FrameFacts, FrameWitness,
    ObservationLimits, OperationFacts, Provisions,
};
use ix_trace_rs::implements;

mod checked_admission;
mod clause_state;
mod correction;
mod disposition_walk;
pub(crate) mod frame_replay;
mod late_data;
pub(crate) mod model_trace;
mod package_authentication;
mod package_frame;
mod package_state;
mod state_clause_derivation;
pub(crate) mod state_clause_replay;
mod temporal;
mod trace_refusal;
mod trace_subject;
pub use clause_state::{
    assertion_json, assertion_of, pending_report, AdmittedPosition, AdmittedValue, Advance,
    CarriedClauseLimits, ClauseMark, ClauseOpen, ClauseProgress, ClauseProgressMark, ClauseRefusal,
    ClauseState,
    ClauseTraceKind, CLAUSE_STATE_FORMAT,
};
pub(crate) use correction::run_correction;
pub use correction::{settle_correction, settle_run_correction, CorrectionRecord};
pub use frame_replay::FrameReplayResult;
pub use model_trace::{run_package_behaviours, PackageBehaviours};
pub use package_authentication::{
    authenticate_emission, AuthenticationFailure, PackageAuthentication, PackagesStage,
};
pub use package_frame::{run_package_frame, PackageFrameFailure, PackageFrameRun};
pub use package_state::{
    package_function_claim_refusal, package_function_claim_report,
    package_function_claim_snapshot_refusal, run_package_state_clause, PackageStateClauseRequest,
};
pub(crate) use state_clause_derivation::derive_state_clause_witness as derive_state_clause_witness_from_request;
pub use state_clause_derivation::DerivationRefusal;
pub use state_clause_replay::StateClauseReplayResult;
pub use temporal::TemporalBounds;
use temporal::TemporalRun;
pub use temporal::{
    admit_progress, authenticate_package_trace, clause_trace_binding, disposition_report,
    name_clause_atom, render_clause_atom, run_package_sampled, run_package_snapshots,
    run_package_temporal, run_package_valuation, sample_fingerprint_with, AdmittedLate, FiniteWindowPremises,
    FiniteWindowReport, FiniteWindowReportView, FiniteWindowSupport, LateEntry,
    PackageSampledRequest, PackageSelectionNotRead, PackageSnapshotRequest, PackageTemporalRequest,
    RenderedClauseAtom, SharedFiniteWindowReport, TemporalAuthentication,
};
pub use trace_refusal::profile_reads;
pub use trace_refusal::TraceRefusal;
pub use trace_subject::{
    run_package_trace_subject, run_trace_subject_clause, PackageTraceSubjectRequest,
    TraceSubjectClauseRequest,
};

use fsl_eval::context::EvalContext;
use fsl_eval::temporal::ProgressLedger;
pub use fsl_foundation::consequent::{
    ConsequentContext, ConsequentContextKind, ConsequentContextRef, ConsequentObservationLimits,
    ConsequentState,
};
use fsl_foundation::progress::ProgressContradiction;
use fsl_replay_base::proof_result::SettlementBasis;
use fsl_replay_base::result::SeparatingWitnessRecord;
use fsl_replay_engine::model_check::derivation::derive_separating_witness;
use fsl_replay_spine::spine::call::{
    convert_call_failure, convert_outcome, run_compiled as run_call_compiled, select,
};
use fsl_replay_spine::spine::clause_request::Unit;
use fsl_replay_spine::spine::lifecycle as front_end;
use fsl_replay_spine::spine::run_vocabulary::OperationContractViolation;
use fsl_replay_spine::spine::temporal_verdict::FiniteWindowAssessment;
pub(crate) use fsl_replay_spine::spine::{CallOutcome, CallValue, RunRefusal};
use fsl_replay_spine::spine::{
    ClauseArgument, ClauseArgumentValue, ClauseRunRequest, ClauseRunSelection, ClauseRunSource,
    NativeConstructionFailure, ProgressRefusal, TemporalIndeterminateReason, TemporalTraceRefusal,
    TemporalUndefinedCause, TemporalVerdict, TraceInput,
};
use fsl_replay_spine::spine::{
    ClauseRunStage, CompileRefusal, DependencyInput, OperationName, RequestClocks, SpineLimits,
};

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

/// One independently evaluated result from a shared clause compilation.
pub struct ClauseRunBatchItem {
    /// The selection's native report.
    pub report: ClauseRunReport,
    /// The original selection needed by the output and correction owners.
    pub selection: ClauseRunSelection,
}

/// Result of a shared clause compilation while preserving each selection.
pub enum ClauseRunBatchSelectionOutcome {
    /// The one shared compile succeeded and every request was evaluated.
    Reports(Vec<ClauseRunBatchItem>),
    /// The shared compile refused before any selection ran.
    CompileRefusal {
        /// The one shared compile refusal.
        report: Box<ClauseRunReport>,
        /// The selections which did not run.
        selections: Vec<ClauseRunSelection>,
    },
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

/// What a valuation run of a temporal clause reads (FR-757, FR-931): the
/// checked clause a TL lowering is built from and, when a trace was
/// supplied, the native valuation a cross-evaluation compares against.
#[derive(Debug)]
pub struct TemporalValuation {
    /// The checked clause.
    pub clause: filament_checked::model::temporal::CheckedTemporalClause,
    /// Actual producer keys of the formula's `holds` nodes, retained from
    /// lowering so source and package atom numbering agree under sharing.
    pub atom_identities:
        BTreeMap<filament_checked::model::temporal::FormulaNodeId, filament_exact::NodeKey>,
    /// The checked Boolean condition of each `holds` atom, keyed by the
    /// formula node whose valuation the clause report carries. These views
    /// let command adapters render a package-independent canonical label.
    pub checked_conditions: Vec<(
        filament_checked::model::temporal::FormulaNodeId,
        filament_checked::CheckedBody,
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
    /// The unit's node facts, read for the aggregate type-argument spelling
    /// the canonical labels print.
    pub(crate) source_facts: fsl_semantics::source::SourceFactsCell,
    /// The valuation over the supplied trace; `None` when the trace is an
    /// empty finite trace, which asks for the clause alone, or a lasso beside a
    /// profile that does not read one.
    pub positions: Option<fsl_replay_spine::spine_eval_api::SpineEvalObservedValuation>,
    /// FR-931 `cross_evaluate.initial`: the valuation of every (instance,
    /// behaviour) closed trace of the model subject a snapshot builds;
    /// `None` for a supplied trace.
    pub behaviours: Option<fsl_replay_certificate_check::model_check::replay::BehaviourValuations>,
}

impl TemporalValuation {
    /// Retain the checked conditions for one temporal clause alongside its
    /// valuation. The formula arena's node order is the source/package
    /// formula order, so the resulting keys are stable across both routes.
    pub(crate) fn from_node(
        node: &filament_checked::model::temporal::CheckedTemporalClauseNode,
        graph: &SourceCheckedGraph,
        positions: Option<fsl_replay_spine::spine_eval_api::SpineEvalObservedValuation>,
        behaviours: Option<fsl_replay_certificate_check::model_check::replay::BehaviourValuations>,
        ctx: &EvalContext<'_>,
    ) -> Result<Self, filament_exact::Stop> {
        let (bounds, storage) = (ctx.bounds(), ctx.builder());
        let clause = node.clause();
        let mut checked_conditions = Vec::new();
        let mut atom_identities = BTreeMap::new();
        for index in 0..clause.formula().nodes().len() {
            let Some(atom) = clause.formula().node_id(index) else {
                continue;
            };
            if !matches!(
                clause.formula().nodes().get(index),
                Some(filament_checked::model::temporal::FormulaNode::Holds)
            ) {
                continue;
            }
            if let Some((body, _)) = node.conditions().get(&atom.index()) {
                checked_conditions.push((atom, body.checked_copy(bounds, storage)?));
            }
            if let Some(key) = node.formula_nodes().get(atom.index()) {
                atom_identities.insert(atom, key.clone());
            }
        }
        let mut roots = checked_conditions
            .iter()
            .map(|(_, body)| body.root())
            .collect::<Vec<_>>();
        for index in node.aggregates().keys() {
            if let Some(parts) = node
                .aggregates()
                .get(index)
                .map(|aggregate| aggregate.read())
            {
                roots.extend(
                    [parts.value, parts.filter, parts.predicate]
                        .into_iter()
                        .flatten()
                        .map(|(root, _)| root),
                );
                roots.push(parts.threshold.0);
            }
        }
        let canonical_declarations = canonical_condition_declarations(graph, &roots, ctx)?;
        let canonical_functions = canonical_condition_functions(graph, &roots, ctx)?;
        let canonical_record_fields = canonical_condition_record_fields(graph, &roots, ctx)?;
        let canonical_union_members = canonical_condition_union_members(graph, &roots, ctx)?;
        Ok(Self {
            clause: clause.checked_copy(bounds, storage)?,
            atom_identities,
            checked_conditions,
            canonical_declarations,
            canonical_functions,
            canonical_record_fields,
            canonical_union_members,
            source_facts: graph.source_facts().clone(),
            positions,
            behaviours,
        })
    }
}

fn canonical_condition_record_fields(
    graph: &SourceCheckedGraph,
    conditions: &[filament_checked::CheckedNode<'_>],
    ctx: &EvalContext<'_>,
) -> Result<BTreeMap<filament_exact::NodeKey, Vec<String>>, filament_exact::Stop> {
    let mut records = BTreeMap::new();
    for root in conditions {
        ctx.bounds().poll()?;
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            ctx.bounds().poll()?;
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::Record { declaration, .. } = node.kind() {
                if let Some(composite) =
                    graph
                        .scope()
                        .types()
                        .composite(declaration, ctx.bounds(), ctx.builder())?
                {
                    if let filament_semantic_value::declaration::CompositeShape::Record(fields) =
                        composite.shape()
                    {
                        let mut names = Vec::with_capacity(fields.len());
                        for field in fields {
                            ctx.bounds().poll()?;
                            names.push(field.name().to_owned());
                        }
                        records.insert(declaration.clone(), names);
                    }
                }
            }
            let mut children = Vec::new();
            node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                |_| (),
                ctx.bounds(),
                ctx.builder(),
            )?;
            for child in children {
                ctx.bounds().poll()?;
                pending.push(node.at(child));
            }
        }
    }
    Ok(records)
}

fn canonical_condition_union_members(
    graph: &SourceCheckedGraph,
    conditions: &[filament_checked::CheckedNode<'_>],
    ctx: &EvalContext<'_>,
) -> Result<BTreeMap<filament_exact::NodeKey, Vec<String>>, filament_exact::Stop> {
    let mut unions = BTreeMap::new();
    for root in conditions {
        ctx.bounds().poll()?;
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            ctx.bounds().poll()?;
            if !visited.insert(node.id()) {
                continue;
            }
            if let NodeKind::Case { declaration, .. } | NodeKind::UnionValue { declaration, .. } =
                node.kind()
            {
                if let Some(composite) =
                    graph
                        .scope()
                        .types()
                        .composite(declaration, ctx.bounds(), ctx.builder())?
                {
                    if let filament_semantic_value::declaration::CompositeShape::Union(members) =
                        composite.shape()
                    {
                        let mut names = Vec::with_capacity(members.len());
                        for member in members {
                            ctx.bounds().poll()?;
                            names.push(member.identifier().to_owned());
                        }
                        unions.insert(declaration.clone(), names);
                    }
                }
            }
            let mut children = Vec::new();
            node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                |_| (),
                ctx.bounds(),
                ctx.builder(),
            )?;
            for child in children {
                ctx.bounds().poll()?;
                pending.push(node.at(child));
            }
        }
    }
    Ok(unions)
}

fn canonical_condition_functions(
    graph: &SourceCheckedGraph,
    conditions: &[filament_checked::CheckedNode<'_>],
    ctx: &EvalContext<'_>,
) -> Result<BTreeMap<usize, String>, filament_exact::Stop> {
    let mut functions = BTreeMap::new();
    for root in conditions {
        ctx.bounds().poll()?;
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            ctx.bounds().poll()?;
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
            node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                |_| (),
                ctx.bounds(),
                ctx.builder(),
            )?;
            for child in children {
                ctx.bounds().poll()?;
                pending.push(node.at(child));
            }
        }
    }
    Ok(functions)
}

fn canonical_condition_declarations(
    graph: &SourceCheckedGraph,
    conditions: &[filament_checked::CheckedNode<'_>],
    ctx: &EvalContext<'_>,
) -> Result<BTreeMap<filament_exact::NodeKey, String>, filament_exact::Stop> {
    let mut declarations = BTreeMap::new();
    for (key, declaration) in graph.semantic_graph().source_enum_declarations() {
        ctx.bounds().poll()?;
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
        ctx.bounds().poll()?;
        let mut pending = vec![*root];
        let mut visited = std::collections::HashSet::new();
        while let Some(node) = pending.pop() {
            ctx.bounds().poll()?;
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
                } else if let Some(resolved) =
                    graph.checked().resolve_declaration(&declaration.clone())
                {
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
                if let Some(declaration) = graph.checked().resolve_declaration(&key.clone()) {
                    declarations.insert(
                        key,
                        format!("ix://{}/{}", declaration.package, declaration.node),
                    );
                }
            }
            let mut children = Vec::new();
            node.kind().map_ref(
                |child| {
                    children.push(*child);
                },
                |_| (),
                ctx.bounds(),
                ctx.builder(),
            )?;
            for child in children {
                ctx.bounds().poll()?;
                pending.push(node.at(child));
            }
        }
    }
    Ok(declarations)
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

/// The carried stop of a [`ClauseDisposition`], recorded through the route
/// context that ran it. A trait outside the facade, so no `fsl_replay` public
/// item names the evaluator context (FR-100-AC-8).
pub trait CarriedStop {
    /// Consume a carried stop and record it through the route context.
    /// Other dispositions are released normally and return `None`.
    fn into_stop(
        self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Box<fsl_foundation::stop_record::StopRecord>, Box<RunRefusal>>>;

    /// Move a carried stop out as its portable record: a cancellation, or a
    /// value, storage or deadline stop, the run carried as its refusal.
    /// `None` for any other disposition, which is left in place.
    fn take_stop(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Box<fsl_foundation::stop_record::StopRecord>, Box<RunRefusal>>>;
}

impl CarriedStop for ClauseDisposition {
    #[implements("FR-356-AC-14")]
    fn into_stop(
        mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Box<fsl_foundation::stop_record::StopRecord>, Box<RunRefusal>>> {
        self.take_stop(ctx)
    }

    fn take_stop(
        &mut self,
        ctx: &EvalContext<'_>,
    ) -> Option<Result<Box<fsl_foundation::stop_record::StopRecord>, Box<RunRefusal>>> {
        let Self::ArgumentRefusal(refusal) = self else {
            return None;
        };
        if !matches!(
            refusal.as_ref(),
            RunRefusal::Cancelled(_) | RunRefusal::Stopped(_)
        ) {
            return None;
        }
        let taken = core::mem::replace(
            refusal.as_mut(),
            RunRefusal::Fault(InternalFault::new("clause", "taken-disposition")),
        );
        Some(match taken {
            RunRefusal::Stopped(record) => Ok(record),
            RunRefusal::Cancelled(cause) => ctx
                .portable_stop(filament_exact::Stop::Cancelled { cause }, None)
                .map_err(|not_a_stop| Box::new(RunRefusal::KernelStop(not_a_stop.0))),
            refusal => Err(Box::new(refusal)),
        })
    }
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
                core::mem::replace(outcome, NativeConstructionFailure::Other(String::new())),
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
    pub fn take_fault(&mut self) -> Option<InternalFault> {
        match self {
            Self::EvaluateFault(fault) => Some(core::mem::replace(
                fault,
                InternalFault::new("clause", "taken-disposition"),
            )),
            _ => None,
        }
    }

    /// Move the original run refusal out of an argument-refusal disposition.
    /// Stops remain in their typed `RunRefusal` form for the caller to carry.
    #[implements("FR-356-AC-14")]
    pub fn take_argument_refusal(&mut self) -> Option<Box<RunRefusal>> {
        let Self::ArgumentRefusal(refusal) = self else {
            return None;
        };
        Some(core::mem::replace(
            refusal,
            Box::new(RunRefusal::Fault(InternalFault::new(
                "clause",
                "taken-disposition",
            ))),
        ))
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
                    population: fsl_semantics::model::key::PopulationKey::decode(String::new()),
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
                        retained: fsl_foundation::progress::ProgressValue::Watermark(0),
                        asserted: fsl_foundation::progress::ProgressValue::Watermark(0),
                    },
                    record: AdmissionRecord {
                        catalog: refusal.record.catalog,
                        fields: BTreeMap::new().into(),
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
            Self::Admit(AdmissionFailure::Refused(record)) => admission_category(record),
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
            } => admission_category(record),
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
            // A stopped admission carries the route's stop, as a stopped run
            // refusal does: a cancellation or a reached bound.
            Self::Admit(AdmissionFailure::Stopped(stop))
            | Self::SnapshotAdmission {
                failure: AdmissionFailure::Stopped(stop),
                ..
            } => fsl_replay_base::shared_wire::diagnostic::kernel_stop_catalog(stop)
                .0
                .category(),
            Self::Admit(AdmissionFailure::Recorded(record))
            | Self::SnapshotAdmission {
                failure: AdmissionFailure::Recorded(record),
                ..
            } => fsl_replay_base::shared_wire::diagnostic::stop_record_catalog(record)
                .0
                .category(),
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

pub use fsl_replay_engine::clause_usage::ClauseRunUsage;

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
    pub state_clause_counterexample: Option<fsl_replay_base::result::StateClauseCounterexample>,
    /// The admitted before/after field slots for an unauthorized frame write,
    /// retained for the FR-286 outcome item's frame witness.
    pub frame_field_values: Option<(String, String)>,
    /// The members of the selected object a refuted state clause reads, with
    /// the typed value each has in the observed snapshot, in body order.
    pub member_reads: Vec<(String, serde_json::Value)>,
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
    pub counterexample:
        Option<fsl_replay_base::model_check::counterexample::ClauseRunCounterexample>,
    /// FR-330 Outputs, FR-283: the decisive information of a temporal
    /// violation (`Completed(false)`) whose deciding `holds` atom FR-107's
    /// evaluator decides, beside `counterexample` and never inside it;
    /// `None` for every other report. FR-267 does not write it.
    pub decisive: Option<fsl_replay_base::result::TemporalDecisive>,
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

pub(crate) use fsl_replay_engine::run_binding::temporal_claim;
pub use fsl_replay_engine::run_binding::RunBinding;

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
    pub fn axes(&self) -> fsl_replay_base::proof_result::axes::OutcomeAxes {
        use fsl_replay_base::proof_result::axes::{ActivationAxis, ExecutionAxis, TruthAxis};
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
        fsl_replay_base::proof_result::axes::OutcomeAxes {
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
    graph: &SourceCheckedGraph,
    clause: &CheckedStateClause,
    sources: ObservationSources<'_>,
    selection: &ClauseSelection,
    ctx: &EvalContext<'_>,
) -> Result<AdmittedObservations, AdmissionFailure> {
    let ObservationSources {
        packages,
        model_limits,
        provisions,
        observation_limits,
    } = sources;
    let (bounds, storage) = (ctx.bounds(), ctx.builder());
    let operation = match clause.operation() {
        Some(operation) => Some(OperationFacts {
            declaring: operation.declaring().clone(),
            declaration: operation.declaration().checked_copy(bounds, storage)?,
        }),
        None => None,
    };
    let clause_facts = ClauseFacts {
        identity: clause.identity().clone(),
        kind: clause.kind(),
        context: clause.context().clone(),
        operation,
        operations: graph.scope().operations().checked_copy(bounds, storage)?,
        named_populations: fsl_semantics::source::state_clause_named_reads(clause),
        read_members: source_read_members(clause),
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
        ctx.bounds(),
        ctx.builder(),
    )
}

/// The packages, documents and limits a clause's observations are admitted from.
pub(crate) struct ObservationSources<'a> {
    pub(crate) packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    pub(crate) model_limits: ModelNormalizationLimits,
    pub(crate) provisions: &'a Provisions<'a>,
    pub(crate) observation_limits: ObservationLimits,
}

/// What one [`run_clause`] asks for.
pub struct ClauseRun<'a> {
    /// The unit, its inputs and the selected clause.
    pub request: ClauseRunRequest,
    /// Explicit clock configurations for checked temporal declarations in the
    /// selected source and its resolved libraries, keyed by each
    /// declaration's exact locus. A non-empty table replaces the
    /// configurations `request.clocks` names.
    pub temporal_selections: &'a [fsl_package_base::TemporalClockSelection],
    /// Bounds native consequent observation inside actual binder and
    /// called-function body occurrences; `None` observes none.
    pub consequent_limits: Option<ConsequentObservationLimits>,
    /// Receives the checked emission's source map for text output. The map
    /// shares the emission's admitted entries, so requesting source
    /// correspondence does not deep-clone the package map. A run that returns
    /// a refusal leaves it untouched.
    pub source_map: Option<
        &'a mut Option<std::sync::Arc<fsl_foundation::source::provenance::PackageSourceMap>>,
    >,
}

impl From<ClauseRunRequest> for ClauseRun<'_> {
    fn from(request: ClauseRunRequest) -> Self {
        Self {
            request,
            temporal_selections: &[],
            consequent_limits: None,
            source_map: None,
        }
    }
}

/// FR-109: `fsl_replay::spine::run_clause`. The unit's clock-bearing
/// declarations take their configurations from `request.clocks` by clock
/// name (FR-640).
#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
pub fn run_clause<'a>(run: impl Into<ClauseRun<'a>>) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_under(run.into(), None, None, None, None, false).map(|(report, _)| report)
}

/// Execute a clause with the cancellation handle supplied at route intake.
/// The same handle reaches compilation and clause evaluation.
#[implements("FR-276-AC-7")]
pub fn run_clause_with_cancel<'a>(
    run: impl Into<ClauseRun<'a>>,
    cancel: &Cancel,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_retaining_selection(run, cancel).map(|(report, _)| report)
}

/// Execute a clause and return the original selection for result writing.
#[implements("FR-276-AC-7", "FR-267-AC-17")]
pub fn run_clause_retaining_selection<'a>(
    run: impl Into<ClauseRun<'a>>,
    cancel: &Cancel,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    run_clause_under(run.into(), Some(cancel), None, None, None, false)
}

/// Execute a clause and return its original selection for result writing.
pub fn run_clause_with_cancel_and_selection<'a>(
    run: impl Into<ClauseRun<'a>>,
    cancel: &Cancel,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    run_clause_under(run.into(), Some(cancel), None, None, None, true)
}

/// A phase of source clause execution owned by the ordinary clause route.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ClauseRunPhase {
    /// Compilation and checked-clause package admission.
    Preparation,
    /// Evaluation and report construction for a supplied snapshot lasso.
    LassoEvaluation,
}

type ClausePhaseObserver<'a> = &'a dyn Fn(ClauseRunPhase, std::time::Duration);

struct ClausePhaseInterval<'a> {
    phase: ClauseRunPhase,
    start: std::time::Instant,
    observe: ClausePhaseObserver<'a>,
}

impl ClauseRunPhase {
    fn begin(self, observer: Option<ClausePhaseObserver<'_>>) -> Option<ClausePhaseInterval<'_>> {
        observer.map(|observe| ClausePhaseInterval {
            phase: self,
            start: std::time::Instant::now(),
            observe,
        })
    }
}

impl Drop for ClausePhaseInterval<'_> {
    fn drop(&mut self) {
        (self.observe)(self.phase, self.start.elapsed());
    }
}

/// Execute the same clause route and observe the intervals its owners expose.
///
/// The observer must leave execution controls unchanged.
///
/// # Errors
/// Returns the original native clause refusal.
pub fn run_clause_observing_phases(
    run: ClauseRun<'_>,
    cancel: &Cancel,
    observe: &dyn Fn(ClauseRunPhase, std::time::Duration),
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    run_clause_under(run, Some(cancel), None, None, Some(observe), true)
}

/// Run an ordinary clause and optionally retain a scratch projection of an
/// independent original timestamped scan. The report and selection retain
/// their native settlement and writing authority.
///
/// # Errors
/// Returns the original native clause refusal.
#[implements("FR-1076-AC-1", "FR-1076-AC-2")]
pub fn run_clause_with_finite_window_probe(
    run: ClauseRun<'_>,
    cancel: &Cancel,
    capture: &std::cell::Cell<Option<fsl_eval::temporal::FiniteWindowProbe>>,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    let selected = match &run.request.selection {
        ClauseRunSelection::Temporal { trace, .. }
        | ClauseRunSelection::SampledTemporal { trace, .. } => matches!(
            trace,
            TraceInput::Timestamped { window, .. }
                if matches!(window.late.relation, fsl_replay_spine::spine::evidence_ledger::RunRelation::Original)
                    && window.late.evidence_ledger.is_none()
                    && window.late.admit_late.is_empty()
                    && window.missing_valuations.is_empty()
        ),
        _ => false,
    };
    capture.set(None);
    run_clause_under(run, Some(cancel), selected.then_some(capture), None, None, false)
}

/// Run the ordinary source clause route and retain one activation when its
/// supplied model lasso completes. Other trace arms supply no observation.
#[implements("FR-1075-AC-3")]
pub fn run_model_clause_observing_activation<'a>(
    run: impl Into<ClauseRun<'a>>,
    at: fsl_eval::temporal::TemporalPosition,
    cancel: &Cancel,
) -> Result<(ClauseRunReport, Option<fsl_eval::temporal::ActivationObservation>), ClauseRunRefusal> {
    let probe = ModelActivationProbe {
        at,
        observation: std::cell::Cell::new(None),
    };
    let (report, _) = run_clause_under(run.into(), Some(cancel), None, Some(&probe), None, false)?;
    Ok((report, probe.observation.into_inner()))
}

struct ModelActivationProbe {
    at: fsl_eval::temporal::TemporalPosition,
    observation: std::cell::Cell<Option<fsl_eval::temporal::ActivationObservation>>,
}

fn run_clause_under(
    run: ClauseRun<'_>,
    cancel: Option<&Cancel>,
    finite_window_probe: Option<&std::cell::Cell<Option<fsl_eval::temporal::FiniteWindowProbe>>>,
    model_activation: Option<&ModelActivationProbe>,
    phases: Option<ClausePhaseObserver<'_>>,
    ordinary_temporal: bool,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    let ClauseRun {
        request,
        temporal_selections,
        consequent_limits,
        source_map,
    } = run;
    let mut emitted_map = None;
    let report = {
        let mut retain_map = |emission: &fsl_package_base::Emission| {
            emitted_map = Some(fsl_package_base::Emission::source_map_shared(emission));
        };
        let mut binding = None;
        let mut report = run_compiling(
            &request,
            temporal_selections,
            false,
            None,
            None,
            ClauseObservers {
                retain_source_map: source_map
                    .is_some()
                    .then_some(&mut retain_map as &mut dyn FnMut(&fsl_package_base::Emission)),
                consequent_limits,
                cancel_override: cancel,
                finite_window_probe,
                model_activation,
                phases,
                ordinary_temporal,
            },
            &mut binding,
        )?;
        report.binding = binding;
        report
    };
    if let Some(out) = source_map {
        *out = emitted_map;
    }
    Ok((report, request.selection))
}

#[cfg(any(test, feature = "test-support"))]
pub(crate) fn run_clause_with_function_modes(
    request: ClauseRunRequest,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    function_modes: &BTreeMap<String, filament_semantic_value::checking::CheckMode>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(
        &request,
        temporal_selections,
        false,
        Some(function_modes),
        None,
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
    run_clause_reading(&request, &[], true, None, None, None)
}

/// Read the temporal valuation under the route's cancellation handle.
pub fn run_temporal_valuation_with_cancel(
    request: &ClauseRunRequest,
    cancel: &Cancel,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(request, &[], true, None, None, Some(cancel))
}

/// Read a temporal valuation and return its original selection for output.
pub fn run_temporal_valuation_with_cancel_and_selection(
    request: ClauseRunRequest,
    cancel: &Cancel,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    let report = run_clause_reading(&request, &[], true, None, None, Some(cancel))?;
    Ok((report, request.selection))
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
    run_clause_reading(&request, &[], true, None, Some((initial, max_steps)), None)
}

/// Read model behaviours under the route's cancellation handle.
pub fn run_temporal_behaviours_with_cancel(
    request: &ClauseRunRequest,
    initial: &DocumentRef,
    max_steps: usize,
    cancel: &Cancel,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    run_clause_reading(
        request,
        &[],
        true,
        None,
        Some((initial, max_steps)),
        Some(cancel),
    )
}

/// Read model behaviours and return their original selection for output.
pub fn run_temporal_behaviours_with_cancel_and_selection(
    request: ClauseRunRequest,
    initial: &DocumentRef,
    max_steps: usize,
    cancel: &Cancel,
) -> Result<(ClauseRunReport, ClauseRunSelection), ClauseRunRefusal> {
    let report = run_clause_reading(
        &request,
        &[],
        true,
        None,
        Some((initial, max_steps)),
        Some(cancel),
    )?;
    Ok((report, request.selection))
}

fn run_clause_reading(
    request: &ClauseRunRequest,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    valuation: bool,
    function_modes: Option<&BTreeMap<String, filament_semantic_value::checking::CheckMode>>,
    behaviours: Option<(&DocumentRef, usize)>,
    cancel: Option<&Cancel>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let mut binding = None;
    let mut report = run_compiling(
        request,
        temporal_selections,
        valuation,
        function_modes,
        behaviours,
        ClauseObservers {
            retain_source_map: None,
            consequent_limits: None,
            cancel_override: cancel,
            finite_window_probe: None,
            model_activation: None,
            phases: None,
            ordinary_temporal: false,
        },
        &mut binding,
    )?;
    report.binding = binding;
    Ok(report)
}

/// The bounds a compile runs under: the published value limits and the caller's
/// cancel.
fn published_bounds(cancel: &Cancel) -> filament_exact::Bounds {
    fsl_replay_spine::route::route_bounds(fsl_replay_base::limits::default_value_limits(), cancel)
}

/// Ordinary unit and library locations retain their compiled source documents.
fn compiled_sources(checked: &front_end::CheckedUnit) -> Vec<Source> {
    let mut sources = Vec::with_capacity(1 + checked.libraries().len());
    sources.push(checked.source().clone());
    sources.extend(checked.libraries().iter().cloned());
    sources
}

/// The run of one request from its unit's source; `binding` is set once the
/// unit has compiled.
struct ClauseObservers<'capture> {
    retain_source_map: Option<&'capture mut dyn FnMut(&fsl_package_base::Emission)>,
    consequent_limits: Option<ConsequentObservationLimits>,
    /// The cancel that replaces the request's own, when the caller holds one.
    cancel_override: Option<&'capture Cancel>,
    finite_window_probe:
        Option<&'capture std::cell::Cell<Option<fsl_eval::temporal::FiniteWindowProbe>>>,
    model_activation: Option<&'capture ModelActivationProbe>,
    phases: Option<ClausePhaseObserver<'capture>>,
    ordinary_temporal: bool,
}

#[ix_trace_rs::implements("NFR-141-AC-10")]
#[implements("FR-109-AC-1", "FR-109-AC-2", "FR-109-AC-3", "FR-109-AC-6")]
#[implements("FR-109-AC-15", "FR-109-AC-16", "FR-109-AC-17")]
#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
#[implements("FR-194-AC-3")]
#[implements("FR-105-AC-21")]
fn run_compiling(
    request: &ClauseRunRequest,
    temporal_selections: &[fsl_package_base::TemporalClockSelection],
    valuation: bool,
    function_modes: Option<&BTreeMap<String, filament_semantic_value::checking::CheckMode>>,
    behaviours: Option<(&DocumentRef, usize)>,
    observers: ClauseObservers<'_>,
    binding: &mut Option<Box<RunBinding>>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    let ClauseObservers {
        mut retain_source_map,
        consequent_limits,
        cancel_override,
        finite_window_probe,
        model_activation,
        phases,
        ordinary_temporal,
    } = observers;
    let preparation = ClauseRunPhase::Preparation.begin(phases);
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
        member_reads: Vec::new(),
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

    // Two route roots under the caller's cancel: the compile runs under the
    // published value limits, and the request's value limits bound admission
    // and evaluation (FR-098-AC-9). Both draw on one storage allowance.
    let cancel = cancel_override.unwrap_or(&request.cancel);
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default())
            .with_finite_window_probe(finite_window_probe);
    let compile_bounds = published_bounds(cancel);
    let compile_ctx = fsl_replay_spine::route::route_ctx_with_owner(
        &compile_bounds,
        ctx.builder().clone(),
        cancel,
    );
    let parser_context = fsl_cst::ParserContext::new();
    let front_end = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            request.limits.source,
            cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let models = front_end::select(
            &parsed,
            &request.packages,
            request.limits.model,
            &compile_bounds,
            compile_ctx.builder(),
        )?
        .into_value();
        let by_name = temporal_selections.is_empty();
        let check_selections = if by_name {
            fsl_replay_engine::spine::request_check_selections(&request.clocks, &parsed)
        } else {
            temporal_selections.to_vec()
        };
        let checked = fsl_replay_engine::spine::check_clause(
            front_end::CheckSubject::from(&parsed),
            front_end::UnitCheckOptions {
                temporal_selections: &check_selections,
                clocks: by_name.then_some(&request.clocks),
                ..front_end::UnitCheckOptions::new(
                    request.package_name.clone(),
                    &models,
                    &request.dependencies,
                    request.limits,
                    &compile_bounds,
                    compile_ctx.builder(),
                )
            },
            function_modes,
        )?
        .into_value();
        let package_selections = if by_name {
            fsl_replay_engine::spine::request_package_selections(
                &request.clocks,
                &checked,
                &[&parsed],
            )
            .map_err(front_end::FrontEndFailure::Refused)?
        } else {
            temporal_selections.to_vec()
        };
        let emitted = fsl_replay_engine::spine::package_with_temporal_selections(
            &checked,
            &package_selections,
            request.limits.package,
            cancel,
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
                Err(front_end::FrontEndStop::Cancelled(cause)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
                }
                Err(front_end::FrontEndStop::Kernel(stop)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::KernelStop(stop)))
                }
                Err(front_end::FrontEndStop::Fault(fault)) => {
                    ClauseDisposition::EvaluateFault(fault)
                }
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
    let sources = compiled_sources(&checked);

    let run = CompiledRun {
        ordinary_temporal,
        bounds: &bounds,
        consequent_limits,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &request.snapshots,
            invocations: &request.invocations,
        },
        observation_limits: request.observation_limits,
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
        let evidence = match fsl_replay_engine::spine::admission_evidence(
            &models,
            &checked,
            &emitted,
            request.limits.imports,
            request.limits.package.emit(),
            ctx.bounds().cancel(),
        ) {
            Ok(evidence) => evidence,
            Err(refusal) => return Ok(report(checked_admission::evidence_failure(*refusal))),
        };
        match checked_admission::read(
            emitted.package().bytes(),
            &evidence,
            request.limits.imports,
            emitted.emission().artifact_identity(),
            &compile_ctx,
        ) {
            Ok(package) => Some(package),
            Err(disposition) => return Ok(report(*disposition)),
        }
    } else {
        None
    };
    drop(preparation);
    if let Some((initial, max_steps)) = behaviours {
        return Ok(run.report(match &request.selection {
            ClauseRunSelection::Temporal { name, .. }
            | ClauseRunSelection::SampledTemporal { name, .. } => {
                model_trace::run_behaviours(&run, name, initial, max_steps, &mut ctx)
            }
            _ => ClauseDisposition::EvaluateFault(
                filament_semantic_value::catalog::InternalFault::new(
                    "temporal",
                    "behaviour-valuation-selects-a-temporal-clause",
                ),
            ),
        }));
    }
    match &request.selection {
        ClauseRunSelection::Clause(selection) => {
            let Some(clause) = package.checked().state_clause(&selection.name) else {
                return Ok(run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                }));
            };
            Ok(check_clause(&run, clause, selection, &mut ctx))
        }
        ClauseRunSelection::ClauseWithPath {
            selection,
            snapshot_path,
        } => {
            let Some(clause) = package.checked().state_clause(&selection.name) else {
                return Ok(run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                }));
            };
            Ok(check_clause_with_path(
                &run,
                clause,
                selection,
                snapshot_path.as_deref(),
                &mut ctx,
            ))
        }
        ClauseRunSelection::Function {
            name,
            arguments,
            snapshot,
            snapshot_path,
        } => run_function(
            &run,
            models.models(),
            name,
            arguments,
            snapshot,
            snapshot_path.as_deref(),
            &mut ctx,
        ),
        ClauseRunSelection::CanonicalFunction {
            name,
            arguments,
            snapshot,
            supplied,
        } => Ok(run_canonical_function(
            &run, &models, name, arguments, snapshot, *supplied, &mut ctx,
        )),
        ClauseRunSelection::Frame {
            operation,
            invocation,
        } => Ok(run_frame(&run, operation, invocation, &mut ctx)),
        ClauseRunSelection::SampledTemporal {
            name,
            trace,
            ledger,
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
                    valuation,
                    tape: None,
                    values: None,
                    timestamped_view: None,
                    model_activation: None,
                },
                &mut ctx,
            ))
        }
        ClauseRunSelection::Temporal {
            name,
            trace,
            over,
            ledger,
        } => {
            let Some(admitted_package) = admitted_package.as_deref() else {
                return Ok(report(ClauseDisposition::EvaluateFault(
                    filament_semantic_value::catalog::InternalFault::new(
                        "FR-050",
                        "temporal-selection-retains-strictly-admitted-package",
                    ),
                )));
            };
            let _evaluation = ClauseRunPhase::LassoEvaluation
                .begin(phases.filter(|_| matches!(trace, TraceInput::Lasso { .. })));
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
                    valuation,
                    tape: None,
                    values: None,
                    timestamped_view: None,
                    model_activation,
                },
                &mut ctx,
            ))
        }
    }
}

struct CompiledClauseProgram {
    models: fsl_replay_spine::spine::AdmittedModels,
    checked: fsl_replay_spine::spine::CheckedUnit,
    emitted: fsl_replay_spine::spine::EmittedUnit,
    sources: Vec<Source>,
    temporal_package: Option<Box<filament_contract_model::CheckedPackageV2>>,
    temporal_selections: std::sync::Arc<[fsl_package_base::TemporalClockSelection]>,
}

/// Source and compile inputs shared by a whole FR-651 `items` request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProgramCompilationRequest {
    /// The native program source identity.
    pub source: SourceIdentity,
    /// The program's display path.
    pub path: String,
    /// The value limits the shared compile runs under.
    pub value_limits: filament_exact::ValueLimits,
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
        call: Box<fsl_replay_spine::spine::Call>,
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
    /// This item's own value limits.
    pub accounting: filament_exact::ValueLimits,
    /// The request's cancellation handle, which reaches the invariant walk.
    pub cancel: Cancel,
}

/// Successful FR-651 batch item results, retained in request order.
pub enum ProgramBatchItemResult {
    /// A clause-family result.
    Clause {
        /// The clause run report.
        report: Box<ClauseRunReport>,
        /// The original selection needed to render the run result.
        selection: ClauseRunSelection,
    },
    /// A value-call result or its per-item refusal.
    Call(Result<Box<ProgramBatchCallOutcome>, Box<RunRefusal>>),
    /// A value-invariant result or its per-item refusal.
    ValueInvariants(Result<ValueInvariantsBatchOutcome, Box<ValueInvariantsBatchFailure>>),
}

/// One call result and, when requested, its requirement items from the same
/// checked package.
pub struct ProgramBatchCallOutcome {
    /// The per-item call execution, retaining its actual backend identity.
    pub outcome: fsl_replay_spine::spine::CallExecution,
    /// FR-395 requirement items available for command-layer settlement.
    pub requirements: Option<fsl_replay_spine::spine::call_requirements::CallRequirements>,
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
    pub checked: Option<fsl_replay_spine::spine::CheckedUnit>,
}

/// Evaluation results of one admitted value-invariant selection.
pub struct ValueInvariantsBatchOutcome {
    /// The ordered evaluation result for each reached invariant/value pair.
    pub evaluation: fsl_replay_spine::spine_eval_api::SpineEvalValueInvariantEvaluation,
    /// FR-106 admission usage for this selection.
    pub admission_usage: fsl_semantics::model::observation::AdmissionUsage,
}

/// A value-invariant item refusal after the whole request compiled.
pub enum ValueInvariantsBatchFailure {
    /// FR-106 admission refused or was incomplete.
    Admission(fsl_semantics::model::observation::AdmissionFailure),
    /// The item's value limits, storage or cancel stopped the evaluation;
    /// the stop is carried, never a verdict.
    Stopped(fsl_foundation::stop_record::StopRecord),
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
    Join(fsl_package_base::DependencyJoinRefusal),
    /// The admitted package holds a model form the package route does not
    /// read yet.
    ModelInput(Box<ReplayPendingPackageForm>),
    /// An imported operation clause could not resolve its consuming use.
    ImportedUse(Box<fsl_package::UseSourceRefusal>),
    /// The original native input owner stopped before semantic preparation.
    Preparation(fsl_package::input_preparation::InputPreparationFailure),
    /// The original timed reader's declared-shape failure.
    TimedProjection(fsl_package::TimedModelError),
    /// The strict reader refused the program's own complete emission: the
    /// reader's typed refusal.
    Read(Box<fsl_package::ImportViewRefusal>),
    /// The program's package name is no library name.
    PackageName,
}

/// The package route's typed reason that no model-check input could be built.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayPendingPackageFormKind {
    /// Native allocation failed while constructing the package form.
    Allocation,
    /// A non-stop kernel fault interrupted package-form construction.
    Fault,
    /// The input no longer retains its original invocation binding.
    InvalidBinding,
    /// Admitted task premises could not be joined to the selected model.
    Task,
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

impl ValueInvariantsBatchFailure {
    #[implements("FR-100-AC-8", "FR-940-AC-76", "FR-940-AC-67", "FR-531-AC-69")]
    fn from_model_input(refusal: fsl_eval::simulation::model::PendingPackageForm) -> Self {
        use fsl_eval::simulation::model::PendingPackageForm as Pending;
        let refusal = match refusal.into_stop() {
            Ok(stop) => return Self::Stopped(stop),
            Err(refusal) => refusal,
        };
        let refusal = match refusal {
            Pending::ImportedUse(original) => return Self::ImportedUse(original),
            Pending::Preparation(original) => return Self::Preparation(*original),
            Pending::TimedProjection(original) => return Self::TimedProjection(original),
            other => other,
        };
        let kind = match &refusal {
            Pending::Stopped(stop) => return Self::Stopped(stop.clone()),
            Pending::Allocation { .. } => {
                return Self::ModelInput(Box::new(ReplayPendingPackageForm {
                    kind: ReplayPendingPackageFormKind::Allocation,
                    message: refusal.to_string(),
                }));
            }
            Pending::Fault(_) => {
                return Self::ModelInput(Box::new(ReplayPendingPackageForm {
                    kind: ReplayPendingPackageFormKind::Fault,
                    message: refusal.to_string(),
                }));
            }
            Pending::InvalidBinding => ReplayPendingPackageFormKind::InvalidBinding,
            Pending::ImportedUse(_) | Pending::Preparation(_) | Pending::TimedProjection(_) => {
                unreachable!("the original reader failure returns directly")
            }
            Pending::Task(_) => ReplayPendingPackageFormKind::Task,
            Pending::Form { .. } => ReplayPendingPackageFormKind::Form,
            Pending::MultipleTimedPreconditions { .. } => {
                ReplayPendingPackageFormKind::MultipleTimedPreconditions
            }
            Pending::MultipleTimedPostconditions { .. } => {
                ReplayPendingPackageFormKind::MultipleTimedPostconditions
            }
            Pending::World(_) | Pending::PlanProjection(_) => ReplayPendingPackageFormKind::World,
            Pending::Model(_) => ReplayPendingPackageFormKind::Model,
            Pending::Operations(_) => ReplayPendingPackageFormKind::Operations,
            Pending::SourceModel(_) => ReplayPendingPackageFormKind::SourceModel,
            Pending::ProbabilisticNodes(_) => ReplayPendingPackageFormKind::ProbabilisticNodes,
            Pending::Reward(_) => ReplayPendingPackageFormKind::Reward,
            Pending::Probabilistic(_) => ReplayPendingPackageFormKind::Probabilistic,
        };
        Self::ModelInput(Box::new(ReplayPendingPackageForm {
            kind,
            message: refusal.to_string(),
        }))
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
    read: fsl_package_base::V2ReadLimits,
    emit: fsl_package_base::EmitLimits,
}

#[derive(Clone)]
struct ClauseCompilationKey {
    identity: SourceIdentity,
    path: String,
    bytes: Vec<u8>,
    language: Option<String>,
    package_name: String,
    packages: fsl_semantics::model::intake::ModelPackageInput,
    dependencies: fsl_replay_spine::spine::DependencyInput,
    limits: fsl_replay_spine::spine::SpineLimits,
    clocks: fsl_replay_spine::spine::RequestClocks,
}

impl ClauseCompilationKey {
    fn from_request(request: &ClauseRunRequest) -> Self {
        let unit = request.source.unit();
        Self {
            identity: unit.identity.clone(),
            path: unit.path.to_owned(),
            bytes: unit.bytes.to_vec(),
            language: unit.language.map(str::to_owned),
            package_name: request.package_name.clone(),
            packages: request.packages.clone(),
            dependencies: request.dependencies.clone(),
            limits: request.limits,
            clocks: request.clocks.clone(),
        }
    }

    fn matches(&self, request: &ClauseRunRequest) -> bool {
        let unit = request.source.unit();
        &self.identity == unit.identity
            && self.path == unit.path
            && self.bytes == unit.bytes
            && self.language.as_deref() == unit.language
            && self.package_name == request.package_name
            && self.packages == request.packages
            && self.dependencies == request.dependencies
            && self.limits == request.limits
            && self.clocks == request.clocks
    }
}

/// One shared native compilation for independently settled clause rows.
pub struct PreparedClauseBatch {
    compiled: CompiledClauseProgram,
    compilation_key: ClauseCompilationKey,
}

impl PreparedClauseBatch {
    /// Evaluate one admitted row against the shared checked program.
    #[implements("FR-1076-AC-4")]
    pub fn run(
        &self,
        request: &ClauseRunRequest,
    ) -> Result<ClauseRunReport, ClauseRunBatchRefusal> {
        if !self.compilation_key.matches(request) {
            return Err(ClauseRunBatchRefusal::DifferentCompilation);
        }
        Ok(run_compiled_clause_selection(
            &self.compiled,
            request,
            &request.cancel,
        ))
    }
}

/// Shared compilation result, leaving row evaluation and settlement to callers.
pub enum ClauseBatchPreparation {
    /// The common checked program is ready for independent row execution.
    Prepared(PreparedClauseBatch),
    /// Shared compilation refused before any row was evaluated.
    CompileRefusal(Box<ClauseRunReport>),
}

/// Prepare compatible clause requests once for bounded, independently
/// cancellable row execution.
///
/// # Errors
/// Returns when the inputs do not share source, dependency, clock and limit
/// inputs. A compile refusal is a native result and is returned in the inner
/// result.
#[implements("FR-1076-AC-4")]
pub fn prepare_clause_batch(
    requests: &[&ClauseRunRequest],
) -> Result<ClauseBatchPreparation, ClauseRunBatchRefusal> {
    let Some(first) = requests.first() else {
        return Err(ClauseRunBatchRefusal::EmptySource);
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
    match compile_clause_program(first, needs_temporal, &first.cancel) {
        Ok(compiled) => Ok(ClauseBatchPreparation::Prepared(PreparedClauseBatch {
            compiled,
            compilation_key: ClauseCompilationKey::from_request(first),
        })),
        Err(report) => Ok(ClauseBatchPreparation::CompileRefusal(report)),
    }
}

/// Compile the common program once, then independently evaluate each
/// selection against that checked graph. Callers must supply requests that
/// share source, package, dependency, clock and limit inputs; only provisions,
/// accounting and selection may differ.
#[implements("FR-1076-AC-4")]
pub fn run_clause_batch(
    requests: Vec<ClauseRunRequest>,
) -> Result<ClauseRunBatchOutcome, ClauseRunBatchRefusal> {
    match run_clause_batch_with_selection(requests)? {
        ClauseRunBatchSelectionOutcome::Reports(items) => Ok(ClauseRunBatchOutcome::Reports(
            items.into_iter().map(|item| item.report).collect(),
        )),
        ClauseRunBatchSelectionOutcome::CompileRefusal { report, .. } => {
            Ok(ClauseRunBatchOutcome::CompileRefusal(report))
        }
    }
}

/// Compile compatible native clause requests once, then evaluate each row
/// independently and retain its own selection for settlement.
///
/// # Errors
/// Returns when request metadata cannot share a compilation. A compile-stage
/// refusal is returned as a batch outcome because it is a native row result.
pub fn run_clause_batch_with_selection(
    requests: Vec<ClauseRunRequest>,
) -> Result<ClauseRunBatchSelectionOutcome, ClauseRunBatchRefusal> {
    if requests.is_empty() {
        return Ok(ClauseRunBatchSelectionOutcome::Reports(Vec::new()));
    }
    let request_refs = requests.iter().collect::<Vec<_>>();
    let reports = run_clause_batch_borrowed(&request_refs, NonZeroUsize::MIN)?;
    let reports = match reports {
        Ok(reports) => reports,
        Err(report) => {
            let selections = requests
                .into_iter()
                .map(|request| request.selection)
                .collect();
            return Ok(ClauseRunBatchSelectionOutcome::CompileRefusal { report, selections });
        }
    };
    let selections = requests
        .into_iter()
        .map(|request| request.selection)
        .collect::<Vec<_>>();
    Ok(ClauseRunBatchSelectionOutcome::Reports(
        reports
            .into_iter()
            .zip(selections)
            .map(|(report, selection)| ClauseRunBatchItem { report, selection })
            .collect(),
    ))
}

/// Compile compatible requests once and evaluate each request independently
/// while leaving the caller's row inputs available for publication or native
/// fallback.
///
/// # Errors
/// The outer result rejects incompatible compile metadata. The inner result
/// carries a shared compile refusal or all per-row native reports.
#[implements("FR-1076-AC-4")]
pub fn run_clause_batch_borrowed(
    requests: &[&ClauseRunRequest],
    workers: NonZeroUsize,
) -> Result<Result<Vec<ClauseRunReport>, Box<ClauseRunReport>>, ClauseRunBatchRefusal> {
    let prepared = match prepare_clause_batch(requests)? {
        ClauseBatchPreparation::Prepared(prepared) => prepared,
        ClauseBatchPreparation::CompileRefusal(report) => return Ok(Err(report)),
    };
    let workers = workers.min(NonZeroUsize::new(requests.len()).unwrap_or(NonZeroUsize::MIN));
    let chunk_size = requests.len().div_ceil(workers.get());
    let prepared = &prepared;
    let mut indexed = std::thread::scope(|scope| -> Result<Vec<_>, ClauseRunBatchRefusal> {
        let handles: Vec<_> = requests
            .chunks(chunk_size)
            .enumerate()
            .map(|(chunk, requests)| {
                scope.spawn(move || {
                    requests
                        .iter()
                        .enumerate()
                        .map(|(offset, request)| {
                            prepared
                                .run(request)
                                .map(|report| (chunk * chunk_size + offset, report))
                        })
                        .collect::<Result<Vec<_>, _>>()
                })
            })
            .collect();
        let chunks = handles
            .into_iter()
            .map(|handle| handle.join().expect("clause batch worker panicked"))
            .collect::<Result<Vec<_>, _>>()?;
        Ok(chunks.into_iter().flatten().collect())
    })?;
    indexed.sort_unstable_by_key(|(index, _)| *index);
    Ok(Ok(indexed.into_iter().map(|(_, report)| report).collect()))
}

/// Whether two requests share the checked program and profile/clock inputs
/// required by [`run_clause_batch_with_selection`]. Selection and per-row
/// provisions may differ.
#[implements("FR-1076-AC-4")]
pub fn clause_batch_compatible(left: &ClauseRunRequest, right: &ClauseRunRequest) -> bool {
    same_clause_compilation(left, right)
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
    cancel: &Cancel,
) -> Result<CompiledClauseProgram, Box<ClauseRunReport>> {
    // The shared compile's route root: the published value limits. Each
    // item's own limits bound its admission and evaluation.
    let bounds = published_bounds(cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    compile_program_parts(
        ProgramSource {
            unit: request.source.unit(),
            package_name: request.package_name.clone(),
            packages: &request.packages,
            dependencies: &request.dependencies,
            limits: request.limits,
            clocks: &request.clocks,
        },
        needs_temporal,
        &ctx,
    )
}

fn compile_program_context(
    request: &ProgramCompilationRequest,
    needs_temporal: bool,
    cancel: &Cancel,
) -> Result<CompiledProgramContext, Box<ClauseRunReport>> {
    // The shared compile's route root: the program's value limits.
    let bounds = fsl_replay_spine::route::route_bounds(request.value_limits, cancel);
    let ctx = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let unit = Unit {
        identity: &request.source,
        path: &request.path,
        bytes: &request.bytes,
        language: None,
    };
    let program = compile_program_parts(
        ProgramSource {
            unit,
            package_name: request.package_name.clone(),
            packages: &request.packages,
            dependencies: &request.dependencies,
            limits: request.limits,
            clocks: &request.clocks,
        },
        needs_temporal,
        &ctx,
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
/// same checked package while retaining each item's own inputs and value
/// limits, under the cancellation handle inherited from its owner.
#[implements("FR-276-AC-7")]
pub fn run_program_batch_with_cancel(
    compilation: ProgramCompilationRequest,
    selections: Vec<ProgramBatchSelection>,
    cancel: &Cancel,
) -> Result<ProgramBatchOutcome, ProgramBatchRefusal> {
    run_program_batch_with_compile(compilation, selections, cancel, |request, temporal| {
        compile_program_context(request, temporal, cancel)
    })
}

#[implements("FR-621-AC-31", "FR-100-AC-27")]
fn run_program_batch_with_compile(
    compilation: ProgramCompilationRequest,
    selections: Vec<ProgramBatchSelection>,
    cancel: &Cancel,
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
            ProgramBatchSelection::Clause(request) => {
                let report = Box::new(run_compiled_clause_selection(
                    &compiled.program,
                    &request,
                    cancel,
                ));
                ProgramBatchItemResult::Clause {
                    report,
                    selection: request.selection,
                }
            }
            ProgramBatchSelection::Call {
                call,
                include_requirements,
            } => {
                // The call item's route root: its own value and storage
                // limits under the batch's cancel.
                let bounds = fsl_replay_spine::route::route_bounds(call.accounting, cancel);
                let mut ctx = fsl_replay_spine::route::route_ctx(&bounds, call.storage);
                let result = run_call_compiled(
                    &compiled.program.checked,
                    &compiled.program.models,
                    &call,
                    &compiled.program.emitted,
                    &fsl_semantics::model::object_environment::ObjectEnvironment::default(),
                    &fsl_eval::execution::SuppliedBackends::default(),
                    &fsl_eval::execution::PrepareLimits::default(),
                    &mut ctx,
                )
                .and_then(|outcome| {
                    let requirements = if include_requirements {
                        Some(
                            fsl_replay_spine::spine::call_requirements::call_requirements_for(
                                &compiled.program.checked,
                                &call,
                                ctx.route(),
                            )?
                            .with_temporal_selections(compiled.program.temporal_selections.clone()),
                        )
                    } else {
                        None
                    };
                    Ok(ProgramBatchCallOutcome {
                        outcome,
                        requirements,
                    })
                });
                ProgramBatchItemResult::Call(result.map(Box::new))
            }
            ProgramBatchSelection::ValueInvariants(mut request) => {
                request.cancel = cancel.clone();
                ProgramBatchItemResult::ValueInvariants(
                    run_compiled_value_invariants(&compiled, *request).map_err(Box::new),
                )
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
    let mut output_owner = output_owner(&compiled.emit);
    let package = compiled.program.checked.package();
    // The program's emission is complete (an emission that is not stops the
    // whole batch at compilation), so its strict read-back is the item's
    // input: a reader refusal stops the item with the reader's own typed
    // cause, and the item never evaluates over the checked graph instead.
    let identity = fsl_semantics::library::LibraryName::new(package.checked().package_name())
        .map_err(|_| ValueInvariantsBatchFailure::PackageName)?;
    let read = fsl_package::read_evaluation_emission_under(
        package,
        compiled.program.emitted.shared_emission(),
        identity,
        &compiled.packages,
        compiled.read,
        compiled.emit,
        fsl_package::SourceWitnessSupplier::new(compiled.program.emitted.shared_emission()),
        &request.cancel,
    )
    .map_err(|refusal| ValueInvariantsBatchFailure::Read(Box::new(refusal)))?;
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, &request.cancel);
    let join = compiled.read.native_join_owner();
    let supply = fsl_package::source_supply(&read, &bounds, &join)
        .map_err(ValueInvariantsBatchFailure::Supply)?;
    let bare = supply
        .bare(&read, &bounds, &join)
        .map_err(ValueInvariantsBatchFailure::Join)?;
    let model =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    run_bare_value_invariants(
        &bare,
        &compiled.packages,
        compiled.model_limits,
        request,
        &bounds,
        model.builder(),
        &join,
        &mut output_owner,
    )
}

/// FR-652, FR-940: run a value-invariant selection over a package's admitted
/// facts. The caller's `bounds` and `storage` govern package model
/// reconstruction, `join` the read of the package's invariant table
/// (FR-255-AC-66), and the request the invariant evaluation.
///
/// # Errors
///
/// [`ValueInvariantsBatchFailure::ModelInput`] for a model form the package
/// route does not read; otherwise as [`run_value_invariants`].
#[implements("FR-940-AC-68", "FR-940-AC-67", "FR-255-AC-66")]
#[allow(
    clippy::too_many_arguments,
    reason = "The package and original execution owners are separate inputs."
)]
pub fn run_bare_value_invariants(
    bare: &fsl_package::BarePackage<'_>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: ModelNormalizationLimits,
    request: ValueInvariantsBatchRequest,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
    join: &filament_exact::StorageBudget,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
) -> Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure> {
    let model = fsl_eval::simulation::model::PackageModelInput::of_state_objects_bounded(
        bare,
        packages,
        model_limits,
        bounds,
        storage,
    )
    .map_err(ValueInvariantsBatchFailure::from_model_input)?;
    let input = model.input();
    run_value_invariants(
        input.model_inputs(),
        input.types,
        input.operations,
        packages,
        model_limits,
        request,
        |observations, ctx| {
            fsl_eval::value::evaluate_bare_value_invariant_selection(
                bare,
                model.refinement_world(),
                observations,
                ctx,
                join,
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
                fsl_eval::value::BareValueInvariantFailure::Stopped(stop) => {
                    match fsl_foundation::stop_record::StopRecord::from_kernel(
                        stop,
                        fsl_replay_spine::route::BUILDER_BYTES_SETTING,
                    ) {
                        Ok(record) => ValueInvariantsBatchFailure::Stopped(record),
                        Err(fsl_foundation::stop_record::NotAStop(_)) => {
                            ValueInvariantsBatchFailure::Evaluation(
                                filament_eval::CallFailure::Fault(InternalFault::new(
                                    "value.invariants",
                                    "non-stop-kernel-failure",
                                )),
                            )
                        }
                    }
                }
            })
        },
    )
}

/// FR-652, FR-940: admit one no-clause value-invariant selection against a
/// model's types and operations, then evaluate it under the item's own
/// value limits and cancel: the item is its own route root.
/// The checked-source and admitted-package routes share this selection,
/// admission and accounting; only `evaluate` differs, the one place a route
/// chooses the invariant bodies' evaluator.
///
/// # Errors
///
/// [`ValueInvariantsBatchFailure::Admission`] when FR-106 admission refuses
/// or is incomplete, otherwise whatever `evaluate` refuses with.
pub fn run_value_invariants<'m>(
    model_selections: impl Into<fsl_semantics::model::observation::ModelSelections<'m>>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    operations: &filament_checked::model::operation::OperationTable,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    model_limits: fsl_semantics::model::accounting::ModelNormalizationLimits,
    request: ValueInvariantsBatchRequest,
    evaluate: impl FnOnce(
        &fsl_semantics::model::observation::ValueInvariantObservations,
        &mut EvalContext<'_>,
    ) -> Result<
        fsl_replay_spine::spine_eval_api::SpineEvalValueInvariantEvaluation,
        ValueInvariantsBatchFailure,
    >,
) -> Result<ValueInvariantsBatchOutcome, ValueInvariantsBatchFailure> {
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, &request.cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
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
            ctx.bounds(),
            ctx.builder(),
        )
        .map_err(ValueInvariantsBatchFailure::Admission)?;
    let evaluation = evaluate(&observations, &mut ctx)?;
    Ok(ValueInvariantsBatchOutcome {
        evaluation,
        admission_usage,
    })
}

#[ix_trace_rs::implements("NFR-141-AC-10")]
#[implements("FR-621-AC-31")]
#[implements("FR-255-AC-16")]
#[implements("FR-096-AC-10")]
#[implements("FR-105-AC-21")]
/// What one program compiles from: its unit, package and the imports it reads.
struct ProgramSource<'a> {
    unit: Unit<'a>,
    package_name: String,
    packages: &'a fsl_semantics::model::intake::ModelPackageInput,
    dependencies: &'a DependencyInput,
    limits: SpineLimits,
    clocks: &'a RequestClocks,
}

fn compile_program_parts(
    source: ProgramSource<'_>,
    needs_temporal: bool,
    ctx: &EvalContext<'_>,
) -> Result<CompiledClauseProgram, Box<ClauseRunReport>> {
    let ProgramSource {
        unit,
        package_name,
        packages,
        dependencies,
        limits,
        clocks,
    } = source;
    let cancel = ctx.bounds().cancel();
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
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
    let parser_context = fsl_cst::ParserContext::new();
    let front_end = || -> Result<_, front_end::FrontEndFailure> {
        let parsed = front_end::parse_with_context(
            &front_end::ParseRequest {
                source: unit.identity,
                path: unit.path,
                bytes: unit.bytes,
            },
            limits.source,
            cancel,
            &parser_context,
        )?
        .into_value();
        if let Some(actual) = extracted_clause_count(&unit, &parsed).filter(|n| *n > 1) {
            return Ok(Err(actual));
        }
        let models =
            front_end::select(&parsed, packages, limits.model, ctx.bounds(), ctx.builder())?
                .into_value();
        let check_selections = fsl_replay_engine::spine::request_check_selections(clocks, &parsed);
        let checked = fsl_replay_engine::spine::check(
            &parsed,
            fsl_replay_spine::spine::UnitCheckOptions {
                temporal_selections: &check_selections,
                clocks: Some(clocks),
                ..fsl_replay_spine::spine::UnitCheckOptions::new(
                    package_name.clone(),
                    &models,
                    dependencies,
                    limits,
                    ctx.bounds(),
                    ctx.builder(),
                )
            },
        )?
        .into_value();
        let package_selections =
            fsl_replay_engine::spine::request_package_selections(clocks, &checked, &[&parsed])
                .map_err(front_end::FrontEndFailure::Refused)?;
        let emitted = fsl_replay_engine::spine::package_with_temporal_selections(
            &checked,
            &package_selections,
            limits.package,
            cancel,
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
        Err(fsl_foundation::diagnostic::StageFailure::Cancelled(cause)) => {
            return Err(Box::new(report(ClauseDisposition::ArgumentRefusal(
                Box::new(RunRefusal::Cancelled(cause)),
            ))));
        }
        Err(failure) => {
            let disposition = match front_end::refusal_or_fault(failure) {
                Ok(refusal) => ClauseDisposition::Compile(refusal),
                Err(front_end::FrontEndStop::Cancelled(cause)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
                }
                Err(front_end::FrontEndStop::Kernel(stop)) => {
                    ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::KernelStop(stop)))
                }
                Err(front_end::FrontEndStop::Fault(fault)) => {
                    ClauseDisposition::EvaluateFault(fault)
                }
            };
            return Err(Box::new(report(disposition)));
        }
    };
    let sources = compiled_sources(&checked);
    let temporal_package = if needs_temporal {
        let evidence = match fsl_replay_engine::spine::admission_evidence(
            &models,
            &checked,
            &emitted,
            limits.imports,
            limits.package.emit(),
            ctx.bounds().cancel(),
        ) {
            Ok(evidence) => evidence,
            Err(refusal) => {
                return Err(Box::new(report(checked_admission::evidence_failure(
                    *refusal,
                ))));
            }
        };
        match checked_admission::read(
            emitted.package().bytes(),
            &evidence,
            limits.imports,
            emitted.emission().artifact_identity(),
            ctx,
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
    cancel: &Cancel,
) -> ClauseRunReport {
    let mut report = evaluate_compiled_selection(compiled, request, cancel);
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
    cancel: &Cancel,
) -> ClauseRunReport {
    // The item's route root: its value limits and the batch's cancel.
    let bounds = fsl_replay_spine::route::route_bounds(request.accounting, cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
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
        ordinary_temporal: false,
        bounds: &bounds,
        consequent_limits: None,
        packages: &request.packages,
        model_limits: request.limits.model,
        provisions: Provisions {
            snapshots: &request.snapshots,
            invocations: &request.invocations,
        },
        observation_limits: request.observation_limits,
        package,
        package_name: &request.package_name,
        sources: &compiled.sources,
        progress_capacity: request.limits.progress.covered_positions,
        emit: request.limits.package.emit(),
    };
    match &request.selection {
        ClauseRunSelection::Clause(selection) => {
            let Some(clause) = package.checked().state_clause(&selection.name) else {
                return run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                });
            };
            check_clause(&run, clause, selection, &mut ctx)
        }
        ClauseRunSelection::ClauseWithPath {
            selection,
            snapshot_path,
        } => {
            let Some(clause) = package.checked().state_clause(&selection.name) else {
                return run.report(ClauseDisposition::MissingName {
                    name: selection.name.clone(),
                });
            };
            check_clause_with_path(&run, clause, selection, snapshot_path.as_deref(), &mut ctx)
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
            &mut ctx,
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
        } => run_canonical_function(
            &run,
            &compiled.models,
            name,
            arguments,
            snapshot,
            *supplied,
            &mut ctx,
        ),
        ClauseRunSelection::Frame {
            operation,
            invocation,
        } => run_frame(&run, operation, invocation, &mut ctx),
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
                    valuation: false,
                    tape: None,
                    values: None,
                    timestamped_view: None,
                    model_activation: None,
                },
                &mut ctx,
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
                    valuation: false,
                    tape: None,
                    values: None,
                    timestamped_view: None,
                    model_activation: None,
                },
                &mut ctx,
            )
        }
    }
}

/// What a clause run or an FR-115 frame run reads besides its selection:
/// [`run_clause`] builds it from its request, and FR-116's frame replay and
/// FR-122's state-clause replay (`crate::execute`) from the recompiled
/// package and byte provision.
pub(crate) struct CompiledRun<'a> {
    /// Only the ordinary source command may select the adopted TL producer.
    pub(crate) ordinary_temporal: bool,
    /// The route's bounds: its value limits and the caller's cancel, the
    /// same bounds the route's [`EvalContext`]
    /// holds.
    pub(crate) bounds: &'a filament_exact::Bounds,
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
    pub(crate) emit: fsl_package_base::EmitLimits,
}

/// A report that holds `disposition` and nothing derived from it yet.
fn undecided_report(disposition: ClauseDisposition) -> ClauseRunReport {
    ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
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
/// under the route's context `ctx`. `clause` is
/// `run.package`'s own state clause of `selection.name`. FR-122's replay
/// (`crate::execute`) runs this same evaluation.
pub(crate) fn check_clause(
    run: &CompiledRun<'_>,
    clause: &CheckedStateClause,
    selection: &ClauseSelection,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    check_clause_with_path(run, clause, selection, None, ctx)
}

fn check_clause_with_path(
    run: &CompiledRun<'_>,
    clause: &CheckedStateClause,
    selection: &ClauseSelection,
    snapshot_path: Option<&str>,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    let mut checked = check_clause_admitted(run, clause, selection, ctx);
    if matches!(&checked.report.disposition, ClauseDisposition::Admit(_)) {
        let failure = checked
            .report
            .disposition
            .take_admission()
            .expect("matched admission disposition");
        let document = absent_member_snapshot(
            &selection.input,
            run.provisions.snapshots,
            run.provisions.invocations,
            &failure,
        );
        if let ClauseSelectionInput::Current { snapshot, .. } = &selection.input {
            checked.report.disposition = ClauseDisposition::SnapshotAdmission {
                failure,
                document: snapshot.clone(),
                path: snapshot_path.map(str::to_owned),
            };
        } else if let Some(document) = document {
            checked.report.disposition = ClauseDisposition::SnapshotAdmission {
                failure,
                document,
                path: None,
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
    graph: &'g SourceCheckedGraph,
    clause: &'g CheckedStateClause,
    evaluation: &'e fsl_eval::value::ClauseEvaluation,
}

impl<'g> ConsequentNodes for SourceConsequentNodes<'g, '_> {
    type Node = filament_checked::CheckedNode<'g>;

    fn root(&self) -> Self::Node {
        self.clause.body().root()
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
    graph: &SourceCheckedGraph,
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
    graph: &SourceCheckedGraph,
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
    graph: &SourceCheckedGraph,
    occurrence: &OccurrenceKey,
    observation: &mut fsl_eval::value::ConsequentObservation,
) -> Result<
    Option<fsl_foundation::source::provenance::SourceRegion>,
    fsl_eval::value::ConsequentObservationRefusal,
> {
    let mut pending = Vec::new();
    observation.reserve_output(&mut pending)?;
    pending.push(graph);
    let mut selected = None;
    while let Some(owner) = pending.pop() {
        if owner.checked().package_name() == occurrence.node().package() {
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
    let mut path = Vec::new();
    let mut ancestry = location.ancestry();
    for _ in 0..location.depth() {
        let Some((_, index)) = ancestry.next() else {
            return Ok(None);
        };
        observation.reserve_output(&mut path)?;
        path.push(index);
    }
    path.reverse();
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
}

/// The members of the selected object that a refuted clause reads, each with
/// its typed value in the selected snapshot, in the order `names` first gives
/// them and once each. A member the object does not carry, or an object the
/// selection does not name, contributes nothing.
pub(crate) fn snapshot_member_reads(
    snapshots: &fsl_semantics::model::observation::DocumentProvision,
    input: &ClauseSelectionInput,
    names: impl IntoIterator<Item = String>,
) -> Vec<(String, serde_json::Value)> {
    let ClauseSelectionInput::Current {
        snapshot,
        self_object: Some(object),
        ..
    } = input
    else {
        return Vec::new();
    };
    let Some(bytes) = snapshots.get(snapshot) else {
        return Vec::new();
    };
    let Ok(document) = serde_json::from_slice::<serde_json::Value>(bytes) else {
        return Vec::new();
    };
    let Some(fields) = document
        .get("populations")
        .and_then(serde_json::Value::as_array)
        .into_iter()
        .flatten()
        .filter(|population| {
            population
                .get("population")
                .and_then(serde_json::Value::as_str)
                == Some(object.population.as_str())
        })
        .filter_map(|population| population.get("objects")?.as_array())
        .flatten()
        .find(|candidate| {
            candidate.get("key").and_then(serde_json::Value::as_str) == Some(object.key.as_str())
        })
        .and_then(|candidate| candidate.get("fields"))
    else {
        return Vec::new();
    };
    let mut reads: Vec<(String, serde_json::Value)> = Vec::new();
    for name in names {
        if !reads.iter().any(|(read, _)| *read == name) {
            if let Some(value) = fields.get(&name) {
                reads.push((name, value.clone()));
            }
        }
    }
    reads
}

/// The members a checked source clause's body reads: every one, and those read
/// on the clause's own `self`, each in body order.
struct SourceMemberReads {
    all: Vec<String>,
    own: Vec<String>,
}

/// Whether `operand` is the clause's `self`, its first parameter.
pub(crate) fn is_clause_self<Child, Literal>(operand: &NodeKind<Child, Literal>) -> bool {
    matches!(operand, NodeKind::Local(0))
}

/// The members a checked source clause's body reads, or `None` when the body
/// calls something whose reads this walk does not see.
fn source_member_reads(clause: &CheckedStateClause) -> Option<SourceMemberReads> {
    let mut reads = SourceMemberReads {
        all: Vec::new(),
        own: Vec::new(),
    };
    let mut stack = vec![clause.body().root()];
    while let Some(node) = stack.pop() {
        let name = match node.kind() {
            NodeKind::Field { field, .. } => Some(field.name().to_owned()),
            NodeKind::Attribute { field, .. } => Some(field.name.to_string()),
            NodeKind::Call { .. } | NodeKind::ImportedCall { .. } | NodeKind::Dispatch { .. } => {
                return None;
            }
            _ => None,
        };
        let mut children: Vec<_> = node.children_iter().collect();
        if let Some(name) = name {
            if children
                .first()
                .is_some_and(|operand| is_clause_self(operand.kind()))
            {
                reads.own.push(name.clone());
            }
            reads.all.push(name);
        }
        children.reverse();
        stack.extend(children);
    }
    Some(reads)
}

/// The members the clause reads anywhere, as the set admission lets an object
/// lack every other declared member of.
fn source_read_members(clause: &CheckedStateClause) -> Option<std::collections::BTreeSet<String>> {
    source_member_reads(clause).map(|reads| reads.all.into_iter().collect())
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
    ctx: &mut EvalContext<'_>,
) -> ClauseCheck {
    use fsl_eval::value::CheckedPackageEvaluation;
    use fsl_foundation::QualifiedName;
    use fsl_replay_engine::model_check::derivation::DerivationError;

    let graph = run.package.checker_record();
    let observations = match admit_clause_observations(
        graph,
        clause,
        ObservationSources {
            packages: run.packages,
            model_limits: run.model_limits,
            provisions: &run.provisions,
            observation_limits: run.observation_limits,
        },
        selection,
        ctx,
    ) {
        Ok(observations) => observations,
        Err(failure) => {
            let failure = absent_member_incomplete(
                &selection_snapshots(
                    &selection.input,
                    run.provisions.snapshots,
                    run.provisions.invocations,
                ),
                failure,
            );
            return ClauseCheck {
                report: run.report(admission_disposition(
                    ctx,
                    failure,
                    ClauseDisposition::Admit,
                )),
                documents: vec![clause_input_document(&selection.input).clone()],
                observations: None,
                stopped_call: None,
            };
        }
    };
    let documents = admitted_documents(&selection.input, &observations);
    let qualified = match QualifiedName::unqualified(&selection.name, ctx.bounds(), ctx.builder()) {
        Ok(qualified) => qualified,
        Err(failure) => {
            let disposition = match failure {
                fsl_foundation::qualified_name::QualifiedNameError::Stopped(stop) => {
                    stopped_disposition(ctx, stop)
                }
                fsl_foundation::qualified_name::QualifiedNameError::Invalid(_) => {
                    ClauseDisposition::MissingName {
                        name: selection.name.clone(),
                    }
                }
            };
            return ClauseCheck {
                report: run.report(disposition),
                documents,
                observations: Some(observations),
                stopped_call: None,
            };
        }
    };
    let mut derived = None;
    let mut stopped_call = None;
    let mut consequent_source_events = ConsequentSourceEvents::Unavailable;
    let disposition = match run.package.evaluate_clause_with_observation(
        &qualified,
        &observations,
        ctx,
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
            match derive_separating_witness(
                graph,
                clause,
                &mut evaluation,
                ctx.bounds(),
                ctx.builder(),
            ) {
                Err(DerivationError::Fault(fault)) => ClauseDisposition::EvaluateFault(fault),
                Err(DerivationError::Stopped(stop)) => stopped_disposition(ctx, stop),
                Ok(witness) => {
                    derived = witness;
                    match convert_outcome(evaluation.evaluation, graph, run.sources, ctx.route()) {
                        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
                        Err(refusal) => match *refusal {
                            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                        },
                    }
                }
            }
        }
        Err(failure) => state_clause_failure(failure, ctx),
    };
    let mut report = settle_state_clause_report(
        run.report(disposition),
        StateClauseSettlement {
            derived,
            consequent_source_events,
            selection,
            admission: observations.usage,
        },
        ctx,
    );
    if report.disposition.truth() == Some(false) {
        report.member_reads = snapshot_member_reads(
            &run.provisions.snapshots,
            &selection.input,
            source_member_reads(clause)
                .map(|reads| reads.own)
                .unwrap_or_default(),
        );
    }
    ClauseCheck {
        report,
        documents,
        observations: Some(observations),
        stopped_call,
    }
}

/// An admission failure as the run's disposition: a stop is carried as its
/// stop record ([`stopped_disposition`]), any other failure by `refused`.
pub(crate) fn admission_disposition(
    ctx: &EvalContext<'_>,
    failure: AdmissionFailure,
    refused: impl FnOnce(AdmissionFailure) -> ClauseDisposition,
) -> ClauseDisposition {
    match failure {
        AdmissionFailure::Stopped(stop) => stopped_disposition(ctx, stop),
        AdmissionFailure::Recorded(record) => {
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Stopped(Box::new(record))))
        }
        failure @ (AdmissionFailure::Refused(_)
        | AdmissionFailure::Incomplete(_)
        | AdmissionFailure::Fault(_)) => refused(failure),
    }
}

/// The category of a refused snapshot admission: its code's category, a defect
/// in the request or snapshot.
fn admission_category(
    record: &filament_semantic_value::admission::AdmissionRecord,
) -> filament_semantic_value::catalog::Category {
    use filament_semantic_value::catalog::Category;
    fsl_foundation::diagnostic::Code::from_code(record.catalog.code())
        .map_or(Category::InternalFailure, |code| code.category())
}

/// The snapshot documents a selection reads an object from: the one snapshot
/// of a `Current` or `PreCall` selection, and the `pre` and `post` snapshots
/// an `invocation` document names. A `Context` selection of side `pre` reads
/// the machine's context from that snapshot; one of side `post` admits the
/// `pre` snapshot and then the `post` one (FR-106-AC-43), so reads both.
pub(crate) fn selection_snapshots<'a>(
    input: &ClauseSelectionInput,
    snapshots: &'a BTreeMap<DocumentRef, Vec<u8>>,
    invocations: &BTreeMap<DocumentRef, Vec<u8>>,
) -> Vec<(DocumentRef, &'a [u8])> {
    let named = |reference: &DocumentRef| {
        snapshots
            .get(reference)
            .map(|bytes| (reference.clone(), bytes.as_slice()))
    };
    match input {
        ClauseSelectionInput::Current { snapshot, .. }
        | ClauseSelectionInput::PreCall { snapshot, .. } => named(snapshot).into_iter().collect(),
        ClauseSelectionInput::Invocation { invocation }
        | ClauseSelectionInput::Context { invocation, .. } => {
            let Some(document) = invocations
                .get(invocation)
                .and_then(|bytes| serde_json::from_slice::<serde_json::Value>(bytes).ok())
            else {
                return Vec::new();
            };
            let sides: &[&str] = match input {
                ClauseSelectionInput::Context {
                    side: ContextSide::Pre,
                    ..
                } => &["pre"],
                _ => &["pre", "post"],
            };
            sides
                .iter()
                .copied()
                .filter_map(|side| {
                    let identity = &document[side]["identity"];
                    named(&DocumentRef {
                        authority: identity["authority"].as_str()?.to_owned(),
                        identity: identity["identity"].as_str()?.to_owned(),
                    })
                })
                .collect()
        }
    }
}

/// Whether the object `record` cites in `snapshot` does not carry the member
/// it cites.
fn snapshot_lacks_member(
    snapshot: &[u8],
    record: &filament_semantic_value::admission::AdmissionRecord,
) -> bool {
    let Some(member) = record.fields.get("member") else {
        return false;
    };
    let Ok(document) = serde_json::from_slice::<serde_json::Value>(snapshot) else {
        return false;
    };
    // A state machine's context, or an object of a population.
    if let Some(machine) = record.fields.get("machine") {
        return document["contexts"]
            .as_array()
            .into_iter()
            .flatten()
            .find(|entry| entry["machine"] == machine.as_str())
            .is_some_and(|entry| entry["fields"].get(member).is_none());
    }
    let (Some(population), Some(object)) =
        (record.fields.get("population"), record.fields.get("object"))
    else {
        return false;
    };
    document["populations"]
        .as_array()
        .into_iter()
        .flatten()
        .filter(|entry| entry["population"] == population.as_str())
        .flat_map(|entry| entry["objects"].as_array().into_iter().flatten())
        .find(|candidate| candidate["key"] == object.as_str())
        .is_some_and(|candidate| candidate["fields"].get(member).is_none())
}

/// A state clause run's admission failure with a declared member the
/// snapshot's object does not carry made [`AdmissionFailure::Incomplete`]: the
/// data lacks a fact the caller can supply, so the run is incomplete. Only a
/// member genuinely absent from the object's `fields` counts; a member that is
/// present but malformed stays a refusal, and so does every other failure.
/// Other routes (temporal snapshot traces, monitor tapes) keep the refusal.
pub(crate) fn absent_member_incomplete(
    snapshots: &[(DocumentRef, &[u8])],
    failure: AdmissionFailure,
) -> AdmissionFailure {
    let AdmissionFailure::Refused(record) = failure else {
        return failure;
    };
    // Only the object-level member check names every member it found missing;
    // a value-level refusal names a part of one member's value.
    let absent = record.catalog.cause() == "missing-member"
        && record.fields.contains_key("missing")
        && snapshots
            .iter()
            .any(|(_, bytes)| snapshot_lacks_member(bytes, &record));
    if absent {
        AdmissionFailure::Incomplete(record)
    } else {
        AdmissionFailure::Refused(record)
    }
}

/// The snapshot of a `PreCall` or `Invocation` selection in which an
/// [`absent_member_incomplete`] failure's object lacks its member, so the
/// failure is reported at that snapshot as a `Current` selection's is.
pub(crate) fn absent_member_snapshot(
    input: &ClauseSelectionInput,
    snapshots: &BTreeMap<DocumentRef, Vec<u8>>,
    invocations: &BTreeMap<DocumentRef, Vec<u8>>,
    failure: &AdmissionFailure,
) -> Option<DocumentRef> {
    let AdmissionFailure::Incomplete(record) = failure else {
        return None;
    };
    if matches!(input, ClauseSelectionInput::Current { .. }) {
        return None;
    }
    let named = record.fields.get("document");
    selection_snapshots(input, snapshots, invocations)
        .into_iter()
        .filter(|(_, bytes)| snapshot_lacks_member(bytes, record))
        .find(|(reference, _)| named.is_none_or(|named| reference.identity == named.as_str()))
        .map(|(reference, _)| reference)
}

/// The request's projected-node owner. The route's storage owner holds bytes.
pub(crate) fn output_owner(
    emit: &fsl_package_base::EmitLimits,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(
        fsl_package_base::internal::output_admission_limits(emit),
    )
}

/// A kernel stop met outside an evaluation outcome, as the run's disposition:
/// a cancellation is [`RunRefusal::Cancelled`], any other stop its portable
/// stop record. The stop is carried, never a verdict; a semantic stop here
/// is a broken invariant.
pub(crate) fn stopped_disposition(
    ctx: &EvalContext<'_>,
    stop: filament_exact::Stop,
) -> ClauseDisposition {
    match stop {
        filament_exact::Stop::Cancelled { cause } => {
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
        }
        other => match ctx.portable_stop(other, None) {
            Ok(record) => ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Stopped(record))),
            Err(fsl_foundation::stop_record::NotAStop(stop)) => {
                ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::KernelStop(stop)))
            }
        },
    }
}

/// The disposition of a state-clause evaluation the evaluator refused, shared
/// by the source route and the package route (FR-1039).
fn state_clause_failure(
    failure: filament_eval::CallFailure,
    ctx: &EvalContext<'_>,
) -> ClauseDisposition {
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
            ClauseDisposition::ArgumentRefusal(convert_call_failure(storage, ctx.route()))
        }
        CallFailure::Cancelled(cause) => {
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
        }
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        CallFailure::Unsupported(_) | CallFailure::Limit(_) => ClauseDisposition::EvaluateFault(
            InternalFault::new("call", "interpreter-returns-no-prepare-refusal"),
        ),
    }
}

/// What a state-clause evaluation derived beside its disposition.
struct StateClauseSettlement<'a> {
    derived: Option<fsl_replay_engine::model_check::derivation::Derived>,
    consequent_source_events: ConsequentSourceEvents,
    selection: &'a ClauseSelection,
    admission: fsl_semantics::model::observation::AdmissionUsage,
}

/// The report of a state-clause run: usage, FR-266's basis and witness for a
/// completed Boolean, and the counterexample of a false one. The source and
/// the package route end here.
fn settle_state_clause_report(
    mut report: ClauseRunReport,
    settlement: StateClauseSettlement<'_>,
    ctx: &EvalContext<'_>,
) -> ClauseRunReport {
    let StateClauseSettlement {
        derived,
        consequent_source_events,
        selection,
        admission,
    } = settlement;
    if report.disposition.truth().is_some() {
        report.consequent_source_events = consequent_source_events;
    }
    report.usage = ClauseRunUsage::from_admission(admission);
    // FR-266: a `Clause` run that completed a Boolean takes FR-265's basis
    // and record; every other disposition keeps `unavailable`.
    if let (Some(derived), ClauseRunStage::Evaluate) = (derived, report.disposition.stage()) {
        if report.disposition.truth().is_some() {
            let (basis, record) = derived.into_parts();
            report.basis = basis;
            report.witness = record;
        }
    }
    if report.disposition.truth() == Some(false) {
        let witness = report
            .witness
            .as_ref()
            .map(|record| {
                fsl_replay_engine::execute::copy_witness(record, ctx.bounds(), ctx.builder())
            })
            .transpose();
        match witness {
            Ok(witness) => {
                report.state_clause_counterexample =
                    Some(fsl_replay_base::result::StateClauseCounterexample {
                        observation: selection.input.clone(),
                        witness,
                    });
            }
            // The stop is the run's outcome: no verdict is reported over a
            // counterexample that could not be kept.
            Err(stop) => {
                report.disposition = stopped_disposition(ctx, stop);
                report.basis = undecided_basis(&report.disposition);
                report.witness = None;
            }
        }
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
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    let resolved = match resolve_frame(run.package.checker_record(), operation, ctx) {
        Ok(resolved) => resolved,
        Err(stop) => return run.report(stopped_disposition(ctx, stop)),
    };
    let Some((context, operation_frame)) = resolved else {
        return run.report(ClauseDisposition::MissingName {
            name: operation.to_string(),
        });
    };
    let mut checked = check_frame(run, context, operation_frame, invocation, ctx);
    if matches!(
        checked.report.disposition,
        ClauseDisposition::Evaluate(CallOutcome::Completed(CallValue::Boolean(true)))
    ) {
        if let Some(admitted) = checked.admitted.as_ref() {
            if let Some(disposition) =
                evaluate_operation_contracts(run, operation_frame, admitted, ctx)
            {
                checked.report.disposition = disposition;
            }
        }
    }
    settle_frame_report(&mut checked.report, checked.admitted.as_ref(), ctx);
    checked.report
}

#[implements("FR-1039-AC-19")]
fn settle_frame_report(
    report: &mut ClauseRunReport,
    admitted: Option<&AdmittedInvocation<'_>>,
    ctx: &EvalContext<'_>,
) {
    report.basis = undecided_basis(&report.disposition);
    if let (ClauseDisposition::FrameViolation(witness), Some(admitted)) =
        (&report.disposition, admitted)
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
                    .map(|value| frame_field_value_text(value, ctx))
            };
            match slot(&observations.pre)
                .transpose()
                .and_then(|pre| Ok(pre.zip(slot(&observations.post).transpose()?)))
            {
                Ok(values) => report.frame_field_values = values,
                // The violation stands; the spelling of its values stopped,
                // and that stop is the run's outcome.
                Err(stop) => {
                    report.disposition = stopped_disposition(ctx, stop);
                    report.basis = undecided_basis(&report.disposition);
                }
            }
        }
    }
}

fn frame_field_value_text(
    value: &filament_exact::FieldValue,
    ctx: &EvalContext<'_>,
) -> Result<String, filament_exact::Stop> {
    use filament_exact::{FieldValue, Value};

    Ok(match value {
        FieldValue::Absent => "absent".to_owned(),
        FieldValue::Null => "null".to_owned(),
        FieldValue::Present(Value::Boolean(value)) => value.to_string(),
        FieldValue::Present(Value::Integer(value)) => value
            .to_decimal_text(ctx.bounds(), ctx.builder())?
            .as_str()
            .to_owned(),
        FieldValue::Present(Value::Reference(reference)) => reference.object().to_string(),
        FieldValue::Present(Value::String(value)) => value.as_str().to_owned(),
        FieldValue::Present(Value::Text(value)) => value.retained().to_owned(),
        other => format!("{other:?}"),
    })
}

/// FR-104's Resolution of a `Frame` selection: `M` and `T` resolve to a
/// domain package and one of its operation owners (an object type, a
/// process or a state machine), `op` names an operation of
/// that type's effective view, and the package holds its frame node only
/// when a clause or attempt names it (FR-105). `None` when any step
/// resolves nothing; a stop while reading the frame is carried.
pub(crate) fn resolve_frame<'g>(
    graph: &'g SourceCheckedGraph,
    operation: &OperationName,
    ctx: &EvalContext<'_>,
) -> Result<
    Option<(
        filament_exact::EffectiveId,
        &'g filament_checked::model::operation::CheckedOperationFrame,
    )>,
    filament_exact::Stop,
> {
    let Some(selection) =
        graph.resolve_operation(&operation.model, &operation.object, &operation.operation)
    else {
        return Ok(None);
    };
    graph.operation_frame(&selection, ctx.bounds(), ctx.builder())
}

/// FR-115 over a resolved operation frame: admit `invocation` by FR-106's
/// checks 1 and 3 to 10, and check it against the frame through the
/// `ProtocolClause` S6a `evaluate` arm (FR-106's check 11). `context` and
/// `operation_frame` are [`resolve_frame`]'s answer over `run.package`.
pub(crate) fn check_frame<'a>(
    run: &'a CompiledRun<'_>,
    context: filament_exact::EffectiveId,
    operation_frame: &filament_checked::model::operation::CheckedOperationFrame,
    invocation: &DocumentRef,
    ctx: &mut EvalContext<'_>,
) -> FrameCheck<'a> {
    use fsl_eval::value::CheckedPackageEvaluation;

    let graph = run.package.checker_record();
    let frame = operation_frame.frame();
    let declaration = match operation_frame
        .operation()
        .declaration()
        .checked_copy(ctx.bounds(), ctx.builder())
    {
        Ok(declaration) => declaration,
        Err(stop) => {
            return FrameCheck {
                report: run.report(stopped_disposition(ctx, stop)),
                documents: vec![invocation.clone()],
                admitted: None,
            };
        }
    };
    let facts = FrameFacts {
        context,
        frame: frame.clone(),
        operation: OperationFacts {
            declaring: operation_frame.operation().declaring().clone(),
            declaration,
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
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return FrameCheck {
                report: run.report(admission_disposition(
                    ctx,
                    failure,
                    ClauseDisposition::Admit,
                )),
                documents: vec![invocation.clone()],
                admitted: None,
            };
        }
    };
    let documents = vec![
        admitted.invocation.clone(),
        admitted.pre.clone(),
        admitted.post.clone(),
    ];

    let evaluation = run.package.evaluate_frame(frame, &admitted, ctx);
    let disposition = frame_disposition(evaluation, ctx, |evaluation| {
        convert_outcome(evaluation, graph, run.sources, ctx.route())
    });
    let mut report = run.report(disposition);
    report.usage = ClauseRunUsage::from_admission(admitted.usage);
    FrameCheck {
        report,
        documents,
        admitted: Some(admitted),
    }
}

fn frame_disposition(
    evaluation: Result<fsl_eval::value::FrameEvaluation, filament_eval::CallFailure>,
    ctx: &EvalContext<'_>,
    convert: impl FnOnce(filament_eval::Evaluation) -> Result<CallOutcome, Box<RunRefusal>>,
) -> ClauseDisposition {
    use filament_eval::{CallFailure, FamilyOutcome};
    use fsl_eval::value::FrameEvaluation;

    match evaluation {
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
        }) => match convert(evaluation) {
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
        ) => ClauseDisposition::ArgumentRefusal(convert_call_failure(storage, ctx.route())),
        Err(CallFailure::Cancelled(cause)) => {
            ClauseDisposition::ArgumentRefusal(Box::new(RunRefusal::Cancelled(cause)))
        }
        // Only a prepared entry on another backend or a prepare limit
        // returns these, and the checked interpreter returns neither.
        Err(CallFailure::Unsupported(_) | CallFailure::Limit(_)) => {
            ClauseDisposition::EvaluateFault(InternalFault::new(
                "call",
                "interpreter-returns-no-prepare-refusal",
            ))
        }
    }
}

/// Imported locations bind text by the checked clause, independently of source labels.
#[implements("FR-105-AC-21", "FR-096-AC-8")]
fn convert_operation_outcome(
    evaluation: filament_eval::Evaluation,
    graph: &SourceCheckedGraph,
    clause: &filament_checked::model::operation_clause::CheckedOperationClause,
    sources: &[Source],
    exec: &fsl_foundation::exec::Exec,
) -> Result<CallOutcome, Box<RunRefusal>> {
    use filament_semantic_value::location::ExpressionOwner;
    let Some(location) = evaluation.location.as_ref() else {
        return convert_outcome(evaluation, graph, sources, exec);
    };
    if !matches!(
        location.origin,
        ExpressionOwner::ModelOperationClause { .. }
    ) {
        return convert_outcome(evaluation, graph, sources, exec);
    }
    if location.origin != fsl_semantics::source::operation_clause_origin(clause) {
        return convert_outcome(evaluation, graph, &[], exec);
    }
    let Some((reference, text)) = graph.operation_clause_source(clause) else {
        return convert_outcome(evaluation, graph, &[], exec);
    };
    let source = fsl_cst::diagnostic::read_source(
        SourceIdentity::new(reference.authority(), reference.identity()),
        reference.identity(),
        text.as_bytes(),
        text.len(),
    )
    .map_err(|diagnostic| {
        Box::new(RunRefusal::Compile(Box::new(CompileRefusal::Source(
            diagnostic,
        ))))
    })?;
    convert_outcome(evaluation, graph, &[source], exec)
}

/// FR-702: after the frame holds, evaluate each kept requires clause and
/// then each kept ensures clause for this operation in list order.
#[implements("FR-702-AC-1", "FR-702-AC-2", "FR-103-AC-13")]
#[implements("FR-105-AC-21")]
fn evaluate_operation_contracts(
    run: &CompiledRun<'_>,
    operation_frame: &filament_checked::model::operation::CheckedOperationFrame,
    admitted: &AdmittedInvocation<'_>,
    ctx: &mut EvalContext<'_>,
) -> Option<ClauseDisposition> {
    use filament_eval::FamilyOutcome;

    let graph = run.package.checker_record();
    let operation = operation_frame.operation();
    let mut contracts: Vec<_> = graph
        .checked()
        .operation_clauses()
        .iter()
        .filter(|clause| {
            clause.declaring() == operation.declaring()
                && clause.operation_name() == operation.declaration().name()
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
            clause,
            admitted.operation_contract_observations(),
            ctx,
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
                    artifact: graph.operation_clause_artifact(clause).map(str::to_owned),
                    span: graph.operation_clause_span(clause),
                    origin: fsl_semantics::source::operation_clause_origin(clause),
                    member: fsl_semantics::model::operation::operation_clause_member(clause),
                },
            ));
        }
        match convert_operation_outcome(evaluation, graph, clause, run.sources, ctx.route()) {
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
/// A stop while spelling a declared result type is carried as the run's
/// disposition.
fn select_function_claim<'checked>(
    run: &CompiledRun<'checked>,
    name: &str,
    ctx: &EvalContext<'_>,
) -> Result<fsl_replay_spine::spine::call::Selected<'checked>, Box<ClauseDisposition>> {
    let package = run.package;
    let sources = run.sources;
    let spelling = |value_type: &ValueType| {
        checker_type_spelling(value_type, ctx)
            .map_err(|stop| Box::new(stopped_disposition(ctx, stop)))
    };
    let selected = match select(package, name, ctx.route()) {
        Ok(selected) => selected,
        Err(refusal) => {
            return Err(match *refusal {
                RunRefusal::MissingDeclaration { function } => {
                    Box::new(ClauseDisposition::MissingName { name: function })
                }
                RunRefusal::UnsupportedResult { function, .. } => {
                    let callable = package.checked().functions().callable(&function);
                    let declared = callable
                        .as_ref()
                        .and_then(|_| function_result_type_locus(sources, &function));
                    let actual = match (&declared, &callable) {
                        (Some((_, _, spelling)), _) => spelling.clone(),
                        (None, Some(callable)) => spelling(callable.result())?,
                        (None, None) => "unknown".to_owned(),
                    };
                    Box::new(ClauseDisposition::NotAPredicate {
                        actual,
                        result_type_locus: declared.map(|(file, span, _)| (file, span)),
                        name: function,
                    })
                }
                other => Box::new(ClauseDisposition::ArgumentRefusal(Box::new(other))),
            });
        }
    };
    if let Some(callable) = package.checked().functions().callable(name) {
        if !matches!(callable.result(), ValueType::Boolean) {
            let declared = function_result_type_locus(sources, name);
            let actual = match &declared {
                Some((_, _, spelling)) => spelling.clone(),
                None => spelling(callable.result())?,
            };
            return Err(Box::new(ClauseDisposition::NotAPredicate {
                name: name.to_owned(),
                actual,
                result_type_locus: declared.map(|(file, span, _)| (file, span)),
            }));
        }
    }
    Ok(selected)
}

fn run_canonical_function(
    run: &CompiledRun<'_>,
    models: &fsl_replay_spine::spine::AdmittedModels,
    name: &str,
    arguments: &[fsl_replay_spine::spine::WireArgument],
    snapshot: &fsl_replay_spine::spine::SuppliedObservation,
    supplied: filament_semantic_value::supplied_stop::SuppliedLimits,
    ctx: &mut EvalContext<'_>,
) -> ClauseRunReport {
    if let Err(disposition) = select_function_claim(run, name, ctx) {
        return run.report(*disposition);
    }
    let (environment, admission_usage) = match admit_current_snapshot(
        run.package.checker_record().model_inputs(),
        run.package.checked().scope().types(),
        run.packages,
        run.model_limits,
        run.provisions.snapshots,
        &snapshot.reference,
        run.observation_limits,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return run.report(admission_disposition(ctx, failure, |failure| {
                ClauseDisposition::SnapshotAdmission {
                    failure,
                    document: snapshot.reference.clone(),
                    path: snapshot.path.clone(),
                }
            }));
        }
    };
    let mut call = fsl_replay_spine::spine::Call::new(
        name.to_owned(),
        Vec::new(),
        *run.bounds.limits(),
        supplied,
    );
    call.canonical_values = true;
    call.wire_arguments = arguments.to_vec();
    call.snapshot = Some(fsl_replay_spine::spine::CallSnapshot {
        observation: snapshot.clone(),
        limits: run.observation_limits,
        admission_limits: fsl_semantics::model::population::PopulationAdmissionLimits::default(),
        relationship_selection: None,
        relationship_extents: None,
        relationship_navigation: None,
    });
    let outcome = fsl_replay_spine::spine::call::evaluate_snapshot_call(
        run.package,
        models,
        &call,
        &environment,
        run.sources,
        ctx,
    );
    let disposition = match outcome {
        Ok(outcome) => ClauseDisposition::Evaluate(outcome),
        Err(refusal) => match *refusal {
            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        },
    };
    let mut report = run.report(disposition);
    report.usage = ClauseRunUsage::from_admission(admission_usage);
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
    ctx: &mut EvalContext<'_>,
) -> Result<ClauseRunReport, ClauseRunRefusal> {
    use fsl_eval::value::CheckedPackageEvaluation;
    let packages = run.packages;
    let model_limits = run.model_limits;
    let snapshots = run.provisions.snapshots;
    let observation_limits = run.observation_limits;
    let package = run.package;
    let package_name = run.package_name;
    let sources = run.sources;
    let report = |disposition: ClauseDisposition| ClauseRunReport {
        binding: None,
        basis: undecided_basis(&disposition),
        witness: None,
        state_clause_counterexample: None,
        frame_field_values: None,
        member_reads: Vec::new(),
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

    let selected = match select_function_claim(run, name, ctx) {
        Ok(selected) => selected,
        Err(disposition) => return Ok(report(*disposition)),
    };

    let (environment, admission_usage) = match admit_current_snapshot(
        package.checker_record().model_inputs(),
        package.checked().scope().types(),
        packages,
        model_limits,
        snapshots,
        snapshot,
        observation_limits,
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(admitted) => admitted,
        Err(failure) => {
            return Ok(report(admission_disposition(ctx, failure, |failure| {
                ClauseDisposition::SnapshotAdmission {
                    failure,
                    document: snapshot.clone(),
                    path: snapshot_path.map(str::to_owned),
                }
            })));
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
                environment = match fsl_replay_spine::spine::call::bind_snapshot_population(
                    environment,
                    models,
                    population,
                    *maximum,
                    position,
                    ctx.route(),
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
                    package.checker_record().model_inputs(),
                    packages,
                    model_limits,
                    type_identity.clone(),
                    ctx.bounds(),
                    ctx.builder(),
                ) {
                    Ok(universe) => universe,
                    Err(failure) => {
                        return Ok(report(admission_disposition(
                            ctx,
                            failure,
                            ClauseDisposition::Admit,
                        )));
                    }
                };
                let Some(reference) = environment.objects().find(universe, key) else {
                    let mut fields = BTreeMap::new();
                    fields.insert("population", population.to_string());
                    fields.insert("object", key.clone());
                    return Ok(report(ClauseDisposition::Admit(AdmissionFailure::Refused(
                        Box::new(AdmissionRecord {
                            catalog: filament_semantic_value::catalog::CatalogCode::new(
                                fsl_foundation::diagnostic::Code::InvalidRuntimeInput.as_str(),
                                "wrong-role-mapping",
                            ),
                            fields: fields.into(),
                            path: Vec::new(),
                            kernel: None,
                        }),
                    ))));
                };
                Value::Reference(reference.clone())
            }
            (ClauseArgumentValue::Form(form), value_type) => {
                // A stop while deriving a universe is carried, never read
                // as an unknown population.
                let universe_stop = std::cell::RefCell::new(None);
                let universe_of =
                    |declared: &filament_exact::EffectiveId| match population_universe_for(
                        package.checker_record().model_inputs(),
                        packages,
                        model_limits,
                        declared.clone(),
                        ctx.bounds(),
                        ctx.builder(),
                    ) {
                        Ok(universe) => Some(universe),
                        Err(
                            failure
                            @ (AdmissionFailure::Stopped(_) | AdmissionFailure::Recorded(_)),
                        ) => {
                            universe_stop.borrow_mut().get_or_insert(failure);
                            None
                        }
                        Err(
                            AdmissionFailure::Refused(_)
                            | AdmissionFailure::Incomplete(_)
                            | AdmissionFailure::Fault(_),
                        ) => None,
                    };
                let world = fsl_replay_spine::spine::run_value::World {
                    objects: &environment,
                    universe_of: &universe_of,
                    restore_reference: None,
                };
                let forms = fsl_replay_spine::spine::run_value::Forms::new(
                    package.checked().scope().types(),
                    package.checked().scope().enums(),
                    ctx.route(),
                )
                .in_world(package_name, Some(&world));
                let read = forms.read(form, value_type);
                if let Some(failure) = universe_stop.borrow_mut().take() {
                    return Ok(report(admission_disposition(
                        ctx,
                        failure,
                        ClauseDisposition::Admit,
                    )));
                }
                match read {
                    Ok(value) => value,
                    Err(fsl_replay_spine::spine::run_value::ReadStop::Refusal(refusal))
                        if matches!(
                            *refusal,
                            RunRefusal::Stopped(_)
                                | RunRefusal::KernelStop(_)
                                | RunRefusal::Cancelled(_)
                        ) =>
                    {
                        return Ok(report(ClauseDisposition::ArgumentRefusal(refusal)));
                    }
                    Err(fsl_replay_spine::spine::run_value::ReadStop::Defect(defect)) => {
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

    let composite = match fsl_semantics::model::state::CompositeBounds::of(
        models.iter().map(|model| &model.view),
        ctx.bounds(),
        ctx.builder(),
    ) {
        Ok(composite) => composite,
        Err(stop) => return Ok(report(stopped_disposition(ctx, stop))),
    };
    if let Err(refusal) = fsl_replay_spine::spine::call::admit_evaluated_unit_bounds(
        &composite,
        package.checked().scope().types(),
        selected.parameters,
        &bound,
        ctx.route(),
    ) {
        return Ok(report(ClauseDisposition::ArgumentRefusal(refusal)));
    }

    let disposition = match package.call(&selected.name, bound, &environment, ctx) {
        Ok(evaluation) => {
            match convert_outcome(evaluation, package.checker_record(), sources, ctx.route()) {
                Ok(outcome) => ClauseDisposition::Evaluate(outcome),
                Err(refusal) => match *refusal {
                    RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
                    other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
                },
            }
        }
        Err(failure) => match *convert_call_failure(failure, ctx.route()) {
            RunRefusal::Fault(fault) => ClauseDisposition::EvaluateFault(fault),
            other => ClauseDisposition::ArgumentRefusal(Box::new(other)),
        },
    };
    let mut result = report(disposition);
    result.usage = ClauseRunUsage::from_admission(admission_usage);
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
            fsl_cst::SyntaxLimits::default(),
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

include!("clause_type_spelling.rs");

#[cfg(test)]
pub(crate) mod tests;

#[cfg(test)]
mod absent_member_tests {
    use super::{absent_member_incomplete, AdmissionFailure};
    use filament_semantic_value::admission::AdmissionRecord;
    use filament_semantic_value::catalog::CatalogCode;
    use ix_trace_rs::trace;
    use std::collections::BTreeMap;

    const SNAPSHOT: &[u8] = br#"{"populations":[{"population":"ix://t/b/changes","objects":[
        {"key":"c","fields":{"closed":{"boolean":true}}}]}]}"#;

    fn snapshot_ref() -> super::DocumentRef {
        super::DocumentRef {
            authority: "t".to_owned(),
            identity: "t:b".to_owned(),
        }
    }

    fn missing(member: &str, cause: &'static str) -> AdmissionFailure {
        AdmissionFailure::Refused(Box::new(AdmissionRecord {
            catalog: CatalogCode::new("invalid_runtime_input", cause),
            fields: BTreeMap::from([
                ("population", "ix://t/b/changes".to_owned()),
                ("object", "c".to_owned()),
                ("member", member.to_owned()),
                ("missing", member.to_owned()),
            ]).into(),
            path: Vec::new(),
            kernel: None,
        }))
    }

    /// FR-285-AC-14: only a member the object does not carry is a missing
    /// fact; a member that is present but malformed, another cause, and a
    /// run with no snapshot stay refusals.
    #[test]
    #[trace("FR-285-AC-14")]
    fn only_a_member_absent_from_the_object_is_incomplete() {
        let incomplete = |failure| matches!(failure, AdmissionFailure::Incomplete(_));
        assert!(incomplete(absent_member_incomplete(
            &[(snapshot_ref(), SNAPSHOT)],
            missing("merged", "missing-member")
        )));
        assert!(!incomplete(absent_member_incomplete(
            &[(snapshot_ref(), SNAPSHOT)],
            missing("closed", "missing-member")
        )));
        assert!(!incomplete(absent_member_incomplete(
            &[(snapshot_ref(), SNAPSHOT)],
            missing("merged", "wrong-value-kind")
        )));
        assert!(!incomplete(absent_member_incomplete(
            &[],
            missing("merged", "missing-member")
        )));
        // A value-level refusal names a part of a member's value, which the
        // object never carries, and lists nothing as missing.
        let AdmissionFailure::Refused(mut value_level) = missing("text", "missing-member") else {
            unreachable!("the helper builds a refusal")
        };
        value_level.fields = filament_semantic_value::admission::AdmissionFields::from_map(
            BTreeMap::from([
                ("member", "text".to_owned()),
                ("object", "c".to_owned()),
                ("population", "ix://t/b/changes".to_owned()),
            ]),
        );
        assert!(!incomplete(absent_member_incomplete(
            &[(snapshot_ref(), SNAPSHOT)],
            AdmissionFailure::Refused(value_level)
        )));
    }
}
