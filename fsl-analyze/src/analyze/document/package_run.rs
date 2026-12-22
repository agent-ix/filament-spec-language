// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-850, FR-940: the items of a `package` request, resolved against the
//! admitted package's name tables and settled over its package forms.
//!
//! A temporal clause is resolved by its `temporal_clause_names` row and run
//! over its package form ([`super::super::PackageClauseSubject`]); a
//! derived deadlock-freedom item is resolved by the identity of the model
//! selection it is over and run over the package route's model-check input
//! ([`super::super::PackageDeadlockSubject`]). Both replay a counterexample
//! from the package bytes and the handoff supply. They are negotiated,
//! echoed and written by the source route's own negotiation and writer, so
//! an item settles with the source route's record, counterexample, replay
//! and summary. A family without a package form stops admission before
//! execution. Its diagnostic retains the selected item's disposition.
//!
//! Authored operation-contract items select their exact admitted requirement
//! row and execute through the same model-system contract adapter as source.
//! Unbounded items retain negotiation's `requires_bound` result. External
//! operation-contract providers retain their explicit unsupported boundary.

use fsl_semantics::check::{
    capability_applies_to_declaration, capability_from_wire, capability_wire, ALL_CAPABILITIES,
};
use std::collections::BTreeMap;

use filament_checked::model::capability::Capability;
use filament_checked::model::capability::DeclarationFamily;
use filament_checked::model::timed::CheckedTimeSourceRef;
use filament_exact::{Cancel, Stop};
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::RoleBinding;
use fsl_eval::simulation::model::{
    PackageModelInput, PendingClauseForm, PendingPackageForm, PreparedTimedSource,
};
use fsl_foundation::{BackendId, RequestIndex};
use fsl_package::{AnalysisView, BarePackage, CheckedNodeId, UnreadModelForm};
use fsl_replay::value_check::ValueTarget;
use fsl_replay::TerminalRecord;
use fsl_route::request::{ExtentClassification, ItemKind};
use fsl_route::{CandidateOutcome, Registry};
use ix_trace_rs::implements;
use serde_json::{json, Map};

use super::super::hyper_route::PackageRelationSubject;
use super::super::package_hyper::PackageHyperSubject;
use super::super::refinement_item::PackageRefinementSubject;
use super::super::request::ProtocolBinding;
use super::super::{
    AnalyzeItem, AnalyzeLimits, ClaimItem, ClauseExplorationLimits, ClauseItemRefusal, Engines,
    ItemForm, ItemOptions, NegotiatedItem, PackageClauseSubject, PackageDeadlockSubject,
    PackageInvariantSubject, PackageItemInputs, PackageStateGraphSubject, SubjectBinding,
    TemporalItem,
};
use super::package_value::{
    clause_target, not_a_form, package_value_claim, ClauseTarget, ValueClaim,
};
use crate::protocol_analysis::finite_replay::admit_trace;
use operation_contract::PackageOperationContractInput;
mod operation_contract;
mod recording_activation;
use recording_activation::recording_activation;
mod resolution_helpers;
pub(crate) use operation_contract::PackageSimulationInput;
#[cfg(feature = "test-support")]
pub use operation_contract::{simulation_extents, SimulationExtentsError};
pub use resolution_helpers::PendingPackageItem;
use resolution_helpers::{declaration_pending_family, pending_refinement, protocol_parallel_name};
mod claim_resolution;
mod plan;
mod probability;
mod schedule;
pub(crate) use plan::{settle_plan_step, PlanStep};
mod hybrid;
mod source_availability;
mod state_clause;
mod task_preparation;

use super::{
    candidate_list, invalid_kind, negotiate_items, negotiated_routes, temporal_settings,
    unknown_claim, unknown_option, write_run, AnalyzeDocumentError, ItemReads, ItemSelection,
    Negotiate, Negotiation, ResolvedClaim, ResolvedItem, SettledParts, SettledRun,
    SettlementGraphs, SubjectSelection,
};

/// A package family that stops the request before execution (FR-940).
/// An indexed refusal retains the responsible item's disposition.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct PendingPackageFamily {
    /// The first affected item, absent for a package-wide input failure.
    pub item: Option<PendingPackageItem>,
    /// What the item names.
    pub family: PendingFamily,
    /// The package node that carries the pending fact, when one does.
    pub node: Option<CheckedNodeId>,
    /// The selected claim's context for a probabilistic or operation-contract
    /// refusal, including why an unresolved probabilistic claim does not resolve.
    pub note: Option<String>,
}

impl PendingPackageFamily {
    /// The node a probabilistic refusal is located at, in words: `None` for
    /// every other family.
    pub fn locus(&self) -> Option<String> {
        matches!(
            self.family,
            PendingFamily::ProbabilisticSourceModel | PendingFamily::ProbabilisticClaimUnresolved
        )
        .then(|| self.node.as_ref().map(node_words))
        .flatten()
    }

    /// The refusal's detail: the item, the family and the node.
    pub fn detail(&self) -> String {
        let at = self
            .node
            .as_ref()
            .map_or_else(String::new, |node| format!(" at {node:?}"));
        match (self.item.as_ref().map(|item| item.index), self.family) {
            (Some(index), PendingFamily::ProbabilisticSourceModel) => format!(
                ": items[{}] names the probabilistic claim {}, which cannot run on the package route: the model has source objects and the package rows carry no effects, fields or populations to step it{}",
                index.get(),
                self.note.as_deref().unwrap_or_default(),
                self.locus()
                    .map_or_else(String::new, |locus| format!(" at node `{locus}`"))
            ),
            (Some(index), PendingFamily::ProbabilisticClaimUnresolved) => format!(
                ": items[{}] names the probabilistic claim {}, which does not resolve against the package's source objects{}",
                index.get(),
                self.note.as_deref().unwrap_or_default(),
                self.locus()
                    .map_or_else(String::new, |locus| format!(" at node `{locus}`"))
            ),
            (Some(index), PendingFamily::ClauseFact(fact)) => format!(
                ": items[{}] names a temporal clause whose {fact} has no package form yet{at}",
                index.get()
            ),
            (Some(index), PendingFamily::ProbabilityForm(fact)) => format!(
                ": items[{}] names a probabilistic claim whose {fact} has no package form yet{at}",
                index.get()
            ),
            (Some(index), PendingFamily::OperationContractRequirementRecord) => format!(
                ": items[{}] names the operation-contract claim {}, whose operation-contract requirement record has no package form yet{at}",
                index.get(),
                self.note.as_deref().unwrap_or_default()
            ),
            (Some(index), PendingFamily::ValueShape) => format!(
                ": items[{}] value-validity has unsupported shape {}{at}",
                index.get(),
                self.note.as_deref().unwrap_or("unavailable-type")
            ),
            (Some(index), PendingFamily::CompositionOwningWorkPermission) => format!(
                ": items[{}] composition owning execution is pending missing native before-work permission{at}",
                index.get()
            ),
            (None, PendingFamily::CompositionOwningWorkPermission) => format!(
                ": composition owning execution is pending missing native before-work permission{at}"
            ),
            (Some(index), family) => format!(
                ": items[{}] names the {} family, which has no package form yet{at}",
                index.get(),
                family.name()
            ),
            (None, PendingFamily::ModelForm(form)) => format!(
                ": the package's {} form has no package form in the model-check input yet{at}",
                form.name()
            ),
            (None, family) => format!(": the {} rule has no package form yet{at}", family.name()),
        }
    }
}

/// The words a claim node is located by: `package/claim/probabilistic_claim/name`.
fn node_words(node: &CheckedNodeId) -> String {
    use filament_contract_model::CheckedNodePathSegment;
    let path: Vec<&str> = node
        .path
        .iter()
        .take(3)
        .filter_map(|segment| match segment {
            CheckedNodePathSegment::Name(name) => Some(&**name),
            _ => None,
        })
        .collect();
    format!("{}/{}", node.package, path.join("/"))
}

/// What a pending package-route item names.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum PendingFamily {
    /// A refinement fact outside the supported byte-backed execution subset.
    RefinementFact(&'static str),
    /// A claimless `simulation` item (FR-634).
    Simulation,
    /// A schedulability item an EN-6 task-product engine decides: the package
    /// route reads no task-product input yet.
    TaskProduct,
    /// A derived item other than a model subject's deadlock-freedom item
    /// (FSpec FR-368).
    Derived,
    /// FR-730's invariant item, pending the package wire contract.
    LoopInvariant,
    /// FR-730's termination item, pending the package wire contract.
    LoopTermination,
    /// A named declaration.
    Declaration,
    /// A value-validity parameter or body form has no package evaluator form.
    ValueShape,
    /// An operation contract whose admitted requirement row and record give
    /// no item. A named `pre` or `post` clause over a bounded extent routed to
    /// the contract check is answered over a package as over its source; an
    /// item naming a contract provider is not yet sent to it (QSL-2934).
    OperationContractRequirementRecord,
    /// A name the package carries no row for while it holds a claim whose
    /// name it does not carry ([`fsl_package::AnalysisView::unnamed_claims`]):
    /// the name may be that claim's, so it is not settled `unknown-claim`.
    UnnamedClaim,
    /// Owning composition execution requires the missing native before-work
    /// permission hook in the type-environment builder.
    CompositionOwningWorkPermission,
    /// A temporal clause fact its package form does not read yet.
    ClauseFact(&'static str),
    /// A form of the package its model-check input does not read yet.
    ModelForm(UnreadModelForm),
    /// A probabilistic claim over a source-object model (FSL FR-740 "Source
    /// objects", FR-940-AC-6): its probabilistic model rebuilds from the
    /// package's rows, but those rows carry no effect frame, field or
    /// population, so no engine can step the model and the claim cannot run.
    ProbabilisticSourceModel,
    /// A probabilistic claim over a source-object model whose probabilistic
    /// model does not rebuild from the package's rows.
    ProbabilisticClaimUnresolved,
    /// An admitted probabilistic claim has a form outside the package route.
    ProbabilityForm(&'static str),
}

impl PendingFamily {
    /// The family's name in a refusal message.
    #[must_use]
    pub const fn name(self) -> &'static str {
        match self {
            Self::RefinementFact(fact) => fact,
            Self::Simulation => "simulation",
            Self::TaskProduct => "task-product",
            Self::Derived => "derived",
            Self::LoopInvariant => "loop-invariant",
            Self::LoopTermination => "loop-termination",
            Self::Declaration => "declaration",
            Self::ValueShape => "value-validity-shape",
            Self::OperationContractRequirementRecord => "operation-contract-requirement-record",
            Self::UnnamedClaim => "unnamed-claim",
            Self::CompositionOwningWorkPermission => "composition-owning-work-permission",
            Self::ClauseFact(fact) => fact,
            Self::ModelForm(_) => "model-form",
            Self::ProbabilisticSourceModel => "probabilistic-source-model",
            Self::ProbabilisticClaimUnresolved => "probabilistic-claim-unresolved",
            Self::ProbabilityForm(fact) => fact,
        }
    }
}

/// Why a `package` request settled no document.
#[derive(Debug, thiserror::Error)]
pub enum PackageRunError {
    /// The original selected model-test target preparation failure.
    #[error(transparent)]
    ModelTestPreparation(Box<fsl_eval::simulation::model::ModelBasedTestError>),
    /// An admitted claim representation is intentionally excluded by package policy.
    #[error(transparent)]
    Policy(fsl_package::ProbabilityPolicyRefusal),
    /// An item, or the package, names a family with no package form yet.
    #[error("unsupported_construct/not-yet-implemented{}", .0.detail())]
    Pending(Box<PendingPackageFamily>),
    /// The package's model-check input retained its typed refusal.
    #[error(transparent)]
    Input(#[from] PendingPackageForm),
    /// A selected model's exact construct lacks the admitted expression occurrences it requires.
    #[error(transparent)]
    HybridOccurrenceCount(Box<fsl_package::HybridOccurrenceCount>),
    /// A source-object operation has no unique joined FR-496 effect row.
    #[error("the package source operation effect row is invalid: {0}")]
    SourceOperationEffect(Box<fsl_package::SourceModelFault>),
    /// A selected clause's admitted facts could not rebuild its checked form.
    #[error("package clause at {node:?} could not rebuild: {refusal}")]
    ClauseBuild {
        /// The selected clause node.
        node: CheckedNodeId,
        /// The builder's original refusal, including any reached limit.
        refusal: Box<fsl_semantics::source::PackageClauseRefusal>,
    },
    /// A composition the default items select (FR-1044) could not be read
    /// from its admitted facts: the original projection refusal, a denied
    /// native charge included.
    #[error("package composition at {node:?} could not be read: {refusal}")]
    Composition {
        /// The composition declaration node.
        node: CheckedNodeId,
        /// The original refusal.
        refusal: Box<fsl_replay::planner::PackageCompositionRefusal>,
    },
    /// The run was refused or faulted as the source route's is.
    #[error(transparent)]
    Document(AnalyzeDocumentError),
}

impl From<AnalyzeDocumentError> for PackageRunError {
    fn from(original: AnalyzeDocumentError) -> Self {
        Self::Document(original)
    }
}

/// What one `package` request (FR-850) settles over.
pub struct PackageRun<'a> {
    /// The admitted package with the handoff's identity and equality rows
    /// attached (FR-531).
    pub package: &'a BarePackage<'a>,
    /// The admitted `checked-package.json` bytes, which replay reads.
    pub package_bytes: &'a [u8],
    /// The handoff's identity and equality file bytes.
    pub supply: fsl_replay::HandoffSupply<'a>,
    /// The request's default subject.
    pub subject: SubjectSelection,
    /// The request's shared subject binding.
    pub binding: SubjectBinding<'a>,
    /// The request's items; `None` for the default items.
    pub items: Option<&'a [ItemSelection]>,
    /// The engines `analyze` may run.
    pub engines: &'a Engines,
    /// The shared limits.
    pub limits: AnalyzeLimits,
    /// Which proofs settle `proved`.
    pub certification: fsl_replay::CertificationPolicy,
    /// The caller-selected function invocation identity.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The caller-selected source observation identity for function replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

/// One item as the package's name tables resolve it.
enum Named<'s> {
    Hybrid {
        index: RequestIndex,
        name: &'s str,
        selected: Box<fsl_package::SelectedHybrid>,
        selection: &'s ItemSelection,
    },
    Simulation(super::super::SimulationItem),
    Hyper {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
    Probability {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
    Refinement {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        selection: &'s ItemSelection,
    },
    RefinementOperationContract {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        occurrence: OccurrenceKey,
        selection: &'s ItemSelection,
    },
    Relation {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
    /// A component composition the default items select (FR-1044).
    Composition {
        index: RequestIndex,
        declaration: CheckedNodeId,
        selection: &'s ItemSelection,
    },
    Settled(ResolvedItem),
    Clause {
        index: RequestIndex,
        name: &'s str,
        claim: OccurrenceKey,
        selection: &'s ItemSelection,
    },
    /// A derived item of the model selection `name`.
    Deadlock {
        index: RequestIndex,
        name: &'s str,
        kind: ItemKind,
        selection: &'s ItemSelection,
    },
    ProtocolFreedom {
        index: RequestIndex,
        name: &'s str,
        protocol: String,
        selection: &'s ItemSelection,
    },
    ProtocolAnalysis {
        index: RequestIndex,
        name: &'s str,
        selection: &'s ItemSelection,
    },
    SuppliedProtocol {
        index: RequestIndex,
        name: &'s str,
        selection: &'s ItemSelection,
    },
    StateClause {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
    StateGraph {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
    /// A `value-validity` item over the Boolean value clause a function is.
    Value {
        index: RequestIndex,
        name: &'s str,
        function_name: &'s str,
        selection: &'s ItemSelection,
        claim: Option<OccurrenceKey>,
        role: Option<filament_contract_model::CheckedOccurrenceRole>,
    },
    /// A `schedulability` item over a task-set claim (FR-246, FR-633).
    Schedule {
        index: RequestIndex,
        name: &'s str,
        declaration: CheckedNodeId,
        ordinal: u64,
        selection: &'s ItemSelection,
    },
}

/// How a resolved package-route claim item runs.
enum Route<'a> {
    Probability,
    Refinement(Box<PackageRefinementSubject<'a>>),
    Clause {
        subject: Box<PackageClauseSubject<'a>>,
        protocol: Option<ProtocolBinding>,
    },
    ProtocolFreedom {
        protocol: ProtocolBinding,
        protocol_key: filament_exact::NodeKey,
    },
    ProtocolAnalysis,
    SuppliedProtocol(String),
    Deadlock,
    TimeLock(&'a CheckedTimeSourceRef),
    /// An authored clause read from its original admitted requirement row.
    StateClause,
    StateGraph(Box<PackageStateGraphSubject<'a>>),
    Hyper(Box<PackageHyperSubject<'a>>),
    Relation(Box<PackageRelationSubject<'a>>),
    OperationContract(PackageOperationContractInput<'a>),
    Value(Box<PackageValue<'a>>),
    Schedule(Box<schedule::ScheduleRoute<'a>>),
}

enum RelationRoute<'a> {
    Temporal(Box<PackageRelationSubject<'a>>),
    OperationContract(PackageOperationContractInput<'a>),
}

/// A Boolean value clause's target over the package and the semantic type of
/// its body, which is the `result_bound` of the clause's provider request item.
struct PackageValue<'a> {
    target: ValueTarget<'a>,
    result_bound: Option<filament_exact::NodeKey>,
    record: Option<fsl_route::request::RequirementItem>,
}

/// An authored clause and the optional protocol subject it runs over.
struct ClauseRoute<'a> {
    subject: Box<PackageClauseSubject<'a>>,
    protocol: Option<ProtocolBinding>,
}

/// FR-850, FR-940: resolve `run`'s items against the package's name tables,
/// negotiate them with `negotiate`, run them over their package forms under
/// `cancel` and settle FR-621's document with the source route's writer.
///
/// # Errors
///
/// [`PackageRunError::Pending`] for the first item whose family has no
/// package form yet, and for a package whose model-check input meets a form
/// it does not read yet, before any engine runs;
/// [`PackageRunError::Document`] as [`super::settle_run`] refuses or faults.
#[implements("FSpec-FR-348-AC-3")]
#[implements("FSpec-FR-290-AC-14")]
#[implements("FR-335-AC-2")]
pub fn settle_package_run(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<SettledRun, PackageRunError> {
    settle_package_run_inner(
        run,
        None,
        negotiate,
        cancel,
        fsl_replay::Operation::Analyze,
        &|_| None,
    )
}

/// [`settle_package_run`] with the `prove` operation identity and its shared
/// `aggregate`/`registry` outcome members.
#[implements("FSpec-FR-833-AC-2")]
pub fn settle_prove_package_run(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<SettledRun, PackageRunError> {
    settle_package_run_inner(
        run,
        None,
        negotiate,
        cancel,
        fsl_replay::Operation::Prove,
        &|_| None,
    )
}

/// Settle the value-validity records owned by a package call (FR-961).
/// Each call item retains its admitted row index and expression occurrence.
pub fn settle_package_call(
    run: PackageRun<'_>,
    function: &str,
    call_items: &[super::CallItem],
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
) -> Result<SettledRun, PackageRunError> {
    settle_package_call_with_checkpoint(run, function, call_items, negotiate, cancel, &|_| None)
}

/// Settle a package call's requirement items at frontend deadline checkpoints.
pub fn settle_package_call_with_checkpoint(
    run: PackageRun<'_>,
    function: &str,
    call_items: &[super::CallItem],
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    checkpoint: super::super::ItemCheckpoint<'_>,
) -> Result<SettledRun, PackageRunError> {
    settle_package_run_inner(
        run,
        Some((function, call_items)),
        negotiate,
        cancel,
        fsl_replay::Operation::Analyze,
        checkpoint,
    )
}

#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-39")]
#[implements("FR-940-AC-53")]
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-57")]
#[implements("FR-620-AC-5", "FR-620-AC-10")]
#[implements("FR-620-AC-17")]
#[implements("FR-1048-AC-4")]
#[implements("FR-621-AC-18")]
#[implements("FSpec-FR-520-AC-11")]
#[implements("FSpec-FR-520-AC-12")]
fn settle_package_run_inner(
    run: PackageRun<'_>,
    call: Option<(&str, &[super::CallItem])>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    operation: fsl_replay::Operation,
    checkpoint: super::super::ItemCheckpoint<'_>,
) -> Result<SettledRun, PackageRunError> {
    with_package_settlement(
        run,
        call,
        negotiate,
        cancel,
        operation,
        None,
        checkpoint,
        |admitted, _| admitted.execute().map(|(_, result)| result),
    )?
}

/// Visit a package analyze operation after admission and negotiation, before execution.
///
/// The registry lent to the callback is the one used by this package operation.
/// Caller operational failures can remain in the callback's return type.
///
/// # Errors
/// Returns the original package, budget, subject or negotiation refusal.
#[implements("FR-620-AC-18")]
#[implements("FR-620-AC-19", "FR-620-AC-20")]
pub fn with_admitted_package_analyze<R>(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    visit: impl FnOnce(super::AdmittedAnalyze<'_, PackageRunError>) -> R,
) -> Result<R, PackageRunError> {
    with_admitted_package_and_checkpoint(
        run,
        negotiate,
        cancel,
        fsl_replay::Operation::Analyze,
        &|_| None,
        visit,
    )
}

/// Visit an admitted package analyze or prove operation with a per-item
/// frontend cancellation checkpoint.
pub fn with_admitted_package_and_checkpoint<R>(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    operation: fsl_replay::Operation,
    checkpoint: super::super::ItemCheckpoint<'_>,
    visit: impl FnOnce(super::AdmittedAnalyze<'_, PackageRunError>) -> R,
) -> Result<R, PackageRunError> {
    with_package_settlement(
        run,
        None,
        negotiate,
        cancel,
        operation,
        None,
        checkpoint,
        |admitted, _| visit(admitted),
    )
}

/// A protocol monitor stream's admitted package run (FR-644 "Protocol
/// obligations"): the model input the run's own input owner built, under the
/// run's subject, invocation authority and one cumulative native budget, and
/// the run's one recording-mode `global-conformance` item, which settles over
/// the stream's recording once the stream finishes.
pub struct AdmittedProtocolMonitor<'v> {
    input: Option<&'v fsl_eval::simulation::model::ModelCheckInput<'v>>,
    recording: &'v std::cell::OnceCell<Vec<u8>>,
    admitted: super::AdmittedAnalyze<'v, PackageRunError>,
}

impl<'v> AdmittedProtocolMonitor<'v> {
    /// The run's model input; `None` when its item settled by name, so the
    /// run built no input.
    pub fn input(&self) -> Option<&'v fsl_eval::simulation::model::ModelCheckInput<'v>> {
        self.input
    }

    /// Settle the run's item over the stream's `recording` bytes, exactly as
    /// a `native-analyze/1` package request settles that item over a supplied
    /// recording document.
    ///
    /// # Errors
    /// The run's own settlement refusal.
    #[implements("FR-644-AC-28", "FR-644-AC-30", "FR-895-AC-64")]
    pub fn settle(self, recording: Vec<u8>) -> Result<SettledRun, PackageRunError> {
        self.recording
            .set(recording)
            .map_err(|_| PackageRunError::from(AnalyzeDocumentError::Fault))?;
        self.admitted.execute().map(|(_, settled)| settled)
    }
}

/// The strict read-back of `package`'s own analysis emission under
/// `selections`, the bytes a provider's package request carries: a protocol
/// monitor stream's package run reads only these (FR-644 "Protocol
/// obligations"). Returns `None` when the emission or its read-back is
/// refused, and preserves a stopped read as its original `Stop`.
#[implements("FR-644-AC-35")]
pub fn admitted_analysis_read<'p>(
    package: &'p fsl_package::CheckedPackage,
    selections: &[fsl_package_base::TemporalClockSelection],
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: &AnalyzeLimits,
) -> Result<Option<fsl_package::AdmittedPackageRead<'p>>, Stop> {
    let identity = match fsl_semantics::library::LibraryName::new(package.checked().package_name())
    {
        Ok(identity) => identity,
        Err(_) => return Ok(None),
    };
    let fsl_package_base::AnalysisEmission::Complete(emission) =
        crate::provider::emit_selected_for_analysis(package, selections, limits.subject.emit)
    else {
        return Ok(None);
    };
    let emission = std::sync::Arc::new(emission);
    match fsl_package::read_evaluation_emission(
        package,
        &emission,
        identity,
        packages,
        limits.read,
        limits.subject.emit,
        fsl_package::SourceWitnessSupplier::new(&emission),
    ) {
        Ok(read) => Ok(Some(read)),
        Err(fsl_package::ImportViewRefusal::Read { refusal, .. }) => match *refusal {
            fsl_foundation::diagnostic::StageFailure::Stopped(stop) => Err(stop),
            _ => Ok(None),
        },
        Err(_) => Ok(None),
    }
}

/// Visit the package run a protocol monitor stream runs over (FR-644
/// "Protocol obligations"). `run` selects exactly one recording-mode
/// `global-conformance` item; the run is admitted and negotiated as an
/// analyze run, and its item reads the recording the visitor settles it
/// with rather than a supplied document.
///
/// # Errors
/// Returns the original package, budget, subject or negotiation refusal.
#[implements("FR-644-AC-28", "FR-644-AC-35")]
pub fn with_admitted_package_protocol_monitor<R>(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    visit: impl FnOnce(AdmittedProtocolMonitor<'_>) -> R,
) -> Result<R, PackageRunError> {
    let recording = std::cell::OnceCell::new();
    with_package_settlement(
        run,
        None,
        negotiate,
        cancel,
        fsl_replay::Operation::Analyze,
        Some(&recording),
        &|_| None,
        |admitted, input| {
            visit(AdmittedProtocolMonitor {
                input,
                recording: &recording,
                admitted,
            })
        },
    )
}

/// Visit an existing prove package operation using the same admitted boundary.
///
/// # Errors
/// Preserves the package operation's original refusal before visiting execution.
#[implements("FSpec-FR-833-AC-2")]
pub fn with_admitted_package_prove<R>(
    run: PackageRun<'_>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    visit: impl FnOnce(super::AdmittedAnalyze<'_, PackageRunError>) -> R,
) -> Result<R, PackageRunError> {
    with_admitted_package_and_checkpoint(
        run,
        negotiate,
        cancel,
        fsl_replay::Operation::Prove,
        &|_| None,
        visit,
    )
}

#[implements("FR-620-AC-17", "FR-620-AC-18")]
#[implements("FR-620-AC-19", "FR-620-AC-20")]
#[implements("FR-507-AC-1", "FR-627-AC-4")]
#[implements("FR-1044-AC-16")]
#[implements("FSpec-FR-492-AC-19", "FR-620-AC-21")]
#[implements("FR-620-AC-22")]
#[implements("FR-621-AC-42")]
#[implements("FR-940-AC-28")]
#[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
#[implements("FR-753-AC-9", "FR-753-AC-10")]
#[implements("FR-255-AC-71", "FSpec-FR-331-AC-75")]
#[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
#[implements("FR-941-AC-15")]
fn with_package_settlement<R>(
    run: PackageRun<'_>,
    call: Option<(&str, &[super::CallItem])>,
    negotiate: &dyn Negotiate,
    cancel: &Cancel,
    operation: fsl_replay::Operation,
    streamed: Option<&std::cell::OnceCell<Vec<u8>>>,
    checkpoint: super::super::ItemCheckpoint<'_>,
    visit: impl for<'v> FnOnce(
        super::AdmittedAnalyze<'v, PackageRunError>,
        Option<&'v fsl_eval::simulation::model::ModelCheckInput<'v>>,
    ) -> R,
) -> Result<R, PackageRunError> {
    let PackageRun {
        package,
        package_bytes,
        supply,
        subject,
        binding,
        items,
        engines,
        limits,
        certification,
        invocation,
        source_observation,
    } = run;
    // The package run's own route: resolution, input preparation and the
    // shared subject admission run under the request's bounds and cancel.
    let root = limits.route_root(cancel);
    let mut exec = root.exec();
    let explicit_items = items.is_some();
    let defaults = items
        .is_none()
        .then(|| default_selections(package, &binding, &subject, &limits, &mut exec))
        .transpose()?;
    let items: &[ItemSelection] = items.or(defaults.as_deref()).unwrap_or_default();
    let hybrid_reader = package.hybrid_reader();
    let named = if let Some((function, call_items)) = call {
        if call_items.len() != items.len() {
            return Err(AnalyzeDocumentError::Fault.into());
        }
        call_items
            .iter()
            .zip(items)
            .map(|(item, selection)| Named::Value {
                index: item.request_index,
                name: function,
                function_name: function,
                selection,
                claim: Some(item.claim.clone()),
                role: Some(filament_contract_model::CheckedOccurrenceRole::Expression),
            })
            .collect()
    } else {
        resolve_names(package, items, &hybrid_reader, &exec)?
    };
    // FR-1044: admit each selected composition's facts before constructing
    // owning worlds, so both reads share the route's bounds and storage.
    let mut facts: BTreeMap<RequestIndex, super::composition_item::CompositionFacts> =
        BTreeMap::new();
    for item in &named {
        poll_package(&exec)?;
        if let Named::Composition {
            index, declaration, ..
        } = item
        {
            facts.insert(
                *index,
                composition_facts(package, declaration, exec.bounds(), exec.builder())?,
            );
        }
    }
    let mut runnable = false;
    let mut whole_package_observation = false;
    for item in &named {
        poll_package(&exec)?;
        runnable |= !matches!(item, Named::Settled(_) | Named::Hybrid { .. });
        whole_package_observation |= matches!(item, Named::Simulation(_));
    }
    let mut protocol_refinements = Vec::new();
    for selected in &named {
        poll_package(&exec)?;
        let Named::Refinement {
            index,
            declaration,
            selection,
            ..
        } = selected
        else {
            continue;
        };
        if !matches!(
            package.package().term(declaration),
            Some(filament_contract_model::CheckedTerm::Refinement {
                protocol: Some(_),
                ..
            })
        ) {
            continue;
        }
        let view = package
            .refinement_with_fairness(declaration)
            .map_err(|refusal| pending_refinement(*index, selection, declaration, refusal.fact))?;
        protocol_refinements.push(view);
    }
    let mut selected_tasks = Vec::new();
    {
        let mut context = fsl_package::input_preparation::InputPreparation::new(
            exec.bounds(),
            exec.builder(),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "task-product-selection",
            },
        );
        for item in &named {
            context.work(1).map_err(|stop| {
                input_refusal(PendingPackageForm::Preparation(Box::new(stop.into())))
            })?;
            if let Named::Schedule {
                declaration,
                ordinal,
                ..
            } = item
            {
                context.storage(1, 0).map_err(|stop| {
                    input_refusal(PendingPackageForm::Preparation(Box::new(stop.into())))
                })?;
                selected_tasks.push((declaration, *ordinal));
            }
        }
    }
    // The input is built only for an item that runs, so a request whose
    // items all settle by name settles as the source route's does.
    let mut input = runnable
        .then(|| {
            PackageModelInput::of_item_inputs_with_hybrid_graph(
                package,
                (!protocol_refinements.is_empty()).then_some(protocol_refinements.as_slice()),
                &selected_tasks,
                binding.packages,
                limits.subject.normalization,
                exec.bounds(),
                exec.builder(),
                &hybrid_reader,
                whole_package_observation,
            )
        })
        .transpose()
        .map_err(input_refusal)?;
    // Component packages below are the already joined views authenticated by
    // the request's own dependency closure; none is joined again.
    drop(selected_tasks);
    let reference_budget = std::sync::Arc::new(
        fsl_eval::simulation::model::ReferenceExecution::new(exec.bounds(), exec.builder()),
    );
    let reference_identity = super::super::reference_output::identity_limits(&limits);
    input = input
        .map(|input| input.with_reference_budget(reference_budget.clone(), reference_identity));
    let mut needed = Vec::new();
    for fact in facts.values() {
        poll_package(&exec)?;
        for identity in fact.guarantee_packages() {
            poll_package(&exec)?;
            needed.push(identity);
        }
    }
    let mut component_packages = Vec::new();
    for (at, artifact) in supply.dependencies.iter().enumerate() {
        poll_package(&exec)?;
        if !needed.contains(&artifact.identity.as_str()) {
            continue;
        }
        let admitted_before = &supply.dependencies[..at];
        let mut component = None;
        for view in package.dependency_views() {
            poll_package(&exec)?;
            if view.package().name() == artifact.identity {
                component = Some(view);
                break;
            }
        }
        let component = component.ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
        component_packages.push(ComponentPackage {
            artifact,
            admitted_before,
            package: component,
        });
    }
    let mut component_inputs = Vec::with_capacity(component_packages.len());
    for component in &component_packages {
        poll_package(&exec)?;
        let input = PackageModelInput::of_item_inputs_cancellable(
            component.package,
            None,
            &[],
            binding.packages,
            limits.subject.normalization,
            reference_budget.bounds(),
            reference_budget.storage(),
        )
        .map_err(input_refusal)?
        .with_reference_budget(reference_budget.clone(), reference_identity);
        component_inputs.push(input);
    }
    let mut registry = Registry::new();
    for descriptor in engines.registrations() {
        poll_package(&exec)?;
        registry
            .register(descriptor.clone())
            .map_err(|_| AnalyzeDocumentError::Fault)?;
    }
    let mut compositions = PackageCompositions {
        exec: &exec,
        limits: &limits,
        registry: &registry,
        subject: &subject,
        dependencies: supply.dependencies,
        components: component_packages
            .iter()
            .zip(&component_inputs)
            .map(|(component, input)| {
                (
                    component.artifact.identity.as_str(),
                    ClaimReads {
                        exec: &exec,
                        package: component.package,
                        input: Some(input),
                        package_bytes: &component.artifact.bytes,
                        supply: fsl_replay::HandoffSupply {
                            dependencies: component.admitted_before,
                            identities: &component.artifact.identity_bytes,
                            equality: Some(&component.artifact.equality_bytes),
                            definition_catalog: supply.definition_catalog,
                        },
                        binding: &binding,
                        limits,
                        subject: &subject,
                        registry: &registry,
                        explicit_items,
                        invocation: invocation.as_ref(),
                        source_observation: source_observation.as_ref(),
                    },
                )
            })
            .collect(),
        routes: BTreeMap::new(),
        inputs: BTreeMap::new(),
        claims: Vec::new(),
    };
    let mut groups = Vec::new();
    let mut composition_claims: Vec<OccurrenceKey> = Vec::new();
    let reads = ClaimReads {
        exec: &exec,
        package,
        input: input.as_ref(),
        package_bytes,
        supply,
        binding: &binding,
        limits,
        subject: &subject,
        registry: &registry,
        explicit_items,
        invocation: invocation.as_ref(),
        source_observation: source_observation.as_ref(),
    };
    let mut resolved = Vec::with_capacity(named.len());
    let mut routes: BTreeMap<RequestIndex, Route<'_>> = BTreeMap::new();
    let mut owners: BTreeMap<OccurrenceKey, Option<String>> = BTreeMap::new();
    let mut clause_claims: Vec<OccurrenceKey> = Vec::new();
    let mut invariant_claims: Vec<OccurrenceKey> = Vec::new();
    let mut graph_claims: Vec<OccurrenceKey> = Vec::new();
    let mut protocol_claims: Vec<OccurrenceKey> = Vec::new();
    let mut value_claims: Vec<OccurrenceKey> = Vec::new();
    let mut hyper_claims: Vec<OccurrenceKey> = Vec::new();
    // Each alias the hyper items name, with its model's identity.
    let mut hyper_subjects = BTreeMap::new();
    let mut relation_claims: Vec<OccurrenceKey> = Vec::new();
    let mut schedule_claims: Vec<OccurrenceKey> = Vec::new();
    let mut probability_claims: Vec<OccurrenceKey> = Vec::new();
    let mut hybrid_items = BTreeMap::new();
    for item in named {
        poll_package(&exec)?;
        match item {
            Named::Hybrid {
                index,
                name,
                selected,
                selection,
            } => match hybrid::resolve(&reads, index, name, &selected, selection)? {
                Resolution::Settled(settled) => resolved
                    .push(selection.settlement(settled, Some(Capability::TemporalSatisfaction))),
                Resolution::Claim(claim, ()) => {
                    owners.insert(
                        claim.item.claim.clone(),
                        Some(selected.model().node.package().to_owned()),
                    );
                    clause_claims.push(claim.item.claim.clone());
                    hybrid_items.insert(index, selected);
                    resolved.push(ResolvedItem::Claim(claim));
                }
            },
            Named::Simulation(item) => resolved.push(ResolvedItem::Simulation(Box::new(item))),
            Named::Composition {
                index, selection, ..
            } => {
                let facts = facts
                    .get(&index)
                    .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
                let selected =
                    super::composition_item::select(&compositions, facts, index, selection);
                if let ResolvedItem::Composition(claim) = &selected.item {
                    composition_claims.push(claim.claim.item.claim.clone());
                }
                resolved.push(selected.item);
                groups.push((index, selected.premises));
            }
            selected => match reads.resolve_named(selected)? {
                Resolution::Settled(settled) => resolved.push(settled),
                Resolution::Claim(claim, route) => {
                    let index = claim.item.request_index;
                    let occurrence = claim.item.claim.clone();
                    match &route {
                        Some(Route::Hyper(subject)) => {
                            hyper_claims.push(occurrence);
                            if claim.item.kind == Capability::TemporalSatisfaction {
                                if let Some(models) = subject.subject_models() {
                                    hyper_subjects.extend(models.clone());
                                }
                            }
                        }
                        Some(Route::Probability) => probability_claims.push(occurrence),
                        Some(
                            Route::Refinement(_) | Route::Relation(_) | Route::OperationContract(_),
                        ) => relation_claims.push(occurrence),
                        Some(Route::Clause { subject, .. }) => {
                            let occurrence = subject.occurrence().clone();
                            owners.insert(
                                occurrence.clone(),
                                owner_of_clause(package, subject.clause()),
                            );
                            clause_claims.push(occurrence);
                        }
                        Some(Route::StateClause) => invariant_claims.push(occurrence),
                        Some(Route::Value(_)) => value_claims.push(occurrence),
                        Some(Route::Schedule(_)) => schedule_claims.push(occurrence),
                        Some(Route::StateGraph(subject)) => {
                            owners.insert(
                                occurrence.clone(),
                                owner_of_graph(package, subject.claim()),
                            );
                            graph_claims.push(occurrence);
                        }
                        Some(Route::ProtocolAnalysis | Route::SuppliedProtocol(_)) => {
                            protocol_claims.push(occurrence)
                        }
                        Some(
                            Route::Deadlock | Route::TimeLock(_) | Route::ProtocolFreedom { .. },
                        )
                        | None => {}
                    }
                    if let Some(route) = route {
                        routes.insert(index, route);
                    }
                    resolved.push(ResolvedItem::Claim(claim));
                }
            },
        }
    }
    if defaults.is_some() {
        resolution_helpers::default_derived_items(items, &mut resolved, &subject);
    }
    // FR-1044: the premise items follow every other item, each resolved
    // over its component package and run on its own route.
    let first = resolved.len();
    let premises =
        super::composition_item::premise_items(&mut compositions, groups, &mut resolved, first)?;
    resolved.extend(premises);
    // FR-173: the request writer adds the deadlock-freedom item of each
    // distinct model subject the hyper items name, after every other item and
    // in alias order, as the source route does.
    for identity in hyper_subjects.values() {
        poll_package(&exec)?;
        let index = RequestIndex::new(resolved.len());
        match reads.hyper_subject_deadlock(index, identity, &resolved)? {
            None => {}
            Some(Resolution::Settled(settled)) => {
                resolved.push(settled.with_settlement_kind(Capability::TemporalSatisfaction))
            }
            Some(Resolution::Claim(claim, ())) => {
                routes.insert(index, Route::Deadlock);
                resolved.push(ResolvedItem::Claim(claim));
            }
        }
    }
    let PackageCompositions {
        routes: premise_routes,
        inputs: premise_inputs,
        claims: premise_claims,
        ..
    } = compositions;
    routes.extend(premise_routes);
    clause_claims.extend(premise_claims);
    let resolved =
        source_availability::settle(resolved, &routes, input.as_ref(), &premise_inputs, &exec)
            .map_err(input_refusal)?;
    let family = |kind: ItemKind, claim: &OccurrenceKey| match kind {
        ItemKind::Formula if composition_claims.contains(claim) => {
            Some(DeclarationFamily::Protocol)
        }
        ItemKind::Formula if probability_claims.contains(claim) => {
            Some(DeclarationFamily::Probabilistic)
        }
        ItemKind::Formula if protocol_claims.contains(claim) => Some(DeclarationFamily::Protocol),
        ItemKind::Formula if value_claims.contains(claim) => Some(DeclarationFamily::Value),
        ItemKind::Formula if schedule_claims.contains(claim) => Some(DeclarationFamily::RealTime),
        ItemKind::Formula if relation_claims.contains(claim) => {
            Some(DeclarationFamily::RelationClaim)
        }
        ItemKind::Formula if invariant_claims.contains(claim) => {
            Some(DeclarationFamily::StateModel)
        }
        ItemKind::Formula => (clause_claims.contains(claim)
            || graph_claims.contains(claim)
            || hyper_claims.contains(claim))
        .then_some(DeclarationFamily::TemporalTrace),
        other => crate::claim_family::kind_family(other),
    };
    let model_input = input.as_ref().map(PackageModelInput::input);
    let mut needs_invocation = false;
    if let Some(model) = model_input.as_ref() {
        for item in &resolved {
            poll_package(&exec)?;
            if let ResolvedItem::Claim(claim) = item {
                let item_kind = match claim.item.form.as_ref() {
                    Some(ItemForm::Temporal(temporal)) => temporal.item_kind,
                    _ => ItemKind::Formula,
                };
                needs_invocation |= super::super::claim_requires_function_invocation(
                    model,
                    &binding,
                    &claim.item,
                    family(item_kind, &claim.item.claim),
                );
            }
        }
    }
    if needs_invocation
        && invocation
            .as_ref()
            .is_none_or(|reference| !reference.is_named())
    {
        return Err(AnalyzeDocumentError::from(if invocation.is_some() {
            super::super::AnalyzeRefusal::InvocationInvalid
        } else {
            super::super::AnalyzeRefusal::InvocationRequired
        })
        .into());
    }
    if needs_invocation
        && source_observation.as_ref().is_none_or(|reference| {
            reference.authority.trim().is_empty() || reference.identity.trim().is_empty()
        })
    {
        return Err(AnalyzeDocumentError::from(if source_observation.is_some() {
            super::super::AnalyzeRefusal::SourceObservationInvalid
        } else {
            super::super::AnalyzeRefusal::SourceObservationRequired
        })
        .into());
    }
    let is_invariant = |claim: &OccurrenceKey| state_clause::is_invariant(input.as_ref(), claim);
    limits
        .engines
        .admit_items(items, &resolved, |_| {
            model_input
                .as_ref()
                .is_some_and(|model| !model.time_sources.is_empty())
        })
        .and_then(|()| limits.engines.admit_resolved_spill(&resolved, is_invariant))
        .map_err(AnalyzeDocumentError::from)?;
    let admit = |item: &mut ClaimItem, exec: &mut EvalContext<'_>| match &model_input {
        Some(model) => super::admit_reductions(model, &binding, &limits, item, exec),
        None => Ok(Ok(())),
    };
    // As the source route's owning model: a clause's `over` object type's
    // package, else the package's one model selection.
    let owner = |claim: &OccurrenceKey| {
        owners
            .get(claim)
            .cloned()
            .unwrap_or_else(|| sole_model(package))
    };
    let Negotiation {
        components: _,
        gates,
        negotiated,
        unrouted_items,
        settled,
        echoes,
        simulations,
    } = negotiate_items(
        resolved,
        negotiate,
        &ItemReads {
            admit: &admit,
            registrations: engines,
            extent: &|item, exec| {
                if matches!(
                    routes.get(&item.request_index),
                    Some(Route::OperationContract(_))
                ) {
                    return Ok(None);
                }
                let owner = if package.package().name() == item.claim.node().package() {
                    Some(package)
                } else {
                    component_packages.iter().find_map(|component| {
                        (component.artifact.identity == item.claim.node().package())
                            .then_some(component.package)
                    })
                };
                let Some(owner) = owner else { return Ok(None) };
                let held = std::ptr::eq(owner, package)
                    .then(|| hybrid_reader.wire())
                    .flatten();
                let (bounds, storage) = (exec.bounds(), exec.builder());
                let stopped = |stop| super::stopped(exec, stop);
                let mut found = None;
                for row in owner.package().requirement_items().iter() {
                    exec.bounds()
                        .poll()
                        .map_err(|stop| super::stopped(exec, stop))?;
                    let same_occurrence = row.occurrence.role.as_wire()
                        == item.claim.origin().role().as_str()
                        && row.occurrence.ordinal == item.claim.origin().ordinal()
                        && serde_json::to_value(row.kind).ok().as_ref()
                            == Some(&json!(capability_wire(item.kind)));
                    if !same_occurrence {
                        continue;
                    }
                    let key = match held {
                        Some(wire) => Some(wire.key(&row.claim, bounds, storage).map_err(
                            |error| match error {
                                fsl_package_base::wire_id::WireIdError::Stopped(stop) => {
                                    stopped(stop)
                                }
                                _ => AnalyzeDocumentError::Fault,
                            },
                        )?),
                        None => owner
                            .node_key(&row.claim, bounds, storage)
                            .map_err(stopped)?,
                    };
                    if key.as_ref() == Some(item.claim.node()) {
                        found = Some(row);
                        break;
                    }
                }
                let Some(row) = found else { return Ok(None) };
                let extent = super::package_value::extent(owner, row, bounds, storage)
                    .map_err(stopped)?
                    .ok_or(AnalyzeDocumentError::Fault)?;
                if item.kind == Capability::OperationContract {
                    super::native_operation_contract_extent(&extent)
                } else {
                    super::native_requirement_extent(&extent)
                }
                .map(Some)
                .map_err(|_| AnalyzeDocumentError::Fault)
            },
            owner: &owner,
            family: &family,
            engines: limits.engines,
            operation,
        },
        &mut exec,
    )?;
    let echoes = super::composition_native::bind_policies(echoes, certification);
    if let Some(model) = model_input.as_ref() {
        // FR-624: the shared subject binding is admitted before any item
        // runs, as on the source route.
        fsl_eval::simulation::model::ModelSystem::new(
            super::super::request::simulation(model, &binding, &limits),
            &mut exec,
        )
        .map_err(|failure| {
            AnalyzeDocumentError::from(super::super::AnalyzeRefusal::Binding(failure))
        })?;
    }
    let selection = super::admitted::selection_facts(&negotiated, &echoes, |claim| {
        !binding.initial.is_empty() && is_invariant(claim)
    });
    let (_, admitted_routes) = negotiated_routes(&negotiated, &unrouted_items, engines);
    let mut has_operation_contract = false;
    for item in &negotiated {
        poll_package(&exec)?;
        has_operation_contract |= item.item.kind == Capability::OperationContract;
    }
    let operation_contract_type_aliases = if has_operation_contract {
        let mut preparation = fsl_package::input_preparation::InputPreparation::new(
            exec.bounds(),
            exec.builder(),
            filament_contract_model::NativeJoinLocus {
                source: filament_contract_model::NativeJoinLocusSource::Package,
                form: "operation-contract-type-name",
            },
        );
        let mut aliases = BTreeMap::new();
        for model in package.model_selections() {
            if let Some(alias) = package
                .alias_for_model(&model.identity, &mut preparation)
                .map_err(|stop| {
                    input_refusal(PendingPackageForm::Preparation(Box::new(stop.into())))
                })?
            {
                preparation
                    .storage(1, (model.identity.len() + alias.len()) as u128)
                    .map_err(|stop| {
                        input_refusal(PendingPackageForm::Preparation(Box::new(stop.into())))
                    })?;
                aliases.insert(model.identity, alias.to_owned());
            }
        }
        aliases
    } else {
        BTreeMap::new()
    };
    let execute = Box::new(|| {
        let mut analyzed = Vec::with_capacity(negotiated.len());
        let work = if let (Some(input), Some(_)) = (input.as_ref(), model_input.as_ref()) {
            // A provider's request over the package carries the admitted bytes
            // and their dependency closure, read once for every item it decides.
            let provider_decides = |item: &NegotiatedItem| {
                (matches!(routes.get(&item.item.request_index), Some(Route::Value(_)))
                    || matches!(&item.item.form, Some(ItemForm::Composition(_))))
                    && item.disposition.target().is_some_and(|backend| {
                        engines
                            .get(backend.id())
                            .is_some_and(|engine| engine.provider().is_some())
                    })
            };
            let mut any_provider = false;
            for item in &negotiated {
                poll_package(&exec)?;
                any_provider |= provider_decides(item);
            }
            let admitted = if any_provider {
                let mut dependencies = Vec::with_capacity(supply.dependencies.len());
                for dependency in supply.dependencies {
                    poll_package(&exec)?;
                    dependencies.push(fsl_replay::HybridProcessDependency {
                        identity: dependency.identity.clone(),
                        package: dependency.bytes.to_vec(),
                    });
                }
                Some(std::sync::Arc::new(
                    crate::provider::AdmittedProviderPackage {
                        name: input.package().package().name().to_owned(),
                        bytes: package_bytes.to_vec(),
                        dependencies,
                    },
                ))
            } else {
                None
            };
            let work = WorkInputs {
                engines,
                exec: &exec,
                admitted,
                input,
                package_bytes,
                supply,
                binding: &binding,
                limits,
                family: &family,
                inputs: &premise_inputs,
                operation_contract_type_aliases: &operation_contract_type_aliases,
                invocation: invocation.as_ref(),
                source_observation: source_observation.as_ref(),
                streamed,
            };
            Some(work)
        } else {
            None
        };
        for item in &negotiated {
            poll_package(&exec)?;
            if let Some(selected) = hybrid_items.get(&item.item.request_index) {
                let wire = hybrid_reader.wire().ok_or(AnalyzeDocumentError::Fault)?;
                analyzed.push(hybrid::item(
                    selected,
                    package_bytes,
                    wire,
                    supply,
                    item,
                    engines,
                    limits,
                )?);
            } else if let Some(work) = &work {
                let route = routes.remove(&item.item.request_index);
                analyzed.push(work.item(route, item, cancel));
            }
        }
        let mut output_admission = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let mut records = super::super::analyze_items_with_diagnostics_and_checkpoint(
            engines,
            analyzed,
            cancel,
            &exec,
            certification,
            limits.diagnostics,
            &mut output_admission,
            checkpoint,
        )
        .map_err(AnalyzeDocumentError::from)?;
        let details = records
            .iter_mut()
            .map(super::super::ItemDetail::of)
            .collect();
        let item_diagnostics = records
            .iter()
            .filter(|record| !record.item_diagnostics.is_empty())
            .map(|record| (record.request_index, record.item_diagnostics.clone()))
            .collect();
        let diagnostics = records
            .iter()
            .filter_map(|record| {
                record
                    .provider_diagnostic
                    .clone()
                    .map(|diagnostic| (record.request_index, *diagnostic))
            })
            .collect();
        let shared_recording_outputs = records
            .iter()
            .filter_map(|record| {
                record
                    .recording_owner
                    .as_ref()
                    .map(|owner| owner.publication.clone())
                    .or_else(|| record.shared_recording_output.clone())
                    .map(|output| (record.request_index, output))
            })
            .collect();
        let protocol_conformance = records
            .iter_mut()
            .filter_map(|record| {
                record
                    .protocol_conformance
                    .take()
                    .map(|output| (record.request_index, *output))
            })
            .collect();
        let diagnostic_items = if limits.diagnostics.is_some() {
            records
                .iter()
                .map(super::super::AnalyzeRecord::diagnostic_context)
                .collect()
        } else {
            Vec::new()
        };
        let (mut records, counterexamples, recording_settlements, precomputed_outcomes) =
            super::super::split_records_over_retaining_with_precomputed(records, None, &exec);
        super::gate_compositions(&mut records, &gates);
        let (targets, item_routes) = negotiated_routes(&negotiated, &unrouted_items, engines);
        let mut simulated = Vec::new();
        if let Some(model) = model_input.as_ref() {
            for item in &simulations {
                poll_package(&exec)?;
                match super::super::simulation_item::simulate(
                    model,
                    &binding,
                    &limits,
                    item,
                    cancel,
                    &mut output_admission,
                ) {
                    Ok(written) => simulated.push(written),
                    Err(super::super::simulation_item::SimulationFault::NativeConstruction(
                        outcome,
                    )) => return Err(AnalyzeDocumentError::NativeConstruction(Box::new(outcome)).into()),
                    Err(super::super::simulation_item::SimulationFault::NativeConstructionShared(
                        outcome,
                    )) => return Err(AnalyzeDocumentError::NativeConstructionShared(outcome).into()),
                    Err(super::super::simulation_item::SimulationFault::Binding(failure)) => {
                        return Err(AnalyzeDocumentError::from(
                            super::super::AnalyzeRefusal::Binding(failure),
                        )
                        .into());
                    }
                    Err(super::super::simulation_item::SimulationFault::ReferenceOutput(cause)) => {
                        return Err(AnalyzeDocumentError::ReferenceOutput(cause).into());
                    }
                    Err(super::super::simulation_item::SimulationFault::OutputAdmission(failure)) => {
                        return Err(AnalyzeDocumentError::OutputAdmission(failure).into());
                    }
                    Err(super::super::simulation_item::SimulationFault::CauseCodec(error)) => {
                        return Err(AnalyzeDocumentError::CauseCodec(error).into());
                    }
                    Err(super::super::simulation_item::SimulationFault::IncompleteProjection(state)) => {
                        return Err(AnalyzeDocumentError::IncompleteProjection(state).into());
                    }
                    Err(super::super::simulation_item::SimulationFault::IncompleteProjectionAllocation { requested }) => {
                        return Err(AnalyzeDocumentError::IncompleteProjectionAllocation { requested }.into());
                    }
                    Err(super::super::simulation_item::SimulationFault::IncompleteProjectionCapacity { requested }) => {
                        return Err(AnalyzeDocumentError::IncompleteProjectionCapacity { requested }.into());
                    }
                    Err(super::super::simulation_item::SimulationFault::Fault) => {
                        return Err(AnalyzeDocumentError::Fault.into());
                    }
                }
            }
        }
        let read_graph = |bytes: &[u8]| {
            use fsl_package_base::wire_id::BoundedWireGraphError;
            match super::super::DocumentGraphs::of_bytes(
                bytes,
                super::super::reference_output::identity_limits(&limits),
                exec.bounds(),
                exec.builder(),
            ) {
                Ok(graph) => Ok(Ok(graph)),
                Err(BoundedWireGraphError::Graph(error)) => Ok(Err(
                    super::super::GraphUnavailable::Unreadable(error.to_string()),
                )),
                Err(BoundedWireGraphError::Stop(stop)) => Err(super::stopped(&exec, stop)),
            }
        };
        let own = match hybrid_reader.wire() {
            Some(wire) => Ok(std::borrow::Cow::Borrowed(wire)),
            None => read_graph(package_bytes)?.map(std::borrow::Cow::Owned),
        };
        // Only composition items write ids from retained component packages.
        let dependencies = if facts.is_empty() {
            BTreeMap::new()
        } else {
            supply
                .dependencies
                .iter()
                .map(|artifact| Ok((artifact.identity.clone(), read_graph(&artifact.bytes)?)))
                .collect::<Result<_, AnalyzeDocumentError>>()?
        };
        Ok(write_run(
            SettledParts {
                output_admission,
                recording_settlements,
                shared_recording_outputs,
                records,
                diagnostic_items,
                counterexamples,
                details,
                diagnostics,
                item_diagnostics,
                protocol_conformance,
                precomputed_outcomes,
                graphs: SettlementGraphs {
                    own,
                    unavailable_nodes: BTreeMap::new(),
                    dependencies,
                },
            },
            settled,
            &echoes,
            &targets,
            &item_routes,
            &simulated,
            engines,
            operation,
            &limits,
            input.as_ref().map(|input| {
                (
                    fsl_replay_base::certificate::subject::vocabulary::SubjectPackage::Package(
                        input,
                    ),
                    &binding,
                )
            }),
            model_input
                .as_ref()
                .and_then(|input| input.reference_budget())
                .map(|(budget, limits)| (std::sync::Arc::clone(budget), limits))
                .as_ref(),
            Some(&exec),
        )?)
    });
    Ok(visit(
        super::AdmittedAnalyze::new(
            super::AnalyzeSelection {
                registry: &registry,
                emission: None,
                selected: selection.selected,
                requests: selection.requests,
                claim_names: selection.claim_names,
                routes: admitted_routes,
                required: selection.required,
                reference_budget: Some((
                    std::sync::Arc::clone(&reference_budget),
                    reference_identity,
                )),
                cancel: Some(cancel.clone()),
                source_owner: None,
                admitted_owner: Some(package),
                certification,
            },
            execute,
        ),
        model_input.as_ref(),
    ))
}

/// The model package owning a temporal clause: its `over` object type's
/// package, else the package's one model selection.
fn owner_of_clause(
    package: &BarePackage<'_>,
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> Option<String> {
    match &clause.over().1 {
        filament_exact::ValueType::Reference(object_type) => {
            Some(object_type.original().package().to_owned())
        }
        _ => sole_model(package),
    }
}

/// The model package owning a state-graph claim: its `over` object type's
/// package, else the package's one model selection.
fn owner_of_graph(
    package: &BarePackage<'_>,
    claim: &filament_checked::model::state_graph::CheckedStateGraphClaim,
) -> Option<String> {
    match claim.over() {
        Some(over) => Some(over.object().original().package().to_owned()),
        None => sole_model(package),
    }
}

/// Whether the package node `node` is a `claim`/`state_graph` node (FR-410).
#[ix_trace_rs::string_edge]
fn is_state_graph(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<bool, PackageRunError> {
    for candidate in &view.package().resolved_graph().nodes {
        poll_package(exec)?;
        if candidate.node_id == *node {
            return Ok(&*candidate.node_tag
                == filament_contract_model::CheckedNodeTag::Claim.as_wire()
                && candidate.semantic_form.as_ref()
                    == filament_contract_model::ClaimForm::StateGraph.as_wire());
        }
    }
    Ok(false)
}

/// The package's one model selection, when it has exactly one.
fn sole_model(package: &BarePackage<'_>) -> Option<String> {
    match AnalysisView::model_selections(package).as_slice() {
        [selection] => Some(selection.identity.clone()),
        _ => None,
    }
}

fn poll_package(exec: &EvalContext<'_>) -> Result<(), PackageRunError> {
    exec.bounds()
        .poll()
        .map_err(|stop| PackageRunError::from(super::stopped(exec, stop)))
}

/// FR-850 "Building the analysis input": each item resolved by name against
/// the package, read only through the view (FR-940). A temporal clause is
/// named by its `temporal_clause_names` row; a derived deadlock-freedom item
/// by the identity of the model selection the package records. A name
/// neither carries settles `invalid-request` `invalid_capability`/
/// `unknown-claim` as the source route settles it, but only when the
/// package holds no claim whose name it does not carry (an `invariant`
/// state clause, a refinement, a state-graph claim) and no component
/// composition, which only the default items select over a package yet: the
/// name could be that claim's or composition's. A named composition resolves
/// through the same admitted facts as a default composition (FR-1044).
#[ix_trace_rs::string_edge]
#[implements("FR-940-AC-54")]
#[implements("FR-940-AC-57")]
#[implements("FR-1048-AC-4")]
#[implements("FR-940-AC-64")]
#[implements("FR-940-AC-6", "FR-850-AC-9")]
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
#[implements("FSpec-FR-521-AC-2", "FR-622-AC-3")]
fn resolve_names<'s>(
    view: &BarePackage<'_>,
    selections: &'s [ItemSelection],
    hybrid_reader: &fsl_package::PackageHybridReader<'_>,
    exec: &EvalContext<'_>,
) -> Result<Vec<Named<'s>>, PackageRunError> {
    let clauses = view.clause_names();
    let declared = view.declared_names();
    let unnamed = !view.unnamed_claims().is_empty();
    let models: Vec<String> = view
        .model_selections()
        .into_iter()
        .map(|selection| selection.identity)
        .collect();
    let mut named = Vec::with_capacity(selections.len());
    for selection in selections {
        poll_package(exec)?;
        let index = RequestIndex::new(named.len());
        let unknown_kind = selection
            .kind
            .as_deref()
            .is_some_and(|label| capability_from_wire(label).is_err());
        let selected_hybrid = if unknown_kind {
            None
        } else {
            hybrid::select(hybrid_reader, exec, selection)?
        };
        if let Some(item) =
            selection.recording_refusal(index, selection_on_each(view, selection)?, |name| {
                resolution_helpers::temporal_declaration(view, name)
            })
        {
            named.push(Named::Settled(item));
            continue;
        }
        let resolved = (|| {
            let pending = |family| {
                PackageRunError::Pending(Box::new(PendingPackageFamily {
                    item: Some(PendingPackageItem::selected(index, selection, family)),
                    note: None,
                    family,
                    node: None,
                }))
            };
            let item_kind = selection
                .temporal
                .as_ref()
                .and_then(|temporal| temporal.item_kind)
                .map(super::ItemKindSelection::kind);
            let loop_item = matches!(
                item_kind,
                Some(ItemKind::LoopInvariant | ItemKind::LoopTermination)
            );
            if loop_item {
                let Some(name) = selection.claim.as_deref() else {
                    return Ok(Named::Settled(unknown_claim(index, "")));
                };
                if let Some(protocol) = protocol_proof_repeat_name(view, name, exec)? {
                    return Ok(Named::ProtocolFreedom {
                        index,
                        name,
                        protocol,
                        selection,
                    });
                }
            }
            let Some(name) = selection.claim.as_deref() else {
                if let (Some(super::SIMULATION_KIND), Some(settings)) =
                    (selection.kind.as_deref(), selection.simulation.as_ref())
                {
                    return Ok(Named::Simulation(super::super::SimulationItem {
                        index,
                        settings: settings.clone(),
                        subject: selection
                            .temporal
                            .as_ref()
                            .and_then(|temporal| temporal.subject.clone()),
                    }));
                }
                return Err(pending(PendingFamily::Simulation));
            };
            let derived = item_kind.is_some_and(|kind| kind != ItemKind::Formula);
            // FR-940-AC-64: a `composition` request over a claim that is not a
            // composition cannot be serialized as a typed composition item, so
            // it settles `inapplicable-kind` at name resolution, as the source
            // route does before it builds the request echo.
            let composition_kind =
                selection.kind.as_deref() == Some(capability_wire(Capability::Composition));
            let inapplicable = |family| {
                Named::Settled(super::inapplicable_kind(
                    index,
                    Some(name),
                    Capability::Composition,
                    Some(family),
                ))
            };
            let protocol = if matches!(
                selection.kind.as_deref(),
                Some("local-projection" | "realizability" | "finite-replay" | "global-conformance")
            ) || (item_kind == Some(ItemKind::DeadlockFreedom)
                && selection.kind.as_deref()
                    == Some(capability_wire(Capability::TemporalSatisfaction)))
            {
                match view.protocol_execution_named(name) {
                    Ok(form) => form.is_some(),
                    Err(fsl_package::protocol_view::ViewRefusal::MalformedMember {
                        node,
                        member: "operator",
                    }) => {
                        let mut detail = Map::new();
                        detail.insert("fact".to_owned(), json!("operator"));
                        detail.insert("node".to_owned(), json!(node));
                        return Ok(Named::Settled(ResolvedItem::Settled {
                            claim_name: Some(name.to_owned()),
                            scoped: false,
                            record: Box::new(TerminalRecord::disposition_unsupported(
                                index,
                                CatalogCode::new("unsupported_construct", "not-yet-implemented"),
                                detail,
                            )),
                        }));
                    }
                    Err(_) => return Err(PackageRunError::from(AnalyzeDocumentError::Fault)),
                }
            } else {
                false
            };
            if matches!(
                selection.kind.as_deref(),
                Some("finite-replay" | "global-conformance")
            ) && protocol
            {
                return Ok(Named::SuppliedProtocol {
                    index,
                    name,
                    selection,
                });
            }
            if matches!(
                selection.kind.as_deref(),
                Some("local-projection" | "realizability")
            ) && protocol
            {
                return Ok(Named::ProtocolAnalysis {
                    index,
                    name,
                    selection,
                });
            }
            if item_kind == Some(ItemKind::DeadlockFreedom)
                && selection.kind.as_deref()
                    == Some(capability_wire(Capability::TemporalSatisfaction))
                && protocol
            {
                return Ok(Named::ProtocolFreedom {
                    index,
                    name,
                    protocol: name.to_owned(),
                    selection,
                });
            }
            if item_kind == Some(ItemKind::RaceFreedom) {
                if view.protocol_execution_named(name).ok().flatten().is_some() {
                    return Ok(Named::ProtocolFreedom {
                        index,
                        name,
                        protocol: name.to_owned(),
                        selection,
                    });
                }
                if let Some(protocol) = protocol_parallel_name(view, name) {
                    return Ok(Named::ProtocolFreedom {
                        index,
                        name,
                        protocol,
                        selection,
                    });
                }
            }
            if unknown_kind && !derived && hybrid::names_hybrid(hybrid_reader, exec, name)? {
                return Ok(Named::Settled(invalid_kind(
                    index,
                    Some(name),
                    "unknown-kind",
                )));
            }
            if let Some(selected) = selected_hybrid {
                if !derived && !composition_kind {
                    return match selected {
                        Ok(selected) => Ok(Named::Hybrid {
                            index,
                            name,
                            selected,
                            selection,
                        }),
                        Err(failure) => {
                            Ok(Named::Settled(hybrid::unsupported(index, name, failure)))
                        }
                    };
                }
            }
            let mut clause = None;
            for row in &clauses {
                poll_package(exec)?;
                if row.name.as_ref() == name {
                    clause = Some(row);
                    break;
                }
            }
            if let Some(row) = clause {
                if derived && !loop_item {
                    return Ok(Named::Settled(unknown_claim(index, name)));
                }
                if composition_kind {
                    return Ok(inapplicable(DeclarationFamily::TemporalTrace));
                }
                let key = clause_declaration_key(view, &row.declaration, exec)?
                    .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
                // W58: the declaration is its own `claim` occurrence of a
                // node structurally equal clauses may share.
                let claim = super::occurrence_key(key, "claim", row.occurrence, exec)
                    .map_err(|stop| PackageRunError::from(super::stopped(exec, stop)))?;
                return Ok(Named::Clause {
                    index,
                    name,
                    claim,
                    selection,
                });
            }
            if loop_item {
                let mut model_selected = false;
                for identity in &models {
                    poll_package(exec)?;
                    if identity == name {
                        model_selected = true;
                        break;
                    }
                }
                if !model_selected {
                    return Ok(Named::Settled(unknown_claim(index, name)));
                }
            }
            // FR-850-AC-7, FR-940-AC-7: any other claim by its `claim_names`
            // row. An `invariant` state clause runs over the package route's
            // input; a claim of another family has no package form yet.
            if let Some(found) = view.claim_name(name) {
                // FR-1044: a named component composition runs the source
                // route's composition analysis over the package's admitted
                // composition facts, whether selected or defaulted.
                if !derived
                    && selection.kind.as_deref() == Some(capability_wire(Capability::Composition))
                    && is_component_composition(view, &found.declaration, exec)?
                {
                    return Ok(Named::Composition {
                        index,
                        declaration: found.declaration,
                        selection,
                    });
                }
                if matches!(
                    view.package().term(&found.declaration),
                    Some(filament_contract_model::CheckedTerm::Refinement { .. })
                ) {
                    // Derived deadlock and time-lock items name a model alias,
                    // not a refinement declaration, as on the source route.
                    if matches!(
                        item_kind,
                        Some(ItemKind::DeadlockFreedom | ItemKind::TimeLockFreedom)
                    ) {
                        return Ok(Named::Settled(unknown_claim(index, name)));
                    }
                    if composition_kind {
                        return Ok(inapplicable(DeclarationFamily::RelationClaim));
                    }
                    return Ok(Named::Refinement {
                        index,
                        name,
                        declaration: found.declaration,
                        selection,
                    });
                }
                if derived {
                    return Err(pending(PendingFamily::Derived));
                }
                let mut probabilistic = false;
                for node in &view.package().resolved_graph().nodes {
                    poll_package(exec)?;
                    if node.node_id == found.declaration
                        && node.semantic_form.as_ref()
                            == filament_contract_model::ClaimForm::ProbabilisticClaim.as_wire()
                    {
                        probabilistic = true;
                        break;
                    }
                }
                if probabilistic {
                    if composition_kind {
                        return Ok(inapplicable(DeclarationFamily::Probabilistic));
                    }
                    return Ok(Named::Probability {
                        index,
                        name,
                        declaration: found.declaration,
                        ordinal: found.occurrence.ordinal,
                        selection,
                    });
                }
                let mut relation = false;
                for node in &view.package().resolved_graph().nodes {
                    poll_package(exec)?;
                    if node.node_id == found.declaration && node.step_relation_body().is_some() {
                        relation = true;
                        break;
                    }
                }
                if relation {
                    if composition_kind {
                        return Ok(inapplicable(DeclarationFamily::RelationClaim));
                    }
                    return Ok(Named::Relation {
                        index,
                        name,
                        declaration: found.declaration,
                        ordinal: found.occurrence.ordinal,
                        selection,
                    });
                }
                let mut hyperproperty = false;
                for node in &view.package().resolved_graph().nodes {
                    poll_package(exec)?;
                    if node.node_id == found.declaration
                        && &*node.node_tag
                            == filament_contract_model::CheckedNodeTag::Claim.as_wire()
                        && node.semantic_form.as_ref()
                            == filament_contract_model::ClaimForm::Hyperproperty.as_wire()
                    {
                        hyperproperty = true;
                        break;
                    }
                }
                if hyperproperty {
                    if composition_kind {
                        return Ok(inapplicable(DeclarationFamily::TemporalTrace));
                    }
                    return Ok(Named::Hyper {
                        index,
                        name,
                        declaration: found.declaration,
                        ordinal: found.occurrence.ordinal,
                        selection,
                    });
                }
                if is_schedulability(view, &found.declaration, exec)? {
                    if composition_kind {
                        // The source route settles a schedulability claim without a family.
                        return Ok(Named::Settled(invalid_kind(
                            index,
                            Some(name),
                            "inapplicable-kind",
                        )));
                    }
                    return Ok(Named::Schedule {
                        index,
                        name,
                        declaration: found.declaration,
                        ordinal: found.occurrence.ordinal,
                        selection,
                    });
                }
                if is_state_graph(view, &found.declaration, exec)? {
                    if composition_kind {
                        return Ok(inapplicable(DeclarationFamily::TemporalTrace));
                    }
                    return Ok(Named::StateGraph {
                        index,
                        name,
                        declaration: found.declaration,
                        ordinal: found.occurrence.ordinal,
                        selection,
                    });
                }
                if !is_state_clause(view, &found.declaration, exec)? {
                    return Err(pending(declaration_pending_family(
                        view,
                        &found.declaration,
                    )));
                }
                if composition_kind {
                    return Ok(inapplicable(DeclarationFamily::StateModel));
                }
                return Ok(Named::StateClause {
                    index,
                    name,
                    declaration: found.declaration,
                    ordinal: found.occurrence.ordinal,
                    selection,
                });
            }
            let function = view.value_function(name).map(|function| function.node);
            let declaration = if let Some(function) = function.as_ref() {
                Some(function)
            } else {
                let mut declared_declaration = None;
                for (declared_name, declaration) in &declared {
                    poll_package(exec)?;
                    if declared_name == name {
                        declared_declaration = Some(*declaration);
                        break;
                    }
                }
                declared_declaration
            };
            if let Some(declaration) = declaration {
                if !derived
                    && selection.kind.as_deref() == Some(capability_wire(Capability::ValueValidity))
                {
                    return Ok(Named::Value {
                        index,
                        name,
                        function_name: name,
                        selection,
                        claim: None,
                        role: None,
                    });
                }
                return Err(pending(declaration_pending_family(view, declaration)));
            }
            if derived {
                let mut selected = false;
                for identity in &models {
                    poll_package(exec)?;
                    if identity == name {
                        selected = true;
                        break;
                    }
                }
                return match (item_kind, selected) {
                    (
                        Some(
                            kind @ (ItemKind::DeadlockFreedom
                            | ItemKind::TimeLockFreedom
                            | ItemKind::RaceFreedom
                            | ItemKind::LoopInvariant
                            | ItemKind::LoopTermination),
                        ),
                        true,
                    ) => Ok(Named::Deadlock {
                        index,
                        name,
                        kind,
                        selection,
                    }),
                    (_, true) => Err(pending(PendingFamily::Derived)),
                    (_, false) => Ok(Named::Settled(model_alias(index, name, &models))),
                };
            }
            if unnamed {
                return Err(pending(PendingFamily::UnnamedClaim));
            }
            Ok(Named::Settled(unknown_claim(index, name)))
        })()?;
        match resolved {
            Named::Settled(settled) => {
                named.push(Named::Settled(selection.early_settlement(settled)))
            }
            Named::Refinement {
                name,
                declaration,
                selection,
                ..
            } if selection.kind.as_deref()
                == Some(capability_wire(Capability::OperationContract)) =>
            {
                let occurrences = super::package_operation_contract_simulation_occurrences(
                    view,
                    &declaration,
                    exec,
                )?
                .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
                for occurrence in occurrences {
                    let index = RequestIndex::new(named.len());
                    named.push(Named::RefinementOperationContract {
                        index,
                        name,
                        declaration: declaration.clone(),
                        occurrence,
                        selection,
                    });
                }
            }
            other => named.push(other),
        }
    }
    Ok(named)
}

fn selection_on_each(
    view: &BarePackage<'_>,
    selection: &ItemSelection,
) -> Result<Option<bool>, PackageRunError> {
    if selection.recording.is_some()
        || selection.execution_instance.is_some()
        || selection.workflow_bindings.is_some()
    {
        match selection.claim.as_deref() {
            Some(name) => recording_activation(view, name),
            None => Ok(None),
        }
    } else {
        Ok(None)
    }
}

fn protocol_member<'a>(
    term: &'a fsl_package::CheckedTerm,
    selected: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<&'a fsl_package::CheckedTerm>, PackageRunError> {
    use fsl_package::CheckedTerm;
    let terms = match term {
        CheckedTerm::Application { arguments, .. } => arguments,
        CheckedTerm::Aggregate { members, .. } => members,
        _ => return Ok(None),
    };
    for term in terms {
        poll_package(exec)?;
        if let CheckedTerm::Binding { name, value, .. } = term {
            if &**name == selected {
                return Ok(Some(&**value));
            }
        }
    }
    Ok(None)
}

/// Resolve an admitted repeat with checker premises, independently of their value form.
#[implements("FR-1048-AC-4")]
fn protocol_proof_repeat_name(
    view: &dyn AnalysisView,
    name: &str,
    exec: &EvalContext<'_>,
) -> Result<Option<String>, PackageRunError> {
    let Some((protocol, path)) = name.split_once("::") else {
        return Ok(None);
    };
    let Some(form) = view.protocol_execution_named(protocol).ok().flatten() else {
        return Ok(None);
    };
    let mut repeat = None;
    for control in &form.controls {
        poll_package(exec)?;
        if control.operation == fsl_package::protocol_view::ControlOperation::Repeat
            && control.path.join("::") == path
        {
            repeat = Some(control);
            break;
        }
    }
    let Some(repeat) = repeat else {
        return Ok(None);
    };
    let Some(proof) = protocol_member(&repeat.node.body, "proof", exec)? else {
        return Ok(None);
    };
    if protocol_member(proof, "invariant", exec)?.is_none() {
        return Ok(None);
    }
    if protocol_member(proof, "variant", exec)?.is_none() {
        return Ok(None);
    }
    Ok(Some(protocol.to_owned()))
}

/// The checked protocol binding carried by an item subject, if it is a
/// protocol subject. `None` distinguishes a model subject; malformed
/// capacities or role bindings name the member for the request's ordinary
/// invalid-value disposition.
#[implements("FR-1050-AC-8", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
fn protocol_binding(
    subject: &SubjectSelection,
    input: &PackageModelInput<'_>,
) -> Result<Option<ProtocolBinding>, super::ProtocolBindingRefusal> {
    let Some(selection) = subject.protocol.as_ref() else {
        return Ok(None);
    };
    selection
        .validate_quire_assignments()
        .map_err(|_| super::ProtocolBindingRefusal::Member("subject.protocol.roles"))?;
    let capacities = selection
        .capacity_bindings()
        .map_err(super::ProtocolBindingRefusal::Capacity)?;
    let memory: Vec<_> = subject
        .memory
        .iter()
        .filter(|entry| entry.parallel.split("::").next() == Some(selection.protocol.as_str()))
        .cloned()
        .collect();
    let effective = input
        .package()
        .protocol_execution_named(&selection.protocol)
        .ok()
        .flatten()
        .and_then(|form| {
            fsl_eval::simulation::protocol::ResolvedMemory::resolve_package(&form, &memory).ok()
        })
        .map(|resolved| {
            resolved
                .parallels()
                .iter()
                .map(|parallel| (parallel.parallel.clone(), parallel.model))
                .collect()
        })
        .unwrap_or_default();
    Ok(Some(ProtocolBinding {
        protocol: selection.protocol.clone(),
        over: selection.over.as_ref().map(|over| {
            (
                over.reference.population.to_string(),
                over.reference.key.clone(),
            )
        }),
        roles: selection
            .roles
            .iter()
            .filter(|(_, selection)| {
                selection
                    .quire_assignment
                    .as_ref()
                    .is_none_or(|assignment| {
                        assignment.classification
                            == super::super::document::AssignmentClassification::Effective
                    })
            })
            .map(|(role, binding)| RoleBinding {
                role: role.clone(),
                model: binding.selection.clone(),
            })
            .collect(),
        quire_assignments: selection
            .roles
            .iter()
            .filter_map(|(role, selection)| {
                Some(super::super::request::QuireRoleAssignmentBinding {
                    role: role.clone(),
                    expected_role_spec: selection.expected_role_spec.clone()?,
                    selected_scope: selection.selected_scope.clone()?,
                    assignment: selection.quire_assignment.clone()?,
                })
            })
            .collect(),
        capacities,
        memory,
        effective,
    }))
}

/// Whether the package node `node` names a state clause. The kind determines
/// whether FR-489 routes it to `contract-checker` or EN-1.
#[ix_trace_rs::string_edge]
fn is_state_clause(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<bool, PackageRunError> {
    for candidate in &view.package().resolved_graph().nodes {
        poll_package(exec)?;
        if candidate.node_id == *node {
            return Ok(candidate.semantic_form.as_ref()
                == filament_contract_model::StateForm::StateClause.as_wire());
        }
    }
    Ok(false)
}

/// FR-850: a derived item whose `claim` names no claim row and no model
/// identity the package records settles `invalid-request`
/// `invalid_capability`/`model-alias`, naming the claim and every recorded
/// identity in model-selection order.
fn model_alias(index: RequestIndex, name: &str, identities: &[String]) -> ResolvedItem {
    let mut detail = Map::new();
    detail.insert("name".to_owned(), json!(name));
    detail.insert("identities".to_owned(), json!(identities));
    ResolvedItem::Settled {
        claim_name: Some(name.to_owned()),
        scoped: false,
        record: Box::new(TerminalRecord::disposition_invalid_request(
            index,
            CatalogCode::new("invalid_capability", "model-alias"),
            detail,
        )),
    }
}

/// What a resolved claim reads beside its name.
enum Resolution<R> {
    Settled(ResolvedItem),
    Claim(Box<ResolvedClaim>, R),
}

/// What the package route's claim resolution reads.
struct ClaimReads<'e, 'r, 'a> {
    /// The run's execution context: the bounds and storage owner every
    /// identity the resolution builds is retained under.
    exec: &'e EvalContext<'e>,
    package: &'a BarePackage<'a>,
    input: Option<&'r PackageModelInput<'a>>,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    binding: &'r SubjectBinding<'a>,
    limits: AnalyzeLimits,
    subject: &'r SubjectSelection,
    registry: &'r Registry,
    explicit_items: bool,
    invocation: Option<&'r filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<&'r fsl_semantics::model::observation::DocumentRef>,
}

impl<'r, 'a: 'r> ClaimReads<'_, 'r, 'a> {
    /// The run's stop for a kernel `stop` under this route.
    fn stopped(&self, stop: filament_exact::Stop) -> PackageRunError {
        super::stopped(self.exec, stop).into()
    }

    /// The run's stop for a shared resolver's stopped selection: its kernel
    /// stop, else the route's own stop.
    fn expansion_stopped(&self, stop: fsl_eval::simulation::ExpansionStop) -> PackageRunError {
        match stop.kernel {
            Some(kernel) => self.stopped(*kernel),
            None => self.refused(),
        }
    }

    /// The error for a read whose refusal carries no stop of its own: the
    /// route's stop when the route has stopped, else a fault.
    fn refused(&self) -> PackageRunError {
        match self.exec.poll() {
            Err(record) => AnalyzeDocumentError::Stopped(record).into(),
            Ok(()) => AnalyzeDocumentError::Fault.into(),
        }
    }

    /// The key of `node` in the selected package, retained under the route.
    fn node_key(
        &self,
        node: &CheckedNodeId,
    ) -> Result<Option<filament_exact::NodeKey>, PackageRunError> {
        self.package
            .node_key(node, self.exec.bounds(), self.exec.builder())
            .map_err(|stop| self.stopped(stop))
    }

    /// The `role` occurrence `ordinal` of `node`, retained under the route.
    fn occurrence_key(
        &self,
        node: filament_exact::NodeKey,
        role: &str,
        ordinal: u64,
    ) -> Result<OccurrenceKey, PackageRunError> {
        super::occurrence_key(node, role, ordinal, self.exec).map_err(|stop| self.stopped(stop))
    }

    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    #[implements("FR-940-AC-57")]
    fn refinement_operation_contract(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        occurrence: OccurrenceKey,
        selection: &ItemSelection,
    ) -> Result<Resolution<PackageOperationContractInput<'r>>, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        if self.node_key(declaration)?.as_ref() != Some(occurrence.node())
            || !matches!(
                self.package.package().term(declaration),
                Some(filament_contract_model::CheckedTerm::Refinement { .. })
            )
        {
            return Err(fault());
        }
        let role = [
            filament_contract_model::CheckedOccurrenceRole::Declaration,
            filament_contract_model::CheckedOccurrenceRole::Generated,
        ]
        .into_iter()
        .find(|role| role.as_wire() == occurrence.origin().role().as_str());
        let input = match role {
            Some(filament_contract_model::CheckedOccurrenceRole::Declaration)
                if occurrence.origin().ordinal() == 0 =>
            {
                PackageOperationContractInput::not_step_simulatable(occurrence.clone())
            }
            Some(filament_contract_model::CheckedOccurrenceRole::Generated) => {
                let input = self.input.ok_or_else(fault)?;
                let abstract_initial = selection
                    .temporal
                    .as_ref()
                    .and_then(|temporal| temporal.abstract_subject.as_ref())
                    .map(|subject| {
                        subject
                            .initial_states
                            .iter()
                            .map(super::DocumentSelection::reference)
                            .collect()
                    })
                    .unwrap_or_default();
                PackageOperationContractInput::simulation(
                    self.package,
                    input,
                    declaration,
                    occurrence.clone(),
                    abstract_initial,
                    self.limits.position_limit,
                    self.exec,
                )
                .map_err(|stop| self.stopped(stop))?
                .map_err(|_| fault())?
            }
            _ => return Err(fault()),
        };
        let extent = input.extent().unwrap_or(ExtentClassification::Bounded);
        let (claim, simulation) = input.into_parts();
        let claim = claim.map_err(|_| fault())?;
        if role == Some(filament_contract_model::CheckedOccurrenceRole::Declaration)
            && (claim.bound
                || !matches!(
                    claim.target,
                    fsl_replay::contract_check::ContractSubject::NotStepSimulable
                ))
        {
            return Err(fault());
        }
        let input = match simulation {
            Some(simulation) => PackageOperationContractInput::Simulation {
                claim: Ok(claim),
                simulation,
                extent,
            },
            None => PackageOperationContractInput::NotStepSimulatable(claim),
        };
        let kind = match selection.kind.as_deref() {
            Some(label) => capability_from_wire(label).map_err(|_| fault())?,
            None => Capability::OperationContract,
        };
        if kind != Capability::OperationContract {
            return Err(fault());
        }
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let candidates = tie(
            self.registry.candidates(kind, named.as_ref()),
            kind,
            named.as_ref(),
        );
        let own_subject = self.own_subject(index, selection)?;
        let mut routing_selection = selection.clone();
        if let Some(temporal) = routing_selection.temporal.as_mut() {
            temporal.abstract_subject = None;
        }
        let item = ClaimItem {
            request_index: index,
            claim: occurrence,
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: Some(ItemForm::Temporal(temporal_settings(
                &selection.temporal.clone().unwrap_or_default(),
            ))),
        };
        let unrouted = routing_selection.unrouted_beyond_sampling()
            || reads_no_clocks(&routing_selection)
            || !own_subject.same_model(self.subject);
        let resolved = ResolvedClaim {
            item,
            claim_name: name.to_owned(),
            candidates,
            subject: own_subject,
            unrouted,
        };
        Ok(Resolution::Claim(Box::new(resolved), input))
    }

    #[implements("FR-940-AC-81")]
    fn refinement(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        selection: &ItemSelection,
    ) -> Result<Resolution<Box<PackageRefinementSubject<'r>>>, PackageRunError> {
        use filament_contract_model::{
            CapabilityKind, DomainKey as WireDomain, DomainKind as WireKind, RequirementExtent,
        };
        use filament_semantic_value::bound::DomainKey;
        use fsl_foundation::bound::DomainKind;
        use fsl_semantics::family::{ClaimExtent, Requirements};
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let pending = |fact| pending_refinement(index, selection, declaration, fact);
        let input = self.input.ok_or_else(fault)?;
        let package = input.package();
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let key = package
            .node_key(declaration, bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim = OccurrenceKey::declaration(key.clone(), bounds, storage)
            .map_err(|stop| self.stopped(stop))?;
        let recorded = package
            .package()
            .requirement_items()
            .iter()
            .find(|row| {
                row.claim == *declaration
                    && row.occurrence.role
                        == filament_contract_model::CheckedOccurrenceRole::Declaration
                    && row.occurrence.ordinal == 0
                    && row.kind == CapabilityKind::TemporalSatisfaction
            })
            .ok_or_else(|| pending("refinement requirement record"))?;
        let extent = match &recorded.extent {
            RequirementExtent::Unbounded(domains)
                if matches!(domains.as_slice(),
                [(WireDomain::Node { node, path }, WireKind::InfiniteTrace)] if node == declaration && path.is_empty()) =>
            {
                ClaimExtent::from_domains(
                    [(
                        DomainKey::Node {
                            node: key.clone(),
                            path: Vec::new(),
                        },
                        DomainKind::InfiniteTrace,
                    )]
                    .into_iter()
                    .collect(),
                )
            }
            _ => return Err(pending("refinement requirement extent")),
        };
        let subject = PackageRefinementSubject::new(
            input,
            declaration,
            self.binding.clone(),
            self.limits,
            claim.clone(),
            self.exec.bounds(),
            self.exec.builder(),
        )
        .map_err(|refusal| match refusal {
            fsl_replay::PackageRefinementRefusal::Preparation(failure) => {
                input_refusal(PendingPackageForm::Preparation(failure))
            }
            refusal => refusal.pending_fact().map_or_else(fault, pending),
        })?;
        let kind = match selection.kind.as_deref() {
            Some("refinement") | None => Capability::TemporalSatisfaction,
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refusal) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refusal));
        }
        let requirements = Requirements::new(Capability::TemporalSatisfaction, extent)
            .over_model_subject()
            .with_property_form(
                filament_semantic_value::fairness::PropertyForm::Refinement { liveness: false },
            );
        let candidates = self.registry.restrict_to_timing(
            if kind == Capability::TemporalSatisfaction {
                fsl_route::request::requirement_candidates(
                    &requirements,
                    self.registry,
                    named.as_ref(),
                )
            } else {
                self.registry.candidates(kind, named.as_ref())
            },
            false,
        );
        let temporal = selection.temporal.clone().unwrap_or_default();
        let mut form = temporal_settings(&temporal);
        if let Err(member) =
            subject.bind_abstract_protocol(&mut form, self.exec.bounds(), self.exec.builder())
        {
            let refused = super::invalid_member(index, name, member.path());
            return Ok(Resolution::Settled(refused));
        }
        form.pending_reductions.clone_from(&selection.reductions);
        let own_subject = self.own_subject(index, selection)?;
        form.protocol = match protocol_binding(&own_subject, input) {
            Ok(binding) => binding,
            Err(refusal) => return Ok(Resolution::Settled(refusal.settled(index, name))),
        };
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent: super::requirements_extent_classification(&requirements),
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: (kind == Capability::TemporalSatisfaction).then_some(ItemForm::Temporal(form)),
        };
        let unrouted = selection.unrouted()
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            Box::new(subject),
        ))
    }

    /// The item's own subject over the request's, including a protocol
    /// subject selected by this item.
    fn own_subject(
        &self,
        _index: RequestIndex,
        selection: &ItemSelection,
    ) -> Result<SubjectSelection, PackageRunError> {
        let own = selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.subject.clone())
            .map_or_else(
                || self.subject.clone(),
                |own| own.completed_by(self.subject),
            );
        Ok(own)
    }

    /// FR-620's item over the temporal clause `name` at `key`, as the
    /// source route's `resolve_one` resolves an authored clause: its claim
    /// occurrence from the clause's name row, the record's kind, extent and
    /// candidates from the package form's claim.
    #[implements("FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    #[implements("FR-940-AC-6", "FR-632-AC-1")]
    fn clause(
        &self,
        index: RequestIndex,
        name: &str,
        claim: &OccurrenceKey,
        selection: &ItemSelection,
    ) -> Result<Resolution<ClauseRoute<'r>>, PackageRunError> {
        let input = self
            .input
            .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
        let own_subject = self.own_subject(index, selection)?;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let protocol = match protocol_binding(&own_subject, input) {
            Ok(protocol) => protocol,
            Err(refusal) => {
                return Ok(Resolution::Settled(refusal.settled(index, name)));
            }
        };
        if temporal.item_kind.is_some_and(|kind| {
            !matches!(
                kind.kind(),
                ItemKind::Formula | ItemKind::LoopInvariant | ItemKind::LoopTermination
            )
        }) && protocol.is_none()
        {
            return Err(PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::temporal(index, selection)),
                note: None,
                family: PendingFamily::Derived,
                node: None,
            })));
        }
        let mut form = temporal_settings(&temporal);
        let clause_subject = PackageClauseSubject::new_with_invocation(
            PackageItemInputs {
                input,
                package_bytes: self.package_bytes,
                supply: self.supply,
                binding: self.binding.clone(),
                limits: self.limits,
                invocation: self.invocation.cloned(),
                source_observation: self.source_observation.cloned(),
            },
            claim,
            ClauseExplorationLimits {
                limits: form.limits.limits,
                max_depth: form.max_depth,
                max_candidates: form.max_candidates,
            },
            self.exec.bounds(),
            self.exec.builder(),
        )
        .map_err(|refusal| match refusal {
            ClauseItemRefusal::Stopped(stop) => self.stopped(stop),
            ClauseItemRefusal::Use(refusal) => {
                PackageRunError::from(AnalyzeDocumentError::ReferenceOutput(Box::new(
                    fsl_replay::ReferenceOutputError::UseForm(Box::new(refusal)),
                )))
            }
            ClauseItemRefusal::BudgetUnavailable => {
                PackageRunError::from(AnalyzeDocumentError::ReferenceOutput(Box::new(
                    fsl_replay::ReferenceOutputError::BudgetUnavailable,
                )))
            }
            ClauseItemRefusal::Build(refusal) => PackageRunError::ClauseBuild {
                node: fsl_package_base::wire_id::structural_id(claim.node()),
                refusal: Box::new(refusal),
            },
            ClauseItemRefusal::Pending { fact, node } => {
                PackageRunError::Pending(Box::new(PendingPackageFamily {
                    item: Some(PendingPackageItem::temporal(index, selection)),
                    note: None,
                    family: PendingFamily::ClauseFact(fact),
                    node: Some(node),
                }))
            }
            ClauseItemRefusal::UnknownClause | ClauseItemRefusal::UnnamedClause => {
                PackageRunError::from(AnalyzeDocumentError::Fault)
            }
        })?;
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            // A temporal clause's one record is `temporal-satisfaction`.
            None => Capability::TemporalSatisfaction,
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if capability_applies_to_declaration(kind, DeclarationFamily::TemporalTrace) {
            if let Some(refused) = unknown_option(
                index,
                Some(name),
                self.registry,
                named.as_ref(),
                selection.options.as_ref().unwrap_or(&backend_options),
                selection.prove_pointer_index,
            ) {
                return Ok(Resolution::Settled(refused));
            }
        }
        let clause = clause_subject.clause();
        let record = kind == Capability::TemporalSatisfaction;
        let (extent, candidates) = if record {
            (
                clause_extent(clause),
                self.registry.restrict_to_timing(
                    fsl_route::request::requirement_candidates(
                        &fsl_semantics::source::claim_requirements_over(
                            clause.claim(),
                            clause_subject.facts().unsupported_punctual(),
                            fsl_semantics::family::ClaimExtent::Bounded,
                        ),
                        self.registry,
                        named.as_ref(),
                    ),
                    clause_subject.facts().timed(),
                ),
            )
        } else {
            (
                ExtentClassification::Bounded,
                tie(
                    self.registry.candidates(kind, named.as_ref()),
                    kind,
                    named.as_ref(),
                ),
            )
        };
        form.fairness = clause.fairness().to_vec();
        form.pending_reductions.clone_from(&selection.reductions);
        form.protocol.clone_from(&protocol);
        let item_form = (kind == Capability::TemporalSatisfaction
            || kind == Capability::GlobalConformance)
            .then(|| ItemForm::Temporal(form));
        let item = ClaimItem {
            request_index: index,
            claim: clause_subject.occurrence().clone(),
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: item_form,
        };
        let unrouted = selection.unrouted()
            || (selection.reductions.is_some() && kind != Capability::TemporalSatisfaction)
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            ClauseRoute {
                subject: Box::new(clause_subject),
                protocol,
            },
        ))
    }

    /// A Boolean value clause or an explicitly selected scalar record.
    /// Non-Boolean function names retain their declaration's inapplicable
    /// family; unsupported parameter shapes keep their typed refusal.
    #[implements("FR-940-AC-13", "FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
    #[ix_trace_rs::string_edge]
    #[implements("FR-753-AC-9")]
    fn value(
        &self,
        index: RequestIndex,
        name: &str,
        function_name: &str,
        selection: &ItemSelection,
        selected_claim: Option<&OccurrenceKey>,
        selected_role: Option<filament_contract_model::CheckedOccurrenceRole>,
    ) -> Result<Resolution<Option<PackageValue<'a>>>, PackageRunError> {
        let kind = Capability::ValueValidity;
        let unavailable = |family, note| {
            PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::new(index, name, kind)),
                note,
                family,
                node: None,
            }))
        };
        let pending = || unavailable(PendingFamily::Declaration, None);
        let shape_refusal = |note| unavailable(PendingFamily::ValueShape, Some(note));
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let inapplicable = |function: fsl_package::ValueFunction| {
            let ValueClaim::NotAForm { claim, .. } =
                not_a_form(self.package, function, bounds, storage)
                    .map_err(|stop| self.stopped(stop))?
            else {
                return Err(pending());
            };
            let named = selection.backend.as_deref().map(BackendId::new);
            let candidates = tie(
                self.registry.candidates(kind, named.as_ref()),
                kind,
                named.as_ref(),
            );
            Ok(Resolution::Claim(
                Box::new(ResolvedClaim {
                    item: ClaimItem {
                        request_index: index,
                        claim,
                        kind,
                        extent: ExtentClassification::Bounded,
                        backend: named,
                        candidates: candidate_list(&candidates),
                        options: options(selection, selection.backend_options()),
                        form: None,
                    },
                    claim_name: name.to_owned(),
                    candidates,
                    subject: self.own_subject(index, selection)?,
                    unrouted: selection.unrouted(),
                }),
                None,
            ))
        };
        let (function, claim, semantic_type) =
            match package_value_claim(self.package, function_name, selected_claim, bounds, storage)
                .map_err(|stop| self.stopped(stop))?
            {
                None | Some(ValueClaim::Pending { .. }) => return Err(pending()),
                Some(ValueClaim::NotAForm { function, .. }) => return inapplicable(function),
                Some(ValueClaim::Clause {
                    function,
                    claim,
                    semantic_type,
                }) => (function, claim, semantic_type),
            };
        let claim = &claim;
        let target = match clause_target(self.package, &function, claim, bounds, storage) {
            ClauseTarget::Target(target) => *target,
            ClauseTarget::NotAForm if selected_claim.is_none() => {
                return inapplicable(function);
            }
            ClauseTarget::NotAForm => {
                return Err(shape_refusal("Selection(NoForm)".to_owned()));
            }
            ClauseTarget::Unread(refusal) => return Err(shape_refusal(format!("{refusal:?}"))),
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if capability_applies_to_declaration(kind, DeclarationFamily::Value) {
            if let Some(refused) = unknown_option(
                index,
                Some(name),
                self.registry,
                named.as_ref(),
                selection.options.as_ref().unwrap_or(&backend_options),
                selection.prove_pointer_index,
            ) {
                return Ok(Resolution::Settled(refused));
            }
        }
        let selected_expression =
            selected_role == Some(filament_contract_model::CheckedOccurrenceRole::Expression);
        let record = if selected_expression {
            let mut rows = Vec::new();
            for row in self.package.requirement_items().iter() {
                let at = super::package_value::occurrence(self.package, row, bounds, storage)
                    .map_err(|stop| self.stopped(stop))?;
                if at.as_ref() == Some(claim) {
                    rows.push(row);
                }
            }
            let [row] = rows.as_slice() else {
                return Err(pending());
            };
            match super::package_value::requirement_item(
                self.package,
                row,
                index,
                self.registry,
                named.as_ref(),
                (bounds, storage),
            ) {
                Ok(record) => Some(record),
                Err(super::package_value::PackageRequirementRefusal::Stopped(stop)) => {
                    return Err(self.stopped(stop))
                }
                Err(_) => return Err(pending()),
            }
        } else {
            None
        };
        let extent = record.as_ref().map_or_else(
            || {
                target
                    .clause_extent()
                    .map_or(ExtentClassification::Bounded, ExtentClassification::of)
            },
            |record| record.extent(),
        );
        let candidates = self.registry.candidates(kind, named.as_ref());
        let own_subject = self.own_subject(index, selection)?;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let item = ClaimItem {
            request_index: index,
            claim: claim.clone(),
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: None,
        };
        let unrouted = selection.unrouted()
            || selection.reductions.is_some()
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            Some(PackageValue {
                target,
                result_bound: semantic_type,
                record,
            }),
        ))
    }

    /// Resolve conformance or supplied replay/recording over a package protocol.
    #[implements("FR-896-AC-8", "FR-896-AC-9", "FR-896-AC-10", "FR-990-AC-11")]
    #[implements("FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    #[implements("FR-896-AC-12", "FSpec-FR-331-AC-52", "FSpec-FR-331-AC-53")]
    #[implements("FR-895-AC-46", "FR-940-AC-83")]
    fn supplied_protocol(
        &self,
        index: RequestIndex,
        name: &str,
        selection: &ItemSelection,
    ) -> Result<Resolution<()>, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let kind = match selection.kind.as_deref().map(capability_from_wire) {
            Some(Ok(kind @ (Capability::FiniteReplay | Capability::GlobalConformance))) => kind,
            _ => {
                return Ok(Resolution::Settled(invalid_kind(
                    index,
                    Some(name),
                    "unknown-kind",
                )));
            }
        };
        let assessed_root_draft =
            match super::recording_assessed_root(index, name, selection, kind, self.exec) {
                Ok(root) => root,
                Err(ResolvedItem::SelectionStopped(stop, _)) => {
                    return Err(self.expansion_stopped(stop))
                }
                Err(refused) => return Ok(Resolution::Settled(refused)),
            };
        let form = input
            .package()
            .protocol_execution_named(name)
            .map_err(|_| fault())?
            .ok_or_else(fault)?;
        let declaration = form.protocol.clause().clone();
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let key = input
            .package()
            .node_key(&declaration, bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim =
            OccurrenceKey::declaration(key, bounds, storage).map_err(|stop| self.stopped(stop))?;
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        if kind == Capability::GlobalConformance
            && selection.recording.is_some()
            && !crate::protocol_analysis::recording::package_recording_supported(
                &input.input(),
                name,
                self.exec,
            )
            .map_err(|_| self.refused())?
        {
            return Err(PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::new(index, name, kind)),
                family: PendingFamily::Declaration,
                node: Some(declaration),
                note: None,
            })));
        }
        let candidates = self.registry.candidates(kind, named.as_ref());
        let temporal = selection.temporal.clone().unwrap_or_default();
        let own_subject = self.own_subject(index, selection)?;
        // FR-896-AC-8/9: a `subject.protocol` binding this protocol selects
        // the item's `over` and roles; one binding another protocol declines.
        let mut form = temporal_settings(&temporal);
        if kind == Capability::GlobalConformance {
            if own_subject
                .protocol
                .as_ref()
                .is_some_and(|selected| selected.protocol != name)
            {
                return Ok(Resolution::Settled(super::invalid_value(
                    index,
                    name,
                    "temporal.subject.protocol",
                )));
            }
            form.protocol = match protocol_binding(&own_subject, input) {
                Ok(protocol) => protocol,
                Err(refusal) => {
                    return Ok(Resolution::Settled(refusal.settled(index, name)));
                }
            };
        }
        // FR-896-AC-10: a deadlock-freedom item needs an explicit protocol
        // subject, as on the source route (FR-850-AC-2).
        if kind == Capability::GlobalConformance
            && form.protocol.is_none()
            && temporal
                .item_kind
                .is_some_and(|item_kind| item_kind.kind() == ItemKind::DeadlockFreedom)
        {
            return Ok(Resolution::Settled(super::invalid_value(
                index,
                name,
                "temporal.subject.protocol",
            )));
        }
        let item_form = (kind == Capability::GlobalConformance).then(|| ItemForm::Temporal(form));
        let mut item_options = options(selection, backend_options);
        item_options.assessed_root = assessed_root_draft
            .as_ref()
            .and(selection.assessed_root.as_ref())
            .cloned();
        item_options.assessed_root_draft = assessed_root_draft;
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item: ClaimItem {
                    request_index: index,
                    claim,
                    kind,
                    extent: ExtentClassification::Bounded,
                    backend: named,
                    candidates: candidate_list(&candidates),
                    options: item_options,
                    form: item_form,
                },
                claim_name: name.to_owned(),
                candidates,
                unrouted: selection.unrouted()
                    || selection.reductions.is_some()
                    || reads_no_clocks(selection)
                    || !own_subject.same_model(self.subject),
                subject: own_subject,
            }),
            (),
        ))
    }

    /// A native projection or realizability item over an admitted protocol declaration.
    #[implements("FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    #[implements("FR-636-AC-8", "FR-636-AC-9", "FR-636-AC-10")]
    fn protocol_analysis(
        &self,
        index: RequestIndex,
        name: &str,
        selection: &ItemSelection,
    ) -> Result<Resolution<()>, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let kind = match selection.kind.as_deref().map(capability_from_wire) {
            Some(Ok(Capability::LocalProjection)) => Capability::LocalProjection,
            Some(Ok(Capability::Realizability)) => Capability::Realizability,
            _ => {
                return Ok(Resolution::Settled(invalid_kind(
                    index,
                    Some(name),
                    "unknown-kind",
                )));
            }
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let mut backend_options = selection.backend_options();
        let role = (kind == Capability::LocalProjection)
            .then(|| backend_options.remove("role"))
            .flatten();
        let published_options = backend_options
            .iter()
            .filter(|(key, _)| !matches!(key.as_str(), "role_knowledge" | "environment"))
            .map(|(key, value)| (key.clone(), value.clone()))
            .collect();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&published_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let mut settings =
            match super::protocol_analysis_selection(index, name, selection, kind, role, self.exec)
            {
                Ok(settings) => settings,
                Err(ResolvedItem::SelectionStopped(stop, _)) => {
                    return Err(self.expansion_stopped(stop))
                }
                Err(refused) => return Ok(Resolution::Settled(refused)),
            };
        let own_subject = self.own_subject(index, selection)?;
        if !own_subject
            .protocol
            .as_ref()
            .is_some_and(|selected| selected.protocol == name)
        {
            return Ok(Resolution::Settled(super::invalid_member(
                index,
                name,
                "temporal.subject.protocol",
            )));
        }
        let protocol = match protocol_binding(&own_subject, input) {
            Ok(Some(protocol)) => protocol,
            Ok(None) => {
                return Ok(Resolution::Settled(super::invalid_member(
                    index,
                    name,
                    "temporal.subject.protocol",
                )));
            }
            Err(refusal) => {
                return Ok(Resolution::Settled(refusal.settled(index, name)));
            }
        };
        let form = input
            .package()
            .protocol_execution_named(name)
            .map_err(|_| fault())?
            .ok_or_else(fault)?;
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let key = input
            .package()
            .node_key(form.protocol.clause(), bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim =
            OccurrenceKey::declaration(key, bounds, storage).map_err(|stop| self.stopped(stop))?;
        settings.protocol = Some(protocol.clone());
        let candidates = self.registry.candidates(kind, named.as_ref());
        let mut item_options = options(selection, backend_options);
        item_options.protocol_analysis = Some(settings);
        let temporal = selection.temporal.clone().unwrap_or_default();
        let mut form = temporal_settings(&temporal);
        form.protocol = Some(protocol);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item: ClaimItem {
                    request_index: index,
                    claim,
                    kind,
                    extent: ExtentClassification::Unbounded {
                        finite_bound_available: false,
                    },
                    backend: named,
                    candidates: candidate_list(&candidates),
                    options: item_options,
                    form: Some(ItemForm::Temporal(form)),
                },
                claim_name: name.to_owned(),
                candidates,
                unrouted: selection.unrouted_routing_options(false, false)
                    || selection.reductions.is_some()
                    || reads_no_clocks(selection)
                    || !own_subject.same_model(self.subject),
                subject: own_subject,
            }),
            (),
        ))
    }

    /// A protocol's deadlock-freedom item or a parallel's race-freedom item,
    /// anchored at that protocol's declaration occurrence.
    #[implements("FR-1048-AC-4", "FR-1048-AC-5", "FR-1048-AC-6", "FSpec-FR-785-AC-3")]
    fn protocol_freedom(
        &self,
        index: RequestIndex,
        name: &str,
        protocol_name: &str,
        selection: &ItemSelection,
    ) -> Result<Resolution<(ProtocolBinding, filament_exact::NodeKey)>, PackageRunError> {
        let input = self
            .input
            .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
        let own_subject = self.own_subject(index, selection)?;
        if selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.item_kind)
            == Some(super::ItemKindSelection::DeadlockFreedom)
            && !own_subject
                .protocol
                .as_ref()
                .is_some_and(|selected| selected.protocol == protocol_name)
        {
            return Ok(Resolution::Settled(super::invalid_value(
                index,
                name,
                "temporal.subject.protocol",
            )));
        }
        let Some(selected) = own_subject.protocol.as_ref() else {
            let mut detail = Map::new();
            detail.insert("member".to_owned(), json!("temporal.subject.protocol"));
            return Ok(Resolution::Settled(ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: false,
                record: Box::new(
                    TerminalRecord::disposition_declined(
                        index,
                        fsl_replay::ProofRefusalCause::InvalidInput,
                        fsl_replay::DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                        CatalogCode::new("invalid_runtime_input", "missing-member"),
                    )
                    .with_diagnostic_detail(detail),
                ),
            }));
        };
        if selected.protocol != protocol_name {
            return Ok(Resolution::Settled(unknown_claim(index, name)));
        }
        let protocol = match protocol_binding(&own_subject, input) {
            Ok(Some(protocol)) => protocol,
            Ok(None) => return Ok(Resolution::Settled(unknown_claim(index, name))),
            Err(refusal) => {
                return Ok(Resolution::Settled(refusal.settled(index, name)));
            }
        };
        let Some(form) = input
            .package()
            .protocol_execution_named(protocol_name)
            .ok()
            .flatten()
        else {
            return Ok(Resolution::Settled(unknown_claim(index, name)));
        };
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let protocol_key = input
            .package()
            .node_key(form.protocol.clause(), bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
        let loop_kind = selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.item_kind);
        let claim = if matches!(
            loop_kind,
            Some(
                super::ItemKindSelection::LoopInvariant | super::ItemKindSelection::LoopTermination
            )
        ) {
            let Some((_, path)) = name.split_once("::") else {
                return Ok(Resolution::Settled(unknown_claim(index, name)));
            };
            let mut repeat = None;
            for control in &form.controls {
                poll_package(self.exec)?;
                if control.operation == fsl_package::protocol_view::ControlOperation::Repeat
                    && control.path.join("::") == path
                {
                    repeat = Some(control);
                    break;
                }
            }
            let Some(repeat) = repeat else {
                return Ok(Resolution::Settled(unknown_claim(index, name)));
            };
            if loop_kind == Some(super::ItemKindSelection::LoopTermination)
                && matches!(protocol_member(&repeat.node.body, "maximum", self.exec)?,
                    Some(fsl_package::CheckedTerm::Aggregate { members, .. }) if !members.is_empty())
            {
                return Ok(Resolution::Settled(invalid_kind(
                    index,
                    Some(name),
                    "inapplicable-kind",
                )));
            }
            if selection
                .temporal
                .as_ref()
                .is_some_and(|temporal| temporal.max_depth.is_some())
            {
                return Ok(Resolution::Settled(super::invalid_value(
                    index,
                    name,
                    "temporal.max_depth",
                )));
            }
            let key = input
                .package()
                .node_key(&repeat.node.node_id, bounds, storage)
                .map_err(|stop| self.stopped(stop))?
                .ok_or(PackageRunError::from(AnalyzeDocumentError::Fault))?;
            let ordinal = u64::try_from(repeat.id.index())
                .map_err(|_| PackageRunError::from(AnalyzeDocumentError::Fault))?;
            self.occurrence_key(key, "declaration", ordinal)?
        } else {
            OccurrenceKey::declaration(protocol_key.clone(), bounds, storage)
                .map_err(|stop| self.stopped(stop))?
        };
        let temporal = selection.temporal.clone().unwrap_or_default();
        let form = temporal_settings(&temporal);
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let candidates = self.registry.restrict_to_timing(
            self.registry
                .candidates(Capability::TemporalSatisfaction, named.as_ref()),
            false,
        );
        let mut temporal_form = form;
        temporal_form.protocol = Some(protocol.clone());
        let extent = if temporal_form.item_kind == ItemKind::DeadlockFreedom {
            ExtentClassification::Bounded
        } else {
            ExtentClassification::Unbounded {
                finite_bound_available: false,
            }
        };
        let item = ClaimItem {
            request_index: index,
            claim: claim.clone(),
            kind: Capability::TemporalSatisfaction,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: Some(ItemForm::Temporal(temporal_form)),
        };
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject.clone(),
                unrouted: selection.unrouted_routing_options(false, false)
                    || !own_subject.same_model(self.subject),
            }),
            (protocol, protocol_key),
        ))
    }

    /// Resolve universal hyper analysis from its authenticated package form.
    #[implements("FR-173-AC-3", "FR-173-AC-5", "FR-281-AC-3")]
    fn hyper(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<Box<PackageHyperSubject<'r>>>, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let package = input.package();
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let read_refusal = |refusal| match refusal {
            fsl_package::BareClauseRefusal::Stopped(stop) => self.stopped(stop),
            _ => fault(),
        };
        let key = package
            .node_key(declaration, bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim = self.occurrence_key(key.clone(), "claim", ordinal)?;
        let profile = package
            .hyper_clause_profile(&claim, bounds, storage)
            .map_err(read_refusal)?;
        let unsupported_form = package
            .hyper_clause_hp4_reason(&claim, bounds, storage)
            .map_err(read_refusal)?;
        if !matches!(
            profile,
            filament_checked::model::temporal::TemporalProfile::InfiniteTrace
                | filament_checked::model::temporal::TemporalProfile::EventPositionFalseExtension
        ) || unsupported_form.is_some()
        {
            return Ok(Resolution::Settled(ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: false,
                record: Box::new(TerminalRecord::disposition_unsupported(
                    index,
                    fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    Map::new(),
                )),
            }));
        }
        let pending = |fact| {
            PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::temporal(index, selection)),
                family: PendingFamily::ClauseFact(fact),
                node: Some(declaration.clone()),
                note: None,
            }))
        };
        let (clause, source) = input
            .hyper_clause_with_source(&claim, crate::plan::MODEL_BASED_POSITIONS, bounds, storage)
            .map_err(|refusal| match refusal {
                PendingClauseForm::Read(fsl_package::BareClauseRefusal::Pending {
                    fact, ..
                }) => pending(fact),
                PendingClauseForm::Read(fsl_package::BareClauseRefusal::Stopped(stop)) => {
                    self.stopped(stop)
                }
                _ => fault(),
            })?;
        use fsl_eval::simulation::model::ModelEvaluator;
        package
            .hyper_reference_literals(&clause, None, bounds, storage)
            .map_err(|_| pending("hyper-reference-bindings"))?;
        // Hyper requirements are reconstructed from the authenticated form.
        // requirement_items currently carries HP-1 rows only. Every admitted
        // object parameter is a Reference (a bounded type position); the
        // universal infinite-trace clause itself is the unbounded domain.
        let requirements = source.requirements().as_ref().map_err(|_| fault())?.clone();
        let own_subject = self.own_subject(index, selection)?;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let mut settings = temporal_settings(&temporal);
        settings
            .pending_reductions
            .clone_from(&selection.reductions);
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            None => Capability::TemporalSatisfaction,
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let candidates = self.registry.restrict_to_timing(
            if kind == Capability::TemporalSatisfaction {
                fsl_route::request::requirement_candidates(
                    &requirements,
                    self.registry,
                    named.as_ref(),
                )
            } else {
                self.registry.candidates(kind, named.as_ref())
            },
            false,
        );
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent: super::requirements_extent_classification(&requirements),
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: (kind == Capability::TemporalSatisfaction)
                .then_some(ItemForm::Temporal(settings)),
        };
        let unrouted = selection.unrouted_beyond_sampling()
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            Box::new(PackageHyperSubject::new(
                input,
                clause,
                source,
                self.binding.clone(),
                self.limits,
            )),
        ))
    }

    #[implements("FR-940-AC-53")]
    fn model_relation(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<RelationRoute<'r>>, PackageRunError> {
        use filament_contract_model::{
            CapabilityKind, DomainKey as WireDomain, DomainKind as WireKind, RequirementExtent,
        };
        use filament_semantic_value::bound::DomainKey;
        use fsl_foundation::bound::DomainKind;
        use fsl_semantics::family::{ClaimExtent, Requirements};
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let (bounds, storage) = (self.exec.bounds(), self.exec.builder());
        let input = self.input.ok_or_else(fault)?;
        let package = input.package();
        let key = package
            .node_key(declaration, bounds, storage)
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim = self.occurrence_key(key.clone(), "claim", ordinal)?;
        let selected = fsl_package::ClaimOccurrence {
            declaration: declaration.clone(),
            occurrence: filament_contract_model::CheckedOccurrence {
                role: filament_contract_model::CheckedOccurrenceRole::Claim,
                ordinal,
            },
        };
        let settled = |record| {
            Resolution::Settled(ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: false,
                record: Box::new(record),
            })
        };
        let malformed = || {
            settled(
                TerminalRecord::failed_with(
                    index,
                    BackendId::new(crate::model_check::manifest::BACKEND_ID),
                    super::super::items::BROKEN,
                )
                .with_diagnostic_detail(
                    serde_json::json!({"node": declaration, "selection": "malformed-node"})
                        .as_object()
                        .cloned()
                        .unwrap_or_default(),
                ),
            )
        };
        let form = match package.model_relation_form(&selected, bounds, storage) {
            Ok(form) => form,
            Err(fsl_package::ModelRelationFormRefusal::MissingSubjectDeclarationOrder {
                package,
                node,
            }) => {
                let locus = fsl_foundation::node_wire::node_key_to_json(&key, bounds, storage)
                    .map_err(|stop| self.stopped(stop))?;
                let detail = serde_json::json!({"package": package, "node": node, "locus": locus, "reason": "missing-subject-declaration-order"});
                return Ok(settled(TerminalRecord::disposition_unsupported(
                    index,
                    CatalogCode::new("unknown_required_feature", "unsupported-feature"),
                    detail.as_object().cloned().unwrap_or_default(),
                )));
            }
            Err(fsl_package::ModelRelationFormRefusal::Stopped(stop)) => {
                return Err(self.stopped(stop))
            }
            Err(_) => return Ok(malformed()),
        };
        let relation = match fsl_eval::simulation::model::ModelRelationDescriptor::of_package(
            package, &form, bounds, storage,
        ) {
            Ok(relation) => relation,
            Err(failure) => {
                let refused = super::super::items::package_projection_refusal(
                    package.package().name(),
                    "model-relation-body",
                    serde_json::json!(declaration),
                    &failure,
                    bounds,
                    storage,
                );
                let Some(record) = model_relation_refusal_record(index, refused) else {
                    return Ok(malformed());
                };
                return Ok(settled(record));
            }
        };
        let model_record = form.requirement();
        let actual_extent = match &model_record.extent {
            RequirementExtent::Unbounded(domains)
                if domains.len() == 1
                    && matches!(&domains[0],
                (WireDomain::Node { node, path }, WireKind::InfiniteTrace) if node == declaration && path.is_empty()) =>
            {
                ClaimExtent::from_domains(
                    [(
                        DomainKey::Node {
                            node: key.clone(),
                            path: Vec::new(),
                        },
                        DomainKind::InfiniteTrace,
                    )]
                    .into_iter()
                    .collect(),
                )
            }
            _ => return Ok(malformed()),
        };
        if model_record.kind != CapabilityKind::TemporalSatisfaction {
            return Ok(malformed());
        }
        let requirements =
            Requirements::new(Capability::TemporalSatisfaction, actual_extent).over_model_subject();
        let own_subject = self.own_subject(index, selection)?;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let mut settings = temporal_settings(&temporal);
        settings
            .pending_reductions
            .clone_from(&selection.reductions);
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            None => Capability::TemporalSatisfaction,
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        if kind == Capability::OperationContract {
            let operation_contract = PackageOperationContractInput::relation(
                package,
                &form,
                relation,
                claim.clone(),
                input,
                self.limits.position_limit,
                self.exec,
            )
            .map_err(|stop| self.stopped(stop))?
            .map_err(|fact| {
                PackageRunError::Pending(Box::new(PendingPackageFamily {
                    item: Some(PendingPackageItem::new(index, name, kind)),
                    family: PendingFamily::OperationContractRequirementRecord,
                    node: Some(declaration.clone()),
                    note: Some(fact.to_string()),
                }))
            })?;
            let extent = operation_contract.extent().ok_or_else(fault)?;
            let candidates = tie(
                self.registry.candidates(kind, named.as_ref()),
                kind,
                named.as_ref(),
            );
            let item = ClaimItem {
                request_index: index,
                claim,
                kind,
                extent,
                backend: named,
                candidates: candidate_list(&candidates),
                options: options(selection, backend_options),
                form: None,
            };
            let unrouted = selection.unrouted_beyond_sampling();
            return Ok(Resolution::Claim(
                Box::new(ResolvedClaim {
                    item,
                    claim_name: name.to_owned(),
                    candidates,
                    subject: own_subject,
                    unrouted,
                }),
                RelationRoute::OperationContract(operation_contract),
            ));
        }
        let candidates = self.registry.restrict_to_timing(
            if kind == Capability::TemporalSatisfaction {
                fsl_route::request::requirement_candidates(
                    &requirements,
                    self.registry,
                    named.as_ref(),
                )
            } else {
                self.registry.candidates(kind, named.as_ref())
            },
            false,
        );
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent: super::requirements_extent_classification(&requirements),
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: (kind == Capability::TemporalSatisfaction)
                .then_some(ItemForm::Temporal(settings)),
        };
        let unrouted = selection.unrouted_beyond_sampling()
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            RelationRoute::Temporal(Box::new(PackageRelationSubject::new(
                input,
                relation,
                self.binding.clone(),
                self.limits,
            ))),
        ))
    }

    /// FR-620's item over the state-graph claim `name`, whose `claim_names`
    /// row is on `declaration` at `claim` occurrence `ordinal`, as the source
    /// route's `resolve_one` resolves it: the record's extent and candidates
    /// from the package form's requirement record, narrowed to the claim's
    /// form (FR-628).
    #[implements("FR-940-AC-39")]
    fn state_graph(
        &self,
        index: RequestIndex,
        name: &str,
        declaration: &CheckedNodeId,
        ordinal: u64,
        selection: &ItemSelection,
    ) -> Result<Resolution<Box<PackageStateGraphSubject<'r>>>, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let input = self.input.ok_or_else(fault)?;
        let key = input
            .package()
            .node_key(declaration, self.exec.bounds(), self.exec.builder())
            .map_err(|stop| self.stopped(stop))?
            .ok_or_else(fault)?;
        let claim = self.occurrence_key(key.clone(), "claim", ordinal)?;
        let own_subject = self.own_subject(index, selection)?;
        let temporal = selection.temporal.clone().unwrap_or_default();
        let mut form = temporal_settings(&temporal);
        let subject = PackageStateGraphSubject::new(
            input,
            self.package_bytes,
            self.supply,
            self.binding.clone(),
            self.limits,
            &claim,
            self.exec.bounds(),
            self.exec.builder(),
        )
        .map_err(|refusal| {
            PackageRunError::Pending(Box::new(PendingPackageFamily {
                item: Some(PendingPackageItem::temporal(index, selection)),
                note: None,
                family: refusal
                    .pending_fact()
                    .map_or(PendingFamily::Declaration, |(fact, _)| {
                        PendingFamily::ClauseFact(fact)
                    }),
                node: Some(declaration.clone()),
            }))
        })?;
        let kind = match selection.kind.as_deref() {
            Some(label) => match capability_from_wire(label) {
                Ok(kind) => kind,
                Err(_) => {
                    return Ok(Resolution::Settled(invalid_kind(
                        index,
                        Some(name),
                        "unknown-kind",
                    )));
                }
            },
            None => Capability::TemporalSatisfaction,
        };
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if capability_applies_to_declaration(kind, DeclarationFamily::TemporalTrace) {
            if let Some(refused) = unknown_option(
                index,
                Some(name),
                self.registry,
                named.as_ref(),
                selection.options.as_ref().unwrap_or(&backend_options),
                selection.prove_pointer_index,
            ) {
                return Ok(Resolution::Settled(refused));
            }
        }
        let record = kind == Capability::TemporalSatisfaction;
        let (extent, candidates) = if record {
            (
                ExtentClassification::Unbounded {
                    finite_bound_available: false,
                },
                self.registry.restrict_to_state_graph_form(
                    self.registry.restrict_to_timing(
                        fsl_route::request::requirement_candidates(
                            &fsl_semantics::source::state_graph_requirements(
                                subject.claim().claim(),
                                key.clone(),
                            ),
                            self.registry,
                            named.as_ref(),
                        ),
                        !input.input().time_sources.is_empty(),
                    ),
                    fsl_route::StateGraphFormKind::of(subject.claim().form()),
                ),
            )
        } else {
            (
                ExtentClassification::Bounded,
                // FR-962: `resolve_tie` is the identity on every kind but
                // `operation-contract`, which excludes EN-1 for a claim that
                // is no `invariant` state clause.
                tie(
                    self.registry.candidates(kind, named.as_ref()),
                    kind,
                    named.as_ref(),
                ),
            )
        };
        if let Some(refused) = super::sampling_refusal(index, name, subject.claim(), &temporal) {
            return Ok(Resolution::Settled(refused));
        }
        form.pending_reductions.clone_from(&selection.reductions);
        let item_form = (kind == Capability::TemporalSatisfaction
            || kind == Capability::GlobalConformance)
            .then(|| ItemForm::Temporal(form));
        let item = ClaimItem {
            request_index: index,
            claim,
            kind,
            extent,
            backend: named,
            candidates: candidate_list(&candidates),
            options: options(selection, backend_options),
            form: item_form,
        };
        let unrouted = selection.unrouted_beyond_sampling()
            || (selection.reductions.is_some() && kind != Capability::TemporalSatisfaction)
            || reads_no_clocks(selection)
            || temporal
                .limits
                .is_some_and(|limits| limits.sets_protocol_limits())
            || !own_subject.same_model(self.subject);
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                subject: own_subject,
                unrouted,
            }),
            Box::new(subject),
        ))
    }

    /// FR-626's derived item (`deadlock-freedom`, or a kind the untimed subject does
    /// not derive) over the one model selection the subject reads,
    /// whose identity `name` is, as the source route's `resolve_derived`
    /// resolves it: at the selection's `model_root` anchor with the
    /// `generated` occurrence 0.
    #[implements("FR-124-AC-12", "FR-850-AC-9", "FSpec-FR-368-AC-22")]
    fn deadlock(
        &self,
        index: RequestIndex,
        name: &str,
        kind: ItemKind,
        selection: &ItemSelection,
    ) -> Result<Resolution<Option<&'r CheckedTimeSourceRef>>, PackageRunError> {
        let temporal = selection.temporal.clone().unwrap_or_default();
        if temporal.max_depth.is_some() {
            // FSpec FR-368-AC-20: a derived item carries no `max_depth`.
            let mut detail = Map::new();
            detail.insert("member".to_owned(), json!("temporal.max_depth"));
            return Ok(Resolution::Settled(ResolvedItem::Settled {
                claim_name: Some(name.to_owned()),
                scoped: false,
                record: Box::new(TerminalRecord::disposition_invalid_request(
                    index,
                    CatalogCode::new("invalid_runtime_input", "invalid-value"),
                    detail,
                )),
            }));
        }
        let read = model_read_identities(self.package, self.binding, self.exec)?;
        if let Some(refusal) =
            super::named_model_anchor_refusal(index, name, name, read.iter().map(String::as_str))
        {
            return Ok(Resolution::Settled(refusal));
        }
        let inapplicable =
            || Resolution::Settled(invalid_kind(index, Some(name), "inapplicable-kind"));
        let source = match kind {
            ItemKind::DeadlockFreedom if !model_opts_out(self.package, name, self.exec)? => None,
            ItemKind::TimeLockFreedom => match PackageModelInput::prepared_timed_source(
                self.input.ok_or(AnalyzeDocumentError::Fault)?,
                name,
                self.exec.bounds(),
                self.exec.builder(),
            )
            .map_err(input_refusal)?
            {
                PreparedTimedSource::Available(source) => Some(source),
                PreparedTimedSource::Untimed => return Ok(inapplicable()),
                PreparedTimedSource::Unavailable(model, fault) => {
                    return Ok(Resolution::Settled(ResolvedItem::Settled {
                        claim_name: Some(name.to_owned()),
                        scoped: false,
                        record: Box::new(source_availability::refusal(index, model, fault)),
                    }));
                }
            },
            _ => return Ok(inapplicable()),
        };
        let claim = model_deadlock_claim(name, self.exec)?;
        Ok(
            match self.deadlock_item(index, name, claim, selection, source.is_some())? {
                Resolution::Claim(claim, ()) => Resolution::Claim(claim, source),
                Resolution::Settled(settled) => Resolution::Settled(settled),
            },
        )
    }

    /// FR-173's derived item of the model subject `identity` that a hyper item
    /// names, as the source route's `append_hyper_subject_items` writes it:
    /// none when `resolved` already holds the model's item or the model opts
    /// out, and named by no claim.
    #[implements("FR-173-AC-4")]
    fn hyper_subject_deadlock(
        &self,
        index: RequestIndex,
        identity: &str,
        resolved: &[ResolvedItem],
    ) -> Result<Option<Resolution<()>>, PackageRunError> {
        let claim = model_deadlock_claim(identity, self.exec)?;
        let mut written = false;
        for item in resolved {
            poll_package(self.exec)?;
            if matches!(
                item,
                ResolvedItem::Claim(written)
                    if written.item.claim == claim
                        && matches!(
                            &written.item.form,
                            Some(ItemForm::Temporal(form))
                                if form.item_kind == ItemKind::DeadlockFreedom
                        )
            ) {
                written = true;
                break;
            }
        }
        if written || model_opts_out(self.package, identity, self.exec)? {
            return Ok(None);
        }
        let selection = deadlock_selection(identity.to_owned());
        let mut resolution = self.deadlock_item(index, identity, claim, &selection, false)?;
        if let Resolution::Claim(derived, ()) = &mut resolution {
            derived.claim_name.clear();
        }
        Ok(Some(resolution))
    }

    /// The temporal item of the model subject whose identity `name` is,
    /// anchored at `claim`, with the settings of `selection`.
    fn deadlock_item(
        &self,
        index: RequestIndex,
        name: &str,
        claim: OccurrenceKey,
        selection: &ItemSelection,
        timed: bool,
    ) -> Result<Resolution<()>, PackageRunError> {
        let temporal = selection.temporal.clone().unwrap_or_default();
        let own_subject = self.own_subject(index, selection)?;
        let named = selection.backend.as_deref().map(BackendId::new);
        let backend_options = selection.backend_options();
        if let Some(refused) = unknown_option(
            index,
            Some(name),
            self.registry,
            named.as_ref(),
            selection.options.as_ref().unwrap_or(&backend_options),
            selection.prove_pointer_index,
        ) {
            return Ok(Resolution::Settled(refused));
        }
        let candidates = self.registry.restrict_to_timing(
            self.registry
                .candidates(Capability::TemporalSatisfaction, named.as_ref()),
            timed,
        );
        let mut form = temporal_settings(&temporal);
        form.pending_reductions.clone_from(&selection.reductions);
        let item = ClaimItem {
            request_index: index,
            claim,
            kind: Capability::TemporalSatisfaction,
            extent: ExtentClassification::Unbounded {
                finite_bound_available: false,
            },
            backend: named,
            candidates: candidate_list(&candidates),
            options: ItemOptions {
                required: selection.required.unwrap_or(true),
                max_cases: None,
                max_check_work: None,
                max_states: None,
                max_transitions: None,
                trace: None,
                traces: selection
                    .traces
                    .as_ref()
                    .map(super::DocumentSelection::reference),
                recording: None,
                assessed_root: None,
                assessed_root_draft: None,
                execution_instance: None,
                workflow_bindings: None,
                population: None,
                assessment: None,
                backend_options,
                protocol_analysis: None,
                prove_authored_options: selection.prove_option_context(),
                prove_pointer_index: selection.prove_pointer_index,
            },
            form: Some(ItemForm::Temporal(form)),
        };
        Ok(Resolution::Claim(
            Box::new(ResolvedClaim {
                item,
                claim_name: name.to_owned(),
                candidates,
                unrouted: selection.unrouted()
                    || super::reads_no_clocks(timed, &temporal)
                    || !own_subject.same_model(self.subject),
                subject: own_subject,
            }),
            (),
        ))
    }
}

/// FR-620's item options of `selection`.
#[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
fn options(selection: &ItemSelection, backend_options: BTreeMap<String, String>) -> ItemOptions {
    ItemOptions {
        required: selection.required.unwrap_or(true),
        max_cases: selection.check.map(|check| check.limits.max_cases),
        max_check_work: selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.limits)
            .and_then(|limits| limits.max_check_work),
        max_states: selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.limits)
            .and_then(|limits| limits.max_states),
        max_transitions: selection
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.limits)
            .and_then(|limits| limits.max_transitions),
        trace: selection
            .trace
            .as_ref()
            .map(super::DocumentSelection::reference),
        traces: selection
            .traces
            .as_ref()
            .map(super::DocumentSelection::reference),
        recording: selection
            .recording
            .as_ref()
            .map(super::DocumentSelection::reference),
        assessed_root: None,
        assessed_root_draft: None,
        execution_instance: selection.execution_instance.clone(),
        workflow_bindings: selection.workflow_bindings.clone(),
        population: selection.population.clone(),
        assessment: selection.assessment,
        backend_options,
        protocol_analysis: None,
        prove_authored_options: selection.prove_option_context(),
        prove_pointer_index: selection.prove_pointer_index,
    }
}

/// An untimed subject reads no clock limit; the package route's
/// model-check input reads no timed model, so its subject is untimed.
fn reads_no_clocks(selection: &ItemSelection) -> bool {
    selection
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.limits)
        .is_some_and(|limits| limits.max_clocks.is_some())
}

/// FR-290: the extent classification of a package-form clause's record,
/// from the kinds of its domains. The populations its `holds` atoms name
/// are population domains, which have a finite bound kind, and a package
/// form is under the infinite-trace profile, whose formula domain makes the
/// extent unbounded already, so they do not change it.
fn clause_extent(
    clause: &filament_checked::model::temporal::CheckedTemporalClause,
) -> ExtentClassification {
    let kinds = fsl_semantics::source::claim_domain_kinds(clause.claim());
    if kinds.is_empty() {
        return ExtentClassification::Bounded;
    }
    ExtentClassification::Unbounded {
        finite_bound_available: kinds.iter().all(|kind| kind.finite_kind().is_some()),
    }
}

/// FR-962's tie rule for an item over a temporal clause: EN-1 is excluded
/// from an unnamed `operation-contract` item, since a temporal clause is no
/// `invariant` state clause, and the rule selects no provider for it.
fn tie(
    candidates: CandidateOutcome,
    kind: Capability,
    named: Option<&BackendId>,
) -> CandidateOutcome {
    if named.is_some() || kind != Capability::OperationContract {
        return candidates;
    }
    fsl_route::tie::exclude_en1(candidates, kind, named, false)
}

/// What every package-route analysis item reads.
struct WorkInputs<'w, 'a> {
    engines: &'w Engines,
    /// The package route context retained for item-local bounded reads.
    exec: &'w EvalContext<'w>,
    /// The admitted bytes a provider's request carries, held when a provider
    /// decides an item.
    admitted: Option<std::sync::Arc<crate::provider::AdmittedProviderPackage>>,
    input: &'a PackageModelInput<'a>,
    package_bytes: &'a [u8],
    supply: fsl_replay::HandoffSupply<'a>,
    binding: &'w SubjectBinding<'a>,
    limits: AnalyzeLimits,
    family: &'w dyn Fn(ItemKind, &OccurrenceKey) -> Option<DeclarationFamily>,
    /// The model-check input of each premise item, which runs over its
    /// component package rather than the request's (FR-1044).
    inputs: &'w BTreeMap<RequestIndex, &'a PackageModelInput<'a>>,
    /// The checked package's user-facing aliases for model-owned type
    /// diagnostics.
    operation_contract_type_aliases: &'w BTreeMap<String, String>,
    invocation: Option<&'w filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<&'w fsl_semantics::model::observation::DocumentRef>,
    /// The recording a protocol monitor stream settles its one recording item
    /// over, in place of a supplied document (FR-644 "Protocol obligations").
    streamed: Option<&'w std::cell::OnceCell<Vec<u8>>>,
}

impl<'w, 'a: 'w> WorkInputs<'w, 'a> {
    fn checked_temporal(
        &self,
        form: &super::super::TemporalItem,
    ) -> Result<super::super::TemporalItem, filament_exact::Stop> {
        form.checked_copy(self.exec.bounds(), self.exec.builder())
    }

    fn temporal_copy_stop(
        &self,
        item: &ClaimItem,
        negotiated: &NegotiatedItem,
        family: Option<DeclarationFamily>,
        stop: filament_exact::Stop,
    ) -> AnalyzeItem<'w> {
        let backend = negotiated
            .disposition
            .target()
            .map(|backend| backend.id().as_str())
            .unwrap_or(crate::model_check::manifest::BACKEND_ID);
        AnalyzeItem::new(
            item.request_index,
            item.kind,
            family,
            fsl_route::Mode::Bounded,
            backend,
            move |_| {
                super::super::EngineReport::Refused(super::super::items::kernel_stop_refusal(stop))
            },
        )
    }

    fn model_item_inputs(&self) -> PackageItemInputs<'a> {
        PackageItemInputs {
            input: self.input,
            package_bytes: self.package_bytes,
            supply: self.supply,
            binding: self.binding.clone(),
            limits: self.limits,
            invocation: self.invocation.cloned(),
            source_observation: self.source_observation.cloned(),
        }
    }

    #[implements("FR-940-AC-28")]
    fn uses_authored_contract_checker(negotiated: &NegotiatedItem) -> bool {
        negotiated.item.kind == Capability::OperationContract
            && negotiated.disposition.target().is_some_and(|backend| {
                backend.id().as_str() == crate::contract_check::manifest::BACKEND_ID
            })
    }

    #[implements("FR-940-AC-28")]
    fn carried_contract_item(&self, negotiated: &'w NegotiatedItem) -> AnalyzeItem<'w> {
        let item = &negotiated.item;
        crate::analyze::package_contract_item(
            item.request_index,
            item.claim.clone(),
            self.input,
            super::super::request::simulation(&self.input.input(), self.binding, &self.limits),
            item.options.max_cases,
            &self.binding.universe_selectors,
            self.limits.value,
        )
    }

    #[implements("FR-940-AC-76", "FR-632-AC-1")]
    #[ix_trace_rs::string_edge]
    fn schedule_item(
        &self,
        route: Box<schedule::ScheduleRoute<'a>>,
        negotiated: &'w NegotiatedItem,
        family: Option<DeclarationFamily>,
    ) -> AnalyzeItem<'w> {
        let item = &negotiated.item;
        if negotiated
            .disposition
            .target()
            .is_some_and(|backend| backend.id().as_str() == crate::zone_check::manifest::BACKEND_ID)
        {
            route
                .task_product
                .and_then(|selected| {
                    super::super::task_product_item::prepared_item_selected(
                        super::super::request::simulation(
                            &self.input.input(),
                            self.binding,
                            &self.limits,
                        ),
                        self.limits,
                        &item.options,
                        &item.claim,
                        item.request_index,
                        selected,
                    )
                })
                .unwrap_or_else(|| AnalyzeItem::unadapted(item.request_index, item.kind, family))
        } else {
            route.item(
                item.request_index,
                self.limits
                    .engines
                    .get(fsl_foundation::Setting::ScheduleMaxDemandPoints)
                    .unwrap_or(crate::schedulability::DEFAULT_MAX_DEMAND_POINTS),
                self.limits,
            )
        }
    }

    /// The analysis item of the negotiated `negotiated` on the package
    /// route, as the source route's `work` builds it: a temporal clause
    /// over its package form, a derived deadlock-freedom item over the
    /// package route's input, and any other kind its unadapted item.
    #[ix_trace_rs::string_edge]
    #[implements("FR-940-AC-53")]
    #[implements("FR-940-AC-54")]
    #[implements("FR-940-AC-55")]
    #[implements("FR-940-AC-64")]
    #[implements("FSpec-FR-520-AC-11")]
    #[implements("FR-940-AC-6", "FR-632-AC-1")]
    #[implements("FSpec-FR-520-AC-22", "FSpec-FR-520-AC-23")]
    #[implements("FR-1051-AC-43")]
    #[implements("FSpec-FR-347-AC-2", "FSpec-FR-347-AC-4")]
    #[implements("FR-941-AC-15")]
    fn item(
        &self,
        route: Option<Route<'a>>,
        negotiated: &'w NegotiatedItem,
        cancel: &Cancel,
    ) -> AnalyzeItem<'w> {
        let item = &negotiated.item;
        let operation_contract_route = matches!(route.as_ref(), Some(Route::OperationContract(_)));
        let time_lock_route = matches!(route.as_ref(), Some(Route::TimeLock(_)));
        let temporal_kind = item.temporal_kind();
        let family = (self.family)(temporal_kind, &item.claim);
        let stopped_item = |backend: &str, stop: filament_exact::Stop| {
            AnalyzeItem::new(
                item.request_index,
                item.kind,
                family,
                fsl_route::Mode::Bounded,
                backend,
                move |_| {
                    crate::analyze::EngineReport::Refused(
                        crate::analyze::items::kernel_stop_refusal(stop),
                    )
                },
            )
        };
        if matches!(&route, Some(Route::Value(value)) if value.target.induction().is_some()) {
            if let Some(refusal) = super::induction::refusal(self.engines, negotiated, family) {
                return refusal;
            }
        }
        let mut built = match (&item.form, route) {
            (Some(ItemForm::Composition(form)), _) if item.kind == Capability::Composition => {
                let provider = negotiated.disposition.target().filter(|backend| {
                    self.engines
                        .get(backend.id())
                        .is_some_and(|engine| engine.provider().is_some())
                });
                match (provider, &self.admitted) {
                    (Some(backend), Some(admitted)) => {
                        let routed = match crate::provider::routed_composition_item(
                            self.engines.registrations(),
                            item.request_index,
                            &item.claim,
                            item.backend.as_ref(),
                            self.exec.bounds(),
                            self.exec.builder(),
                        ) {
                            Ok(routed) => routed.map(|routed| {
                                routed.with_options(item.options.backend_options.clone())
                            }),
                            Err(stop) => return stopped_item(backend.id().as_str(), stop),
                        };
                        crate::provider::package_composition_provider_item(
                            item.request_index,
                            backend.id(),
                            std::sync::Arc::clone(admitted),
                            crate::provider::PackageCompositionProviderInput {
                                package: self.input.package(),
                                bounds: self.exec.bounds(),
                                storage: self.exec.builder(),
                                family,
                                packages: self.binding.packages,
                                routed,
                                emit: self.limits.subject.emit,
                                read: self.limits.read,
                                target: crate::provider::CompositionTarget::new(
                                    item.claim.clone(),
                                    form.premises.clone(),
                                    form.assumptions.clone(),
                                    form.components.clone(),
                                ),
                            },
                        )
                    }
                    _ => AnalyzeItem::unadapted(item.request_index, item.kind, family),
                }
            }
            (Some(ItemForm::Probabilistic(form)), Some(Route::Probability))
                if item.kind == Capability::ProbabilisticSatisfaction =>
            {
                probability::item(
                    self.input,
                    self.binding,
                    &self.limits,
                    item,
                    form,
                    self.exec,
                )
            }
            (Some(ItemForm::Temporal(form)), Some(Route::Refinement(subject)))
                if item.kind == Capability::TemporalSatisfaction
                    && matches!(form.item_kind, ItemKind::Formula | ItemKind::Refinement) =>
            {
                let form = match self.checked_temporal(form) {
                    Ok(form) => form,
                    Err(stop) => return self.temporal_copy_stop(item, negotiated, family, stop),
                };
                subject.configured(form).item(item.request_index)
            }
            (_, Some(Route::ProtocolAnalysis)) => super::super::request::protocol_analysis_item(
                Box::new(self.input.package().package().clone()),
                &self.input.input(),
                self.input.package().package().name(),
                self.binding,
                item,
                &self.limits,
            ),
            (_, Some(Route::SuppliedProtocol(protocol)))
                if item.kind == Capability::FiniteReplay =>
            {
                let reference = item.options.trace.as_ref();
                let trace = admit_trace(self.exec, self.binding, reference);
                let replay_limits = match crate::protocol_analysis::finite_replay_limits(
                    self.limits,
                    self.exec.bounds(),
                    self.exec.builder(),
                ) {
                    Ok(limits) => limits,
                    Err(stop) => {
                        return AnalyzeItem::new(
                            item.request_index,
                            item.kind,
                            family,
                            fsl_route::Mode::Bounded,
                            crate::protocol_analysis::manifest::BACKEND_ID,
                            move |_| {
                                crate::analyze::EngineReport::Refused(
                                    crate::analyze::items::kernel_stop_refusal(stop),
                                )
                            },
                        )
                    }
                };
                crate::protocol_analysis::package_finite_replay_item(
                    item.request_index,
                    || crate::protocol_analysis::finite_replay::PackageFiniteReplay {
                        package: self.input,
                        binding: self.binding,
                        limits: replay_limits,
                        bytes: self.package_bytes,
                        supply: self.supply,
                        invocation: self.invocation.cloned(),
                        source_observation: self.source_observation.cloned(),
                    },
                    self.limits,
                    protocol,
                    trace,
                )
            }
            (_, Some(Route::SuppliedProtocol(protocol)))
                if item.kind == Capability::GlobalConformance =>
            {
                match item.options.recording.as_ref() {
                    Some(recording_identity) => {
                        let subject = match item.form.as_ref() {
                            Some(ItemForm::Temporal(form)) => match crate::protocol_analysis::conformance::recording_subject(
                                &self.input.input(), self.binding, &self.limits, form,
                            ) {
                                Ok(subject) => subject,
                                Err(refusal) => return crate::protocol_analysis::conformance::recording_subject_refusal(
                                    item.request_index, refusal,
                                ),
                            },
                            _ => None,
                        };
                        // A protocol monitor stream's item reads the stream's
                        // own recording; a request's item, its supplied document.
                        let recording = match self.streamed {
                            Some(streamed) => streamed.get(),
                            None => self.binding.snapshots.get(recording_identity),
                        }
                        .map(Vec::as_slice);
                        crate::protocol_analysis::conformance::package_global_recording_item(
                            item.request_index,
                            crate::protocol_analysis::conformance::PackageRecordingRequest {
                                assessed_root: item.options.assessed_root_draft.as_ref(),
                                input: self.input.input(),
                                max_messages: item.form.as_ref().and_then(|form| match form {
                                    ItemForm::Temporal(form) => form.max_messages, _ => None,
                                }),
                                max_live_instances: item.form.as_ref().and_then(|form| match form {
                                    ItemForm::Temporal(form) => form.max_live_instances, _ => None,
                                }),
                                selected_protocol: protocol,
                                subject,
                                selected_execution_instance: item.options.execution_instance.clone(),
                                selected_workflow_bindings: item.options.workflow_bindings.clone(),
                                recording_identity: Some(recording_identity.clone()),
                                recording,
                                population: item.options.population.clone(),
                                incremental: item.options.assessment
                                    == Some(super::super::request::AssessmentMode::Incremental),
                                replay_limits: self.limits.replay,
                                compensation_limits: match &item.form {
                                    Some(ItemForm::Temporal(form)) => {
                                        form.recording_compensation_limits
                                    }
                                    _ => crate::analyze::request::RecordingCompensationLimits::default(),
                                },
                                value_limits: self.limits.value,
                            },
                        )
                    }
                    None => crate::protocol_analysis::conformance::package_global_behavior_item(
                        item.request_index,
                        item.kind,
                        self.input.input().clone(),
                        self.binding.clone(),
                        self.limits,
                        protocol,
                        match item.form.as_ref() {
                            Some(ItemForm::Temporal(form)) => match self.checked_temporal(form) {
                                Ok(form) => form,
                                Err(stop) => {
                                    return self.temporal_copy_stop(item, negotiated, family, stop)
                                }
                            },
                            _ => super::super::TemporalItem::default(),
                        },
                    ),
                }
            }
            (
                Some(ItemForm::Temporal(form)),
                Some(Route::Clause {
                    subject,
                    protocol: Some(protocol),
                }),
            ) if item.kind == Capability::TemporalSatisfaction => {
                let form = match self.checked_temporal(form) {
                    Ok(form) => form,
                    Err(stop) => return self.temporal_copy_stop(item, negotiated, family, stop),
                };
                subject
                    .configured(form)
                    .protocol_item(item.request_index, protocol)
            }
            (
                Some(ItemForm::Temporal(form)),
                Some(Route::Clause {
                    subject,
                    protocol: None,
                }),
            ) if item.kind == Capability::TemporalSatisfaction => {
                if subject.facts().time_binding().is_some() {
                    let form = match self.checked_temporal(form) {
                        Ok(form) => form,
                        Err(stop) => {
                            return self.temporal_copy_stop(item, negotiated, family, stop)
                        }
                    };
                    subject.configured(form).zone_item(item.request_index)
                } else {
                    let form = match self.checked_temporal(form) {
                        Ok(form) => form,
                        Err(stop) => {
                            return self.temporal_copy_stop(item, negotiated, family, stop)
                        }
                    };
                    subject.configured(form).item(item.request_index)
                }
            }
            (Some(ItemForm::Temporal(form)), Some(Route::Hyper(subject)))
                if item.kind == Capability::TemporalSatisfaction =>
            {
                let form = match self.checked_temporal(form) {
                    Ok(form) => form,
                    Err(stop) => return self.temporal_copy_stop(item, negotiated, family, stop),
                };
                subject.configured(form).item(item.request_index)
            }
            (Some(ItemForm::Temporal(form)), Some(Route::Relation(subject)))
                if item.kind == Capability::TemporalSatisfaction =>
            {
                let form = match self.checked_temporal(form) {
                    Ok(form) => form,
                    Err(stop) => return self.temporal_copy_stop(item, negotiated, family, stop),
                };
                subject.configured(form).item(item.request_index)
            }
            (
                Some(ItemForm::Temporal(form)),
                Some(Route::ProtocolFreedom {
                    protocol,
                    protocol_key,
                }),
            ) if item.kind == Capability::TemporalSatisfaction => {
                super::super::clause_item::package_protocol_freedom_item(
                    self.input,
                    self.package_bytes,
                    self.supply,
                    self.binding.clone(),
                    self.limits,
                    super::super::clause_item::PackageProtocolSelection {
                        claim: &item.claim,
                        protocol_key,
                        form,
                        protocol,
                        index: item.request_index,
                        invocation: self.invocation.cloned(),
                        source_observation: self.source_observation.cloned(),
                    },
                    self.exec,
                )
            }
            (Some(ItemForm::Temporal(form)), Some(Route::TimeLock(source)))
                if item.kind == Capability::TemporalSatisfaction
                    && form.item_kind == ItemKind::TimeLockFreedom =>
            {
                super::super::timed_item::package_zone_time_lock_item(
                    self.model_item_inputs(),
                    source,
                    &item.claim,
                    item.request_index,
                    form,
                )
            }
            (Some(ItemForm::Temporal(form)), Some(Route::Deadlock))
                if item.kind == Capability::TemporalSatisfaction
                    && form.item_kind == ItemKind::DeadlockFreedom =>
            {
                match PackageDeadlockSubject::new_with_invocation(
                    self.model_item_inputs(),
                    &item.claim,
                    form,
                    self.exec,
                ) {
                    Ok(subject) => subject.item(item.request_index),
                    Err(stop) => stopped_item(crate::model_check::manifest::BACKEND_ID, stop),
                }
            }
            (Some(ItemForm::Temporal(form)), Some(Route::StateGraph(subject)))
                if item.kind == Capability::TemporalSatisfaction =>
            {
                let form = match self.checked_temporal(form) {
                    Ok(form) => form,
                    Err(stop) => return self.temporal_copy_stop(item, negotiated, family, stop),
                };
                subject.configured(form).item(item.request_index)
            }
            (_, Some(Route::OperationContract(input)))
                if item.kind == Capability::OperationContract
                    && negotiated.disposition.target().is_some_and(|backend| {
                        backend.id().as_str() == crate::contract_check::manifest::BACKEND_ID
                    }) =>
            {
                let (selection, simulation) = input.into_parts();
                match simulation {
                    Some(simulation) => {
                        let binding = (*self.binding).clone();
                        crate::analyze::package_simulation_item(
                            item.request_index,
                            item.claim.clone(),
                            selection,
                            simulation,
                            super::super::request::simulation(
                                &self.input.input(),
                                &binding,
                                &self.limits,
                            ),
                            item.options.max_cases,
                            &self.binding.universe_selectors,
                            self.limits.value,
                        )
                    }
                    None => crate::analyze::package_step_relation_item(
                        item.request_index,
                        item.claim.clone(),
                        selection,
                        item.options.max_cases,
                    ),
                }
            }
            (_, Some(Route::StateClause)) if Self::uses_authored_contract_checker(negotiated) => {
                self.carried_contract_item(negotiated)
            }
            (_, Some(Route::StateClause))
                if item.kind == Capability::OperationContract
                    && negotiated.disposition.target().is_some_and(|backend| {
                        backend.id().as_str() == crate::model_check::manifest::BACKEND_ID
                    }) =>
            {
                let form = match &item.form {
                    Some(ItemForm::Temporal(form)) => match self.checked_temporal(form) {
                        Ok(form) => form,
                        Err(stop) => {
                            return self.temporal_copy_stop(item, negotiated, family, stop)
                        }
                    },
                    Some(
                        ItemForm::FiniteHyper(_)
                        | ItemForm::Probabilistic(_)
                        | ItemForm::Hybrid(_)
                        | ItemForm::Composition(_),
                    )
                    | None => self.limits.engines.temporal_item(),
                };
                match PackageInvariantSubject::new(self.model_item_inputs(), &item.claim, &form) {
                    None => AnalyzeItem::unadapted(item.request_index, item.kind, family),
                    Some(subject) => match subject.item(item.request_index, self.exec) {
                        Ok(Some(item)) => item,
                        Ok(None) => AnalyzeItem::unadapted(item.request_index, item.kind, family),
                        Err(stop) => AnalyzeItem::new(
                            item.request_index,
                            item.kind,
                            family,
                            fsl_route::Mode::Bounded,
                            crate::model_check::manifest::BACKEND_ID,
                            move |_| {
                                crate::analyze::EngineReport::Refused(
                                    crate::analyze::items::kernel_stop_refusal(stop),
                                )
                            },
                        ),
                    },
                }
            }
            (_, Some(Route::Schedule(route))) if item.kind == Capability::Schedulability => {
                self.schedule_item(route, negotiated, family)
            }
            (_, Some(Route::Value(value))) if item.kind == Capability::ValueValidity => {
                let PackageValue {
                    target,
                    result_bound,
                    record,
                } = *value;
                let backend = negotiated.disposition.target().filter(|backend| {
                    self.engines
                        .get(backend.id())
                        .is_some_and(|engine| engine.provider().is_some())
                });
                if let (Some(backend), Some(admitted)) = (backend, &self.admitted) {
                    // FR-644-AC-8: the provider is sent the request the
                    // source route sends, over the admitted bytes.
                    let routed = if let Some(record) = record {
                        Some(record)
                    } else if let Some(bounds) = target.clause_extent().zip(result_bound) {
                        match crate::provider::routed_package_clause_item(
                            self.engines.registrations(),
                            item.request_index,
                            &item.claim,
                            bounds,
                            item.backend.as_ref(),
                            self.exec.bounds(),
                            self.exec.builder(),
                        ) {
                            Ok(routed) => routed,
                            Err(stop) => return stopped_item(backend.id().as_str(), stop),
                        }
                    } else {
                        None
                    }
                    .map(|routed| routed.with_options(item.options.backend_options.clone()));
                    crate::provider::package_provider_item(
                        item.request_index,
                        backend.id(),
                        std::sync::Arc::clone(admitted),
                        crate::provider::PackageProviderInput {
                            family,
                            packages: self.binding.packages,
                            routed,
                            emit: self.limits.subject.emit,
                            read: self.limits.read,
                            value: self.limits.value,
                            target,
                        },
                    )
                } else {
                    crate::analyze::value_item_in(
                        item.request_index,
                        family,
                        Ok(crate::value_check::ValueRequest {
                            target: crate::value_check::NativeValueTarget::new(target),
                            max_cases: item.options.max_cases,
                            reported: None,
                        }),
                        self.limits.value,
                    )
                }
            }
            _ => AnalyzeItem::unadapted(item.request_index, item.kind, family),
        };
        let expected = match &item.form {
            _ if operation_contract_route => Some(crate::contract_check::manifest::BACKEND_ID),
            _ if time_lock_route => Some(crate::zone_check::manifest::BACKEND_ID),
            _ if matches!(
                item.kind,
                Capability::GlobalConformance
                    | Capability::LocalProjection
                    | Capability::Realizability
            ) =>
            {
                Some(crate::protocol_analysis::manifest::BACKEND_ID)
            }
            // A timed model's graph item is EN-6's, as the source route's
            // `state_graph_item` selects it; an untimed one is EN-1's.
            Some(ItemForm::Temporal(_))
                if !self
                    .inputs
                    .get(&item.request_index)
                    .copied()
                    .unwrap_or(self.input)
                    .input()
                    .time_sources
                    .is_empty() =>
            {
                Some(crate::zone_check::manifest::BACKEND_ID)
            }
            Some(ItemForm::Temporal(_)) => Some(crate::model_check::manifest::BACKEND_ID),
            Some(ItemForm::Probabilistic(form)) => match form.evidence {
                fsl_route::EvidenceKind::Exact => {
                    Some(crate::exact_probabilistic::manifest::BACKEND_ID)
                }
                fsl_route::EvidenceKind::Statistical => {
                    Some(crate::statistical::manifest::BACKEND_ID)
                }
            },
            Some(ItemForm::FiniteHyper(_) | ItemForm::Hybrid(_) | ItemForm::Composition(_))
            | None => None,
        };
        if let (Some(expected), fsl_route::routing::RouteDisposition::Supported(candidate)) =
            (expected, &negotiated.disposition)
        {
            if candidate.id().as_str() != expected {
                built.diagnostic_grant_required = false;
                built.work = Some(super::super::ItemWork::Engine(Box::new(
                    move |_, _, _, _, _| {
                        Ok(super::super::EngineReport::Refused(
                            super::super::Refusal::Unsupported(
                                fsl_route::NegotiationOutcome::UnsupportedRequestedCapability
                                    .code(),
                            ),
                        ))
                    },
                )));
            }
        }
        built.kind = item.kind;
        built.family = family;
        built.claim = Some(item.claim.clone());
        built.mode = match item.extent {
            ExtentClassification::Bounded => fsl_route::Mode::Bounded,
            ExtentClassification::Unbounded { .. } => fsl_route::Mode::Unbounded,
        };
        // FR-940: the source route's decision itself, not a copy of it.
        let unbounded_name = package_operation_contract_unbounded_name(
            self.input.package(),
            self.input.input().types,
            self.operation_contract_type_aliases,
            &item.claim,
            (self.exec.bounds(), self.exec.builder()),
        );
        built = super::super::request::contract_checker_bound(
            built,
            item,
            unbounded_name.as_ref().ok().and_then(|name| name.clone()),
            &negotiated.disposition,
        );
        if let Err(stop) = unbounded_name {
            built.work = Some(super::super::ItemWork::Engine(Box::new(
                move |_, _, _, _, _| {
                    Ok(super::super::EngineReport::Refused(
                        super::super::items::kernel_stop_refusal(stop),
                    ))
                },
            )));
        }
        built.required(item.options.required).disposed(
            negotiated.disposition.clone(),
            negotiated.diagnostic.clone(),
        )
    }
}

/// The named integer binder whose exact package requirement key is unbounded.
/// This mirrors the source route's use of the requirement record: the package
/// row's `DomainKey` is joined to the admitted clause binder key before its
/// user-authored name is published. The identities read are retained under
/// `bounds` and `storage`; a stop there is returned as the stop it is.
#[implements("FR-104-AC-20")]
fn package_operation_contract_unbounded_name(
    package: &BarePackage<'_>,
    types: &filament_semantic_value::declaration::TypeEnvironment,
    aliases: &BTreeMap<String, String>,
    claim: &OccurrenceKey,
    (bounds, storage): (&filament_exact::Bounds, &filament_exact::StorageBudget),
) -> Result<Option<String>, Stop> {
    use filament_contract_model::{CapabilityKind, DomainKey, DomainKind, RequirementExtent};
    use fsl_package::BareSelectionFailure;

    let selection_stop = |failure: BareSelectionFailure| match failure {
        BareSelectionFailure::NativeJoin(error) => (*error).into_stop().ok(),
        _ => None,
    };

    let mut found = None;
    for row in package.package().requirement_items().iter() {
        bounds.poll()?;
        if row.kind == CapabilityKind::OperationContract
            && row.occurrence.ordinal == claim.origin().ordinal()
            && package.node_key(&row.claim, bounds, storage)?.as_ref() == Some(claim.node())
        {
            found = Some(row);
            break;
        }
    }
    let Some(row) = found else { return Ok(None) };
    let mut integer_domains = Vec::new();
    if let RequirementExtent::Unbounded(domains) = &row.extent {
        for (domain, kind) in domains {
            bounds.poll()?;
            if *kind == DomainKind::Integer {
                integer_domains.push(domain.clone());
            }
        }
    }
    let declarations = match package.state_clause_declarations(bounds, storage) {
        Ok(declarations) => declarations,
        Err(failure) => match selection_stop(failure) {
            Some(stop) => return Err(stop),
            None => return Ok(None),
        },
    };
    let mut declaration = None;
    for candidate in &declarations {
        bounds.poll()?;
        if candidate.identity == *claim.node() && candidate.claim == *claim.origin() {
            declaration = Some(candidate);
            break;
        }
    }
    let Some(declaration) = declaration else {
        return Ok(None);
    };
    let clause = match package.project_state_clause(
        &declaration.identity,
        &declaration.name,
        bounds,
        storage,
    ) {
        Ok(clause) => clause,
        Err(failure) => match selection_stop(failure) {
            Some(stop) => return Err(stop),
            None => return Ok(None),
        },
    };
    for (binder, (name, _)) in clause.binders().iter().zip(clause.parameters()) {
        bounds.poll()?;
        for domain in &integer_domains {
            bounds.poll()?;
            let DomainKey::Node { node, path } = domain else {
                continue;
            };
            if path.is_empty() && package.node_key(node, bounds, storage)?.as_ref() == Some(binder)
            {
                return Ok(Some(name.clone()));
            }
        }
    }

    // The selected clause is always read. Its effective operation candidate
    // adds preconditions declared on the candidate or its ancestors, and the
    // receiver's type contributes its own invariants and inherited ones.
    // Clause projections retain recursively called predicates as functions.
    let selected_operation = declaration.operation.as_ref();
    let receiver = &declaration.context;
    let mut effective_declarations = Vec::new();
    for candidate in &declarations {
        bounds.poll()?;
        let selected =
            candidate.identity == declaration.identity && candidate.claim == declaration.claim;
        let invariant =
            candidate.invariant && types.conforms(receiver, &candidate.context, bounds, storage)?;
        let precondition = match (
            candidate.observation == filament_checked::model::observation::Observation::Pre,
            candidate.operation.as_ref(),
            selected_operation,
        ) {
            (true, Some(effective), Some(selected))
                if effective.operation == selected.operation =>
            {
                types.conforms(&selected.declaring, &effective.declaring, bounds, storage)?
            }
            _ => false,
        };
        if selected || invariant || precondition {
            effective_declarations.push(candidate);
        }
    }
    for effective in effective_declarations {
        bounds.poll()?;
        let projected = match package.project_state_clause(
            &effective.identity,
            &effective.name,
            bounds,
            storage,
        ) {
            Ok(projected) => projected,
            Err(failure) => match selection_stop(failure) {
                Some(stop) => return Err(stop),
                None => return Ok(None),
            },
        };
        let projection = projected.projection();
        let mut pending = Vec::with_capacity(projection.nodes.len());
        for index in 0..projection.nodes.len() {
            bounds.poll()?;
            pending.push(index);
        }
        let mut visited_functions = std::collections::BTreeSet::new();
        while let Some(index) = pending.pop() {
            bounds.poll()?;
            let Some(kind) = projection.kind(index) else {
                continue;
            };
            let value_type = projection.value_type(index);
            if matches!(kind, filament_checked::NodeKind::Attribute { .. }) && value_type.is_none()
            {
                return Ok(None);
            }
            match kind {
                filament_checked::NodeKind::Attribute { field, .. }
                    if value_type == Some(&filament_exact::ValueType::Integer) =>
                {
                    if let Some(object_type) = types.object_type(field.owner.clone()) {
                        let mut integer_attribute = false;
                        for attribute in object_type.attributes() {
                            bounds.poll()?;
                            if attribute.name() == field.name
                                && attribute.value_type() == &filament_exact::ValueType::Integer
                            {
                                integer_attribute = true;
                                break;
                            }
                        }
                        if integer_attribute {
                            let segment = fsl_semantics::model::intake::type_identity_segment(
                                field.owner.original().package(),
                                field.owner.original().node(),
                            )
                            .map(str::to_owned)
                            .unwrap_or_else(|| object_type.name().to_string());
                            let type_name =
                                aliases.get(field.owner.original().package()).map_or_else(
                                    || segment.clone(),
                                    |alias| format!("{alias}::{segment}"),
                                );
                            return Ok(Some(format!("{type_name}.{}", field.name)));
                        }
                    }
                }
                filament_checked::NodeKind::Call { function, .. }
                | filament_checked::NodeKind::ImportedCall { function, .. } => {
                    if visited_functions.insert(*function) {
                        if let Some(function) = projection.function(*function) {
                            pending.push(function.body);
                        }
                    }
                }
                _ => {}
            }
            if let Some(children) = projection.children(index) {
                for child in children {
                    bounds.poll()?;
                    pending.push(*child);
                }
            }
        }
    }
    Ok(None)
}

/// The typed refusal of a package whose model-check input meets a form the
/// package route does not read.
#[implements("FR-753-AC-11")]
#[implements("FR-531-AC-69")]
fn input_refusal(refusal: PendingPackageForm) -> PackageRunError {
    match refusal {
        PendingPackageForm::Form { form, node } => PackageRunError::Pending(Box::new(PendingPackageFamily {
            item: None,
            note: None,
            family: PendingFamily::ModelForm(form),
            node: Some(node),
        })),
        PendingPackageForm::SourceModel(fault) if fault.operation_effect_cause().is_some() => {
            PackageRunError::SourceOperationEffect(fault)
        }
        refusal @ (PendingPackageForm::InvalidBinding
        | PendingPackageForm::World(_)
        | PendingPackageForm::ImportedUse(_)
        | PendingPackageForm::Task(_)
        | PendingPackageForm::Preparation(_)
        | PendingPackageForm::Model(_)
        | PendingPackageForm::Operations(_)
        | PendingPackageForm::TimedProjection(_)
        | PendingPackageForm::PlanProjection(_)
        | PendingPackageForm::ProbabilisticNodes(_)
        | PendingPackageForm::Probabilistic(_)
        | PendingPackageForm::Reward(_)
        | PendingPackageForm::MultipleTimedPreconditions { .. }
        | PendingPackageForm::MultipleTimedPostconditions { .. }
        // Only `source_object_probabilistic_model` reads the source-object
        // rows, so `of` never gives this one.
        | PendingPackageForm::SourceModel(_)) => PackageRunError::Input(refusal),
    }
}

/// One component package a selected composition's premise items run over:
/// its retained dependency artifact and the package view the request's join
/// authenticated for it.
struct ComponentPackage<'a> {
    artifact: &'a fsl_package::DependencyArtifact,
    /// The artifacts admitted before this one, which its replay admits first.
    admitted_before: &'a [fsl_package::DependencyArtifact],
    package: &'a BarePackage<'a>,
}

/// The package route's composition front end (FR-940, FR-1044): it resolves
/// a component guarantee over the component's admitted package as the
/// package route resolves any temporal clause, and keeps the route it runs
/// on.
struct PackageCompositions<'e, 'r> {
    exec: &'e EvalContext<'e>,
    limits: &'r AnalyzeLimits,
    registry: &'r Registry,
    subject: &'r SubjectSelection,
    dependencies: &'r [fsl_package::DependencyArtifact],
    /// Each component package's identity and the claim reads over it.
    components: Vec<(&'r str, ClaimReads<'e, 'r, 'r>)>,
    /// The route of each premise item that runs.
    routes: BTreeMap<RequestIndex, Route<'r>>,
    /// The model-check input each premise item runs over.
    inputs: BTreeMap<RequestIndex, &'r PackageModelInput<'r>>,
    /// The claims of the premise items that run: temporal clauses.
    claims: Vec<OccurrenceKey>,
}

impl<'r> super::composition_item::CompositionFront for PackageCompositions<'_, 'r> {
    type Error = PackageRunError;

    fn exec(&self) -> &EvalContext<'_> {
        self.exec
    }

    fn registry(&self) -> &Registry {
        self.registry
    }

    fn subject(&self) -> &SubjectSelection {
        self.subject
    }

    fn component_graph(
        &self,
        identity: &str,
    ) -> Result<fsl_package_base::wire_id::WireGraph, super::composition_item::Unavailable> {
        let artifact = self
            .dependencies
            .iter()
            .find(|artifact| artifact.identity == identity)
            .ok_or(super::composition_item::Unavailable::NotDependency)?;
        super::super::DocumentGraphs::of_bytes(
            &artifact.bytes,
            super::super::reference_output::identity_limits(self.limits),
            self.exec.bounds(),
            self.exec.builder(),
        )
        .map_err(|error| match error {
            fsl_package_base::wire_id::BoundedWireGraphError::Stop(stop) => {
                super::composition_item::Unavailable::Stopped(stop)
            }
            fsl_package_base::wire_id::BoundedWireGraphError::Graph(error) => {
                super::composition_item::Unavailable::Emission(
                    super::super::GraphUnavailable::Unreadable(error.to_string()),
                )
            }
        })
    }

    fn guarantee_item(
        &mut self,
        index: RequestIndex,
        clause: &super::composition_item::GuaranteeClause,
        identity: &str,
    ) -> Result<super::composition_item::GuaranteeResolution, PackageRunError> {
        let fault = || PackageRunError::from(AnalyzeDocumentError::Fault);
        let Some((_, reads)) = self
            .components
            .iter()
            .find(|(component, _)| *component == identity)
        else {
            return Ok(super::composition_item::GuaranteeResolution::Settled(
                super::composition_item::failed(index, &clause.name),
            ));
        };
        let view = reads.package;
        // `from_view` authenticated the clause's owner and node: its name row
        // in that owner must name the same declaration, else the facts
        // disagree and the run faults rather than analyze another clause.
        let row = view
            .clause_names()
            .iter()
            .find(|row| row.name.as_ref() == clause.name)
            .ok_or_else(fault)?;
        let key = clause_declaration_key(view, &row.declaration, reads.exec)?.ok_or_else(fault)?;
        if key != clause.node {
            return Err(fault());
        }
        let claim = super::occurrence_key(key, "claim", row.occurrence, reads.exec)
            .map_err(|stop| PackageRunError::from(super::stopped(reads.exec, stop)))?;
        let selection = super::composition_item::guarantee_selection(clause);
        match reads.clause(index, &clause.name, &claim, &selection)? {
            Resolution::Settled(settled) => Ok(
                super::composition_item::GuaranteeResolution::Settled(settled),
            ),
            Resolution::Claim(claim, ClauseRoute { subject, protocol }) => {
                let owning_model = owner_of_clause(view, subject.clause());
                self.claims.push(subject.occurrence().clone());
                if let Some(input) = reads.input {
                    self.inputs.insert(index, input);
                }
                self.routes
                    .insert(index, Route::Clause { subject, protocol });
                Ok(super::composition_item::GuaranteeResolution::Claim {
                    claim,
                    owning_model,
                })
            }
        }
    }

    #[implements("FR-1044-AC-18", "FSpec-FR-176-AC-10")]
    fn documents(&self) -> Vec<fsl_replay::planner::DocumentDigest> {
        let first = self.components.first();
        first.map_or_else(Vec::new, |(_, reads)| {
            super::composition_item::subject_documents(reads.binding)
        })
    }
}

/// The declaration key of the temporal subject declared at `declaration`;
/// `None` when the package holds no readable subject there. A stop of the
/// read stops the run.
fn clause_declaration_key(
    view: &BarePackage<'_>,
    declaration: &CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<Option<filament_exact::NodeKey>, PackageRunError> {
    let stopped = |stop| PackageRunError::from(super::stopped(exec, stop));
    let Ok(subject) = fsl_package::checked_views::temporal_subject(
        view.package(),
        declaration,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(stopped)?
    else {
        return Ok(None);
    };
    subject
        .declaration_key(exec.bounds(), exec.builder())
        .map_err(stopped)
}

/// The facts of the composition declared at `node`, read from the admitted
/// package under the invocation's bounds and storage.
fn composition_facts(
    package: &BarePackage<'_>,
    node: &CheckedNodeId,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<super::composition_item::CompositionFacts, PackageRunError> {
    let refused = |refusal| PackageRunError::Composition {
        node: node.clone(),
        refusal,
    };
    let view = package
        .composition(node, bounds, storage)
        .map_err(|refusal| refused(Box::new(refusal.into())))?;
    super::composition_item::CompositionFacts::of_admitted(package, &view, bounds, storage)
        .map_err(refused)
}

/// Whether the package node `node` is a component-composition declaration.
fn is_component_composition(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<bool, PackageRunError> {
    for candidate in &view.package().resolved_graph().nodes {
        poll_package(exec)?;
        if candidate.node_id == *node {
            return Ok(candidate.semantic_form.as_ref()
                == filament_contract_model::CorrespondenceForm::ComponentComposition.as_wire());
        }
    }
    Ok(false)
}

/// FR-620 "Subject, compilation and default items" over a package, as the
/// source route's `default_items` writes them: one item per kind each claim
/// admits and each component composition not under `assume-guarantee`
/// (FR-1044), in source order (a unit's position in the package's source
/// list, then the start byte of the declaration span), then each task-set
/// schedulability claim, then the derived deadlock-freedom item when the
/// subject reads exactly one model that does not opt out. Each item carries
/// the published default of every setting.
#[implements("FR-620-AC-5", "FR-620-AC-10", "FR-1044-AC-10")]
#[implements("FR-124-AC-12", "FSpec-FR-368-AC-22")]
#[implements("FR-1048-AC-4")]
fn default_selections(
    view: &BarePackage<'_>,
    binding: &SubjectBinding<'_>,
    subject: &SubjectSelection,
    limits: &AnalyzeLimits,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<ItemSelection>, PackageRunError> {
    use filament_contract_model::CheckedSourceRegion;

    let units = &view.package().lock().sources;
    let span = |region: &CheckedSourceRegion| -> Result<(usize, u64), PackageRunError> {
        let mut position = None;
        for (index, unit) in units.iter().enumerate() {
            poll_package(exec)?;
            if unit.authority == region.source.authority && unit.identity == region.source.identity
            {
                position = Some(index);
                break;
            }
        }
        Ok((position.unwrap_or(usize::MAX), region.start))
    };
    let mut claims: Vec<((usize, u64), String, Vec<Capability>)> = Vec::new();
    for row in view.clause_names() {
        poll_package(exec)?;
        claims.push((
            span(&row.declaration_region)?,
            row.name.to_string(),
            vec![Capability::TemporalSatisfaction],
        ));
    }
    let mut schedulability: Vec<((usize, u64), String)> = Vec::new();
    let mut declarations: Vec<&CheckedNodeId> = Vec::new();
    for row in view.claim_names() {
        poll_package(exec)?;
        let mut seen = false;
        for declaration in &declarations {
            poll_package(exec)?;
            if **declaration == row.declaration {
                seen = true;
                break;
            }
        }
        if seen {
            continue;
        }
        declarations.push(&row.declaration);
        let name = row.qualified_name.join("::");
        let at = span(&row.declaration_region)?;
        if is_schedulability(view, &row.declaration, exec)? {
            schedulability.push((at, name));
            continue;
        }
        let kinds = if is_component_composition(view, &row.declaration, exec)? {
            // FR-1044: a component composition is a default item; FSpec
            // FR-491 selects an `assume-guarantee` declaration by name only.
            use fsl_package::CompositionViewRefusal;
            let assume_guarantee =
                match view.composition(&row.declaration, exec.bounds(), exec.builder()) {
                    Ok(composition) => {
                        fsl_semantics::check::CompositionRule::from_spelling(composition.rule())
                            == Some(fsl_semantics::check::CompositionRule::AssumeGuarantee)
                    }
                    Err(CompositionViewRefusal::Native(error)) => match error.into_stop() {
                        Ok(stop) => return Err(super::stopped(exec, stop).into()),
                        Err(_) => false,
                    },
                    Err(CompositionViewRefusal::StructuralKey(
                        fsl_package_base::wire_id::WireIdError::Stopped(stop),
                    )) => return Err(super::stopped(exec, stop).into()),
                    Err(_) => false,
                };
            if assume_guarantee {
                continue;
            }
            vec![Capability::Composition]
        } else if is_state_graph(view, &row.declaration, exec)? {
            vec![Capability::TemporalSatisfaction]
        } else if is_state_clause(view, &row.declaration, exec)? {
            vec![Capability::OperationContract]
        } else {
            Vec::new()
        };
        claims.push((at, name, kinds));
    }
    claims.sort_by_key(|(left, ..)| *left);
    schedulability.sort_by_key(|(left, _)| *left);
    let item = |name: String, kind: Option<Capability>| ItemSelection {
        claim: Some(name),
        kind: kind.map(|kind| capability_wire(kind).to_owned()),
        ..ItemSelection::default()
    };
    let mut items: Vec<ItemSelection> = Vec::new();
    for (_, name, kinds) in claims {
        poll_package(exec)?;
        if kinds.is_empty() {
            // A claim form with no package record of its kinds yet: the
            // name alone, which the name tables settle.
            items.push(item(name, None));
            continue;
        }
        for kind in ALL_CAPABILITIES.iter().filter(|kind| kinds.contains(kind)) {
            poll_package(exec)?;
            items.push(item(name.clone(), Some(*kind)));
        }
    }
    for (_, name) in schedulability {
        poll_package(exec)?;
        items.push(item(name, Some(Capability::Schedulability)));
    }
    if let Some(selected) = subject.protocol.as_ref() {
        append_protocol_defaults(
            view,
            binding,
            subject,
            limits,
            exec,
            &selected.protocol,
            &mut items,
        )?;
        return Ok(items);
    }
    let read = model_read_identities(view, binding, exec)?;
    if let [identity] = read.as_slice() {
        if !model_opts_out(view, identity, exec)? {
            items.push(deadlock_selection(identity.clone()));
        }
    }
    Ok(items)
}

/// Derive protocol obligations from the admitted tree, after authored items.
#[implements("FR-1048-AC-4")]
#[implements("FR-224-AC-3", "FR-224-AC-7", "FR-224-AC-8", "FR-224-AC-9")]
fn append_protocol_defaults(
    view: &BarePackage<'_>,
    binding: &SubjectBinding<'_>,
    subject: &SubjectSelection,
    limits: &AnalyzeLimits,
    exec: &mut EvalContext<'_>,
    protocol: &str,
    items: &mut Vec<ItemSelection>,
) -> Result<(), PackageRunError> {
    let mut has_formula = false;
    for selection in items.iter() {
        poll_package(exec)?;
        for row in view.clause_names() {
            poll_package(exec)?;
            if Some(row.name.as_ref()) == selection.claim.as_deref() {
                has_formula = true;
                break;
            }
        }
        if has_formula {
            break;
        }
    }
    if !has_formula {
        return Ok(());
    }
    let Some(form) = view
        .protocol_execution_named(protocol)
        .map_err(|_| PackageRunError::from(AnalyzeDocumentError::Fault))?
    else {
        return Ok(());
    };
    let derived = |name: String, kind| ItemSelection {
        claim: Some(name),
        kind: Some(capability_wire(Capability::TemporalSatisfaction).to_owned()),
        temporal: Some(super::TemporalSelection {
            item_kind: Some(kind),
            ..super::TemporalSelection::default()
        }),
        ..ItemSelection::default()
    };
    let terminal_any = if let Some(term) = form
        .protocol
        .terminal()
        .and_then(|id| view.package().term(id))
    {
        if let Some(mode) = protocol_member(term, "mode", exec)? {
            mode.literal_read(exec.bounds(), exec.builder())
                .map_err(|stop| super::stopped(exec, stop))?
                .is_some_and(|literal| {
                    matches!(literal.value, fsl_package::CheckedLiteralValue::Text("any"))
                })
        } else {
            false
        }
    } else {
        false
    };
    if !terminal_any {
        items.push(derived(
            protocol.to_owned(),
            super::ItemKindSelection::DeadlockFreedom,
        ));
    }
    let mut has_race_candidate = || {
        let input = match PackageModelInput::of_bounded(
            view,
            binding.packages,
            limits.subject.normalization,
            exec.bounds(),
            exec.builder(),
        ) {
            Ok(input) => input,
            Err(error) => match error.into_stop() {
                Ok(stop) => return Err(stop),
                Err(_) => return Ok(None),
            },
        };
        let Ok(Some(protocol)) = protocol_binding(subject, &input) else {
            return Ok(None);
        };
        super::super::protocol_item::package_race_candidate(
            &input.input(),
            binding,
            limits,
            &protocol,
            exec,
        )
    };
    let candidate = has_race_candidate()
        .map_err(|stop| super::stopped(exec, stop))?
        .transpose()
        .map_err(|(stop, bound)| {
            AnalyzeDocumentError::from(super::super::AnalyzeRefusal::ProtocolSelection {
                stop,
                bound,
            })
        })?;
    if candidate == Some(true) {
        items.push(derived(
            protocol.to_owned(),
            super::ItemKindSelection::RaceFreedom,
        ));
    }
    let mut repeats = form
        .controls
        .iter()
        .filter(|control| control.operation == fsl_package::protocol_view::ControlOperation::Repeat)
        .collect::<Vec<_>>();
    repeats.sort_by_key(|repeat| repeat.id.index());
    for repeat in repeats {
        poll_package(exec)?;
        let name = format!("{protocol}::{}", repeat.path.join("::"));
        if protocol_proof_repeat_name(view, &name, exec)?.is_none() {
            continue;
        }
        items.push(derived(
            name.clone(),
            super::ItemKindSelection::LoopInvariant,
        ));
        if matches!(protocol_member(&repeat.node.body, "maximum", exec)?,
            Some(fsl_package::CheckedTerm::Aggregate { members, .. }) if members.is_empty())
        {
            items.push(derived(name, super::ItemKindSelection::LoopTermination));
        }
    }
    Ok(())
}

/// Whether the model `identity` declares `terminal any`, which opts its
/// subject out of the deadlock-freedom item (FR-124).
#[implements("FR-124-AC-12", "FR-940-AC-75")]
fn model_opts_out(
    view: &BarePackage<'_>,
    identity: &str,
    exec: &EvalContext<'_>,
) -> Result<bool, PackageRunError> {
    for terminal in view.package().terminal_rows() {
        poll_package(exec)?;
        if terminal.model.package.as_ref() == identity
            && matches!(
                terminal.declaration,
                filament_contract_model::TerminalDeclaration::Any
            )
        {
            return Ok(true);
        }
    }
    Ok(false)
}

/// The selected model identities whose populations the subject's universes
/// cover. As on the source route, a subject covering none reads them all.
#[implements("FR-124-AC-12", "FSpec-FR-368-AC-22")]
fn model_read_identities(
    view: &dyn AnalysisView,
    binding: &SubjectBinding<'_>,
    exec: &EvalContext<'_>,
) -> Result<Vec<String>, PackageRunError> {
    let mut all = Vec::new();
    for selection in view.model_selections() {
        poll_package(exec)?;
        all.push(selection.identity);
    }
    let mut read = Vec::new();
    for identity in &all {
        poll_package(exec)?;
        let mut selected = false;
        for universe in &binding.universes {
            poll_package(exec)?;
            if universe.population.package == **identity {
                selected = true;
                break;
            }
        }
        if selected {
            read.push(identity.clone());
        }
    }
    if read.is_empty() {
        Ok(all)
    } else {
        Ok(read)
    }
}

/// The deadlock-freedom selection of the model `identity` with the published
/// default of every setting.
fn deadlock_selection(identity: String) -> ItemSelection {
    ItemSelection {
        claim: Some(identity),
        temporal: Some(super::TemporalSelection {
            item_kind: Some(super::ItemKindSelection::DeadlockFreedom),
            ..super::TemporalSelection::default()
        }),
        ..ItemSelection::default()
    }
}

/// The anchor of the model `identity`'s derived items: its `model_root` node
/// with the `generated` occurrence 0, retained under `exec`.
fn model_deadlock_claim(
    identity: &str,
    exec: &EvalContext<'_>,
) -> Result<OccurrenceKey, PackageRunError> {
    let stopped = |stop| PackageRunError::from(super::stopped(exec, stop));
    let root = fsl_semantics::check::model_root_key(
        &filament_checked::model::domain_package::DomainPackageRef {
            identity: identity.to_owned(),
        },
        exec.bounds(),
        exec.builder(),
    )
    .map_err(stopped)?;
    OccurrenceKey::generated(root, exec.bounds(), exec.builder()).map_err(stopped)
}

/// Whether the package node `node` is a `claim`/`schedulability` node (FR-246).
#[ix_trace_rs::string_edge]
fn is_schedulability(
    view: &dyn AnalysisView,
    node: &CheckedNodeId,
    exec: &EvalContext<'_>,
) -> Result<bool, PackageRunError> {
    for candidate in &view.package().resolved_graph().nodes {
        poll_package(exec)?;
        if candidate.node_id == *node {
            return Ok(&*candidate.node_tag
                == filament_contract_model::CheckedNodeTag::Claim.as_wire()
                && candidate.semantic_form.as_ref()
                    == filament_contract_model::ClaimForm::Schedulability.as_wire());
        }
    }
    Ok(false)
}

/// The refusal of a declaration whose package rows the route cannot read as
/// a closed-form subject: typed, naming the declaration.
fn pending_declaration(
    index: RequestIndex,
    name: &str,
    declaration: &CheckedNodeId,
) -> PackageRunError {
    PackageRunError::Pending(Box::new(PendingPackageFamily {
        item: Some(PendingPackageItem::new(
            index,
            name,
            Capability::Schedulability,
        )),
        note: None,
        family: PendingFamily::Declaration,
        node: Some(declaration.clone()),
    }))
}

/// The record of a model-relation form whose projection EN-1 refuses. Each
/// arm names EN-1 (FSL FR-281 "Engine refusals": the record names the engine
/// that decided the refusal).
fn model_relation_refusal_record(
    index: RequestIndex,
    refused: super::super::Refusal,
) -> Option<TerminalRecord> {
    let backend = || BackendId::new(crate::model_check::manifest::BACKEND_ID);
    Some(match refused {
        super::super::Refusal::UnsupportedWithDetail(code, details) => {
            TerminalRecord::disposition_unsupported_by(index, Some(backend()), code, *details)
        }
        super::super::Refusal::FailedWithDetail(code, details) => {
            TerminalRecord::failed_with(index, backend(), code).with_diagnostic_detail(*details)
        }
        super::super::Refusal::Failed(code) => TerminalRecord::failed_with(index, backend(), code),
        _ => return None,
    })
}

#[cfg(test)]
mod model_relation_record_tests {
    use super::*;
    use ix_trace_rs::trace;

    /// QSL-2850 FSL FR-281 "Engine refusals": an unsupported model-relation
    /// projection refusal names EN-1 as its siblings do.
    #[trace("TC-763", "FR-281-AC-11")]
    #[test]
    fn an_unsupported_model_relation_projection_names_en_1() {
        let mut details = Map::new();
        details.insert("fact".to_owned(), json!("model-relation-body"));
        let refused = super::super::super::Refusal::unsupported_with_detail(
            CatalogCode::new("unsupported_construct", "not-yet-implemented"),
            details,
        );
        let record = model_relation_refusal_record(RequestIndex::new(0), refused)
            .expect("an unsupported refusal settles a record");
        assert_eq!(
            record.backend(),
            Some(&BackendId::new(crate::model_check::manifest::BACKEND_ID))
        );
    }
}
