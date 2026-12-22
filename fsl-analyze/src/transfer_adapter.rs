// SPDX-License-Identifier: AGPL-3.0-or-later
//! The semantic adapter for native refinement transfer (ADR-043).

use filament_checked::model::refinement::CheckedRefinement;
use filament_checked::model::temporal::{CheckedTemporalClauseNode, TemporalProfile};
use filament_exact::Cancel;
use filament_exact::ValueType;
use fsl_foundation::Code;
use fsl_replay::planner::{
    read_premise_item, ItemKey, SuppliedTransferPremise, TransferClauseSelection, TransferPremise,
};
use fsl_replay::planner::{PlannerValue, StepForStep};
use fsl_replay::spine::CheckedUnit;
use fsl_replay::{CertificationPolicy, TerminalRecord};
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use crate::analyze::document::{
    resolve_items, settle_run, AnalyzeDocumentError, AnalyzeRun, DocumentSelection, ItemSelection,
    Negotiate, ResolvedItem, SubjectSelection, UniverseRefusal,
};
use crate::analyze::{AnalyzeLimits, Engines, SourceProvision, SubjectBinding};
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::{
    document_reference, AdmissionFailure, DocumentProvision, DocumentRef,
};

/// Checked declarations selected for one refinement transfer.
pub(crate) struct SelectedTransfer<'g> {
    /// The selected checked refinement.
    pub(crate) refinement: &'g CheckedRefinement,
    /// FSL-owned source facts for the selected refinement.
    pub(crate) source: fsl_semantics::check::SourceRefinement<'g>,
    /// Selected temporal clauses, in request order.
    pub(crate) clauses: Vec<&'g CheckedTemporalClauseNode>,
}

enum TransferSelectionStage {
    Select,
    Admit,
}

/// A refused checked refinement-transfer selection.
pub struct TransferSelectionRefusal {
    /// The selection stage.
    stage: TransferSelectionStage,
    /// The request member at fault.
    member: String,
    /// Stable refusal cause.
    cause: &'static str,
    /// Catalogued diagnostic code.
    code: Code,
    /// Human-readable refusal message.
    message: String,
    /// Structured refusal details.
    details: serde_json::Map<String, Value>,
}

impl TransferSelectionRefusal {
    /// Selection stage that refused the request.
    pub fn stage(&self) -> &'static str {
        match self.stage {
            TransferSelectionStage::Select => "select",
            TransferSelectionStage::Admit => "admit",
        }
    }
    /// Request member at fault.
    pub fn member(&self) -> &str {
        &self.member
    }
    /// Stable refusal cause.
    pub fn cause(&self) -> &'static str {
        self.cause
    }
    /// Catalogued diagnostic code.
    pub fn code(&self) -> Code {
        self.code
    }
    /// Human-readable refusal message.
    pub fn message(&self) -> &str {
        &self.message
    }
    /// Structured refusal details.
    pub fn details(&self) -> &serde_json::Map<String, Value> {
        &self.details
    }
}

fn selection_refusal(
    member: impl Into<String>,
    cause: &'static str,
    code: Code,
    message: impl Into<String>,
) -> TransferSelectionRefusal {
    TransferSelectionRefusal {
        stage: TransferSelectionStage::Select,
        member: member.into(),
        cause,
        code,
        message: message.into(),
        details: serde_json::Map::new(),
    }
}

/// Resolve the models, refinement, and temporal claims for a transfer request.
#[implements("FR-1031-AC-2", "FR-1031-AC-3", "FR-1031-AC-5")]
pub(crate) fn select_transfer<'g>(
    graph: &'g fsl_semantics::check::SourceCheckedGraph,
    abstract_model: &str,
    concrete_model: &str,
    refinement_name: &str,
    clause_names: &[String],
    bounds: &filament_exact::Bounds,
) -> Result<SelectedTransfer<'g>, TransferExecutionFailure> {
    for (side, model) in [("abstract", abstract_model), ("concrete", concrete_model)] {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        if graph.checked().model_package_identity(model).is_none() {
            return Err(TransferExecutionFailure::Selection(selection_refusal(
                format!("/refinement_transfer/{side}/model"),
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {model}"),
            )));
        }
    }
    let mut refinement = None;
    for candidate in graph.checked().refinements() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        if candidate.name() == refinement_name {
            refinement = Some(candidate);
            break;
        }
    }
    let refinement = refinement.ok_or_else(|| {
        TransferExecutionFailure::Selection(selection_refusal(
            "/refinement_transfer/refinement",
            "missing-name",
            Code::MissingDeclaration,
            format!("no declaration named {refinement_name}"),
        ))
    })?;
    let facts = graph.refinement_facts_of(refinement).ok_or_else(|| {
        TransferExecutionFailure::Selection(selection_refusal(
            "/refinement_transfer/refinement",
            "missing-facts",
            Code::InvalidRuntimeInput,
            "refinement source facts are unavailable",
        ))
    })?;
    let mut named = Vec::with_capacity(clause_names.len());
    for (index, name) in clause_names.iter().enumerate() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        let mut node = None;
        for candidate in graph.checked().temporal_clauses() {
            bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
            if candidate.clause().name() == name {
                node = Some(candidate);
                break;
            }
        }
        if node.is_none() && declaration_kind(graph, name, bounds)?.is_none() {
            return Err(TransferExecutionFailure::Selection(selection_refusal(
                format!("/refinement_transfer/clauses/{index}"),
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {name}"),
            )));
        }
        named.push(node);
    }
    let declared_abstract = match facts.abstract_side() {
        AbstractSide::Model => refinement.abstract_model().to_owned(),
        AbstractSide::Protocol { clause, .. } => {
            format!("{}::{clause}", refinement.abstract_model())
        }
    };
    for (side, selected, declared) in [
        ("abstract", abstract_model, declared_abstract.as_str()),
        ("concrete", concrete_model, refinement.concrete_model()),
    ] {
        if selected != declared {
            let member = format!("/refinement_transfer/{side}/model");
            let mut refusal = selection_refusal(
                member,
                "invalid-value",
                Code::InvalidRuntimeInput,
                format!("selected model is {selected}, but refinement declares {declared}"),
            );
            refusal.details = serde_json::Map::from_iter([
                ("declared".to_owned(), serde_json::json!(declared)),
                ("given".to_owned(), serde_json::json!(selected)),
            ]);
            return Err(TransferExecutionFailure::Selection(refusal));
        }
    }
    let mut clauses = Vec::with_capacity(named.len());
    for (index, (name, node)) in clause_names.iter().zip(named).enumerate() {
        let pointer = format!("/refinement_transfer/clauses/{index}");
        let Some(node) = node else {
            let kind = declaration_kind(graph, name, bounds)?.unwrap_or("declaration");
            return Err(TransferExecutionFailure::Selection(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!("{kind} is not an infinite-trace temporal clause"),
            )));
        };
        let profile = node.clause().profile();
        if profile != TemporalProfile::InfiniteTrace {
            return Err(TransferExecutionFailure::Selection(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!(
                    "temporal clause with profile {} is not an infinite-trace clause",
                    profile.identity()
                ),
            )));
        }
        clauses.push(node);
    }
    let abstract_package = facts.abstract_model_selection().identity.as_str();
    for (index, node) in clauses.iter().enumerate() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        let over_abstract = matches!(
            &node.clause().over().1,
            ValueType::Reference(object) if object.original().package() == abstract_package
        );
        if !over_abstract {
            return Err(TransferExecutionFailure::Selection(selection_refusal(
                format!("/refinement_transfer/clauses/{index}"),
                "invalid-value",
                Code::InvalidRuntimeInput,
                format!(
                    "clause {} is not over the abstract model {abstract_package}",
                    node.clause().name()
                ),
            )));
        }
    }
    Ok(SelectedTransfer {
        refinement,
        source: fsl_semantics::check::SourceRefinement::new(refinement, facts),
        clauses,
    })
}

fn declaration_kind(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    name: &str,
    bounds: &filament_exact::Bounds,
) -> Result<Option<&'static str>, TransferExecutionFailure> {
    bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
    if graph.checked().state_clause(name).is_some() {
        return Ok(Some("state clause"));
    } else if graph.checked().protocol(name).is_some() {
        return Ok(Some("protocol clause"));
    }
    for clause in graph.checked().hyper_clauses() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        if clause.name() == name {
            return Ok(Some("hyper clause"));
        }
    }
    for clause in graph.finite_hyper_clauses() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        if clause.name() == name {
            return Ok(Some("hyper clause"));
        }
    }
    for node in graph.checked().temporal_clauses() {
        bounds.poll().map_err(TransferExecutionFailure::Stopped)?;
        if node.clause().name() == name {
            return Ok(Some("temporal clause"));
        }
    }
    Ok(None)
}

/// A missing or repeated initial snapshot reference while forming a transfer subject.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TransferSubjectRefusal {
    /// The request member to report.
    member: String,
    /// Why the selected snapshot cannot form a subject.
    reason: &'static str,
}

impl TransferSubjectRefusal {
    /// Request member to report.
    pub fn member(&self) -> &str {
        &self.member
    }
    /// Why the selected snapshot cannot form a subject.
    pub fn reason(&self) -> &'static str {
        self.reason
    }
}

/// Build one abstract or concrete transfer subject from the request's observation keys.
#[implements("FR-1031-AC-1")]
pub fn transfer_subject(
    initial: &[String],
    references: &std::collections::BTreeMap<String, DocumentSelection>,
    side: &str,
) -> Result<SubjectSelection, TransferSubjectRefusal> {
    let initial_states = initial
        .iter()
        .enumerate()
        .map(|(index, key)| {
            references
                .get(key)
                .cloned()
                .ok_or_else(|| TransferSubjectRefusal {
                    member: format!("/refinement_transfer/{side}/initial/{index}"),
                    reason: "initial snapshot key is absent from observations",
                })
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(SubjectSelection {
        universes: initial_states.clone(),
        initial_states,
        proof_bounds: Vec::new(),
        protocol: None,
        memory: Vec::new(),
    })
}

/// Request parts needed to admit transfer observations and both subjects.
pub struct TransferSubjectsInput<'a> {
    /// Observation key to file path mappings from the admitted request.
    observations: &'a std::collections::BTreeMap<String, String>,
    /// Already-read observation bytes, keyed by their request file path.
    observation_bytes: &'a std::collections::BTreeMap<String, Vec<u8>>,
    /// Abstract subject's initial observation keys.
    abstract_initial: &'a [String],
    /// Concrete subject's initial observation keys.
    concrete_initial: &'a [String],
}

impl<'a> TransferSubjectsInput<'a> {
    /// Build the document-admission input from the request edge's decoded fields.
    pub fn new(
        observations: &'a std::collections::BTreeMap<String, String>,
        observation_bytes: &'a std::collections::BTreeMap<String, Vec<u8>>,
        abstract_initial: &'a [String],
        concrete_initial: &'a [String],
    ) -> Self {
        Self {
            observations,
            observation_bytes,
            abstract_initial,
            concrete_initial,
        }
    }
}

/// A refused transfer observation or subject admission.
pub enum TransferSubjectsFailure {
    /// The request's observation map could not be resolved to unique documents.
    Observation {
        /// The request member to report.
        member: String,
        /// Why the observation could not be admitted.
        reason: &'static str,
    },
    /// An initial key does not name an admitted observation.
    Subject(TransferSubjectRefusal),
    /// A selected universe is not supported by its admitted observations.
    Universe(UniverseRefusal),
}

/// The admitted observation documents and abstract/concrete subjects.
pub struct TransferSubjects {
    documents: DocumentProvision,
    abstract_subject: SubjectSelection,
    concrete_subject: SubjectSelection,
}

impl TransferSubjects {
    /// Admitted observation documents.
    pub fn documents(&self) -> &DocumentProvision {
        &self.documents
    }

    /// Abstract subject selection.
    pub fn abstract_subject(&self) -> &SubjectSelection {
        &self.abstract_subject
    }

    /// Concrete subject selection.
    pub fn concrete_subject(&self) -> &SubjectSelection {
        &self.concrete_subject
    }
}

/// Resolve observation keys to document identities and admit the two subjects.
#[implements("FR-1031-AC-1")]
pub fn admit_transfer_subjects(
    input: TransferSubjectsInput<'_>,
) -> Result<TransferSubjects, TransferSubjectsFailure> {
    let TransferSubjectsInput {
        observations,
        observation_bytes,
        abstract_initial,
        concrete_initial,
    } = input;
    let mut documents = DocumentProvision::new();
    let mut references = std::collections::BTreeMap::new();
    let mut by_file = std::collections::BTreeMap::<&String, DocumentRef>::new();
    for (key, file) in observations {
        let reference = match by_file.get(file) {
            Some(reference) => reference.clone(),
            None => {
                let bytes = observation_bytes.get(file).ok_or_else(|| {
                    TransferSubjectsFailure::Observation {
                        member: "/refinement_transfer/observations".to_owned(),
                        reason: "missing observation bytes",
                    }
                })?;
                let reference = document_reference(bytes).ok_or_else(|| {
                    TransferSubjectsFailure::Observation {
                        member: format!("/refinement_transfer/observations/{key}"),
                        reason: "the observation has no document identity",
                    }
                })?;
                if documents.insert(reference.clone(), bytes.clone()).is_some() {
                    return Err(TransferSubjectsFailure::Observation {
                        member: format!("/refinement_transfer/observations/{key}"),
                        reason: "the observation identity is provisioned more than once",
                    });
                }
                by_file.insert(file, reference.clone());
                reference
            }
        };
        references.insert(
            key.clone(),
            DocumentSelection {
                authority: reference.authority,
                identity: reference.identity,
            },
        );
    }
    let abstract_subject = transfer_subject(abstract_initial, &references, "abstract")
        .map_err(TransferSubjectsFailure::Subject)?;
    let concrete_subject = transfer_subject(concrete_initial, &references, "concrete")
        .map_err(TransferSubjectsFailure::Subject)?;
    abstract_subject
        .check_universes(&documents)
        .map_err(TransferSubjectsFailure::Universe)?;
    concrete_subject
        .check_universes(&documents)
        .map_err(TransferSubjectsFailure::Universe)?;
    Ok(TransferSubjects {
        documents,
        abstract_subject,
        concrete_subject,
    })
}

/// Build the published analysis limits from a transfer's caller limits.
#[implements("FR-255-AC-32")]
pub fn transfer_analysis_limits(limits: &fsl_replay::CallerLimits) -> AnalyzeLimits {
    let published = AnalyzeLimits::published(crate::analyze::DeadlineSupply::Unbounded);
    AnalyzeLimits {
        subject: fsl_replay::SubjectRunLimits {
            observation: limits.observation,
            normalization: limits.spine.model,
            emit: limits.spine.package.emit().with_read(limits.spine.imports),
            expansion: published.subject.expansion,
        },
        read: limits.spine.imports,
        value: limits.value,
        ..published
    }
}

/// All admitted route fields needed to execute native refinement transfer.
pub struct TransferRouteInput<'a> {
    /// The checked source unit that owns the selected declarations.
    checked: &'a CheckedUnit,
    /// Request model packages used to resolve subject bindings.
    packages: &'a ModelPackageInput,
    /// Observation key to file path mappings from the request.
    observations: &'a std::collections::BTreeMap<String, String>,
    /// Already-read observation bytes keyed by request file path.
    observation_bytes: &'a std::collections::BTreeMap<String, Vec<u8>>,
    /// Abstract subject's initial observation keys.
    abstract_initial: &'a [String],
    /// Concrete subject's initial observation keys.
    concrete_initial: &'a [String],
    /// Abstract model selected by the request.
    abstract_model: &'a str,
    /// Concrete model selected by the request.
    concrete_model: &'a str,
    /// Selected refinement declaration name.
    refinement: &'a str,
    /// Selected temporal claim names in request order.
    clauses: &'a [String],
    /// Optional supplied refinement premise result.
    supplied_refinement: Option<&'a Value>,
    /// Optional supplied claim premise results by clause name.
    supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
    /// Effective caller limits.
    limits: &'a fsl_replay::CallerLimits,
    /// Registered analyzers for premise settlement.
    engines: &'a Engines,
    /// Effective certification policy.
    certification: CertificationPolicy,
    /// Analyzer negotiation supplied by the command edge.
    negotiate: &'a dyn Negotiate,
    /// Cancellation token for this request.
    cancel: &'a Cancel,
}

impl<'a> TransferRouteInput<'a> {
    /// Build the adapter input from decoded request data and admitted files.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        checked: &'a CheckedUnit,
        packages: &'a ModelPackageInput,
        observations: &'a std::collections::BTreeMap<String, String>,
        observation_bytes: &'a std::collections::BTreeMap<String, Vec<u8>>,
        abstract_initial: &'a [String],
        concrete_initial: &'a [String],
        abstract_model: &'a str,
        concrete_model: &'a str,
        refinement: &'a str,
        clauses: &'a [String],
        supplied_refinement: Option<&'a Value>,
        supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
        limits: &'a fsl_replay::CallerLimits,
        engines: &'a Engines,
        certification: CertificationPolicy,
        negotiate: &'a dyn Negotiate,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            checked,
            packages,
            observations,
            observation_bytes,
            abstract_initial,
            concrete_initial,
            abstract_model,
            concrete_model,
            refinement,
            clauses,
            supplied_refinement,
            supplied_claims,
            limits,
            engines,
            certification,
            negotiate,
            cancel,
        }
    }
}

/// Why route observation admission or native transfer execution refused.
pub enum TransferRouteFailure {
    /// The route's observations or subjects could not be admitted.
    Subjects(TransferSubjectsFailure),
    /// The checked transfer could not be selected, settled, or certified.
    Execution(TransferExecutionFailure),
}

/// Admit route observations and execute the selected native refinement transfer.
#[implements("FR-1030-AC-1", "FR-1031-AC-1", "FR-1031-AC-5")]
pub fn execute_transfer_route(
    input: TransferRouteInput<'_>,
) -> Result<TransferExecutionResult, TransferRouteFailure> {
    let TransferRouteInput {
        checked,
        packages,
        observations,
        observation_bytes,
        abstract_initial,
        concrete_initial,
        abstract_model,
        concrete_model,
        refinement,
        clauses,
        supplied_refinement,
        supplied_claims,
        limits,
        engines,
        certification,
        negotiate,
        cancel,
    } = input;
    let subjects = admit_transfer_subjects(TransferSubjectsInput::new(
        observations,
        observation_bytes,
        abstract_initial,
        concrete_initial,
    ))
    .map_err(TransferRouteFailure::Subjects)?;
    execute_transfer(TransferExecutionInput::new(
        checked,
        packages,
        subjects.documents(),
        subjects.abstract_subject(),
        subjects.concrete_subject(),
        abstract_model,
        concrete_model,
        refinement,
        clauses,
        supplied_refinement,
        supplied_claims,
        engines,
        transfer_analysis_limits(limits),
        certification,
        negotiate,
        cancel,
    ))
    .map_err(TransferRouteFailure::Execution)
}

/// Inputs to the checked refinement-transfer execution, after the request's
/// documents and subjects have been decoded by the edge crate.
pub struct TransferExecutionInput<'a> {
    /// The checked source unit that owns the selected declarations.
    checked: &'a CheckedUnit,
    /// Request model packages used to resolve subject bindings.
    packages: &'a ModelPackageInput,
    /// Admitted observation documents selected by the request.
    documents: &'a DocumentProvision,
    /// Abstract subject selections.
    abstract_subject: &'a SubjectSelection,
    /// Concrete subject selections.
    concrete_subject: &'a SubjectSelection,
    /// Abstract model name from the request.
    abstract_model: &'a str,
    /// Concrete model name from the request.
    concrete_model: &'a str,
    /// Selected refinement declaration name.
    refinement: &'a str,
    /// Selected temporal claim names in request order.
    clauses: &'a [String],
    /// Optional supplied refinement premise result.
    supplied_refinement: Option<&'a Value>,
    /// Optional supplied claim premise results by clause name.
    supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
    /// Registered analyzers for premise settlement.
    engines: &'a Engines,
    /// Effective limits for premise admission and settlement.
    limits: AnalyzeLimits,
    /// Effective certification policy for the selected profile.
    certification: CertificationPolicy,
    /// Analyzer negotiation supplied by the command edge.
    negotiate: &'a dyn Negotiate,
    /// Cancellation token for this request.
    cancel: &'a Cancel,
}

impl<'a> TransferExecutionInput<'a> {
    /// Build the typed execution request after the command edge has admitted its inputs.
    #[allow(clippy::too_many_arguments)]
    pub fn new(
        checked: &'a CheckedUnit,
        packages: &'a ModelPackageInput,
        documents: &'a DocumentProvision,
        abstract_subject: &'a SubjectSelection,
        concrete_subject: &'a SubjectSelection,
        abstract_model: &'a str,
        concrete_model: &'a str,
        refinement: &'a str,
        clauses: &'a [String],
        supplied_refinement: Option<&'a Value>,
        supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
        engines: &'a Engines,
        limits: AnalyzeLimits,
        certification: CertificationPolicy,
        negotiate: &'a dyn Negotiate,
        cancel: &'a Cancel,
    ) -> Self {
        Self {
            checked,
            packages,
            documents,
            abstract_subject,
            concrete_subject,
            abstract_model,
            concrete_model,
            refinement,
            clauses,
            supplied_refinement,
            supplied_claims,
            engines,
            limits,
            certification,
            negotiate,
            cancel,
        }
    }
}

/// One clause result produced by native refinement-transfer execution.
pub struct TransferClauseResult {
    /// The selected temporal clause name.
    clause: String,
    /// The planner result wire document.
    result: Value,
}

impl TransferClauseResult {
    /// Name of the selected temporal clause.
    pub fn clause(&self) -> &str {
        &self.clause
    }
    /// Planner result wire document.
    pub fn result(&self) -> &Value {
        &self.result
    }
}

/// The checked transfer result, ready for command-owned wire serialization.
pub struct TransferExecutionResult {
    /// The native exit code derived from the transfer results.
    exit_code: u8,
    /// The selected refinement name.
    refinement_name: String,
    /// The selected refinement node identity.
    refinement_node: filament_exact::NodeKey,
    /// Whether the selected refinement is step-for-step.
    step_for_step: StepForStep,
    /// Results in the selected clause order.
    transfers: Vec<TransferClauseResult>,
}

impl TransferExecutionResult {
    /// Native exit code derived from the transfer results.
    pub fn exit_code(&self) -> u8 {
        self.exit_code
    }
    /// Name of the selected refinement.
    pub fn refinement_name(&self) -> &str {
        &self.refinement_name
    }
    /// Identity of the selected refinement node.
    pub fn refinement_node(&self) -> &filament_exact::NodeKey {
        &self.refinement_node
    }
    /// Step-for-step fact for the selected refinement.
    pub fn step_for_step(&self) -> &StepForStep {
        &self.step_for_step
    }
    /// Results in selected clause order.
    pub fn transfers(&self) -> &[TransferClauseResult] {
        &self.transfers
    }
}

/// Why the checked transfer execution could not produce a normal result.
pub enum TransferExecutionFailure {
    /// A name or initial snapshot selection was refused.
    Selection(TransferSelectionRefusal),
    /// A user-supplied premise did not match its selected slot.
    SuppliedPremise(SuppliedPremiseRefusal),
    /// Native analyze could not settle a selected premise.
    AnalyzeDocument(AnalyzeDocumentError),
    /// The original checked transfer admission or subject-wire refusal.
    Settlement(fsl_replay::planner::TransferSettlementRefusal),
    /// A checked invariant or internal serialization failed.
    Fault,
    /// A bounded request-item wire stopped while materializing a premise.
    Stopped(filament_exact::Stop),
    /// An internally built item selection did not satisfy its wire schema.
    InvalidSelection(String),
}

impl From<SuppliedPremiseFailure> for TransferExecutionFailure {
    fn from(failure: SuppliedPremiseFailure) -> Self {
        match failure {
            SuppliedPremiseFailure::Refused(refusal) => Self::SuppliedPremise(refusal),
            SuppliedPremiseFailure::Stopped(stop) => Self::Stopped(stop),
        }
    }
}

struct ResolvedTransferPremise {
    resolved: Option<ResolvedItem>,
    key: ItemKey,
    wire: Value,
}

/// Execute selection, premise admission, analysis, and transfer settlement.
#[implements("FR-1052-AC-17", "FR-1030-AC-2", "FR-1030-AC-3", "FR-1030-AC-13")]
pub fn execute_transfer(
    input: TransferExecutionInput<'_>,
) -> Result<TransferExecutionResult, TransferExecutionFailure> {
    let TransferExecutionInput {
        checked,
        packages,
        documents,
        abstract_subject,
        concrete_subject,
        abstract_model,
        concrete_model,
        refinement: refinement_name,
        clauses,
        supplied_refinement,
        supplied_claims,
        engines,
        limits,
        certification,
        negotiate,
        cancel,
    } = input;
    let empty_supplied_claims = std::collections::BTreeMap::new();
    let supplied_claims = supplied_claims.unwrap_or(&empty_supplied_claims);
    let package = checked.package();
    let graph = package.checker_record();
    let route = limits.route_root(cancel);
    let mut exec = route.exec();
    let selected = select_transfer(
        graph,
        abstract_model,
        concrete_model,
        refinement_name,
        clauses,
        exec.bounds(),
    )?;
    let refinement = selected.refinement;
    let refinement_node = refinement
        .identity()
        .ok_or(TransferExecutionFailure::Fault)?
        .clone();

    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        exec.bounds()
            .poll()
            .map_err(TransferExecutionFailure::Stopped)?;
        registry
            .register(descriptor.clone())
            .map_err(|_| TransferExecutionFailure::Fault)?;
    }
    let abstract_binding = abstract_subject
        .binding_with_source_packages(packages, documents, graph.source_packages())
        .map_err(|ambiguity| transfer_binding_refusal("abstract", ambiguity))?;
    let concrete_binding = concrete_subject
        .binding_with_source_packages(packages, documents, graph.source_packages())
        .map_err(|ambiguity| transfer_binding_refusal("concrete", ambiguity))?;
    let admitted_subjects: fsl_replay::planner::AdmittedTransferSubjects<'_, '_> =
        fsl_replay::planner::admit_transfer_subjects(
            package,
            &refinement_node,
            [&concrete_binding, &abstract_binding],
            limits.subject,
            &mut exec,
        )
        .map_err(transfer_subject_refusal)?;
    let mut claim_selections = Vec::with_capacity(selected.clauses.len());
    for node in &selected.clauses {
        exec.bounds()
            .poll()
            .map_err(TransferExecutionFailure::Stopped)?;
        let stutter_closure = matches!(
            node.clause().property_form(),
            Some(filament_semantic_value::fairness::PropertyForm::Liveness)
        );
        claim_selections.push(ItemSelection {
            claim: Some(node.clause().name().to_owned()),
            kind: Some("temporal-satisfaction".to_owned()),
            temporal: Some(super::analyze::document::TemporalSelection {
                subject: Some(abstract_subject.clone()),
                stutter_closure: stutter_closure.then_some(true),
                ..Default::default()
            }),
            ..Default::default()
        });
    }
    let units = [checked.source().reference().clone()];
    let route = limits.route_root(cancel);
    let mut exec = route.exec();
    let mut resolve =
        |subject: &SubjectSelection, binding: &SubjectBinding<'_>, selections: &[ItemSelection]| {
            resolve_items(
                package,
                subject,
                Some(selections),
                &registry,
                &units,
                binding,
                &limits,
                &mut exec,
            )
            .into_iter()
            .map(|resolved| transfer_premise(resolved, subject, exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>, _>>()
        };
    let refinement_selection = vec![ItemSelection {
        claim: Some(refinement.name().to_owned()),
        kind: Some("refinement".to_owned()),
        temporal: Some(super::analyze::document::TemporalSelection {
            item_kind: Some(super::analyze::document::ItemKindSelection::Refinement),
            subject: Some(concrete_subject.clone()),
            abstract_subject: Some(super::analyze::document::AbstractSubjectSelection {
                identity: selected
                    .source
                    .facts()
                    .abstract_model_selection()
                    .identity
                    .clone(),
                initial_states: abstract_subject.initial_states.clone(),
                protocol: None,
            }),
            ..Default::default()
        }),
        ..Default::default()
    }];
    let [mut refinement_premise] = <[ResolvedTransferPremise; 1]>::try_from(resolve(
        concrete_subject,
        &concrete_binding,
        &refinement_selection,
    )?)
    .map_err(|_| TransferExecutionFailure::Fault)?;
    let claim_premises = resolve(abstract_subject, &abstract_binding, &claim_selections)?;
    drop(resolve);

    let supplied_refinement = supplied_refinement
        .map(|supplied| {
            admit_supplied_premise(
                supplied,
                &refinement_premise.key,
                &refinement_premise.wire,
                "/refinement_transfer/premises/refinement",
                exec.route(),
            )
        })
        .transpose()
        .map_err(TransferExecutionFailure::from)?;
    let mut supplied_claim_results = Vec::with_capacity(selected.clauses.len());
    for (node, premise) in selected.clauses.iter().zip(&claim_premises) {
        exec.bounds()
            .poll()
            .map_err(TransferExecutionFailure::Stopped)?;
        supplied_claim_results.push(
            supplied_claims
                .get(node.clause().name())
                .map(|supplied| {
                    admit_supplied_premise(
                        supplied,
                        &premise.key,
                        &premise.wire,
                        &format!(
                            "/refinement_transfer/premises/claims/{}",
                            node.clause().name()
                        ),
                        exec.route(),
                    )
                })
                .transpose(),
        );
    }
    let supplied_claim_results = supplied_claim_results
        .into_iter()
        .collect::<Result<Vec<_>, _>>()
        .map_err(TransferExecutionFailure::from)?;

    let settled_refinement = match &supplied_refinement {
        Some(_) => None,
        None => {
            let analyzed = analyze_transfer_items(
                (checked, package),
                concrete_binding.clone(),
                vec![take_transfer_claim(&mut refinement_premise)?],
                engines,
                limits,
                certification,
                (negotiate, cancel),
            )
            .map_err(TransferExecutionFailure::AnalyzeDocument)?;
            Some(
                analyzed
                    .into_iter()
                    .next()
                    .ok_or(TransferExecutionFailure::Fault)?,
            )
        }
    };
    let mut claim_premise_keys = Vec::with_capacity(claim_premises.len());
    let mut items = Vec::new();
    for (mut premise, supplied) in claim_premises.into_iter().zip(&supplied_claim_results) {
        exec.bounds()
            .poll()
            .map_err(TransferExecutionFailure::Stopped)?;
        if supplied.is_none() {
            items.push(take_transfer_claim(&mut premise)?);
        }
        claim_premise_keys.push(premise.key);
    }
    let analyzed = if items.is_empty() {
        Vec::new()
    } else {
        analyze_transfer_items(
            (checked, package),
            abstract_binding.clone(),
            items,
            engines,
            limits,
            certification,
            (negotiate, cancel),
        )
        .map_err(TransferExecutionFailure::AnalyzeDocument)?
    };
    let mut analyzed = analyzed.into_iter();

    let mut transfers = Vec::new();
    let mut values = Vec::new();
    let mut step_for_step = None;
    for ((node, premise), supplied) in selected
        .clauses
        .iter()
        .zip(claim_premise_keys)
        .zip(supplied_claim_results)
    {
        exec.bounds()
            .poll()
            .map_err(TransferExecutionFailure::Stopped)?;
        let claim = match &supplied {
            Some(_) => None,
            None => Some(analyzed.next().ok_or(TransferExecutionFailure::Fault)?),
        };
        let (claim_input, claim_key) = match &supplied {
            Some(supplied) => (
                SuppliedTransferPremise::as_premise(supplied),
                SuppliedTransferPremise::key(supplied),
            ),
            None => (
                TransferPremise::native(
                    &premise,
                    claim.as_ref().ok_or(TransferExecutionFailure::Fault)?,
                ),
                &premise,
            ),
        };
        let refinement_input = match &supplied_refinement {
            Some(supplied) => SuppliedTransferPremise::as_premise(supplied),
            None => TransferPremise::native(
                &refinement_premise.key,
                settled_refinement
                    .as_ref()
                    .ok_or(TransferExecutionFailure::Fault)?,
            ),
        };
        let result: fsl_replay::planner::SettledTransfer = fsl_replay::planner::settle_transfer(
            package,
            TransferClauseSelection {
                refinement: &refinement_node,
                clause: &claim_key.claim,
            },
            [refinement_input, claim_input],
            &admitted_subjects,
            certification,
            None,
        )
        .map_err(TransferExecutionFailure::Settlement)?;
        step_for_step = Some(result.step_for_step().clone());
        values.push(result.value);
        transfers.push(TransferClauseResult {
            clause: node.clause().name().to_owned(),
            result: result.wire,
        });
    }
    let exit_code = exit_code(values.into_iter());
    Ok(TransferExecutionResult {
        exit_code,
        refinement_name: refinement.name().to_owned(),
        refinement_node,
        step_for_step: step_for_step.ok_or(TransferExecutionFailure::Fault)?,
        transfers,
    })
}

fn transfer_premise(
    resolved: ResolvedItem,
    subject: &SubjectSelection,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ResolvedTransferPremise, TransferExecutionFailure> {
    let ResolvedItem::Claim(claim) = &resolved else {
        return Err(TransferExecutionFailure::Fault);
    };
    let wire = claim
        .item
        .request_item_wire(subject, bounds, storage)
        .map_err(|error| match error {
            super::analyze::document::RequestItemWireError::Stopped(stop) => {
                TransferExecutionFailure::Stopped(stop)
            }
            super::analyze::document::RequestItemWireError::Json(_) => {
                TransferExecutionFailure::Fault
            }
        })?;
    let item = read_premise_item(&wire).map_err(|_| TransferExecutionFailure::Fault)?;
    Ok(ResolvedTransferPremise {
        resolved: Some(resolved),
        key: item.key,
        wire,
    })
}

fn take_transfer_claim(
    premise: &mut ResolvedTransferPremise,
) -> Result<ResolvedItem, TransferExecutionFailure> {
    match premise.resolved.take() {
        Some(item @ ResolvedItem::Claim(_)) => Ok(item),
        _ => Err(TransferExecutionFailure::Fault),
    }
}
#[implements("FR-480-AC-2", "FR-1030-AC-13", "FSpec-FR-820-AC-3")]
fn transfer_binding_refusal(
    side: &'static str,
    ambiguity: crate::analyze::document::AmbiguousSourcePopulation,
) -> TransferExecutionFailure {
    let record = ambiguity.admission_record();
    TransferExecutionFailure::Selection(TransferSelectionRefusal {
        stage: TransferSelectionStage::Admit,
        member: format!("/refinement_transfer/{side}/initial"),
        cause: record.catalog.cause(),
        code: Code::AmbiguousDeclaration,
        message: ambiguity.to_string(),
        details: record
            .fields
            .into_iter()
            .map(|(name, value)| (name.to_owned(), json!(value)))
            .collect(),
    })
}

#[implements("FR-480-AC-2", "FR-1030-AC-13", "FSpec-FR-820-AC-3")]
fn transfer_subject_refusal(
    refusal: fsl_replay::planner::TransferSettlementRefusal,
) -> TransferExecutionFailure {
    use fsl_replay::planner::TransferSettlementRefusal;
    match refusal {
        TransferSettlementRefusal::Model {
            side,
            index,
            source,
        } => match source {
            AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record) => {
                TransferExecutionFailure::Selection(TransferSelectionRefusal {
                    stage: TransferSelectionStage::Admit,
                    member: format!("/refinement_transfer/{side}/initial/{index}"),
                    cause: record.catalog.cause(),
                    code: Code::from_code(record.catalog.code())
                        .unwrap_or(Code::InvalidRuntimeInput),
                    message: format!(
                        "snapshot admission refused: {}/{}",
                        record.catalog.code(),
                        record.catalog.cause()
                    ),
                    details: Map::new(),
                })
            }
            AdmissionFailure::Fault(_) => TransferExecutionFailure::Fault,
            source @ AdmissionFailure::Stopped(_) => {
                TransferExecutionFailure::Settlement(TransferSettlementRefusal::Model {
                    side,
                    index,
                    source,
                })
            }
        },
        TransferSettlementRefusal::SelectedUniverse { side, source } => {
            TransferExecutionFailure::Selection(TransferSelectionRefusal {
                stage: TransferSelectionStage::Admit,
                member: format!("/refinement_transfer/{side}/universes"),
                code: Code::InvalidRuntimeInput,
                cause: match &source {
                    fsl_replay::UniverseSelectionRefusal::Unprovisioned { .. } => "invalid-request",
                    fsl_replay::UniverseSelectionRefusal::Incomplete { .. } => {
                        "incomplete_population"
                    }
                },
                message: source.to_string(),
                details: Map::new(),
            })
        }
        refusal => TransferExecutionFailure::Settlement(refusal),
    }
}

/// Settle the native analyze items used as premises for one refinement transfer.
#[implements("FR-531-AC-69")]
pub(crate) fn analyze_transfer_items(
    (checked, package): (
        &fsl_replay::spine::CheckedUnit,
        &fsl_package::CheckedPackage,
    ),
    binding: SubjectBinding<'_>,
    items: Vec<ResolvedItem>,
    engines: &Engines,
    limits: AnalyzeLimits,
    certification: CertificationPolicy,
    (negotiate, cancel): (
        &dyn crate::analyze::document::Negotiate,
        &filament_exact::Cancel,
    ),
) -> Result<Vec<TerminalRecord>, AnalyzeDocumentError> {
    let mut provision = SourceProvision::default();
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        provision.insert(source.reference(), source.text().as_bytes().to_vec());
    }
    let analyzed = settle_run(
        AnalyzeRun {
            source_observation: None,
            selections: &[],
            package,
            binding,
            provision,
            items,
            engines,
            limits,
            certification,
            invocation: None,
        },
        negotiate,
        cancel,
    )?;
    Ok(analyzed.records)
}

/// A refusal while admitting a caller supplied transfer premise.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{message}")]
pub struct SuppliedPremiseRefusal {
    /// The member path to report.
    member: String,
    /// The FR-272 code.
    code: &'static str,
    /// The FR-272 cause.
    cause: &'static str,
    /// The reader's diagnostic message.
    message: String,
}

enum SuppliedPremiseFailure {
    Refused(SuppliedPremiseRefusal),
    Stopped(filament_exact::Stop),
}

impl SuppliedPremiseRefusal {
    /// Request member to report.
    pub fn member(&self) -> &str {
        &self.member
    }
    /// FR-272 diagnostic code.
    pub fn code(&self) -> &'static str {
        self.code
    }
    /// FR-272 cause.
    pub fn cause(&self) -> &'static str {
        self.cause
    }
    /// Reader diagnostic message.
    pub fn message(&self) -> &str {
        &self.message
    }
}

/// Admit a supplied transfer premise against its selected result slot.
#[implements("FR-1030-AC-3", "FR-1030-AC-13")]
pub(crate) fn admit_supplied_premise(
    value: &Value,
    expected_key: &ItemKey,
    expected_wire: &Value,
    pointer: &str,
    exec: &fsl_foundation::exec::Exec<'_>,
) -> Result<SuppliedTransferPremise, SuppliedPremiseFailure> {
    let refused = |member: String, message: &str| SuppliedPremiseRefusal {
        member,
        code: "invalid_runtime_input",
        cause: "invalid-value",
        message: message.to_owned(),
    };
    let request = value.get("request").ok_or_else(|| {
        SuppliedPremiseFailure::Refused(refused(
            pointer.to_owned(),
            "premise result is missing its request item",
        ))
    })?;
    let pair: SuppliedTransferPremise =
        fsl_replay::planner::read_supplied_transfer_premise(value, exec).map_err(|fault| {
            match fault {
                fsl_replay::planner::RequestRefusal::Stopped { stop, .. } => {
                    SuppliedPremiseFailure::Stopped(stop)
                }
                fsl_replay::planner::RequestRefusal::Cancelled(cause) => {
                    SuppliedPremiseFailure::Stopped(filament_exact::Stop::Cancelled { cause })
                }
                fault => SuppliedPremiseFailure::Refused(SuppliedPremiseRefusal {
                    member: format!("{pointer}{}", fault.pointer()),
                    code: fault.code(),
                    cause: fault.cause(),
                    message: fault.to_string(),
                }),
            }
        })?;
    let slot_key = |mut key: ItemKey| {
        if let Some(temporal) = key.temporal.as_mut() {
            temporal.stutter_closure = false;
        }
        key
    };
    if slot_key(pair.key().clone()) != slot_key(expected_key.clone()) {
        return Err(SuppliedPremiseFailure::Refused(refused(
            pointer.to_owned(),
            "premise item identity does not match its slot",
        )));
    }
    if request.pointer("/temporal/subject") != expected_wire.pointer("/temporal/subject") {
        return Err(SuppliedPremiseFailure::Refused(refused(
            pointer.to_owned(),
            "premise item subject does not match the selected subject",
        )));
    }
    Ok(pair)
}

/// FR-1030-AC-1: a transfer succeeds only when every clause is proved.
#[implements("FR-1030-AC-1")]
pub(crate) fn exit_code(mut values: impl Iterator<Item = PlannerValue>) -> u8 {
    if values.all(|value| value == PlannerValue::Proved) {
        0
    } else {
        22
    }
}

#[cfg(test)]
mod tests {
    use fsl_replay::planner::PlannerValue;
    use ix_trace_rs::trace;

    use super::{exit_code, transfer_subject};

    #[trace("TC-2920", "FR-1030-AC-1")]
    #[test]
    fn transfer_succeeds_only_when_every_value_is_proved() {
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Proved].into_iter()),
            0
        );
        assert_eq!(
            exit_code([PlannerValue::Proved, PlannerValue::Incomplete].into_iter()),
            22
        );
    }

    #[trace("FR-1031-AC-1")]
    #[test]
    fn transfer_subject_requires_every_initial_key_to_name_an_observation() {
        let refusal = transfer_subject(
            &["absent".to_owned()],
            &std::collections::BTreeMap::new(),
            "abstract",
        )
        .expect_err("an initial key absent from observations is refused");
        assert_eq!(refusal.member, "/refinement_transfer/abstract/initial/0");
        assert_eq!(
            refusal.reason,
            "initial snapshot key is absent from observations"
        );
    }
}
