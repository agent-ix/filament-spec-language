// SPDX-License-Identifier: AGPL-3.0-or-later
//! The semantic adapter for native refinement transfer (ADR-043).

use filament_checked::model::refinement::{
    CheckedRefinement, CheckedStepClass as StepClass, CheckedStepTarget as StepTarget,
};
use filament_checked::model::temporal::{
    CheckedTemporalClauseNode, TemporalProfile, TimeSourceKind,
};
use filament_exact::Cancel;
use filament_exact::ValueType;
use filament_semantic_value::fairness::FairnessConstraint;
use fsl_foundation::Code;
use fsl_replay::planner::{
    read_premise_item, read_result_entry, EntryOrigin, ItemKey, TransferFacts,
    TransferPremiseValue, TransferSettlement,
};
use fsl_replay::planner::{strength_implies, PlannerValue, StepArm, StepForStep, StepRow};
use fsl_replay::spine::CheckedUnit;
use fsl_replay::{Certification, CertificationPolicy, ItemLabel};
use fsl_semantics::check::AbstractSide;
use ix_trace_rs::implements;
use serde_json::{json, Map, Value};

use crate::analyze::document::{
    analyze_document, resolve_items, AnalyzeDocumentError, AnalyzeRun, DocumentSelection,
    ItemSelection, Negotiate, ResolvedItem, SubjectSelection, UniverseRefusal,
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

/// A refused checked refinement-transfer selection.
pub struct TransferSelectionRefusal {
    /// The selection stage.
    stage: &'static str,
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
        self.stage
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
        stage: "select",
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
) -> Result<SelectedTransfer<'g>, TransferSelectionRefusal> {
    for (side, model) in [("abstract", abstract_model), ("concrete", concrete_model)] {
        if graph.checked().model_package_identity(model).is_none() {
            return Err(selection_refusal(
                format!("/refinement_transfer/{side}/model"),
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {model}"),
            ));
        }
    }
    let refinement = graph
        .checked()
        .refinements()
        .iter()
        .find(|refinement| refinement.name() == refinement_name)
        .ok_or_else(|| {
            selection_refusal(
                "/refinement_transfer/refinement",
                "missing-name",
                Code::MissingDeclaration,
                format!("no declaration named {refinement_name}"),
            )
        })?;
    let facts = graph.refinement_facts_of(refinement).ok_or_else(|| {
        selection_refusal(
            "/refinement_transfer/refinement",
            "missing-facts",
            Code::InvalidRuntimeInput,
            "refinement source facts are unavailable",
        )
    })?;
    let named = clause_names
        .iter()
        .enumerate()
        .map(|(index, name)| {
            let pointer = format!("/refinement_transfer/clauses/{index}");
            match graph
                .checked()
                .temporal_clauses()
                .iter()
                .find(|node| node.clause().name() == name)
            {
                Some(node) => Ok(Some(node)),
                None if declaration_kind(graph, name).is_some() => Ok(None),
                None => Err(selection_refusal(
                    pointer,
                    "missing-name",
                    Code::MissingDeclaration,
                    format!("no declaration named {name}"),
                )),
            }
        })
        .collect::<Result<Vec<_>, TransferSelectionRefusal>>()?;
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
            return Err(refusal);
        }
    }
    let mut clauses = Vec::with_capacity(named.len());
    for (index, (name, node)) in clause_names.iter().zip(named).enumerate() {
        let pointer = format!("/refinement_transfer/clauses/{index}");
        let Some(node) = node else {
            let kind = declaration_kind(graph, name).unwrap_or("declaration");
            return Err(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!("{kind} is not an infinite-trace temporal clause"),
            ));
        };
        let profile = node.clause().profile();
        if profile != TemporalProfile::InfiniteTrace {
            return Err(selection_refusal(
                pointer,
                "type-mismatch",
                Code::IllTyped,
                format!(
                    "temporal clause with profile {} is not an infinite-trace clause",
                    profile.identity()
                ),
            ));
        }
        clauses.push(node);
    }
    let abstract_package = facts.abstract_model_selection().identity.as_str();
    for (index, node) in clauses.iter().enumerate() {
        let over_abstract = matches!(
            &node.clause().over().1,
            ValueType::Reference(object) if object.original().package() == abstract_package
        );
        if !over_abstract {
            return Err(selection_refusal(
                format!("/refinement_transfer/clauses/{index}"),
                "invalid-value",
                Code::InvalidRuntimeInput,
                format!(
                    "clause {} is not over the abstract model {abstract_package}",
                    node.clause().name()
                ),
            ));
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
) -> Option<&'static str> {
    if graph.checked().state_clause(name).is_some() {
        Some("state clause")
    } else if graph.checked().protocol(name).is_some() {
        Some("protocol clause")
    } else if graph
        .checked()
        .hyper_clauses()
        .iter()
        .any(|clause| clause.name() == name)
        || graph
            .finite_hyper_clauses()
            .iter()
            .any(|clause| clause.name() == name)
    {
        Some("hyper clause")
    } else {
        graph
            .checked()
            .temporal_clauses()
            .iter()
            .any(|node| node.clause().name() == name)
            .then_some("temporal clause")
    }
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
    AnalyzeLimits {
        observation: limits.observation,
        normalization: limits.spine.model,
        accounting: limits.accounting.0,
        emit: limits.spine.package.emit().with_read(limits.spine.imports),
        read: limits.spine.imports,
        ..AnalyzeLimits::published(crate::analyze::DeadlineSupply::Unbounded)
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
    /// Concrete initial keys retained in the result wire.
    concrete_initial_wire: &'a [String],
    /// Package identity named by the result wire.
    package_name: &'a str,
    /// Selected refinement declaration name.
    refinement: &'a str,
    /// Selected temporal claim names in request order.
    clauses: &'a [String],
    /// Optional supplied refinement premise result.
    supplied_refinement: Option<&'a Value>,
    /// Optional supplied claim premise results by clause name.
    supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
    /// Optional planner work limit from the request.
    max_work: Option<u64>,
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
        concrete_initial_wire: &'a [String],
        package_name: &'a str,
        refinement: &'a str,
        clauses: &'a [String],
        supplied_refinement: Option<&'a Value>,
        supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
        max_work: Option<u64>,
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
            concrete_initial_wire,
            package_name,
            refinement,
            clauses,
            supplied_refinement,
            supplied_claims,
            max_work,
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
        concrete_initial_wire,
        package_name,
        refinement,
        clauses,
        supplied_refinement,
        supplied_claims,
        max_work,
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
        concrete_initial_wire,
        package_name,
        refinement,
        clauses,
        supplied_refinement,
        supplied_claims,
        max_work,
        engines,
        transfer_analysis_limits(limits),
        certification,
        negotiate,
        cancel,
    ))
    .map_err(TransferRouteFailure::Execution)
}

/// Encode a transfer subject using the analyze document's wire fields.
pub(crate) fn transfer_subject_wire(subject: &SubjectSelection) -> Value {
    serde_json::json!({
        "initial_states": subject.initial_states.iter().map(transfer_selection_wire).collect::<Vec<_>>(),
        "universes": subject.universes.iter().map(transfer_selection_wire).collect::<Vec<_>>(),
        "proof_bounds": subject.proof_bounds,
    })
}

/// Encode a selected observation reference using the analyze document's wire fields.
pub(crate) fn transfer_selection_wire(selection: &DocumentSelection) -> Value {
    serde_json::json!({
        "authority": selection.authority,
        "identity": selection.identity,
    })
}

/// Read item selections built for the checked transfer request.
pub(crate) fn read_transfer_selections(
    items: Value,
) -> Result<Vec<ItemSelection>, serde_json::Error> {
    serde_json::from_value(items)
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
    /// Concrete initial keys from the request, retained in the result wire.
    concrete_initial: &'a [String],
    /// Package identity named by the result wire.
    package_name: &'a str,
    /// Selected refinement declaration name.
    refinement: &'a str,
    /// Selected temporal claim names in request order.
    clauses: &'a [String],
    /// Optional supplied refinement premise result.
    supplied_refinement: Option<&'a Value>,
    /// Optional supplied claim premise results by clause name.
    supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
    /// Optional planner work limit from the request.
    max_work: Option<u64>,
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
        concrete_initial: &'a [String],
        package_name: &'a str,
        refinement: &'a str,
        clauses: &'a [String],
        supplied_refinement: Option<&'a Value>,
        supplied_claims: Option<&'a std::collections::BTreeMap<String, Value>>,
        max_work: Option<u64>,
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
            concrete_initial,
            package_name,
            refinement,
            clauses,
            supplied_refinement,
            supplied_claims,
            max_work,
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
    /// A checked invariant or internal serialization failed.
    Fault,
    /// An internally built item selection did not satisfy its wire schema.
    InvalidSelection(String),
}

struct TransferPremise {
    resolved: ResolvedItem,
    key: ItemKey,
    identity: Value,
    wire: Value,
}

/// Execute selection, premise admission, analysis, and transfer settlement.
#[implements("FR-1052-AC-17")]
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
        concrete_initial,
        package_name,
        refinement: refinement_name,
        clauses,
        supplied_refinement,
        supplied_claims,
        max_work,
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
    let selected = select_transfer(
        graph,
        abstract_model,
        concrete_model,
        refinement_name,
        clauses,
    )
    .map_err(TransferExecutionFailure::Selection)?;
    let refinement = selected.refinement;
    admit_transfer_snapshots(
        package,
        packages,
        documents,
        abstract_subject,
        concrete_subject,
        &selected.source.facts().abstract_model_selection().identity,
        &selected.source.facts().concrete_model_selection().identity,
        limits,
    )?;

    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .map_err(|_| TransferExecutionFailure::Fault)?;
    }
    let abstract_binding = abstract_subject
        .binding_with_source_packages(packages, documents, graph.source_packages())
        .map_err(|_| TransferExecutionFailure::Fault)?;
    let concrete_binding = concrete_subject
        .binding_with_source_packages(packages, documents, graph.source_packages())
        .map_err(|_| TransferExecutionFailure::Fault)?;
    let units = [checked.source().reference().clone()];
    let resolve =
        |subject: &SubjectSelection, binding: &SubjectBinding<'_>, selections: &[ItemSelection]| {
            resolve_items(
                package,
                subject,
                Some(selections),
                &registry,
                &units,
                binding,
                &limits,
            )
            .into_iter()
            .map(|resolved| transfer_premise(resolved, subject))
            .collect::<Result<Vec<_>, _>>()
        };
    let refinement_selection = read_transfer_selections(json!([{
        "claim": refinement.name(),
        "kind": "refinement",
        "temporal": {
            "item_kind": "refinement",
            "subject": transfer_subject_wire(concrete_subject),
            "abstract_subject": {
                "identity": selected.source.facts().abstract_model_selection().identity,
                "initial_states": abstract_subject.initial_states.iter().map(transfer_selection_wire).collect::<Vec<_>>(),
            },
        },
    }]))
    .map_err(|error| TransferExecutionFailure::InvalidSelection(error.to_string()))?;
    let [refinement_premise] = <[TransferPremise; 1]>::try_from(resolve(
        concrete_subject,
        &concrete_binding,
        &refinement_selection,
    )?)
    .map_err(|_| TransferExecutionFailure::Fault)?;
    let claim_selections = selected
        .clauses
        .iter()
        .map(|node| {
            let mut temporal = json!({"subject": transfer_subject_wire(abstract_subject)});
            if matches!(node.clause().property_form(), Some(filament_semantic_value::fairness::PropertyForm::Liveness)) {
                temporal["stutter_closure"] = json!(true);
            }
            json!({"claim": node.clause().name(), "kind": "temporal-satisfaction", "temporal": temporal})
        })
        .collect::<Vec<_>>();
    let claim_selections = read_transfer_selections(Value::Array(claim_selections))
        .map_err(|error| TransferExecutionFailure::InvalidSelection(error.to_string()))?;
    let claim_premises = resolve(abstract_subject, &abstract_binding, &claim_selections)?;

    let supplied_refinement = supplied_refinement
        .map(|supplied| {
            admit_supplied_premise(
                supplied,
                &refinement_premise.key,
                &refinement_premise.wire,
                "/refinement_transfer/premises/refinement",
            )
        })
        .transpose()
        .map_err(TransferExecutionFailure::SuppliedPremise)?;
    let supplied_claim_results = selected
        .clauses
        .iter()
        .zip(&claim_premises)
        .map(|(node, premise)| {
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
                    )
                })
                .transpose()
        })
        .collect::<Result<Vec<_>, _>>()
        .map_err(TransferExecutionFailure::SuppliedPremise)?;

    let settled_refinement = match supplied_refinement {
        Some(supplied) => supplied.value,
        None => {
            let analyzed = analyze_transfer_items(
                checked,
                package,
                concrete_binding,
                vec![clone_transfer_claim(&refinement_premise.resolved)?],
                engines,
                limits,
                certification,
                negotiate,
                cancel,
            )
            .map_err(TransferExecutionFailure::AnalyzeDocument)?
            .ok_or(TransferExecutionFailure::Fault)?;
            analyze_record_value(analyzed.first().ok_or(TransferExecutionFailure::Fault)?)
                .map_err(|_| TransferExecutionFailure::Fault)?
        }
    };
    let in_process = supplied_claim_results
        .iter()
        .enumerate()
        .filter_map(|(index, supplied)| supplied.is_none().then_some(index))
        .collect::<Vec<_>>();
    let analyzed = if in_process.is_empty() {
        Vec::new()
    } else {
        let items = in_process
            .iter()
            .map(|index| {
                let premise = claim_premises
                    .get(*index)
                    .ok_or(TransferExecutionFailure::Fault)?;
                clone_transfer_claim(&premise.resolved)
            })
            .collect::<Result<Vec<_>, _>>()?;
        analyze_transfer_items(
            checked,
            package,
            abstract_binding,
            items,
            engines,
            limits,
            certification,
            negotiate,
            cancel,
        )
        .map_err(TransferExecutionFailure::AnalyzeDocument)?
        .ok_or(TransferExecutionFailure::Fault)?
    };
    let mut analyzed = analyzed.iter();

    let dense = graph
        .time_sources()
        .iter()
        .any(|time| time.model == concrete_model && matches!(time.source, TimeSourceKind::Dense));
    let step_for_step = step_for_step_fact(selected.source, dense);
    let concrete_subject_wire = json!({
        "model": concrete_model,
        "initial": concrete_initial,
    });
    let refinement_node = selected
        .source
        .refinement()
        .identity()
        .ok_or(TransferExecutionFailure::Fault)?
        .clone();
    let budget = fsl_replay::planner::Budget {
        max_work: max_work.unwrap_or(fsl_replay::planner::DEFAULT_MAX_WORK),
    };
    let mut transfers = Vec::new();
    let mut values = Vec::new();
    for ((node, premise), supplied) in selected
        .clauses
        .iter()
        .zip(claim_premises)
        .zip(supplied_claim_results)
    {
        let (claim, stutter_closure) = match supplied {
            Some(supplied) => (supplied.value, supplied.stutter_closure),
            None => {
                let record = analyzed.next().ok_or(TransferExecutionFailure::Fault)?;
                (
                    analyze_record_value(record).map_err(|_| TransferExecutionFailure::Fault)?,
                    true,
                )
            }
        };
        let temporal_facts = graph
            .temporal_clause_facts_of(node)
            .ok_or(TransferExecutionFailure::Fault)?;
        let fragment_operator = fsl_semantics::check::position_counting_operator(temporal_facts);
        let unimplied = node
            .clause()
            .fairness()
            .iter()
            .find(|needed| !fairness_implies(selected.source, needed))
            .cloned();
        let result = settle_clause(
            package_name,
            &refinement_node,
            node,
            fragment_operator,
            unimplied,
            concrete_subject_wire.clone(),
            refinement_premise.identity.clone(),
            premise.identity,
            step_for_step.clone(),
            stutter_closure,
            settled_refinement,
            claim,
            budget,
            certification,
        )
        .map_err(|_| TransferExecutionFailure::Fault)?;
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
        step_for_step,
        transfers,
    })
}

fn transfer_premise(
    resolved: ResolvedItem,
    subject: &SubjectSelection,
) -> Result<TransferPremise, TransferExecutionFailure> {
    let ResolvedItem::Claim(claim) = &resolved else {
        return Err(TransferExecutionFailure::Fault);
    };
    let wire = claim
        .item
        .request_item_wire(subject)
        .map_err(|_| TransferExecutionFailure::Fault)?;
    let item = read_premise_item(&wire).map_err(|_| TransferExecutionFailure::Fault)?;
    let identity = item
        .key
        .to_wire()
        .map_err(|_| TransferExecutionFailure::Fault)?;
    Ok(TransferPremise {
        resolved,
        key: item.key,
        identity,
        wire,
    })
}

fn clone_transfer_claim(item: &ResolvedItem) -> Result<ResolvedItem, TransferExecutionFailure> {
    match item {
        ResolvedItem::Claim(claim) => Ok(ResolvedItem::Claim(Box::new((**claim).clone()))),
        _ => Err(TransferExecutionFailure::Fault),
    }
}

#[implements("FR-480-AC-2")]
fn admit_transfer_snapshots(
    package: &fsl_package::CheckedPackage,
    packages: &ModelPackageInput,
    documents: &DocumentProvision,
    abstract_subject: &SubjectSelection,
    concrete_subject: &SubjectSelection,
    abstract_model_identity: &str,
    concrete_model_identity: &str,
    limits: AnalyzeLimits,
) -> Result<(), TransferExecutionFailure> {
    for (side, subject, model) in [
        ("abstract", abstract_subject, abstract_model_identity),
        ("concrete", concrete_subject, concrete_model_identity),
    ] {
        let binding = subject
            .binding_with_source_packages(
                packages,
                documents,
                package.checker_record().source_packages(),
            )
            .map_err(|ambiguity| {
                let record = ambiguity.admission_record();
                TransferExecutionFailure::Selection(TransferSelectionRefusal {
                    stage: "admit",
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
            })?;
        for (index, initial) in binding.initial.iter().enumerate() {
            let request = fsl_eval::simulation::model::ModelSimulationRequest {
                input: fsl_eval::simulation::model::ModelCheckInput::source(package),
                packages,
                normalization: limits.normalization,
                snapshots: documents,
                initial: vec![initial.clone()],
                universes: binding.universes.clone(),
                observation: limits.observation,
                expansion: limits.expansion,
                meter: limits.accounting,
                emit: limits.emit,
            };
            match fsl_eval::simulation::model::ModelSystem::over_model(request, model) {
                Ok(_) => {}
                Err(AdmissionFailure::Refused(record) | AdmissionFailure::Incomplete(record)) => {
                    let code =
                        Code::from_code(record.catalog.code()).unwrap_or(Code::InvalidRuntimeInput);
                    return Err(TransferExecutionFailure::Selection(
                        TransferSelectionRefusal {
                            stage: "admit",
                            member: format!("/refinement_transfer/{side}/initial/{index}"),
                            cause: record.catalog.cause(),
                            code,
                            message: format!(
                                "snapshot admission refused: {}/{}",
                                record.catalog.code(),
                                record.catalog.cause()
                            ),
                            details: Map::new(),
                        },
                    ));
                }
                Err(AdmissionFailure::Fault(_)) => return Err(TransferExecutionFailure::Fault),
            }
        }
    }
    Ok(())
}

/// Settle the native analyze items used as premises for one refinement transfer.
#[implements("FR-531-AC-69")]
pub(crate) fn analyze_transfer_items(
    checked: &fsl_replay::spine::CheckedUnit,
    package: &fsl_package::CheckedPackage,
    binding: SubjectBinding<'_>,
    items: Vec<ResolvedItem>,
    engines: &Engines,
    limits: AnalyzeLimits,
    certification: CertificationPolicy,
    negotiate: &dyn crate::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
) -> Result<Option<Vec<Value>>, AnalyzeDocumentError> {
    let mut provision = SourceProvision::default();
    for source in std::iter::once(checked.source()).chain(checked.libraries()) {
        provision.insert(source.reference(), source.text().as_bytes().to_vec());
    }
    let analyzed = analyze_document(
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
    Ok(analyzed.0.get("items").and_then(Value::as_array).cloned())
}

/// Build and settle one transfer from checked declarations and admitted premises.
#[implements("FR-1030-AC-1", "FR-1030-AC-2")]
pub(crate) fn settle_clause(
    package: &str,
    refinement_node: &filament_exact::NodeKey,
    clause: &CheckedTemporalClauseNode,
    fragment_operator: Option<String>,
    unimplied: Option<FairnessConstraint>,
    subject: Value,
    refinement_identity: Value,
    claim_identity: Value,
    step_for_step: StepForStep,
    stutter_closure: bool,
    refinement_value: TransferPremiseValue,
    claim_value: TransferPremiseValue,
    budget: fsl_replay::planner::Budget,
    certification: CertificationPolicy,
) -> Result<fsl_replay::planner::SettledTransfer, fsl_replay::planner::KeyWireError> {
    let facts = TransferFacts {
        package: package.to_owned(),
        refinement: refinement_node.clone(),
        clause: clause.identity().clone(),
        subject,
        refinement_identity,
        abstract_claim_identity: claim_identity,
        step_for_step,
        fragment_operator,
        fairness_implied: unimplied.is_none(),
        unimplied_constraint: unimplied,
        liveness: matches!(
            clause.clause().property_form(),
            Some(filament_semantic_value::fairness::PropertyForm::Liveness)
        ),
    };
    let settlement = TransferSettlement::from_settled_facts(
        &facts,
        stutter_closure,
        [
            (facts.refinement_identity.clone(), refinement_value),
            (facts.abstract_claim_identity.clone(), claim_value),
        ],
    );
    fsl_replay::planner::settle_transfer(&settlement, budget, certification)
}

/// A supplied transfer premise and its selected slot value.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct SuppliedPremise {
    /// The settled result value used by the transfer planner.
    pub value: fsl_replay::planner::TransferPremiseValue,
    /// Whether the supplied item was checked over stutter closure.
    pub stutter_closure: bool,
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

/// Read the result value from a settled analyze record.
#[implements("FSpec-FR-1030-AC-3")]
pub(crate) fn analyze_record_value(
    value: &Value,
) -> Result<fsl_replay::planner::TransferPremiseValue, ()> {
    let label: ItemLabel = value
        .pointer("/record/result")
        .cloned()
        .and_then(|result| serde_json::from_value(result).ok())
        .ok_or(())?;
    if label != ItemLabel::Proved {
        return Ok(fsl_replay::planner::TransferPremiseValue::Other(label));
    }
    let certification = value
        .pointer("/record/certification")
        .cloned()
        .and_then(|certification| serde_json::from_value(certification).ok())
        .unwrap_or(Certification::Uncertified);
    Ok(fsl_replay::planner::TransferPremiseValue::Proved(
        certification,
    ))
}

/// Admit a supplied transfer premise against its selected result slot.
#[implements("FSpec-FR-1030-AC-3")]
pub(crate) fn admit_supplied_premise(
    value: &Value,
    expected_key: &ItemKey,
    expected_wire: &Value,
    pointer: &str,
) -> Result<SuppliedPremise, SuppliedPremiseRefusal> {
    let refused = |member: String, message: &str| SuppliedPremiseRefusal {
        member,
        code: "invalid_runtime_input",
        cause: "invalid-value",
        message: message.to_owned(),
    };
    let request = value.get("request").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its request item",
        )
    })?;
    let item = read_premise_item(request).map_err(|fault| SuppliedPremiseRefusal {
        member: format!("{pointer}/request{}", fault.pointer),
        code: fault.cause.code(),
        cause: fault.cause.as_str(),
        message: fault.to_string(),
    })?;
    let stutter_closure = item
        .key
        .temporal
        .as_ref()
        .is_some_and(|temporal| temporal.stutter_closure);
    let slot_key = |mut key: ItemKey| {
        if let Some(temporal) = key.temporal.as_mut() {
            temporal.stutter_closure = false;
        }
        key
    };
    if slot_key(item.key) != slot_key(expected_key.clone()) {
        return Err(refused(
            pointer.to_owned(),
            "premise item identity does not match its slot",
        ));
    }
    if request.pointer("/temporal/subject") != expected_wire.pointer("/temporal/subject") {
        return Err(refused(
            pointer.to_owned(),
            "premise item subject does not match the selected subject",
        ));
    }
    let result = value.get("result").ok_or_else(|| {
        refused(
            pointer.to_owned(),
            "premise result is missing its result entry",
        )
    })?;
    let entry = read_result_entry(result, 0, EntryOrigin::FirstParty)
        .map_err(|fault| SuppliedPremiseRefusal {
            member: format!("{pointer}/result{}", fault.pointer),
            code: fault.cause.code(),
            cause: fault.cause.as_str(),
            message: fault.to_string(),
        })?
        .read_from_bytes();
    Ok(SuppliedPremise {
        value: fsl_replay::planner::TransferPremiseValue::of(entry.record.value()),
        stutter_closure,
    })
}

/// FSpec FR-1030-AC-2: explain the first checked-refinement row that prevents
/// step-for-step correspondence, after accounting for dense time.
#[implements("FR-1030-AC-2")]
pub(crate) fn step_for_step_fact(
    source: fsl_semantics::check::SourceRefinement<'_>,
    dense: bool,
) -> StepForStep {
    let refinement = source.refinement();
    let facts = source.facts();
    let holds = !dense
        && refinement.steps().iter().all(|row| {
            matches!(row.class(), StepClass::Operation(_))
                && matches!(row.target(), StepTarget::Abstract { .. })
        });
    step_for_step_value(holds, dense, || {
        let (index, row) = refinement.steps().iter().enumerate().find(|(_, row)| {
            !matches!(row.class(), StepClass::Operation(_))
                || !matches!(row.target(), StepTarget::Abstract { .. })
        })?;
        let operation = facts
            .step(index)
            .and_then(|step| step.concrete_operation())
            .map(|(ty, name)| {
                let node = ty.original().node();
                format!(
                    "{}::{}::{name}",
                    refinement.concrete_model(),
                    node.rsplit('/').next().unwrap_or(node)
                )
            });
        let arm = match row.target() {
            StepTarget::Stutter => StepArm::Stutter,
            StepTarget::Any => StepArm::Any,
            StepTarget::Node { .. } => StepArm::Node,
            StepTarget::Abstract { .. } => StepArm::Abstract,
        };
        Some(StepRow { operation, arm })
    })
}

fn step_for_step_value(
    holds: bool,
    dense: bool,
    row: impl FnOnce() -> Option<StepRow>,
) -> StepForStep {
    if holds {
        return StepForStep::Holds;
    }
    if dense {
        return StepForStep::Dense;
    }
    match row() {
        Some(row) => StepForStep::Row(row),
        None => StepForStep::Unexplained,
    }
}

/// Whether the refinement's abstract operation fairness implies `needed`.
pub(crate) fn fairness_implies(
    source: fsl_semantics::check::SourceRefinement<'_>,
    needed: &FairnessConstraint,
) -> bool {
    source
        .facts()
        .abstract_operation_fairness()
        .any(|supplied| {
            supplied.operation() == needed.operation()
                && strength_implies(
                    (supplied.kind(), supplied.granularity()),
                    (needed.kind(), needed.granularity()),
                )
        })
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
    use fsl_replay::planner::{PlannerValue, StepArm, StepForStep, StepRow};
    use ix_trace_rs::trace;

    use super::{exit_code, step_for_step_value, transfer_subject};

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn dense_time_takes_precedence_without_reading_step_rows() {
        assert_eq!(
            step_for_step_value(false, true, || panic!("no row is read")),
            StepForStep::Dense
        );
    }

    #[trace("TC-2920", "FR-1030-AC-2")]
    #[test]
    fn a_failed_fact_names_only_the_first_supplied_row() {
        let row = StepRow {
            operation: Some("Third::Counter::inc".to_owned()),
            arm: StepArm::Any,
        };
        assert_eq!(
            step_for_step_value(false, false, || Some(row.clone())),
            StepForStep::Row(row)
        );
        assert_eq!(
            step_for_step_value(false, false, || None),
            StepForStep::Unexplained
        );
        assert_eq!(
            step_for_step_value(true, false, || panic!("no row is read")),
            StepForStep::Holds
        );
    }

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
