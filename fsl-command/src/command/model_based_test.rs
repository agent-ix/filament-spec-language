// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-190: decode a direct `model_based_test` request.

use ix_trace_rs::implements;
use serde_json::Value;

use fsl_foundation::Code;

use super::{
    package_name, wire, FormalSource, Intake, NativeResult, PreparedModelBasedTestRun, PreparedRun,
    Result, RunCause,
};

#[implements("FR-1039-AC-20")]
pub(super) fn initial_subject(
    initial: Option<&fsl_semantics::model::observation::DocumentRef>,
) -> fsl_analyze::analyze::document::SubjectSelection {
    let selected = initial
        .map(fsl_analyze::analyze::document::DocumentSelection::of)
        .into_iter()
        .collect::<Vec<_>>();
    fsl_analyze::analyze::document::SubjectSelection {
        initial_states: selected.clone(),
        universes: selected,
        ..Default::default()
    }
}

/// Limits and selection admitted by the direct model-based test member.
pub(super) struct Request {
    pub(super) clause: ClauseSelector,
    pub(super) seed: u64,
    pub(super) max_cases: u64,
    pub(super) max_trace_length: Option<u64>,
    pub(super) max_value_bits: Option<u8>,
    pub(super) initial: Option<String>,
    pub(super) guided: Option<GuidedRequest>,
}

/// Guided limits explicitly supplied by a request.
#[derive(Clone, Copy)]
pub(super) struct GuidedLimits {
    pub(super) window_cases: std::num::NonZeroUsize,
    pub(super) walk_horizon: usize,
    pub(super) coverage: fsl_eval::simulation::model::BoundedCoverageLimits,
}

/// Whether a guided member requests derived defaults or supplied limits.
#[derive(Clone, Copy)]
pub(super) enum GuidedRequest {
    /// Derive limits from the surrounding model request.
    Defaults,
    /// Use the complete explicitly supplied limit set.
    Limits(GuidedLimits),
}

#[derive(Clone, Copy, Debug)]
pub(super) struct EffectiveGuidedRequest {
    pub(super) window_cases: std::num::NonZeroUsize,
    pub(super) walk_horizon: usize,
    pub(super) coverage: fsl_eval::simulation::model::BoundedCoverageLimits,
}

#[implements("FR-1074-AC-6")]
pub(super) fn effective_guided_request(
    request: &fsl_eval::simulation::model::ModelBasedTestRequest<'_>,
    selected: Option<&GuidedRequest>,
) -> Result<Option<EffectiveGuidedRequest>> {
    if request.subject.is_none() && selected.is_some() {
        return Err(refuse("guided", "unsupported-subject"));
    }
    if request.subject.is_none() {
        return Ok(None);
    }
    let horizon = request
        .max_trace_length
        .ok_or_else(|| refuse("max_trace_length", "missing-member"))?
        .min(request.max_steps);
    let horizon =
        usize::try_from(horizon).map_err(|_| refuse("max_trace_length", "invalid-value"))?;
    let defaults = EffectiveGuidedRequest {
        window_cases: std::num::NonZeroUsize::new(8)
            .ok_or_else(|| refuse("guided.window_cases", "invalid-value"))?,
        walk_horizon: horizon,
        coverage: fsl_eval::simulation::model::BoundedCoverageLimits {
            horizon,
            max_path_steps: horizon,
            position_limit: request.position_limit,
            max_contexts: request.exploration.max_states,
            max_transition_visits: request.exploration.max_transitions,
            max_suite_paths: usize::try_from(request.max_cases)
                .map_err(|_| refuse("max_cases", "invalid-value"))?,
            max_suite_steps: usize::try_from(request.max_steps)
                .map_err(|_| refuse("max_steps", "invalid-value"))?,
            max_report_bytes: usize::try_from(request.emit.output_bytes)
                .map_err(|_| refuse("emit.output_bytes", "invalid-value"))?,
        },
    };
    Ok(Some(match selected {
        None | Some(GuidedRequest::Defaults) => defaults,
        Some(GuidedRequest::Limits(limits)) => EffectiveGuidedRequest {
            window_cases: limits.window_cases,
            walk_horizon: limits.walk_horizon,
            coverage: limits.coverage,
        },
    }))
}

fn guided_uint(
    object: &serde_json::Map<String, Value>,
    field: &str,
) -> std::result::Result<u64, RunCause> {
    scalar(object, field, Value::as_u64)
}

fn guided_usize(
    object: &serde_json::Map<String, Value>,
    field: &str,
    positive: bool,
) -> std::result::Result<usize, RunCause> {
    let value = guided_uint(object, field)?;
    if positive && value == 0 {
        return Err(refuse(field, "invalid-value"));
    }
    usize::try_from(value).map_err(|_| refuse(field, "invalid-value"))
}

fn exact_members(
    object: &serde_json::Map<String, Value>,
    allowed: &[&str],
    parent: &'static str,
) -> std::result::Result<(), RunCause> {
    if let Some(unknown) = object
        .keys()
        .find(|key| !allowed.iter().any(|allowed| key.as_str() == *allowed))
    {
        return Err(refuse(unknown, "unknown-member"));
    }
    if object.len() != allowed.len() {
        return Err(refuse(parent, "invalid-value"));
    }
    Ok(())
}

#[implements("FR-1074-AC-6")]
fn decode_guided(value: &Value) -> std::result::Result<GuidedRequest, RunCause> {
    let Value::Object(object) = value else {
        return Err(refuse("guided", "invalid-value"));
    };
    if object.is_empty() {
        return Ok(GuidedRequest::Defaults);
    }
    exact_members(
        object,
        &["window_cases", "walk_horizon", "coverage"],
        "guided",
    )?;
    let window = guided_usize(object, "window_cases", true)?;
    let window_cases = std::num::NonZeroUsize::new(window)
        .ok_or_else(|| refuse("window_cases", "invalid-value"))?;
    let walk_horizon = guided_usize(object, "walk_horizon", true)?;
    let coverage_value = object
        .get("coverage")
        .ok_or_else(|| refuse("coverage", "missing-member"))?;
    let Value::Object(coverage) = coverage_value else {
        return Err(refuse("coverage", "invalid-value"));
    };
    exact_members(
        coverage,
        &[
            "horizon",
            "max_path_steps",
            "position_limit",
            "max_contexts",
            "max_transition_visits",
            "max_suite_paths",
            "max_suite_steps",
            "max_report_bytes",
        ],
        "coverage",
    )?;
    let coverage_limits = fsl_eval::simulation::model::BoundedCoverageLimits {
        horizon: guided_usize(coverage, "horizon", false)?,
        max_path_steps: guided_usize(coverage, "max_path_steps", false)?,
        position_limit: guided_uint(coverage, "position_limit")?,
        max_contexts: guided_usize(coverage, "max_contexts", false)?,
        max_transition_visits: guided_usize(coverage, "max_transition_visits", false)?,
        max_suite_paths: guided_usize(coverage, "max_suite_paths", false)?,
        max_suite_steps: guided_usize(coverage, "max_suite_steps", false)?,
        max_report_bytes: guided_usize(coverage, "max_report_bytes", false)?,
    };
    Ok(GuidedRequest::Limits(GuidedLimits {
        window_cases,
        walk_horizon,
        coverage: coverage_limits,
    }))
}

/// A decode refusal or a kernel stop while reading a node identity.
#[derive(Debug)]
pub(super) enum DecodeError {
    /// The request member is malformed.
    Request(RunCause),
    /// Bounded identity reading stopped.
    Stop(filament_exact::Stop),
}

impl From<RunCause> for DecodeError {
    fn from(cause: RunCause) -> Self {
        Self::Request(cause)
    }
}

impl From<filament_exact::Stop> for DecodeError {
    fn from(stop: filament_exact::Stop) -> Self {
        Self::Stop(stop)
    }
}

/// A direct request names a local clause or carries its checked node identity.
pub(super) enum ClauseSelector {
    Name(String),
    Identity(filament_exact::NodeKey),
}

/// A refusal of the `model_based_test` member `member` with its catalog cause.
pub(super) fn refuse(member: &str, cause: &'static str) -> RunCause {
    RunCause::ModelBasedTestRequest {
        code: Code::InvalidRuntimeInput,
        path: format!("/model_based_test/{member}"),
        cause,
        root: None,
    }
}

/// A malformed part of the request outside the `model_based_test` member.
fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::ClauseRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

/// The scalar a member must hold, refused `missing-member` when absent and
/// `invalid-value` when present but unusable.
fn scalar<'a, T>(
    members: &'a serde_json::Map<String, Value>,
    member: &str,
    read: impl FnOnce(&'a Value) -> Option<T>,
) -> Result<T> {
    let value = members
        .get(member)
        .ok_or_else(|| refuse(member, "missing-member"))?;
    read(value).ok_or_else(|| refuse(member, "invalid-value"))
}

/// Read the closed member and validate its scalar bounds before source intake.
#[implements("FSpec-FR-190-AC-48")]
pub(super) fn decode(
    value: &Value,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> std::result::Result<Request, DecodeError> {
    let Value::Object(members) = value else {
        return Err(DecodeError::Request(invalid(
            "model_based_test",
            "expected an object",
        )));
    };
    if let Some(unknown) = members.keys().find(|key| {
        !matches!(
            key.as_str(),
            "clause"
                | "seed"
                | "max_cases"
                | "max_trace_length"
                | "max_value_bits"
                | "initial"
                | "guided"
        )
    }) {
        return Err(DecodeError::Request(refuse(unknown, "unknown-member")));
    }
    let clause_value = members
        .get("clause")
        .ok_or_else(|| refuse("clause", "missing-member"))?;
    let clause = match clause_value {
        Value::String(name) if !name.is_empty() => ClauseSelector::Name(name.clone()),
        Value::Object(_) => ClauseSelector::Identity(
            fsl_foundation::node_wire::node_key_from_json(clause_value, bounds, storage).map_err(
                |stop| match stop {
                    filament_exact::Stop::Semantic(filament_exact::SemanticStop::NodeWire(_)) => {
                        DecodeError::Request(refuse("clause", "invalid-value"))
                    }
                    stop => DecodeError::Stop(stop),
                },
            )?,
        ),
        _ => return Err(DecodeError::Request(refuse("clause", "invalid-value"))),
    };
    let seed = scalar(members, "seed", Value::as_u64)?;
    let max_cases = scalar(members, "max_cases", |value| {
        value
            .as_u64()
            .filter(|count| (1..=fsl_eval::simulation::model::MAX_CASES_COUNT).contains(count))
    })?;
    let max_trace_length = members
        .contains_key("max_trace_length")
        .then(|| {
            scalar(members, "max_trace_length", |value| {
                value.as_u64().filter(|length| *length > 0)
            })
        })
        .transpose()?;
    let max_value_bits = members
        .get("max_value_bits")
        .map(|value| {
            if !value.is_number() {
                return Err(refuse("max_value_bits", "wrong-value-kind"));
            }
            value
                .as_u64()
                .filter(|bits| (1..=64).contains(bits))
                .and_then(|bits| u8::try_from(bits).ok())
                .ok_or_else(|| refuse("max_value_bits", "invalid-value"))
        })
        .transpose()?;
    let initial = members
        .contains_key("initial")
        .then(|| {
            scalar(members, "initial", |value| {
                value.as_str().filter(|path| !path.is_empty())
            })
            .map(str::to_owned)
        })
        .transpose()?;
    let guided = members.get("guided").map(decode_guided).transpose()?;
    Ok(Request {
        clause,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        initial,
        guided,
    })
}

/// Resolve only identities in the checked package's selected dependency
/// closure. A string remains package-local; it never falls through to an
/// imported declaration with the same spelling.
#[implements("FSpec-FR-190-AC-48")]
#[implements("FR-752-AC-23")]
fn resolve_clause<'a>(
    package: &'a fsl_package::CheckedPackage,
    selection: &ClauseSelector,
) -> Option<(
    &'a fsl_package::CheckedPackage,
    filament_exact::NodeKey,
    bool,
)> {
    match selection {
        ClauseSelector::Name(name) => {
            let graph = package.checker_record();
            if let Some(clause) = graph
                .checked()
                .state_clauses()
                .iter()
                .find(|clause| clause.name() == name)
            {
                Some((package, clause.identity().clone(), true))
            } else if let Some(clause) = graph
                .checked()
                .temporal_clauses()
                .iter()
                .find(|clause| clause.clause().name() == name)
            {
                Some((package, clause.identity().clone(), true))
            } else {
                graph
                    .checked()
                    .functions()
                    .callable(name)
                    .map(|callable| (package, callable.identity().clone(), false))
            }
        }
        ClauseSelector::Identity(identity) => std::iter::once(package)
            .chain(package.dependencies().values().map(std::sync::Arc::as_ref))
            .find_map(|candidate| {
                let graph = candidate.checker_record();
                if let Some(clause) = graph
                    .checked()
                    .state_clauses()
                    .iter()
                    .find(|clause| clause.identity() == identity)
                {
                    return Some((candidate, clause.identity().clone(), true));
                }
                if graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .any(|clause| clause.identity() == identity)
                {
                    return Some((candidate, identity.clone(), true));
                }
                if graph
                    .checked()
                    .functions()
                    .callable_by_identity(identity)
                    .is_some()
                {
                    return Some((candidate, identity.clone(), false));
                }
                graph
                    .semantic_graph()
                    .nodes()
                    .any(|node| {
                        node.key() == *identity
                            && node.node_tag() == fsl_semantics::check::NodeTag::State
                            && node.semantic_form() == "frame"
                    })
                    .then(|| (candidate, identity.clone(), true))
            }),
    }
}

#[derive(serde::Deserialize)]
struct Snapshot {
    model: SnapshotModel,
    #[serde(default)]
    populations: Vec<SnapshotPopulation>,
}

#[derive(serde::Deserialize)]
struct SnapshotModel {
    identity: String,
}

#[derive(serde::Deserialize)]
struct SnapshotPopulation {
    population: String,
    #[serde(default)]
    objects: Vec<SnapshotObject>,
}

#[derive(serde::Deserialize)]
struct SnapshotObject {
    key: String,
}

pub(super) fn model_test_error(
    error: fsl_eval::simulation::model::ModelBasedTestRefusal,
) -> RunCause {
    RunCause::ModelBasedTestRequest {
        code: Code::from_code(error.code).unwrap_or(Code::RuntimeInvariant),
        path: format!("/model_based_test/{}", error.member),
        cause: error.cause,
        root: None,
    }
}

#[implements("FR-752-AC-25", "FR-753-AC-11")]
pub(super) fn model_input_error(
    original: fsl_eval::simulation::model::ModelBasedTestError,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    use fsl_analyze::analyze::document::{
        AnalyzeDocumentError, PackageRunError, PendingFamily, PendingPackageFamily,
    };
    use fsl_eval::simulation::model::{
        ModelBasedTestError as E, PendingClauseForm, PendingPackageForm,
    };
    use fsl_replay::ReferenceOutputError;
    let reference = |error| {
        super::analyze::analyze_document_cause(AnalyzeDocumentError::ReferenceOutput(Box::new(
            error,
        )))
    };
    let route_stop = |stop| super::stop_cause(stop, |stop| exec.route().stop_record(stop));
    let catalog = filament_semantic_value::catalog::CatalogCoded::catalog_code(&original);
    match original {
        E::Fault(original) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(original)))
        }
        E::RequestRefused(original) => model_test_error(*original),
        // A caller bound a state-model run reaches outside a sampled case.
        E::Stopped(stop) => super::ctx_stop(exec, *stop),
        E::Expansion(fsl_eval::simulation::ExpansionFailure::Stopped(record)) => {
            super::ctx_stop_record(record)
        }
        E::UnsupportedValueBound { node, path } => RunCause::ModelBasedTestRequest {
            code: Code::from_code(catalog.code()).unwrap_or(Code::RuntimeInvariant),
            path: "/model_based_test/subject".to_owned(),
            cause: catalog.cause(),
            root: Some(Box::new(wire::model_based_test_result::Root {
                node: wire::model_based_test_result::WireNodeId(node),
                path,
            })),
        },
        E::PackageValueInput { node, failure } => match *failure {
            PendingPackageForm::World(original) => match *original {
                fsl_package::BareSelectionFailure::Slot(
                    fsl_package::SlotSelectionFailure::Fault(original),
                ) => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(original))),
                original => super::analyze::package_input_refusal(
                    PendingPackageForm::World(Box::new(original)),
                    node.package(),
                    &route_stop,
                ),
            },
            original => {
                super::analyze::package_input_refusal(original, node.package(), &route_stop)
            }
        },
        E::PackageProjection { node, failure } => match *failure {
            fsl_package::BareUseProjectionRefusal::Use(original) => {
                reference(ReferenceOutputError::UseSource(Box::new(original)))
            }
            fsl_package::BareUseProjectionRefusal::Selection(original) => {
                super::analyze::package_input_refusal(
                    PendingPackageForm::World(Box::new(original)),
                    node.package(),
                    &route_stop,
                )
            }
        },
        E::PackageClause { node, failure } => match *failure {
            PendingClauseForm::Stopped(stop) => super::ctx_stop_record(stop),
            PendingClauseForm::Allocation { .. } | PendingClauseForm::Fault(_) => {
                RunCause::AnalyzeFault
            }
            PendingClauseForm::Use(original) => {
                reference(ReferenceOutputError::UseForm(Box::new(original)))
            }
            PendingClauseForm::ReferenceExecutionUnavailable => {
                reference(ReferenceOutputError::BudgetUnavailable)
            }
            PendingClauseForm::Build(refusal) => super::analyze::package_run_cause(
                PackageRunError::ClauseBuild {
                    node: fsl_package::wire_id::structural_id(&node),
                    refusal: Box::new(refusal),
                },
                node.package(),
                exec,
            ),
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Selection(original)) => {
                super::analyze::package_input_refusal(
                    PendingPackageForm::World(Box::new(original)),
                    node.package(),
                    &route_stop,
                )
            }
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Stopped(stop)) => {
                super::ctx_stop(exec, stop)
            }
            PendingClauseForm::Read(fsl_package::BareClauseRefusal::Pending {
                fact,
                node: selected,
            }) => super::analyze::package_run_cause(
                PackageRunError::Pending(Box::new(PendingPackageFamily {
                    item: None,
                    family: PendingFamily::ClauseFact(fact),
                    node: Some(selected),
                    note: None,
                })),
                node.package(),
                exec,
            ),
        },
        _ => RunCause::AnalyzeFault,
    }
}

#[implements("FSpec-FR-190-AC-38", "FSpec-FR-190-AC-41")]
fn partition_record(
    partition: &fsl_eval::simulation::model::ModelBoundaryPartition,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<wire::model_based_test_result::Partition> {
    use fsl_eval::simulation::model::{ModelPartitionStatus, ModelPartitionUncoveredReason};
    use wire::model_based_test_result::{Partition, Root, TypedValue, UncoveredReason, WireNodeId};
    let root = Root {
        node: WireNodeId(copy_node_key(&partition.node, bounds, storage)?),
        path: partition.path.clone(),
    };
    let kind = partition.kind;
    let value = match &partition.text_value {
        Some(text) => TypedValue::Text {
            value: text.clone(),
        },
        None => TypedValue::Integer {
            value: crate::bounded::integer_text(&partition.value, bounds, storage)
                .map_err(RunCause::NativeStop)?
                .to_string(),
        },
    };
    Ok(match partition.status.as_ref() {
        Some(ModelPartitionStatus::Covered { first_case }) => Partition::Covered {
            root,
            kind,
            value,
            first_case: *first_case,
        },
        Some(ModelPartitionStatus::Refused { first_case }) => Partition::Refused {
            root,
            kind,
            value,
            first_case: *first_case,
        },
        Some(ModelPartitionStatus::Uncovered { reason, bounds }) => {
            let (reason, stopped_by) = match reason {
                ModelPartitionUncoveredReason::PreconditionFalse => {
                    (UncoveredReason::PreconditionFalse, None)
                }
                ModelPartitionUncoveredReason::Unreachable => (UncoveredReason::Unreachable, None),
                ModelPartitionUncoveredReason::UnreachableWithinBound => {
                    (UncoveredReason::UnreachableWithinBound, None)
                }
                ModelPartitionUncoveredReason::NotGenerated => {
                    (UncoveredReason::NotGenerated, None)
                }
                ModelPartitionUncoveredReason::Undetermined { stopped_by } => {
                    (UncoveredReason::Undetermined, Some(stopped_by.clone()))
                }
            };
            Partition::Uncovered {
                root,
                kind,
                value,
                reason,
                bounds: bounds.clone(),
                stopped_by,
            }
        }
        None => Partition::Uncovered {
            root,
            kind,
            value,
            reason: UncoveredReason::NotGenerated,
            bounds: Vec::new(),
            stopped_by: None,
        },
    })
}

fn copy_node_key(
    node: &filament_exact::NodeKey,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<filament_exact::NodeKey> {
    let wire = fsl_foundation::node_wire::node_key_to_json(node, bounds, storage)
        .map_err(RunCause::NativeStop)?;
    fsl_foundation::node_wire::node_key_from_json(&wire, bounds, storage)
        .map_err(RunCause::NativeStop)
}

/// The `{node, occurrence}` locus of the occurrence of `node` at `origin`.
/// The document type is shared with the contract checker; the members are
/// derived here, not with the checker's own builder (FR-1051).
fn document_locus(
    node: &filament_exact::NodeKey,
    origin: &filament_exact::Origin,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<fsl_replay::contract_check::DocumentLocus> {
    use fsl_replay::contract_check::{DocumentLocus, DocumentOccurrence};
    Ok(DocumentLocus {
        node: wire::model_based_test_result::WireNodeId(copy_node_key(node, bounds, storage)?),
        occurrence: DocumentOccurrence {
            role: origin.role().to_string(),
            ordinal: origin.ordinal(),
        },
    })
}

/// FSpec FR-485 "Counterexample": the `contract-counterexample` of a refuted
/// operation contract clause with no implementation binding, so its
/// obligation is `definedness` and `bound` is false.
fn contract_counterexample_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
    contract: &fsl_eval::simulation::model::ModelBasedContractEvidence,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<wire::model_based_test_result::Counterexample> {
    use fsl_replay::contract_check::{
        ContractCounterexampleDocument, ContractCounterexampleTag, ContractExecutionDocument,
        ContractObligation, DocumentArgument,
    };
    use wire::model_based_test_result::{Counterexample, WireNodeId};
    let clause = result
        .clause_node
        .as_ref()
        .ok_or_else(|| invalid("model_based_test", "the run selected no clause node"))?;
    let anchor = contract
        .operation_anchor
        .as_ref()
        .ok_or_else(|| invalid("model_based_test", "the operation names no anchor node"))?;
    let claim = contract
        .claim
        .as_ref()
        .ok_or_else(|| invalid("model_based_test", "the clause names no claim occurrence"))?;
    Ok(Counterexample::Contract(ContractCounterexampleDocument {
        kind: ContractCounterexampleTag::ContractCounterexample,
        obligation: ContractObligation::Definedness,
        violated: document_locus(clause, claim, bounds, storage)?,
        bound: false,
        executions: vec![ContractExecutionDocument {
            operation: Some(WireNodeId(copy_node_key(anchor, bounds, storage)?)),
            context_object: contract.context_object.clone(),
            pre_state: contract.pre_state.clone(),
            arguments: contract
                .arguments
                .iter()
                .map(|(parameter, value)| DocumentArgument {
                    parameter: parameter.clone(),
                    value: value.clone(),
                })
                .collect(),
            result: contract.result.clone(),
            post_state: contract.post_state.clone(),
            concrete: None,
            abstract_arguments: None,
        }],
    }))
}

#[implements("FSpec-FR-190-AC-30", "FSpec-FR-190-AC-42")]
fn counterexample_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Option<wire::model_based_test_result::Counterexample>> {
    use fsl_eval::simulation::model::ModelBasedCounterexample;
    use wire::model_based_test_result::{
        AssignedValue, AssignmentsCounterexample, AssignmentsTag, Counterexample,
        TraceCounterexample, WireNodeId,
    };
    let Some(counterexample) = result.counterexample.as_ref() else {
        return Ok(None);
    };
    Ok(Some(match counterexample {
        ModelBasedCounterexample::Trace(trace) => {
            let evidence = result.trace_evidence.as_ref().ok_or_else(|| {
                invalid(
                    "model_based_test",
                    "a retained trace names no initial state",
                )
            })?;
            if let Some(contract) = &evidence.contract {
                return contract_counterexample_record(result, contract, bounds, storage).map(Some);
            }
            let steps: Vec<fsl_replay::ModelStep> = trace
                .trace
                .steps
                .iter()
                .map(|step| {
                    Ok(fsl_replay::ModelStep {
                        transition: step.transition.clone(),
                        post_state: step.key.clone(),
                        delay: None,
                    })
                })
                .collect::<Result<_>>()?;
            let last = trace
                .trace
                .steps
                .last()
                .map_or(&trace.trace.initial, |step| &step.key);
            Counterexample::Trace(TraceCounterexample(
                fsl_replay::test_trace_wire(
                    evidence.initial_state,
                    steps,
                    evidence.over.as_ref(),
                    evidence.terminal_stutter,
                    last,
                )
                .map_err(|error| invalid("model_based_test", error.to_string()))?,
            ))
        }
        ModelBasedCounterexample::ValueAssignment(_) => {
            let Some(assignment) = result.assignment.as_ref() else {
                return Ok(None);
            };
            Counterexample::Assignments(AssignmentsCounterexample {
                kind: AssignmentsTag::Assignments,
                values: assignment
                    .iter()
                    .map(|assigned| {
                        Ok(AssignedValue {
                            parameter: WireNodeId(copy_node_key(
                                &assigned.parameter,
                                bounds,
                                storage,
                            )?),
                            value: assigned.value.clone(),
                        })
                    })
                    .collect::<Result<Vec<_>>>()?,
            })
        }
    }))
}

fn retained_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
) -> Option<wire::model_based_test_result::Retained> {
    use fsl_eval::simulation::model::ModelBasedRetainedDisposition as Eval;
    use wire::model_based_test_result::{Minimality, ModelBasedTestDisposition, Replay, Retained};
    result.counterexample.as_ref()?;
    Some(Retained {
        minimality: Minimality::OneMinimal,
        replay: Replay::Reproduced,
        disposition: match result.retained? {
            Eval::PredicateFalse => ModelBasedTestDisposition::PredicateFalse,
            Eval::InvariantViolated => ModelBasedTestDisposition::InvariantViolated,
            Eval::UndefinedEvaluation => ModelBasedTestDisposition::UndefinedEvaluation,
            Eval::ModelCheckFailed => ModelBasedTestDisposition::ModelCheckFailed,
        },
    })
}

/// The `undefined-evaluation` cause of a value clause's retained case.
fn undefined_cause_record(
    undefined: &fsl_eval::simulation::model::ModelBasedUndefined,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<wire::model_based_test_result::Cause> {
    Ok(wire::model_based_test_result::Cause::UndefinedEvaluation {
        at: wire::model_based_test_result::UndefinedWhere {
            locus: document_locus(
                undefined.locus.node(),
                undefined.locus.origin(),
                bounds,
                storage,
            )?,
        },
        cause: fsl_replay::undefined_reason(&undefined.cause).to_owned(),
        detail: fsl_replay_base::shared_wire::diagnostic::MalformedNumberDetail::from_cause(
            &undefined.cause,
        ),
    })
}

/// The FR-331 cause of a record, `None` for a cause FR-190 states as a
/// diagnostic instead.
#[implements("FR-752-AC-22", "FSpec-FR-190-AC-35")]
fn cause_record(
    cause: &fsl_eval::simulation::model::ModelBasedTestCause,
) -> Option<wire::model_based_test_result::Cause> {
    use fsl_eval::simulation::model::{ModelBasedTestCause, ModelBasedTestDefect};
    use wire::model_based_test_result::{Cause, Defect};
    Some(match cause {
        ModelBasedTestCause::NoEvaluatedCase => Cause::NoEvaluatedCase,
        ModelBasedTestCause::LimitReached {
            limit,
            value,
            setting,
        } => Cause::LimitReached {
            limit: limit.limit_name().to_owned(),
            value: *value,
            setting: setting.clone(),
        },
        ModelBasedTestCause::InitialStateLimit { value } => Cause::LimitReached {
            limit: "max_states".to_owned(),
            value: *value,
            setting: fsl_foundation::Setting::ExploreStates.name().to_owned(),
        },
        ModelBasedTestCause::TraceStepLimit { value } => Cause::LimitReached {
            limit: "max_steps".to_owned(),
            value: *value,
            setting: "simulation.max_steps".to_owned(),
        },
        ModelBasedTestCause::ToolFailure { defect } => Cause::ToolFailure {
            defect: match defect {
                ModelBasedTestDefect::OracleDisagreement => Defect::OracleDisagreement,
                ModelBasedTestDefect::InvalidShrink => Defect::InvalidShrink,
            },
        },
        ModelBasedTestCause::NoContractLevelReading
        | ModelBasedTestCause::NoImplementationEngine => return None,
    })
}

/// The FR-190 result record of `result`, over the package `package`.
///
/// # Errors
///
/// A run entered below clause selection carries no clause node to write.
#[implements(
    "FSpec-FR-190-AC-23",
    "FSpec-FR-190-AC-27",
    "FSpec-FR-190-AC-28",
    "FSpec-FR-190-AC-29",
    "FSpec-FR-190-AC-31",
    "FSpec-FR-190-AC-33",
    "FSpec-FR-190-AC-37",
    "FSpec-FR-190-AC-39",
    "FSpec-FR-190-AC-40"
)]
pub(super) fn result_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
    package: &str,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<wire::ModelBasedTestResultRecord> {
    use wire::model_based_test_result::{
        Cases, Checks, Count, ModelBasedTestDiagnostic, ModelBasedTestRequestLimits, Profile,
        Provenance, SizeBounded, Skipped, UnsignedDecimal, ValueBoundCuts, WireNodeId,
    };
    let bounds = exec.bounds();
    let storage = exec.builder();
    let clause = result.clause_node.as_ref().ok_or_else(|| {
        invalid(
            "model_based_test",
            "the run selected no clause node to write",
        )
    })?;
    let clause = copy_node_key(clause, exec.bounds(), exec.builder())?;
    let skipped = |reason| result.checks.skipped.get(&reason).copied().unwrap_or(0);
    let state_model = result.state_model;
    let diagnostic = match result.cause {
        Some(fsl_eval::simulation::model::ModelBasedTestCause::NoContractLevelReading) => {
            Some(ModelBasedTestDiagnostic::no_contract_level_reading())
        }
        Some(fsl_eval::simulation::model::ModelBasedTestCause::NoImplementationEngine) => {
            Some(ModelBasedTestDiagnostic::no_implementation_engine())
        }
        _ => None,
    };
    Ok(wire::ModelBasedTestResultRecord {
        package: package.to_owned(),
        clause: WireNodeId(clause),
        profile: Profile {
            authority: result.profile.authority().to_owned(),
            identity: result.profile.identity().to_owned(),
        },
        result: result.evidence,
        checking: Some(wire::model_based_test_result::CheckingStatus::NotChecked),
        cause: result
            .undefined
            .as_ref()
            .map(|undefined| undefined_cause_record(undefined, exec.bounds(), exec.builder()))
            .transpose()?
            .or_else(|| result.cause.as_ref().and_then(cause_record)),
        diagnostic,
        counterexample: counterexample_record(result, exec.bounds(), exec.builder())?,
        retained: retained_record(result),
        cases: Cases {
            generated: result.counts.generated,
            passed: result.counts.passing,
            failed: result.counts.failing,
            discarded: result.counts.discarded,
            discarded_by: result.discarded_by.clone(),
        },
        checks: Checks {
            evaluated: result.checks.evaluated,
            skipped: Skipped {
                precondition_false: skipped(
                    fsl_eval::simulation::model::ModelBasedTestDiscardReason::PreconditionFalse,
                ),
                invariant_false: skipped(
                    fsl_eval::simulation::model::ModelBasedTestDiscardReason::InvariantFalse,
                ),
            },
        },
        limits: ModelBasedTestRequestLimits {
            max_cases: Count::try_from(result.max_cases)
                .map_err(|_| refuse("max_cases", "invalid-value"))?,
            max_trace_length: state_model
                .then(|| UnsignedDecimal::of(result.max_trace_length as u64)),
        },
        provenance: Provenance {
            seed: UnsignedDecimal::of(result.seed),
            max_value_bits: result.provenance.max_value_bits,
            size_bounded: result
                .provenance
                .size_bounded
                .iter()
                .map(|root| {
                    Ok(SizeBounded {
                        root: wire::model_based_test_result::Root {
                            node: WireNodeId(copy_node_key(
                                &root.node,
                                exec.bounds(),
                                exec.builder(),
                            )?),
                            path: root.path.clone(),
                        },
                        measures: root
                            .measures
                            .iter()
                            .map(|name| (*name).to_owned())
                            .collect(),
                        values: root.values.clone(),
                    })
                })
                .collect::<Result<Vec<_>>>()?,
            value_bound_cuts: if state_model {
                Some(ValueBoundCuts {
                    count: result.provenance.value_bound_cuts.count,
                    first: first_cut_record(result)?,
                })
            } else {
                None
            },
        },
        partitions: result
            .partitions
            .iter()
            .map(|partition| partition_record(partition, exec.bounds(), exec.builder()))
            .collect::<Result<Vec<_>>>()?,
        partition_coverage: result.partition_coverage.clone(),
        operations: state_model.then(|| result.operations.clone()),
        coverage: state_model.then(|| result.coverage.clone()),
        guided: None,
    })
}

/// The first value-bound cut as the record writes it, each transition
/// identity read back from its canonical text.
fn first_cut_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
) -> Result<Option<wire::model_based_test_result::FirstCut>> {
    let Some(first) = result.provenance.value_bound_cuts.first.as_ref() else {
        return Ok(None);
    };
    let identity = |text: &String| {
        serde_json::from_str::<Value>(text).map_err(|_| {
            invalid(
                "model_based_test",
                "a transition identity is not canonical JSON text",
            )
        })
    };
    Ok(Some(wire::model_based_test_result::FirstCut {
        initial_state: u64::try_from(first.initial_state).unwrap_or(u64::MAX),
        prefix: first.prefix.iter().map(identity).collect::<Result<_>>()?,
        transition: identity(&first.transition)?,
    }))
}

/// The run-level inputs shared with every other `run` route.
pub(super) struct Context<'a> {
    pub(super) source: FormalSource,
    pub(super) integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    pub(super) library_integer_division: Vec<(String, fsl_replay::AdmittedIntegerDivision)>,
    pub(super) overrides: &'a super::RequestOverrides<'a>,
}

#[implements("FR-752-AC-16", "FR-752-AC-15")]
pub(super) fn prepare(
    intake: &mut Intake<'_>,
    request: &wire::Request,
    member: &Value,
    context: Context<'_>,
) -> Result<PreparedRun> {
    let Context {
        source,
        integer_division,
        library_integer_division,
        overrides,
    } = context;
    // The member is closed, so no request carries these: they run at the
    // published defaults and the caller's values.
    let published = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let effective = super::overrides::effective_limits(
        super::overrides::RunRoute::ModelBasedTest,
        super::overrides::RequestLimits {
            value_limits: published.value,
            observation: None,
        },
        overrides,
    )?;
    let limits = effective.spine;
    let selection =
        decode(member, intake.bounds(), intake.storage()).map_err(|error| match error {
            DecodeError::Request(cause) => cause,
            DecodeError::Stop(stop) => intake.stop(stop),
        })?;
    if request.package.is_some()
        || request.call.is_some()
        || request.clause.is_some()
        || request.items.is_some()
    {
        return Err(invalid(
            "model_based_test",
            "model_based_test cannot be combined with another run selection",
        ));
    }

    if request
        .models
        .iter()
        .any(|model| !super::is_model_input_format(model))
    {
        return Err(invalid("models", "expected semantic-ir/2.0.0"));
    }
    let domain_sources = request
        .models
        .iter()
        .enumerate()
        .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
        .collect::<Result<Vec<_>>>()?;
    let packages =
        super::package_input_from_selected_models(intake, &request.models, &domain_sources)?;
    let libraries = request
        .libraries
        .iter()
        .enumerate()
        .map(|(index, library)| {
            Ok((
                library,
                intake.source(&library.source, &format!("libraries[{index}].source"))?,
            ))
        })
        .collect::<Result<Vec<(&wire::RunLibrary, FormalSource)>>>()?;
    let extension_catalog = super::extension_catalog(&request.extensions, intake)?;
    let dependencies =
        fsl_replay::spine::DependencyInput::new(libraries.iter().map(|(library, read)| {
            fsl_replay::spine::SuppliedLibrary {
                identity: library.identity.clone(),
                source: read.source().identity().clone(),
                path: read.source().path().to_owned(),
                bytes: read.source().text().as_bytes().to_vec(),
            }
        }))
        .and_then(|dependencies| {
            dependencies.with_refinement_internals(libraries.iter().filter_map(|(library, _)| {
                library
                    .refinement_internals
                    .as_ref()
                    .map(|value| (library.identity.clone(), value.clone()))
            }))
        })
        .and_then(|dependencies| dependencies.with_integer_division(library_integer_division))
        .map_err(|refusal| {
            super::spine_run_failure(
                &source,
                libraries.iter().map(|(_, source)| source),
                fsl_replay::spine::CompileRefusal::DependencyInput(refusal),
            )
        })?;
    let failure = |failure| match failure {
        fsl_foundation::diagnostic::StageFailure::Cancelled(cause) => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
        }
        failure => match fsl_replay::spine::refusal_or_fault(failure) {
            Ok(refusal) => super::spine_run_failure(
                &source,
                libraries.iter().map(|(_, source)| source),
                *refusal,
            ),
            Err(fsl_replay::spine::FrontEndStop::Cancelled(cause)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Cancelled(cause)))
            }
            Err(fsl_replay::spine::FrontEndStop::Kernel(stop)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::KernelStop(stop)))
            }
            Err(fsl_replay::spine::FrontEndStop::Fault(fault)) => {
                RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault)))
            }
        },
    };
    let cancel = intake.cancel.clone();
    let bounds = intake.bounds().clone();
    let storage = intake.storage().clone();
    let parse_request = fsl_replay::spine::ParseRequest {
        source: source.source().identity(),
        path: source.source().path(),
        bytes: source.source().text().as_bytes(),
    };
    let parsed = fsl_replay::spine::parse_selecting_extensions_context(
        &parse_request,
        fsl_replay::spine::ProfileCatalogInput {
            catalog: &extension_catalog,
            limits: fsl_semantics::library::bundle::ResolvedPackageLimits::default(),
        },
        limits.source,
        &cancel,
        intake.parser_context(),
    )
    .map_err(failure)?
    .into_value();
    let admitted = fsl_replay::spine::select(&parsed, &packages, limits.model, &bounds, &storage)
        .map_err(failure)?
        .into_value();
    let checked = match &integer_division {
        Some(law) => fsl_replay::spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions {
                integer_division: Some(*law),
                ..fsl_replay::spine::UnitCheckOptions::new(
                    package_name(source.source().identity()),
                    &admitted,
                    &dependencies,
                    limits,
                    &bounds,
                    &storage,
                )
            },
        ),
        None => fsl_replay::spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                package_name(source.source().identity()),
                &admitted,
                &dependencies,
                limits,
                &bounds,
                &storage,
            ),
        ),
    }
    .map_err(failure)?
    .into_value();
    let package = checked.package();
    let Some((clause_package, clause_identity, is_state_clause)) =
        resolve_clause(package, &selection.clause)
    else {
        let cause = match &selection.clause {
            ClauseSelector::Name(_) => "unknown-member",
            ClauseSelector::Identity(_) => "invalid-value",
        };
        return Err(refuse("clause", cause));
    };
    let callable = (!is_state_clause)
        .then(|| {
            clause_package
                .checked()
                .functions()
                .callable_by_identity(&clause_identity)
        })
        .flatten();
    if !is_state_clause {
        let callable = callable.expect("callable selected above");
        if callable.result() != &filament_exact::ValueType::Boolean {
            return Err(refuse("clause", "invalid-value"));
        }
        if callable.parameters().iter().any(|(_, value_type)| {
            !matches!(
                value_type,
                filament_exact::ValueType::Integer
                    | filament_exact::ValueType::Int(_)
                    | filament_exact::ValueType::Text(_)
            )
        }) {
            return Err(refuse("clause", "invalid-value"));
        }
    }
    if is_state_clause && selection.max_trace_length.is_none() {
        return Err(refuse("max_trace_length", "missing-member"));
    }
    if !is_state_clause && selection.initial.is_some() {
        return Err(refuse("initial", "unknown-member"));
    }

    let subject = if is_state_clause {
        let initial_file = selection
            .initial
            .as_deref()
            .ok_or_else(|| refuse("initial", "missing-member"))?;
        let initial_bytes = intake.file(initial_file, intake.remaining)?;
        let supplied = fsl_replay::spine::SuppliedObservation::from_document(
            "model_based_test.initial",
            initial_bytes.clone(),
        )
        .map_err(|error| invalid(&error.at, error.reason))?;
        let initial = supplied.reference.clone();
        let snapshot: Snapshot = serde_json::from_slice(&initial_bytes)
            .map_err(|error| invalid("initial", format!("invalid snapshot: {error}")))?;
        let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
            initial.clone(),
            initial_bytes,
        )]);
        let universe_subject = initial_subject(Some(&initial));
        universe_subject
            .check_universes(&snapshots)
            .map_err(RunCause::AnalyzeUniverse)?;
        let universes: Vec<fsl_eval::simulation::model::PopulationUniverse> = snapshot
            .populations
            .into_iter()
            .map(
                |population| fsl_eval::simulation::model::PopulationUniverse {
                    population: filament_checked::key::DeclarationKey {
                        package: snapshot.model.identity.clone(),
                        node: population.population,
                    },
                    keys: population
                        .objects
                        .into_iter()
                        .map(|object| object.key)
                        .collect(),
                },
            )
            .collect();
        Some((snapshots, vec![initial], universes))
    } else {
        None
    };
    let sampler = filament_semantic_value::selection::DefinitionRef::new(
        "agent-ix",
        "filament.simulation.sampler/v1",
    )
    .map_err(|error| invalid("model_based_test", format!("{error:?}")))?;
    let request = fsl_eval::simulation::model::ModelBasedTestRequest {
        clause: Some(clause_identity),
        profile: sampler,
        seed: selection.seed,
        max_cases: selection.max_cases,
        max_trace_length: selection.max_trace_length,
        max_steps: super::overrides::analyze_limits(published, overrides)
            .simulation
            .max_steps,
        max_value_bits: selection.max_value_bits.map(u64::from),
        subject: subject.as_ref().map(|(snapshots, initial, universes)| {
            fsl_eval::simulation::model::ModelBasedTestSubject {
                packages: &packages,
                snapshots,
                initial: initial.clone(),
                universes: universes.clone(),
            }
        }),
        expansion: super::overrides::analyze_limits(published, overrides)
            .subject
            .expansion,
        normalization: limits.model,
        observation: effective.observation,
        emit: limits.package.emit(),
        exploration: fsl_eval::simulation::ExplorationLimits::default(),
        position_limit: published.position_limit,
    };
    // The run's route root: the effective value limits over the request's
    // cancellation handle.
    let run_bounds = fsl_replay_spine::route::route_bounds(effective.value, &cancel);
    let mut ctx =
        fsl_replay_spine::route::route_ctx(&run_bounds, filament_eval::StorageLimits::default());
    let guided_request = effective_guided_request(&request, selection.guided.as_ref())?;
    let (record, guided) = if let Some(guided) = guided_request.as_ref() {
        let (record, suite) = fsl_eval::simulation::model::run_model_based_test_with_guided(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(package),
            )),
            &request,
            fsl_foundation::evidence::EvidenceMode::Checked,
            &fsl_eval::simulation::model::NativeAdmission,
            fsl_eval::simulation::model::GuidedSuiteRequest {
                sampler: &request.profile,
                seed: request.seed,
                candidate_cases: usize::try_from(request.max_cases)
                    .map_err(|_| refuse("max_cases", "invalid-value"))?,
                window_cases: guided.window_cases,
                walk_horizon: guided.walk_horizon,
                coverage: guided.coverage,
            },
            &mut ctx,
        )
        .map_err(|error| model_input_error(error, &ctx))?;
        let guided = suite.map(|suite| match suite {
            Ok(suite) => super::package_run::model_test::guided_result(&suite),
            Err(error) => {
                super::package_run::model_test::guided_error_result(&error, guided.coverage.horizon)
            }
        });
        (record, guided)
    } else {
        let record = fsl_eval::simulation::model::run_model_based_test(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(package),
            )),
            &request,
            &fsl_eval::simulation::model::NativeAdmission,
            &mut ctx,
        )
        .map_err(|error| model_input_error(error, &ctx))?;
        (record, None)
    };
    let exit_code =
        super::package_run::model_test::guided_exit_code(record.exit_code(), guided.as_ref());
    // The record is written after the run has stopped, so it runs under the
    // published value limits, not the reached bound.
    let render_bounds = fsl_replay_spine::route::route_bounds(published.value, &cancel);
    let ctx =
        fsl_replay_spine::route::route_ctx(&render_bounds, filament_eval::StorageLimits::default());
    let mut record = result_record(&record, &package_name(source.source().identity()), &ctx)?;
    record.guided = guided;
    let document = wire::ModelBasedTestDocument {
        format: fsl_replay::spine::Label::new(),
        model_based_test: record,
    };
    let value = NativeResult::model_based_test_document(
        &document,
        &ctx,
        &mut super::package_run::output_owner(),
    )?;
    let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    Ok(PreparedRun::ModelBasedTest(Box::new(
        PreparedModelBasedTestRun {
            value,
            exit_code,
            sources,
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::{
        decode_guided, effective_guided_request, result_record, undefined_cause_record, wire,
        GuidedRequest,
    };
    use filament_exact::{Cancel, NodeKey, Origin, PathSegment, Role, Undefined, Value, ValueType};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::{
        ExpansionLimits, ModelBasedTestRequest, ModelBasedTestResult, ModelBasedTestSubject,
        ModelBasedUndefined, NativeAdmission, PopulationUniverse, RootAdmission,
    };
    use fsl_eval::temporal::UndefinedCause;
    use fsl_foundation::source::SourceIdentity;
    use fsl_replay::spine::{DependencyInput, SpineLimits, SuppliedLibrary};
    use fsl_semantics::model::intake::ModelPackageInput;
    use ix_trace_rs::trace;
    use serde_json::json;

    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n";

    #[trace("FR-1074-AC-6")]
    #[test]
    fn explicit_guided_defaults_without_a_state_subject_are_refused() {
        let profile = filament_semantic_value::selection::DefinitionRef::new(
            "agent-ix",
            "filament.model.complete/v1",
        )
        .unwrap();
        let request = ModelBasedTestRequest {
            clause: None,
            profile,
            seed: 0,
            max_cases: 1,
            max_trace_length: Some(1),
            max_steps: 1,
            max_value_bits: None,
            subject: None,
            expansion: ExpansionLimits { max_candidates: 1 },
            normalization: fsl_semantics::model::accounting::ModelNormalizationLimits::default(),
            observation: fsl_semantics::model::observation::ObservationLimits::default(),
            emit: fsl_package::EmitLimits::fixture(),
            exploration: fsl_eval::simulation::ExplorationLimits::default(),
            position_limit: 1,
        };
        let error = effective_guided_request(&request, Some(&GuidedRequest::Defaults))
            .expect_err("a guided request without a model subject must refuse");
        assert!(matches!(
            error,
            super::super::RunCause::ModelBasedTestRequest {
                path,
                cause: "unsupported-subject",
                ..
            } if path == "/model_based_test/guided"
        ));
    }

    fn guided_request() -> serde_json::Value {
        json!({
            "window_cases": 3,
            "walk_horizon": 5,
            "coverage": {
                "horizon": 4,
                "max_path_steps": 5,
                "position_limit": 100,
                "max_contexts": 100,
                "max_transition_visits": 500,
                "max_suite_paths": 20,
                "max_suite_steps": 100,
                "max_report_bytes": 4096
            }
        })
    }

    #[trace("FR-1074-AC-6")]
    #[test]
    fn guided_request_decodes_closed_limits_and_rejects_unknown_members() {
        let guided = guided_request();
        let request = decode_guided(&guided).expect("guided limits are admitted");
        let GuidedRequest::Limits(limits) = request else {
            panic!("the supplied guided limits are retained");
        };
        assert_eq!(limits.window_cases.get(), 3);
        assert_eq!(limits.walk_horizon, 5);
        let mut unknown = guided;
        unknown["draw_source"] = json!({"kind": "recorded"});
        assert!(decode_guided(&unknown).is_err());
    }

    #[trace("FR-1074-AC-6")]
    #[test]
    fn guided_result_has_exact_bounded_shape() {
        let result = wire::model_based_test_result::GuidedSuiteResult {
            status: wire::model_based_test_result::GuidedSuiteStatus::Bounded,
            cause: None,
            selected_ordinals: vec!["0".to_owned()],
            coverage: wire::model_based_test_result::GuidedCoverageResult {
                horizon: 4,
                feasible_edges: "8".to_owned(),
                observed_edges: "2".to_owned(),
                feasible_pairs: "4".to_owned(),
                observed_pairs: "1".to_owned(),
            },
        };
        let encoded = serde_json::to_value(result).expect("guided refusal serializes");
        assert_eq!(
            encoded,
            json!({
                "status": "bounded",
                "cause": null,
                "selected_ordinals": ["0"],
                "coverage": {
                    "horizon": 4,
                    "feasible_edges": "8",
                    "observed_edges": "2",
                    "feasible_pairs": "4",
                    "observed_pairs": "1"
                }
            })
        );
        assert!(
            serde_json::from_value::<wire::model_based_test_result::GuidedSuiteResult>(json!({
                "status": "bounded",
                "cause": null,
                "selected_ordinals": [],
                "coverage": {
                    "horizon": 4,
                    "feasible_edges": "0",
                    "observed_edges": "0",
                    "feasible_pairs": "0",
                    "observed_pairs": "0",
                    "extra": true
                }
            }))
            .is_err()
        );
    }

    fn fixture_packages<'a>(documents: impl IntoIterator<Item = &'a [u8]>) -> ModelPackageInput {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        fsl_model_intake::package_input(documents, context.bounds(), context.storage())
            .expect("the fixture model packages admit")
    }

    /// The checked unit, its package named `app`, of `unit` over `packages`.
    fn checked(
        unit: &str,
        packages: &ModelPackageInput,
        dependencies: &DependencyInput,
    ) -> fsl_replay::spine::CheckedUnit {
        let cancel = Cancel::new();
        let identity = SourceIdentity::new("agent-ix", "app");
        let limits = SpineLimits::default();
        let context =
            fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
        let parsed = fsl_replay::spine::parse(
            &fsl_replay::spine::ParseRequest {
                source: &identity,
                path: "app.native",
                bytes: unit.as_bytes(),
            },
            limits.source,
            &cancel,
        )
        .expect("the unit parses")
        .into_value();
        let admitted = fsl_replay::spine::select(
            &parsed,
            packages,
            limits.model,
            context.bounds(),
            context.storage(),
        )
        .expect("the models admit")
        .into_value();
        fsl_replay::spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "app".to_owned(),
                &admitted,
                dependencies,
                limits,
                context.bounds(),
                context.storage(),
            ),
        )
        .expect("the unit checks")
        .into_value()
    }

    /// The library entry's run of `clause` over `package`, seed 7.
    fn run(
        package: &fsl_package::CheckedPackage,
        clause: NodeKey,
        subject: Option<ModelBasedTestSubject<'_>>,
        admission: &dyn RootAdmission,
    ) -> ModelBasedTestResult {
        run_with_evidence_mode(
            package,
            clause,
            subject,
            admission,
            fsl_foundation::evidence::EvidenceMode::Checked,
        )
    }

    fn run_with_evidence_mode(
        package: &fsl_package::CheckedPackage,
        clause: NodeKey,
        subject: Option<ModelBasedTestSubject<'_>>,
        admission: &dyn RootAdmission,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> ModelBasedTestResult {
        let max_trace_length = subject.is_some().then_some(8);
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let mut context =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        fsl_eval::simulation::model::run_model_based_test_with_evidence_mode(
            fsl_eval::simulation::model::ModelBasedTestInput::Source(Box::new(
                fsl_eval::simulation::model::ModelCheckInput::source(package),
            )),
            &ModelBasedTestRequest {
                clause: Some(clause),
                profile: filament_semantic_value::selection::DefinitionRef::new(
                    "agent-ix",
                    "filament.simulation.sampler/v1",
                )
                .expect("the sampler"),
                seed: 7,
                max_cases: 10,
                max_trace_length,
                max_steps: u64::MAX,
                max_value_bits: None,
                subject,
                expansion: ExpansionLimits {
                    max_candidates: 1_000_000,
                },
                normalization: Default::default(),
                observation: Default::default(),
                emit: fsl_package_base::EmitLimits::fixture(),
                exploration: Default::default(),
                position_limit: 10_000,
            },
            evidence_mode,
            admission,
            &mut context,
        )
        .expect("the run settles in a result record")
    }

    /// The record written for `result`, after the strict reader accepts it.
    fn written(result: &ModelBasedTestResult) -> serde_json::Value {
        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let ctx =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let record = result_record(result, "app", &ctx).expect("a record");
        let record = serde_json::to_value(record).expect("a record is JSON");
        let document = json!({"format": "native-model-based-test-result/1",
            "model_based_test": record});
        let bytes = fsl_foundation::canonical_json::encode(&document).expect("canonical");
        wire::read_model_based_test_result(&bytes, fsl_replay::spine::NativeRunLimits::UNBOUNDED)
            .expect("the strict reader accepts the written record");
        record
    }

    /// FSpec FR-190-AC-29: a value clause of an imported library runs, with
    /// `package` the checked package and `clause.package` the library.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-29")]
    #[test]
    fn an_imported_value_clause_names_the_library_in_its_clause() {
        let profile = "profile v = \"filament.value.complete/v1\";\n";
        let dependencies = DependencyInput::new([SuppliedLibrary {
            identity: "lib".to_owned(),
            source: SourceIdentity::new("agent-ix", "lib"),
            path: "lib.native".to_owned(),
            bytes: format!(
                "{HEADER}{profile}predicate Nonneg using v (q: Int[0, 3]): Boolean {{ q >= 0 }}\n"
            )
            .into_bytes(),
        }])
        .expect("dependency input");
        let unit = checked(
            &format!(
                "{HEADER}{profile}import \"lib\" as l;\n\
                 predicate Uses using v (q: Int[0, 3]): Boolean {{ l::Nonneg(q) }}\n"
            ),
            &fixture_packages(std::iter::empty::<&[u8]>()),
            &dependencies,
        );
        let package = unit.package();
        let clause = package
            .dependencies()
            .values()
            .find_map(|library| {
                let found = library.checked().functions().callable("Nonneg")?;
                Some(found.identity().clone())
            })
            .expect("the library declares Nonneg");
        let result = run(package, clause, None, &NativeAdmission);
        let record = written(&result);
        assert_eq!(record["package"], "app", "{record}");
        assert_eq!(record["clause"]["package"], "lib", "{record}");
        assert_eq!(record["result"], "tested", "{record}");
    }

    /// An admission that accepts every value, so also the out-of-bound ones.
    struct AcceptAll;

    impl RootAdmission for AcceptAll {
        fn parameter(
            &self,
            _: &ValueType,
            _: &Value,
            _: &filament_exact::Bounds,
            _: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            Ok(true)
        }

        fn value(
            &self,
            _: &ValueType,
            _: &Value,
            _: &filament_exact::Bounds,
            _: &filament_exact::StorageBudget,
        ) -> Result<bool, filament_exact::Stop> {
            Ok(true)
        }
    }

    /// The library entry's run over the spine model, from one `ConfigVersion`
    /// at `versionNumber` 0, of the node `select` names in the unit whose one
    /// clause is `post Step` on `attemptUpdate`.
    fn spine_run(
        select: impl FnOnce(&fsl_package::CheckedPackage) -> NodeKey,
        admission: &dyn RootAdmission,
        claim: &str,
        evidence_mode: fsl_foundation::evidence::EvidenceMode,
    ) -> serde_json::Value {
        let model: &[u8] =
            include_bytes!("../../../examples/config-version/model.semantic-ir.json");
        let packages = fixture_packages([model]);
        let unit = checked(
            &format!(
                "{HEADER}profile v = \"filament.model.complete/v1\";\n\
                 model Config = \"example/config-version\";\n\
                 post Step using v on Config::ConfigVersion::attemptUpdate {{{claim}}}\n"
            ),
            &packages,
            &DependencyInput::default(),
        );
        let package = unit.package();
        let snapshot = serde_json::to_vec(&json!({
            "format": "filament.state.snapshot/v1",
            "identity": {"authority": "agent-ix", "identity": "mbt-initial"},
            "observation": "current",
            "anchor": {"kind": "initialization", "name": "start"},
            "model": {"identity": "example/config-version"},
            "populations": [{"population": "ix://example/config-version/config_history",
                "complete": true, "objects": [{"key": "c1",
                    "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": "0"},
                        "parent": {"absent": {}}}}]}]
        }))
        .expect("a snapshot");
        let initial =
            fsl_replay::spine::SuppliedObservation::from_document("initial", snapshot.clone())
                .expect("a snapshot document")
                .reference;
        let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
            initial.clone(),
            snapshot,
        )]);
        let subject = ModelBasedTestSubject {
            packages: &packages,
            snapshots: &snapshots,
            initial: vec![initial],
            universes: vec![PopulationUniverse {
                population: filament_checked::key::DeclarationKey {
                    package: "example/config-version".to_owned(),
                    node: "ix://example/config-version/config_history".to_owned(),
                },
                keys: vec!["c1".to_owned()],
            }],
        };
        let result = run_with_evidence_mode(
            package,
            select(package),
            Some(subject),
            admission,
            evidence_mode,
        );
        written(&result)
    }

    /// FSpec FR-190 "Refusals" and FR-190-AC-35: an admission that accepts an
    /// out-of-bound value of a value clause settles the run `failed` with the
    /// `tool-failure` cause, never a `runtime_invariant` refusal.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-35")]
    #[test]
    fn an_accepting_admission_over_a_value_clause_is_written_as_a_tool_failure() {
        let unit = checked(
            &format!(
                "{HEADER}profile v = \"filament.value.complete/v1\";\n\
                 predicate Nonneg using v (q: Int[0, 3]): Boolean {{ q >= 0 }}\n"
            ),
            &fixture_packages(std::iter::empty::<&[u8]>()),
            &DependencyInput::new([]).expect("dependency input"),
        );
        let package = unit.package();
        let clause = package
            .checked()
            .functions()
            .callable("Nonneg")
            .expect("Nonneg is declared")
            .identity()
            .clone();
        let result = run(package, clause, None, &AcceptAll);
        let record = written(&result);
        assert_eq!(record["result"], "failed", "{record}");
        assert_eq!(
            record["cause"],
            json!({"type": "tool-failure", "defect": "oracle-disagreement"}),
            "{record}"
        );
        assert_eq!(result.exit_code(), 30, "{record}");
        assert_eq!(record["cases"]["passed"], 0, "{record}");
    }

    /// FSpec FR-190-AC-35: an admission that accepts an out-of-bound value of a
    /// state model is written as the `tool-failure` cause.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-35")]
    #[test]
    fn an_accepting_admission_is_written_as_a_tool_failure_cause() {
        let record = spine_run(
            |package| {
                package
                    .checked()
                    .state_clause("Step")
                    .expect("the Step clause")
                    .identity()
                    .clone()
            },
            &AcceptAll,
            "true",
            fsl_foundation::evidence::EvidenceMode::Checked,
        );
        assert_eq!(record["result"], "failed", "{record}");
        assert_eq!(
            record["cause"],
            json!({"type": "tool-failure", "defect": "oracle-disagreement"}),
            "{record}"
        );
    }

    #[trace("FR-752-AC-27")]
    #[test]
    fn off_keeps_the_concrete_refuted_trace_without_contract_detail() {
        let record = spine_run(
            |package| {
                package
                    .checked()
                    .state_clause("Step")
                    .expect("the Step clause")
                    .identity()
                    .clone()
            },
            &NativeAdmission,
            "false",
            fsl_foundation::evidence::EvidenceMode::Off,
        );
        assert_eq!(record["result"], "refuted", "{record}");
        assert_eq!(record["checking"], "not-checked", "{record}");
        assert!(record.get("counterexample").is_some(), "{record}");
        assert_ne!(
            record["counterexample"]["type"], "contract-counterexample",
            "{record}"
        );
        assert!(record.get("retained").is_some(), "{record}");
        assert_eq!(record["cases"]["failed"], 1, "{record}");

        let decode = |record: &serde_json::Value| {
            let document = json!({
                "format": "native-model-based-test-result/1",
                "model_based_test": record
            });
            let bytes = fsl_foundation::canonical_json::encode(&document).unwrap();
            wire::read_model_based_test_result(
                &bytes,
                fsl_replay::spine::NativeRunLimits::UNBOUNDED,
            )
        };
        let mut legacy = record.clone();
        legacy.as_object_mut().unwrap().remove("checking");
        decode(&legacy).expect("legacy records remain readable");
        let mut malformed = record;
        malformed["checking"] = serde_json::Value::Null;
        assert!(decode(&malformed).is_err());
        malformed["checking"] = json!("not-checked");
        malformed.as_object_mut().unwrap().remove("counterexample");
        assert!(decode(&malformed).is_err());
    }

    /// FSpec FR-190-AC-37: the `frame` clause of an operation with no
    /// implementation binding is written `unsupported`, with no `cause` and
    /// the FSpec FR-485 "Frame" diagnostic.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-37")]
    #[test]
    fn an_unbound_frame_clause_is_unsupported_with_the_frame_diagnostic() {
        let record = spine_run(
            |package| {
                let graph = package.checker_record();
                let declaring = graph
                    .checked()
                    .state_clause("Step")
                    .and_then(|clause| clause.operation())
                    .expect("Step names an operation")
                    .declaring()
                    .clone();
                let anchor = graph
                    .operation_anchor_of(declaring, "attemptUpdate")
                    .expect("the operation anchor");
                graph
                    .operation_frame_by_anchor(anchor)
                    .expect("the operation frame")
                    .frame()
            },
            &NativeAdmission,
            "true",
            fsl_foundation::evidence::EvidenceMode::Checked,
        );
        assert_eq!(record["result"], "unsupported", "{record}");
        assert!(record.get("cause").is_none(), "{record}");
        assert_eq!(record["cases"]["generated"], 0, "{record}");
        let expected = br#"{"cause":"unsupported-requested-capability","code":"unsupported_projection","detail":{"form":"frame","kind":"operation-contract","reason":"no-contract-level-reading"}}"#;
        assert_eq!(
            fsl_foundation::canonical_json::encode(&record["diagnostic"]).expect("canonical"),
            expected,
            "{record}"
        );
    }

    /// FSpec FR-190-AC-31 (the writer's half): the cause of an undefined
    /// value clause is `where.locus`, the undefined expression's occurrence,
    /// and the catalogued reason.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-31")]
    #[test]
    fn a_division_by_zero_is_written_as_the_undefined_evaluation_cause() {
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let node = NodeKey::construct(
            "test".to_owned(),
            vec![PathSegment::Text("Recip".to_owned())],
            0,
            bounds,
            storage,
        )
        .expect("a bounded node");
        let node_wire = fsl_foundation::node_wire::node_key_to_json(&node, bounds, storage)
            .expect("a bounded node id");
        let role =
            Role::construct("expression".to_owned(), bounds, storage).expect("a bounded role");
        let origin = Origin::construct(role, 2, bounds, storage).expect("a bounded origin");
        let written = serde_json::to_value(
            undefined_cause_record(
                &ModelBasedUndefined {
                    locus: OccurrenceKey::new(node, origin),
                    cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
                },
                bounds,
                storage,
            )
            .expect("a bounded cause is written"),
        )
        .expect("a cause is JSON");
        assert_eq!(
            written,
            json!({"type": "undefined-evaluation", "cause": "division-by-zero",
                "where": {"locus": {"node": node_wire,
                    "occurrence": {"role": "expression", "ordinal": 2}}}})
        );
    }
    #[trace("FR-752-AC-22")]
    #[test]
    fn an_initial_ordinal_limit_uses_the_existing_exploration_setting() {
        let cause = super::cause_record(
            &fsl_eval::simulation::model::ModelBasedTestCause::InitialStateLimit { value: 1 },
        )
        .unwrap();
        assert_eq!(
            serde_json::to_value(cause).unwrap(),
            json!({
                "type": "limit-reached", "limit": "max_states", "value": 1, "setting": "explore.states"
            })
        );
    }
}
