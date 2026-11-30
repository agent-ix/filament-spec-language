// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-190: decode a direct `model_based_test` request.

use ix_trace_rs::implements;
use serde_json::Value;

use fsl_foundation::Code;

use super::{
    package_name, wire, FormalSource, Intake, PreparedModelBasedTestRun, PreparedRun, Result,
    RunCause,
};

/// Limits and selection admitted by the direct model-based test member.
pub(super) struct Request {
    pub(super) clause: String,
    pub(super) seed: u64,
    pub(super) max_cases: u64,
    pub(super) max_trace_length: Option<u64>,
    pub(super) max_value_bits: Option<u8>,
    pub(super) initial: Option<String>,
}

/// A refusal of the `model_based_test` member `member` with its catalog cause.
fn refuse(member: &str, cause: &'static str) -> RunCause {
    RunCause::ModelBasedTestRequest {
        code: Code::InvalidRuntimeInput,
        path: format!("/model_based_test/{member}"),
        cause,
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
pub(super) fn decode(value: &Value) -> Result<Request> {
    let Value::Object(members) = value else {
        return Err(invalid("model_based_test", "expected an object"));
    };
    if let Some(unknown) = members.keys().find(|key| {
        !matches!(
            key.as_str(),
            "clause" | "seed" | "max_cases" | "max_trace_length" | "max_value_bits" | "initial"
        )
    }) {
        return Err(refuse(unknown, "unknown-member"));
    }
    let clause = scalar(members, "clause", |value| {
        value.as_str().filter(|name| !name.is_empty())
    })?
    .to_owned();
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
        .contains_key("max_value_bits")
        .then(|| {
            scalar(members, "max_value_bits", |value| {
                value.as_u64().and_then(|bits| u8::try_from(bits).ok())
            })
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
    Ok(Request {
        clause,
        seed,
        max_cases,
        max_trace_length,
        max_value_bits,
        initial,
    })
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

fn model_test_error(error: fsl_eval::simulation::model::ModelBasedTestRefusal) -> RunCause {
    RunCause::ModelBasedTestRequest {
        code: Code::from_code(error.code).unwrap_or(Code::RuntimeInvariant),
        path: format!("/model_based_test/{}", error.member),
        cause: error.cause,
    }
}

fn partition_record(
    partition: &fsl_eval::simulation::model::ModelBoundaryPartition,
) -> wire::model_based_test_result::Partition {
    use fsl_eval::simulation::model::{ModelPartitionStatus, ModelPartitionUncoveredReason};
    use wire::model_based_test_result::{NodeId, Partition, Root, TypedValue, UncoveredReason};
    let root = Root {
        node: NodeId(partition.node.clone()),
        path: partition.path.clone(),
    };
    let kind = partition.kind;
    let value = match &partition.text_value {
        Some(text) => TypedValue::Text {
            value: text.clone(),
        },
        None => TypedValue::Integer {
            value: partition.value.to_string(),
        },
    };
    match partition.status.as_ref() {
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
    }
}

/// The `{node, occurrence}` locus of the occurrence of `node` at `origin`.
/// The document type is shared with the contract checker; the members are
/// derived here, not with the checker's own builder (FR-1051).
fn document_locus(
    node: &filament_exact::NodeKey,
    origin: &filament_exact::Origin,
) -> fsl_replay::contract_check::DocumentLocus {
    use fsl_replay::contract_check::{DocumentLocus, DocumentOccurrence};
    DocumentLocus {
        node: wire::model_based_test_result::NodeId(node.clone()),
        occurrence: DocumentOccurrence {
            role: origin.role().to_string(),
            ordinal: u64::from(origin.ordinal()),
        },
    }
}

/// FSpec FR-485 "Counterexample": the `contract-counterexample` of a refuted
/// operation contract clause with no implementation binding, so its
/// obligation is `definedness` and `bound` is false.
fn contract_counterexample_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
    contract: &fsl_eval::simulation::model::ModelBasedContractEvidence,
) -> Result<wire::model_based_test_result::Counterexample> {
    use fsl_replay::contract_check::{
        ContractCounterexampleDocument, ContractCounterexampleTag, ContractExecutionDocument,
        ContractObligation, DocumentArgument,
    };
    use wire::model_based_test_result::{Counterexample, NodeId};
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
        violated: document_locus(clause, claim),
        bound: false,
        executions: vec![ContractExecutionDocument {
            operation: Some(NodeId(anchor.clone())),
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
        }],
    }))
}

fn counterexample_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
) -> Result<Option<wire::model_based_test_result::Counterexample>> {
    use fsl_eval::simulation::model::ModelBasedCounterexample;
    use wire::model_based_test_result::{
        AssignedValue, AssignmentsCounterexample, AssignmentsTag, Counterexample, NodeId,
        TraceCounterexample,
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
                return contract_counterexample_record(result, contract).map(Some);
            }
            let steps: Vec<fsl_replay::ModelStep> = trace
                .trace
                .steps
                .iter()
                .map(|step| fsl_replay::ModelStep {
                    transition: step.transition.clone(),
                    post_state: step.key.clone(),
                    delay: None,
                })
                .collect();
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
                    .map(|assigned| AssignedValue {
                        parameter: NodeId(assigned.parameter.clone()),
                        value: assigned.value.clone(),
                    })
                    .collect(),
            })
        }
    }))
}

fn retained_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
) -> Option<wire::model_based_test_result::Retained> {
    use fsl_eval::simulation::model::ModelBasedRetainedDisposition as Eval;
    use wire::model_based_test_result::{Disposition, Minimality, Replay, Retained};
    result.counterexample.as_ref()?;
    Some(Retained {
        minimality: Minimality::OneMinimal,
        replay: Replay::Reproduced,
        disposition: match result.retained? {
            Eval::PredicateFalse => Disposition::PredicateFalse,
            Eval::InvariantViolated => Disposition::InvariantViolated,
            Eval::UndefinedEvaluation => Disposition::UndefinedEvaluation,
            Eval::ModelCheckFailed => Disposition::ModelCheckFailed,
        },
    })
}

/// The `undefined-evaluation` cause of a value clause's retained case.
fn undefined_cause_record(
    undefined: &fsl_eval::simulation::model::ModelBasedUndefined,
) -> wire::model_based_test_result::Cause {
    wire::model_based_test_result::Cause::UndefinedEvaluation {
        at: wire::model_based_test_result::UndefinedWhere {
            locus: document_locus(undefined.locus.node(), undefined.locus.origin()),
        },
        cause: fsl_replay::undefined_reason(&undefined.cause).to_owned(),
    }
}

/// The FR-331 cause of a record, `None` for a cause FR-190 states as a
/// diagnostic instead.
#[implements("FR-752-AC-22")]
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
    "FSpec-FR-190-AC-31"
)]
pub(super) fn result_record(
    result: &fsl_eval::simulation::model::ModelBasedTestResult,
    package: &str,
) -> Result<wire::ModelBasedTestResultRecord> {
    use wire::model_based_test_result::{
        Cases, Checks, Count, Diagnostic, NodeId, Profile, Provenance, RunLimits, SizeBounded,
        Skipped, UnsignedDecimal, ValueBoundCuts,
    };
    let clause = result.clause_node.clone().ok_or_else(|| {
        invalid(
            "model_based_test",
            "the run selected no clause node to write",
        )
    })?;
    let skipped = |reason| result.checks.skipped.get(&reason).copied().unwrap_or(0);
    let state_model = result.state_model;
    let diagnostic = match result.cause {
        Some(fsl_eval::simulation::model::ModelBasedTestCause::NoContractLevelReading) => {
            Some(Diagnostic::no_contract_level_reading())
        }
        Some(fsl_eval::simulation::model::ModelBasedTestCause::NoImplementationEngine) => {
            Some(Diagnostic::no_implementation_engine())
        }
        _ => None,
    };
    Ok(wire::ModelBasedTestResultRecord {
        package: package.to_owned(),
        clause: NodeId(clause),
        profile: Profile {
            authority: result.profile.authority().to_owned(),
            identity: result.profile.identity().to_owned(),
        },
        result: result.evidence,
        cause: result
            .undefined
            .as_ref()
            .map(undefined_cause_record)
            .or_else(|| result.cause.as_ref().and_then(cause_record)),
        diagnostic,
        counterexample: counterexample_record(result)?,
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
        limits: RunLimits {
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
                .map(|root| SizeBounded {
                    root: wire::model_based_test_result::Root {
                        node: NodeId(root.node.clone()),
                        path: root.path.clone(),
                    },
                    measures: root
                        .measures
                        .iter()
                        .map(|name| (*name).to_owned())
                        .collect(),
                    values: root.values.clone(),
                })
                .collect(),
            value_bound_cuts: if state_model {
                Some(ValueBoundCuts {
                    count: result.provenance.value_bound_cuts.count,
                    first: first_cut_record(result)?,
                })
            } else {
                None
            },
        },
        partitions: result.partitions.iter().map(partition_record).collect(),
        partition_coverage: result.partition_coverage.clone(),
        operations: state_model.then(|| result.operations.clone()),
        coverage: state_model.then(|| result.coverage.clone()),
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
            accounting: published.accounting,
            observation: None,
        },
        overrides,
    )?;
    let limits = effective.spine;
    let selection = decode(member)?;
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
    let packages = super::package_input_from_selected_models(
        intake.parser_context(),
        &request.models,
        &domain_sources,
    )?;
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
    let failure = |failure| match fsl_replay::spine::refusal_or_fault(failure) {
        Ok(refusal) => super::spine_run_failure(
            &source,
            libraries.iter().map(|(_, source)| source),
            *refusal,
        ),
        Err(fault) => RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Fault(fault))),
    };
    let cancel = filament_exact::Cancel::new();
    let parse_request = fsl_replay::spine::ParseRequest {
        source: source.source().identity(),
        path: source.source().path(),
        bytes: source.source().text().as_bytes(),
    };
    let parsed = fsl_replay::spine::parse_selecting_extensions_context(
        &parse_request,
        fsl_replay::spine::ProfileCatalogInput {
            catalog: &extension_catalog,
            limits: fsl_semantics::library::bundle::PackageLimits::default(),
        },
        limits.source,
        &cancel,
        intake.parser_context(),
    )
    .map_err(failure)?
    .into_value();
    let admitted = fsl_replay::spine::select(&parsed, &packages, limits.model, &cancel)
        .map_err(failure)?
        .into_value();
    let checked = match &integer_division {
        Some(law) => fsl_replay::spine::check_with_integer_division(
            &parsed,
            package_name(source.source().identity()),
            &admitted,
            &dependencies,
            law,
            limits,
            &cancel,
        ),
        None => fsl_replay::spine::check(
            &parsed,
            package_name(source.source().identity()),
            &admitted,
            &dependencies,
            limits,
            &cancel,
        ),
    }
    .map_err(failure)?
    .into_value();
    let package = checked.package();
    let graph = package.graph();
    let state_clause = graph.state_clause(&selection.clause);
    let callable = graph.callable(&selection.clause);
    let is_state_clause = state_clause.is_some();
    let clause_identity = if let Some(clause) = state_clause {
        clause.identity().clone()
    } else if let Some(callable) = callable.as_ref() {
        callable.identity.clone()
    } else {
        return Err(refuse("clause", "unknown-member"));
    };
    if !is_state_clause {
        let callable = callable.expect("callable selected above");
        if callable.result != &filament_exact::ValueType::Boolean {
            return Err(refuse("clause", "invalid-value"));
        }
        if callable.parameters.iter().any(|(_, value_type)| {
            value_type != &filament_exact::ValueType::Integer
                && !matches!(value_type, filament_exact::ValueType::Int(_))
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
        .map_err(|error| invalid(&error.member, error.reason))?;
        let initial = supplied.reference.clone();
        let snapshot: Snapshot = serde_json::from_slice(&initial_bytes)
            .map_err(|error| invalid("initial", format!("invalid snapshot: {error}")))?;
        let snapshots = fsl_semantics::model::observation::DocumentProvision::from([(
            initial.clone(),
            initial_bytes,
        )]);
        let reference =
            serde_json::json!({"authority": initial.authority, "identity": initial.identity});
        let universe_subject: fsl_analyze::analyze::document::SubjectSelection =
            serde_json::from_value(serde_json::json!({
                "initial_states": [reference],
                "universes": [reference],
                "proof_bounds": [],
            }))?;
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
        expansion: super::overrides::analyze_limits(published, overrides).expansion,
        accounting: effective.accounting.0,
        normalization: limits.model,
        observation: effective.observation,
        emit: limits.package.emit(),
        exploration: fsl_eval::simulation::Limits::default(),
        position_limit: published.position_limit,
    };
    let record = fsl_eval::simulation::model::run_model_based_test(
        package,
        &request,
        &fsl_eval::simulation::model::NativeAdmission,
        &cancel,
    )
    .map_err(model_test_error)?;
    let exit_code = record.exit_code();
    let record = result_record(&record, &package_name(source.source().identity()))?;
    let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    Ok(PreparedRun::ModelBasedTest(Box::new(
        PreparedModelBasedTestRun {
            record,
            exit_code,
            sources,
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::undefined_cause_record;
    use filament_exact::{NodeKey, Origin, PathSegment, Role, Undefined};
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_eval::simulation::model::ModelBasedUndefined;
    use fsl_eval::temporal::UndefinedCause;
    use ix_trace_rs::trace;
    use serde_json::json;

    /// FSpec FR-190-AC-31 (the writer's half): the cause of an undefined
    /// value clause is `where.locus`, the undefined expression's occurrence,
    /// and the catalogued reason.
    #[trace("FSpec-TC-1600", "FSpec-FR-190-AC-31")]
    #[test]
    fn a_division_by_zero_is_written_as_the_undefined_evaluation_cause() {
        let node =
            NodeKey::new("test", vec![PathSegment::Text("Recip".to_owned())], 0).expect("a node");
        let written = serde_json::to_value(undefined_cause_record(&ModelBasedUndefined {
            locus: OccurrenceKey::new(node.clone(), Origin::new(Role::new("expression"), 2)),
            cause: UndefinedCause::Kernel(Undefined::DivisionByZero),
        }))
        .expect("a cause is JSON");
        let node = serde_json::to_value(fsl_foundation::node_wire::NodeId(node)).expect("a NodeId");
        assert_eq!(
            written,
            json!({"type": "undefined-evaluation", "cause": "division-by-zero",
                "where": {"locus": {"node": node,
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
