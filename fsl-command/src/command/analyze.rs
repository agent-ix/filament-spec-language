// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-620: the `native-analyze/1` request reader and the analyze run over
//! it. The reader applies FR-026's envelope and intake rules, compiles the
//! program as FR-027 compiles it, provisions the supplied documents under
//! their own identities, and hands the items to `fsl-analyze`'s resolver
//! and document writer. The caller negotiates (FR-281), so the run takes the
//! caller's [`Negotiate`].

use fsl_semantics::check::capability_wire;
use std::cell::OnceCell;
use std::path::Path;
use std::time::Duration;

use filament_exact::Cancel;
use fsl_analyze::analyze::document::{
    resolve_items_with_protocol_ordinals, with_admitted_package_and_checkpoint,
    with_admitted_source_and_checkpoint, AdmittedAnalyze, AnalyzeDocumentError, AnalyzeRun,
    AnalyzeSelection, ItemResolutionSubject, ItemSelection, Negotiate, PackageRun, PackageRunError,
    ResolvedItem, SettledLedger, SettledRun, SubjectSelection,
};
use fsl_analyze::analyze::{
    AnalyzeLimits, AnalyzePhase, AnalyzePhaseObserver, DeadlineSupply, Engine, Engines,
    SourceProvision,
};
use fsl_analyze::protocol_analysis::SuppliedTrace;
use fsl_analyze::provider::{EngineSet, ProviderOptions};
use fsl_eval::simulation::protocol::{MemorySelection, MemorySelectionRefusal, ResolvedMemory};
use fsl_foundation::exec::Exec;
use fsl_foundation::serde_object::Object;
use fsl_replay::CertificationPolicy;
use fsl_replay_spine::route::{route_bounds, route_exec};
use fsl_semantics::model::observation::DocumentProvision;
use fsl_semantics::model::observation::DocumentRef;
use ix_trace_rs::implements;

use crate::replay_request::RequestDefect;
#[cfg(test)]
use deadline::with_deadline;
use deadline::with_route_deadline;
pub(super) use input_refusal::input_stop_cause;
pub(super) use input_refusal::package_input_refusal;
pub(super) use input_refusal::package_run_cause;
pub(super) use input_refusal::preparation_cause;
mod input_refusal;
use execution::normalize_then_bind;

use super::limits::CommandLimits;
use super::settle::Settle;
use super::{
    check_admitted_sources, intake_with_limit, request_integer_division, require_native_header,
    wire, AdmittedSourceInputs, CaptureBudget, DependentLimit, FileCounts, FormalSource,
    NativeResult, Result, RunCause, RunError, RunLimits, RunResult, SourceCheckContext,
};

#[implements("FR-254-AC-17")]
pub(super) fn emission_message(cause: &fsl_analyze::analyze::GraphUnavailable) -> String {
    use fsl_analyze::analyze::GraphUnavailable;
    match cause {
        GraphUnavailable::EmitRefused(refusal)
            if matches!(
                refusal.as_ref(),
                fsl_package_base::EmitRefusal::RequirementNotEmitted { .. }
            ) =>
        {
            refusal.to_string()
        }
        _ => format!(
            "the result's node identities could not be retained ({})",
            cause.code()
        ),
    }
}

fn invalid(member: &str, reason: impl Into<String>) -> RunCause {
    RunCause::AnalyzeRequest {
        member: member.to_owned(),
        reason: reason.into(),
    }
}

#[implements("FR-940-AC-61")]
pub(super) fn reference_output_cause(error: Box<fsl_replay::ReferenceOutputError>) -> RunCause {
    if let Some(stop) = error.stop() {
        return RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(Box::new(
            stop.clone(),
        ))));
    }
    let catalog = error.catalog_code();
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::from_code(catalog.code())
            .unwrap_or(fsl_foundation::Code::RuntimeInvariant),
        cause: (!catalog.cause().is_empty()).then(|| catalog.cause().to_owned()),
        pointer: (!error.pointer().is_empty()).then(|| error.pointer().to_owned()),
        message: error.to_string(),
    }
}

fn receipt_failure(
    error: fsl_analyze::analyze::document::effect_decision::ReceiptError,
) -> RunCause {
    analyze_document_cause(error.into_analyze_error())
}

fn receipt_identity(
    node: filament_canonical::NodeRef<'_>,
    pointer: &str,
) -> std::result::Result<fsl_analyze::analyze::document::DocumentSelection, RunCause> {
    let malformed = || invalid(pointer, "document identity is malformed");
    let filament_canonical::Node::Object(members) = node.node() else {
        return Err(malformed());
    };
    // DocumentSelection is a closed pair of strings. Extract only that
    // fixed-depth shape; opaque receipt objects never enter serde's walker
    // or an encoder with a pre-canonical, input-derived ceiling.
    let mut value = serde_json::Map::new();
    for (name, node) in members {
        if !matches!(name, "authority" | "identity") {
            return Err(malformed());
        }
        let filament_canonical::Node::String(text) = node.node() else {
            return Err(malformed());
        };
        value.insert(name.to_owned(), serde_json::Value::String(text.to_owned()));
    }
    serde_json::from_value(serde_json::Value::Object(value)).map_err(|_| malformed())
}

#[cfg(test)]
mod dependency_join_cause_tests {
    use super::*;
    use fsl_foundation::Code;
    use ix_trace_rs::trace;

    /// A refused artifact name is `invalid_package` with no cause and no stage
    /// limit; a native denial stays the stage limit.
    #[test]
    #[trace("TC-1331", "FR-531-AC-61")]
    fn a_refused_artifact_name_is_never_a_stage_limit() {
        let name = fsl_package_base::DependencyJoinRefusal::Name {
            package: "dep".to_owned(),
        };
        let RunCause::AnalyzePackage {
            code,
            cause,
            pointer,
            message,
        } = dependency_join_cause(name)
        else {
            panic!("a refused name is a package refusal");
        };
        assert_eq!(code, Code::InvalidPackage);
        assert_eq!((cause, pointer), (None, None));
        assert!(message.contains("`dep`"), "{message}");
        assert!(!message.contains("stage_limit_exceeded"), "{message}");
    }

    #[trace("FR-940-AC-76")]
    #[test]
    fn pending_package_form_message_omits_the_internal_node_identity() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let route_ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let route_stop = |stop| super::super::ctx_stop(&route_ctx, stop);
        let cause = package_input_refusal(
            fsl_eval::simulation::model::PendingPackageForm::Form {
                form: fsl_package::UnreadModelForm::TimedGuardFamilies,
                node: fsl_package::CheckedNodeId {
                    package: "internal-package-id".into(),
                    path: Vec::new(),
                    ordinal: 91,
                },
            },
            "package",
            route_stop,
        );
        let message = cause.to_string();
        assert!(
            message.contains("timed-guard-families form has no package form yet"),
            "{message}"
        );
        assert!(!message.contains("internal-package-id"), "{message}");
        assert!(
            !message.contains('{') && !message.contains('}'),
            "{message}"
        );
    }
}

#[cfg(test)]
mod receipt_failure_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1040-AC-13", "FR-262-AC-14")]
    fn shared_native_allocation_keeps_the_original_source_and_rejects_wrong_shapes() {
        use fsl_eval::simulation::model::ClauseOutcome;
        use std::sync::Arc;

        let source = Arc::new(ClauseOutcome::Allocation {
            requested: 8193,
            location: None,
        });
        let error = RunError {
            operation: fsl_replay::Operation::Analyze,
            recording_retained: None,
            cause: native_construction_shared_cause(Arc::clone(&source)),
            sources: crate::Sources::default(),
        };
        let RunCause::NativeConstructionShared(retained) = &error.cause else {
            panic!("the original shared source must remain retained");
        };
        assert!(Arc::ptr_eq(retained, &source));
        let document = crate::outcome_format::outcome_document_value(&error.outcome_document())
            .expect("the original allocation has its native diagnostic");
        assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
        assert_eq!(
            document["diagnostics"][0]["details"],
            serde_json::json!({"requested": "8193"})
        );
        assert!(super::super::output::error(&error, true).is_ok());

        let source = Arc::new(ClauseOutcome::NotBoolean);
        let error = RunError {
            operation: fsl_replay::Operation::Analyze,
            recording_retained: None,
            cause: native_construction_shared_cause(Arc::clone(&source)),
            sources: crate::Sources::default(),
        };
        let RunCause::NativeConstructionShared(retained) = &error.cause else {
            panic!("invalid storage must still retain its exact original source");
        };
        assert!(Arc::ptr_eq(retained, &source));
        assert_eq!(error.cause.code(), fsl_foundation::Code::RuntimeInvariant);
        assert!(super::super::output::error(&error, true).is_err());
    }

    #[test]
    #[trace("FR-1046-AC-7")]
    fn receipt_resource_and_invariant_errors_keep_public_command_categories() {
        use fsl_analyze::analyze::document::effect_decision::ReceiptError;
        // Typed failure-boundary projection; host allocator exhaustion is
        // deliberately not induced. This is the actual intake error adapter.
        let error = RunError::new(
            fsl_replay::Operation::Analyze,
            receipt_failure(ReceiptError::Allocation { requested: 8193 }),
            crate::Sources::default(),
        );
        assert_eq!(error.category().exit_code(), 22);
        let document =
            crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
        assert_eq!(document["diagnostics"][0]["code"], "resource_exhausted");
        assert_eq!(document["diagnostics"][0]["cause"], "allocation-failed");
        assert_eq!(
            document["diagnostics"][0]["details"],
            serde_json::json!({"requested": "8193"})
        );
        assert_eq!(document["last_stage"], serde_json::Value::Null);
        let error = RunError::new(
            fsl_replay::Operation::Analyze,
            receipt_failure(ReceiptError::Fault),
            crate::Sources::default(),
        );
        assert_eq!(error.category().exit_code(), 30);
        let document =
            crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
        assert_eq!(document["diagnostics"][0]["code"], "runtime_invariant");
    }
}

#[implements("FR-990-AC-10")]
fn validate_activated_population(
    position: usize,
    population: &serde_json::Value,
) -> std::result::Result<(), RequestDefect> {
    let base = format!("/items/{position}/population");
    let invalid_at = |pointer: String, reason: String| Err(RequestDefect::new(pointer, reason));
    let Some(groups) = population.as_array() else {
        return invalid_at(base, "population must be an array".to_owned());
    };
    for (group_index, group) in groups.iter().enumerate() {
        let group_pointer = format!("{base}/{group_index}");
        let Some(group) = group.as_object() else {
            return invalid_at(
                group_pointer,
                "population entry must be an object".to_owned(),
            );
        };
        for key in group.keys() {
            if !matches!(key.as_str(), "role" | "instance" | "members") {
                return invalid_at(
                    format!("{group_pointer}/{}", pointer_token(key)),
                    format!("unknown population entry member `{key}`"),
                );
            }
        }
        let role_pointer = format!("{group_pointer}/role");
        if group
            .get("role")
            .and_then(serde_json::Value::as_str)
            .is_none()
        {
            return invalid_at(role_pointer, "role must be a string".to_owned());
        }
        if let Some(instance) = group.get("instance") {
            if !instance.is_null() && fsl_foundation::WorkflowInstanceKey::read(instance).is_err() {
                return invalid_at(
                    format!("{group_pointer}/instance"),
                    "instance must be null or a closed workflow-instance key".to_owned(),
                );
            }
        }
        let members_pointer = format!("{group_pointer}/members");
        let Some(members) = group.get("members").and_then(serde_json::Value::as_array) else {
            return invalid_at(members_pointer, "members must be an array".to_owned());
        };
        for (member_index, member) in members.iter().enumerate() {
            let member_pointer = format!("{members_pointer}/{member_index}");
            let Some(member) = member.as_object() else {
                return invalid_at(
                    member_pointer,
                    "population member must be an object".to_owned(),
                );
            };
            for key in member.keys() {
                if !matches!(key.as_str(), "authority" | "identity") {
                    return invalid_at(
                        format!("{member_pointer}/{}", pointer_token(key)),
                        format!("unknown population member field `{key}`"),
                    );
                }
            }
            for field in ["authority", "identity"] {
                let pointer = format!("{member_pointer}/{field}");
                let Some(value) = member.get(field).and_then(serde_json::Value::as_str) else {
                    return invalid_at(pointer, format!("{field} must be a string"));
                };
                if value.is_empty() {
                    return invalid_at(pointer, format!("{field} must be nonempty"));
                }
            }
        }
    }
    Ok(())
}

/// Whether `role` is one of FSpec FR-331's five `premises` roles a
/// composition item names.
fn is_premise_role(role: fsl_replay::planner::SlotRole) -> bool {
    use fsl_replay::planner::SlotRole;
    matches!(
        role,
        SlotRole::ComponentGuarantee
            | SlotRole::Rely
            | SlotRole::LivenessDependency
            | SlotRole::Fairness
            | SlotRole::Environment
    )
}

/// FR-1044: a composition item's `premises` is an array of closed
/// `{role, key}` objects whose `role` is one of FSpec FR-331's five, each
/// `key` an object. Whether the list is the derived one is decided against
/// the checked declaration, per item.
fn validate_composition_premises(
    position: usize,
    premises: &serde_json::Value,
) -> std::result::Result<(), RequestDefect> {
    let base = format!("/items/{position}/premises");
    let Some(entries) = premises.as_array() else {
        return Err(RequestDefect::new(base, "premises must be an array"));
    };
    for (entry_index, entry) in entries.iter().enumerate() {
        let pointer = format!("{base}/{entry_index}");
        let Some(entry) = entry.as_object() else {
            return Err(RequestDefect::new(pointer, "a premise must be an object"));
        };
        if let Some(member) = entry
            .keys()
            .find(|member| !matches!(member.as_str(), "role" | "key"))
        {
            return Err(RequestDefect::new(
                format!("{pointer}/{}", pointer_token(member)),
                format!("unknown premise member `{member}`"),
            ));
        }
        match entry.get("role").and_then(serde_json::Value::as_str) {
            Some(role)
                if fsl_replay::planner::SlotRole::parse(role).is_some_and(is_premise_role) => {}
            Some(role) => {
                return Err(RequestDefect::new(
                    format!("{pointer}/role"),
                    format!("`{role}` is not a premise role"),
                ));
            }
            None => {
                return Err(RequestDefect::new(
                    format!("{pointer}/role"),
                    "role must be a string",
                ));
            }
        }
        if !entry.get("key").is_some_and(serde_json::Value::is_object) {
            return Err(RequestDefect::new(
                format!("{pointer}/key"),
                "key must be an object",
            ));
        }
    }
    Ok(())
}

fn pointer_token(value: &str) -> String {
    value.replace('~', "~0").replace('/', "~1")
}

/// A read `native-analyze/1` request: its compiled-from sources, supplied
/// documents, subject, items and limits, with no compiler, evaluator or
/// engine call made.
pub struct PreparedAnalyze {
    input: Box<AnalyzeInput>,
}

/// The owned inputs of one analyze run (FR-620 "Library surface").
pub struct AnalyzeInput {
    /// The public request's starting-registry selection; absent preserves
    /// the entry caller's provider options.
    pub engine_set: Option<EngineSet>,
    /// The program source.
    pub source: FormalSource,
    /// The caller-selected identity for function-target replay, when the
    /// selected items can produce one (FSL FR-620).
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The caller-selected source observation for function-target replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    /// FSpec FR-822's run-wide protocol observation boundary.
    boundary: Option<String>,
    /// Request-wide independent diagnostic grants.
    diagnostics: Option<fsl_foundation::budget::RequestDiagnostics>,
    /// The caller's domain-package selections, compile request members and
    /// libraries, compiled as FR-027 compiles them.
    compile: wire::CompileRequest,
    /// The supplied documents, each under its own identity.
    pub documents: DocumentProvision,
    population_paths: PopulationPaths,
    /// The request's default model subject.
    pub subject: SubjectSelection,
    /// The request's `memory` member (FSL FR-1033, FR-219), also carried by
    /// [`Self::subject`].
    pub memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    /// The caller's items; `None` for FR-620's default items.
    pub items: Option<Vec<ItemSelection>>,
    /// The limits every item of the run shares.
    pub limits: AnalyzeLimits,
    /// The run's deadline in milliseconds.
    pub deadline_ms: Option<u64>,
    /// Which proofs settle `proved` (FR-1052).
    pub certification_override: Option<CertificationPolicy>,
    /// The optional request-supplied integer-division law.
    integer_division: Option<fsl_replay::AdmittedIntegerDivision>,
    request: Vec<u8>,
}

impl PreparedAnalyze {
    /// Transfer the read inputs without running a stage.
    pub fn into_input(self) -> AnalyzeInput {
        *self.input
    }
}

/// Read a `native-analyze/1` request and every file it selects (FR-620,
/// FR-026), performing no compiler, evaluator, engine or provider call.
///
/// # Errors
///
/// `invalid-request` for a malformed, wrong-format or unknown-member
/// request; FR-026's resource causes for a byte or file limit; the source
/// refusal of an unreadable program.
#[implements("FR-287-AC-15")]
pub fn prepare_analyze(
    path: &Path,
    limits: RunLimits,
) -> std::result::Result<PreparedAnalyze, Box<RunError>> {
    let operation = fsl_replay::Operation::Analyze;
    let cancel = Cancel::new();
    with_route_deadline(
        &cancel,
        Duration::from_millis(limits.deadline_ms(deadline::DEFAULT_DEADLINE_MS)),
        |deadline| {
            super::with_request_limits(
                operation,
                path,
                limits.request_bytes,
                &cancel,
                |directory, bytes| {
                    deadline.shorten(deadline::request_milliseconds(bytes)?);
                    prepare_bytes(directory, bytes, limits, &cancel)
                },
            )
        },
    )
}

fn prepare_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: RunLimits,
    cancel: &Cancel,
) -> Result<PreparedAnalyze> {
    let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
    match read(
        directory,
        bytes,
        limits,
        &CommandLimits::analyze(),
        super::request_shape::Family::Analyze,
        &route_exec(&bounds),
    )? {
        Readout::Source(input, _) => Ok(PreparedAnalyze { input }),
        // A prepared run holds the source it compiles; a package request
        // has none to prepare (FR-850).
        Readout::Package(_) => Err(RunCause::AnalyzeNotYetImplemented {
            member: "package",
            item: None,
            detail: ": a prepared run holds a program source".to_owned(),
            locus: None,
        }),
    }
}

/// What [`read`] read: a `program` request's inputs with the intake that
/// still charges compilation, or a `package` request's admitted package.
enum Readout<'d> {
    Source(Box<AnalyzeInput>, super::Intake<'d>),
    Package(Box<PackageSelection>),
}

/// A `package` request (FR-850): the package the strict reader admitted
/// from the request's bytes, with the request's other members.
struct PackageSelection {
    bounds: filament_exact::Bounds,
    storage: filament_exact::StorageBudget,
    engine_set: Option<EngineSet>,
    admitted: AdmittedHandoff,
    members: Box<RunMembers>,
    memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    items: Option<Vec<ItemSelection>>,
    deadline_ms: Option<u64>,
    certification_override: Option<CertificationPolicy>,
    boundary: Option<String>,
    diagnostics: Option<fsl_foundation::budget::RequestDiagnostics>,
    request: Vec<u8>,
}

/// FR-531 "Denial is its own typed refusal": a denied identity join names the
/// `i2.*` setting, never a witness defect.
fn native_join_cause(failure: fsl_package_base::NativeJoinFailure) -> RunCause {
    if let Some(stop) = failure.stop().cloned() {
        return super::native_join_stop(stop);
    }
    let setting = failure.setting().map_or_else(
        || {
            fsl_foundation::Setting::I2NativeJoinStorage
                .name()
                .to_owned()
        },
        |setting| setting.to_string(),
    );
    let detail = failure
        .limit()
        .map(ToString::to_string)
        .unwrap_or_else(|| "native join limit refused".to_owned());
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::StageLimitExceeded,
        cause: failure
            .limit()
            .map(|limit| limit.kind().catalog_cause().to_owned()),
        pointer: None,
        message: format!("stage_limit_exceeded: {setting}: {detail}"),
    }
}

/// FR-531 "Dependency artifact names": a refused artifact name is
/// `invalid_package` with no cause, never a stage limit. A native join
/// refusal is [`native_join_cause`]'s.
#[implements("FR-531-AC-61")]
pub(super) fn dependency_join_cause(refusal: fsl_package_base::DependencyJoinRefusal) -> RunCause {
    match refusal {
        fsl_package_base::DependencyJoinRefusal::Native(failure) => native_join_cause(failure),
        name @ fsl_package_base::DependencyJoinRefusal::Name { .. } => RunCause::AnalyzePackage {
            code: fsl_foundation::Code::InvalidPackage,
            cause: None,
            pointer: None,
            message: name.to_string(),
        },
    }
}

/// FR-1044: a composition whose admitted facts could not be read. A denied
/// native charge names its `i2.*` setting (FR-531); any other refusal of an
/// admitted package's own rows is an internal fault.
fn package_composition_cause(
    _node: &fsl_package::CheckedNodeId,
    refusal: fsl_replay::planner::PackageCompositionRefusal,
) -> RunCause {
    let fsl_replay::planner::PackageCompositionRefusal::Stopped { stop, .. } = refusal else {
        return RunCause::AnalyzeFault;
    };
    input_stop_cause(stop, "bounded composition projection stopped".to_owned())
}

fn package_route_ctx<'a>(
    bounds: &'a filament_exact::Bounds,
    storage: &'a filament_exact::StorageBudget,
) -> fsl_eval::context::EvalContext<'a> {
    fsl_replay_spine::route::route_ctx(
        bounds,
        filament_eval::StorageLimits {
            pending_bytes: 0,
            builder_bytes: storage.bound(),
        },
    )
}

/// Execute an admitted package through its existing bare analysis view.
#[implements("FR-620-AC-18")]
#[implements("FR-620-AC-19")]
#[implements("FR-620-AC-22")]
#[implements("FR-964-AC-5")]
#[implements("FR-1051-AC-43")]
fn run_package_with<R>(
    selection: PackageSelection,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    deadline: &deadline::RouteDeadline<'_>,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
) -> Result<R> {
    let effective_options = request_provider_options(selection.engine_set, options);
    let options = &effective_options;
    let engines = engines_with(providers, options)?;
    let PackageSelection {
        bounds,
        storage,
        engine_set: _,
        admitted,
        members,
        memory,
        items,
        deadline_ms,
        certification_override,
        boundary: _,
        diagnostics: _,
        request,
    } = selection;
    let route_ctx = package_route_ctx(&bounds, &storage);
    let AdmittedHandoff {
        package: admitted,
        identities,
        equality,
        mut budget,
        definition_catalog,
        supplied,
        package_bytes,
        identity_bytes,
        equality_bytes,
        dependencies,
        model_sources: _,
    } = admitted;
    let package = fsl_package::BarePackage::new(&admitted)
        .with_canonical_bytes(&package_bytes)
        .with_dependency_artifacts(&dependencies, budget.bounds(), budget.storage())
        .and_then(|package| {
            package
                .with_supply(
                    fsl_package::BareSupply {
                        identities: &identities,
                        equality: equality.as_ref(),
                    },
                    budget.bounds(),
                    budget.storage(),
                )
                .map_err(fsl_package_base::DependencyJoinRefusal::from)
        })
        .map_err(dependency_join_cause)?;
    let RunMembers {
        documents,
        population_paths: _,
        mut subject,
        limits,
        invocation,
        source_observation,
    } = *members;
    let route_bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&route_bounds, filament_eval::StorageLimits::default());
    check_memory_using(&memory, |protocol, entries| {
        use fsl_package::AnalysisView;
        package
            .protocol_execution_named(protocol)
            .ok()
            .flatten()
            .map(|form| ResolvedMemory::resolve_package(&form, entries))
    })?;
    subject.memory = memory;
    let meaning_subject = subject.clone();
    let meaning_invocation = invocation.clone();
    let binding = subject.binding(&supplied, &documents);
    let run_supply = fsl_replay::HandoffSupply {
        dependencies: &dependencies,
        identities: &identity_bytes,
        equality: equality_bytes.as_deref(),
        definition_catalog: &definition_catalog,
    };
    let run = PackageRun {
        package: &package,
        package_bytes: &package_bytes,
        supply: run_supply,
        subject,
        binding,
        items: items.as_deref(),
        engines: &engines,
        limits,
        certification: CertificationPolicy::for_assurance_selections(
            certification_override,
            &admitted.lock().profile_selections,
        ),
        invocation,
        source_observation,
    };
    let route_bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let route_ctx =
        fsl_replay_spine::route::route_ctx(&route_bounds, filament_eval::StorageLimits::default());
    let open = OpenRequest::new(items.as_deref(), &engines, &limits, operation);
    let invoke = |execution: AdmittedAnalyze<'_, PackageRunError>| {
        visit(AnalyzeExecution {
            admitted: execution.map_settlement(|result| {
                result
                    .map_err(|failure| {
                        package_run_cause(failure, package.package().name(), &route_ctx)
                    })
                    .and_then(|settled| {
                        normalize_then_bind(
                            settled, operation, &items, &documents, &request, &route_ctx,
                        )
                        .map_err(document_cause)
                    })
                    .or_else(|cause| open.settle(cancel, cause, ledger))
            }),
            sources: crate::Sources::default(),
            cancel,
            open: &open,
            request_bytes: &request,
            recovery_request_digest: OnceCell::new(),
            inputs: execution::AnalyzeInputs {
                package: execution::Package::Admitted(
                    &admitted,
                    &package_bytes,
                    run_supply,
                    &package,
                ),
                documents: &documents,
                limits,
                effective_certification: CertificationPolicy::for_assurance_selections(
                    certification_override,
                    &admitted.lock().profile_selections,
                ),
                selections: items.as_deref().unwrap_or_default(),
                subject: &meaning_subject,
                invocation: meaning_invocation.as_ref(),
                provider_options: options,
                frontend_deadline_ms: deadline_ms,
            },
        })
    };
    with_admitted_package_and_checkpoint(
        run,
        negotiate,
        cancel,
        operation,
        &|index| deadline.item_checkpoint(index),
        ledger,
        invoke,
    )
    .map_err(|failure| package_run_cause(failure, package.package().name(), &route_ctx))
}

/// A selected clause is distinct from an absent claim name, including when
/// its checked form reaches a stage limit.
#[implements("FR-940-AC-6")]
#[implements("FR-753-AC-11")]
fn package_clause_refusal(
    node: fsl_package::CheckedNodeId,
    refusal: fsl_semantics::source::PackageClauseRefusal,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> RunCause {
    use fsl_semantics::source::PackageClauseRefusal;
    let message = format!("the selected package clause at {node:?} could not rebuild: {refusal:?}");
    let (code, cause) = match refusal {
        PackageClauseRefusal::Profile(_) => {
            return RunCause::AnalyzeNotYetImplemented {
                member: "package",
                item: None,
                detail: format!(": {message}"),
                locus: None,
            };
        }
        PackageClauseRefusal::Horizon(limit)
        | PackageClauseRefusal::Domains(fsl_semantics::family::ClassifyFailure::Limit(limit)) => (
            fsl_foundation::Code::StageLimitExceeded,
            limit.kind().catalog_cause(),
        ),
        PackageClauseRefusal::Domains(fsl_semantics::family::ClassifyFailure::Fault(fault)) => (
            fsl_foundation::Code::RuntimeInvariant,
            fault.catalog_code().cause(),
        ),
        PackageClauseRefusal::Stopped(stop)
        | PackageClauseRefusal::Domains(fsl_semantics::family::ClassifyFailure::Stopped(stop)) => {
            return super::ctx_stop(exec, stop);
        }
        PackageClauseRefusal::Arena
        | PackageClauseRefusal::Shape
        | PackageClauseRefusal::ClockBinding => (
            fsl_foundation::Code::RuntimeInvariant,
            "established-invariant-broken",
        ),
    };
    RunCause::AnalyzePackage {
        code,
        cause: Some(cause.to_owned()),
        pointer: None,
        message,
    }
}

#[cfg(test)]
mod package_intake_tests {
    use super::*;
    use filament_semantic_value::catalog::{CatalogCode, InternalFault};
    use fsl_eval::simulation::model::PendingPackageForm;
    use fsl_foundation::diagnostic::LimitExceeded;
    use fsl_foundation::setting::Setting;
    use fsl_foundation::Span;
    use fsl_package::SlotSelectionFailure::Fault;
    use fsl_semantics::check::{
        AssemblyCause, AssemblyError, AssemblyRefusal, PackageClauseRefusal,
    };
    use fsl_semantics::model::observation::{AdmissionFailure, AdmissionRecord};
    use ix_trace_rs::trace;

    /// A world preparation failure keeps its original workspace stop through
    /// the command boundary.
    #[trace("TC-3220", "FR-1044-AC-16")]
    #[test]
    fn a_stopped_world_preparation_keeps_its_workspace_stop() {
        use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
        use filament_exact::{PhysicalStop, Stop, StorageBudget, StorageClass};
        use fsl_package_base::{NativeJoinCause, NativeJoinFailure, NativeRowError};

        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let route_ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let storage = StorageBudget::new(StorageClass::Workspace, 7);
        let locus = NativeJoinLocus {
            source: NativeJoinLocusSource::AdapterRow(7),
            form: "bare-world-type-environment",
        };
        let held = storage.reserve(2).unwrap();
        let denied = storage.reserve(6).unwrap_err();
        assert!(matches!(
            denied,
            Stop::Physical(PhysicalStop::WorkspaceLimit { bound: 7, .. })
        ));
        let failure = NativeJoinFailure::Rows(NativeRowError::stopped(denied.clone(), locus));

        drop(held);
        storage.reserve(9).unwrap_err();
        let NativeJoinCause::Rows(row) = failure.native() else {
            panic!("world preparation retains the original native row");
        };
        assert_eq!(row.stop(), Some(&denied));
        assert_eq!(row.locus(), Some(locus));
        let cause = package_input_refusal(
            PendingPackageForm::World(
                fsl_package::BareSelectionFailure::NativeJoin(Box::new(failure)).into(),
            ),
            "test",
            |stop| super::super::ctx_stop(&route_ctx, stop),
        );
        assert!(matches!(cause, RunCause::NativeStop(stop) if stop == denied));
    }
    /// Input admission retains its own class rather than becoming an unnamed fault.
    #[trace("FR-850-AC-3", "FR-940-AC-6")]
    #[test]
    fn package_input_failures_preserve_the_typed_form() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let route_ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let route_stop = |stop| super::super::ctx_stop(&route_ctx, stop);
        let slot = || Box::new(Fault(InternalFault::new("test", "world-invariant")).into());
        let record = || AdmissionRecord {
            catalog: CatalogCode::new("invalid_model_binding", "wrong-model-selection"),
            fields: Default::default(),
            path: Vec::new(),
            kernel: None,
        };
        let failures = [
            (PendingPackageForm::World(slot()), "runtime_invariant"),
            (
                PendingPackageForm::Model(AdmissionFailure::Refused(Box::new(record()))),
                "invalid_model_binding",
            ),
            (
                PendingPackageForm::Operations(AssemblyRefusal::new(
                    fsl_foundation::NonEmptyVec::new(
                        AssemblyError {
                            cause: AssemblyCause::TypeLimit(LimitExceeded::new(
                                Setting::S3Nodes,
                                7,
                                8,
                            )),
                            span: Span { start: 0, end: 0 },
                        },
                        [],
                    ),
                )),
                "stage_limit_exceeded",
            ),
            (
                PendingPackageForm::ProbabilisticNodes(
                    fsl_package::ProbabilisticReadFault::Malformed("node-invariant"),
                ),
                "runtime_invariant",
            ),
            (
                PendingPackageForm::Probabilistic(
                    fsl_semantics::check::PackageProbabilisticRefusal::UnknownOperation(
                        "step".to_owned(),
                    ),
                ),
                "runtime_invariant",
            ),
            (PendingPackageForm::Reward(slot()), "runtime_invariant"),
        ];
        for (failure, code) in failures {
            let cause = package_input_refusal(failure, "test", &route_stop);
            assert_eq!(cause.code().as_str(), code, "{cause:?}");
            assert!(!matches!(
                cause,
                RunCause::AnalyzeFault | RunCause::AnalyzeNotYetImplemented { .. }
            ));
        }
        let cause = package_input_refusal(
            PendingPackageForm::Model(AdmissionFailure::Incomplete(Box::new(AdmissionRecord {
                catalog: CatalogCode::new("incomplete_population", "incomplete-scope"),
                ..record()
            }))),
            "test",
            &route_stop,
        );
        assert_eq!(cause.code().as_str(), "incomplete_population");
    }

    /// FR-940-AC-39: ambiguous timed preconditions and postconditions remain
    /// named unsupported causes instead of being reported as missing code.
    #[trace("FR-940-AC-39")]
    #[test]
    fn timed_clause_ambiguities_keep_distinct_typed_causes() {
        let fixture = fsl_replay_base::test_support::FixtureContext::new();
        let route_ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let route_stop = |stop| super::super::ctx_stop(&route_ctx, stop);
        let node = || fsl_package::CheckedNodeId {
            package: "test/timed".into(),
            path: Vec::new(),
            ordinal: 0,
        };
        let precondition = package_input_refusal(
            PendingPackageForm::MultipleTimedPreconditions {
                node: node(),
                count: 2,
            },
            "test/timed",
            &route_stop,
        );
        assert!(matches!(
            precondition,
            RunCause::AnalyzeAmbiguousTimedPrecondition { count: 2, .. }
        ));
        assert_eq!(
            precondition.code(),
            fsl_foundation::Code::UnsupportedConstruct
        );
        let precondition_text = precondition.to_string();
        assert!(
            precondition_text.starts_with("unsupported_construct/ambiguous-timed-precondition:")
        );
        assert!(
            !precondition_text.contains('{') && !precondition_text.contains('}'),
            "{precondition_text}"
        );
        assert!(
            !precondition_text.contains("CheckedNodeId"),
            "{precondition_text}"
        );

        let postcondition = package_input_refusal(
            PendingPackageForm::MultipleTimedPostconditions {
                node: node(),
                count: 2,
            },
            "test/timed",
            &route_stop,
        );
        assert!(matches!(
            postcondition,
            RunCause::AnalyzeAmbiguousTimedPostcondition { count: 2, .. }
        ));
        assert_eq!(
            postcondition.code(),
            fsl_foundation::Code::UnsupportedConstruct
        );
        let postcondition_text = postcondition.to_string();
        assert!(
            postcondition_text.starts_with("unsupported_construct/ambiguous-timed-postcondition:")
        );
        assert!(
            !postcondition_text.contains('{') && !postcondition_text.contains('}'),
            "{postcondition_text}"
        );
        assert!(
            !postcondition_text.contains("CheckedNodeId"),
            "{postcondition_text}"
        );
    }

    /// A real builder domain limit retains its configured bound and limit class.
    #[trace("FR-850-AC-3", "FR-940-AC-6")]
    #[test]
    fn a_known_package_clause_retains_its_build_refusal() {
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let form = || fsl_semantics::check::PackageClauseForm {
            name: "C".to_owned(),
            span: Span { start: 0, end: 0 },
            profile: filament_checked::model::temporal::TemporalProfile::InfiniteTrace,
            package_name: "test".to_owned(),
            over: ("x".to_owned(), filament_exact::ValueType::Boolean),
            clock: "events".to_owned(),
            activation: filament_checked::model::temporal::Activation::Origin,
            trigger: None,
            captures: Vec::new(),
            populations: Vec::new(),
            fairness: Vec::new(),
            protocol_fairness: Vec::new(),
            fairness_order: Vec::new(),
            formula: vec![fsl_semantics::check::PackageFormulaNode::Constant(true)],
            temporal_intervals: Vec::new(),
        };
        let types = filament_semantic_value::declaration::TypeEnvironment::default();
        assert!(fsl_semantics::check::package_clause(form(), &types, 1, &bounds, &storage).is_ok());
        let refusal = fsl_semantics::check::package_clause(form(), &types, 0, &bounds, &storage)
            .expect_err("a real domain traversal exceeds its configured bound");
        let PackageClauseRefusal::Domains(fsl_semantics::family::ClassifyFailure::Limit(limit)) =
            &refusal
        else {
            panic!("the domain limit remains typed: {refusal:?}");
        };
        assert_eq!(limit.configured_bound(), 0);
        assert_eq!(limit.actual(), 1);
        let node = fsl_package_base::wire_id::structural_id(
            &filament_exact::NodeKey::construct(
                "test".to_owned(),
                vec![filament_exact::PathSegment::Text("C".to_owned())],
                0,
                bounds,
                storage,
            )
            .expect("a bounded node"),
        );
        for (refusal, bound) in [
            (
                PackageClauseRefusal::Horizon(LimitExceeded::new(Setting::S3Steps, 7, 8)),
                7,
            ),
            (refusal, 0),
        ] {
            let fsl_analyze::analyze::ClauseItemRefusal::Build(refusal) =
                fsl_analyze::analyze::ClauseItemRefusal::from(
                    fsl_eval::simulation::model::PendingClauseForm::Build(refusal),
                )
            else {
                panic!("a selected clause keeps its builder refusal rather than becoming unknown");
            };
            let cause = package_clause_refusal(node.clone(), refusal, &exec);
            assert_eq!(cause.code().as_str(), "stage_limit_exceeded");
            assert_eq!(cause.category().exit_code(), 22);
            let RunCause::AnalyzePackage { message, cause, .. } = cause else {
                panic!("typed limit");
            };
            assert!(
                message.contains(&format!("configured_bound: {bound}")),
                "{message}"
            );
            assert!(matches!(
                cause.as_deref(),
                Some("work-budget-exceeded" | "node-count-exceeded")
            ));
        }
    }

    /// A bounded value stop keeps its resource cause, while cancellation
    /// preserves its cancellation cause.
    #[trace("FR-1044-AC-10")]
    #[test]
    fn a_denied_composition_value_and_cancel_stop_keep_their_causes() {
        use filament_exact::{LimitKind, Needed, Stop};
        use fsl_replay::planner::PackageCompositionRefusal;
        let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
        let node = fsl_package_base::wire_id::structural_id(
            &filament_exact::NodeKey::construct(
                "test".to_owned(),
                vec![filament_exact::PathSegment::Text("Sys".to_owned())],
                0,
                bounds,
                storage,
            )
            .expect("a bounded node"),
        );
        let refusal = PackageCompositionRefusal::Stopped {
            stop: Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 0,
                needed: Needed::Exact(1),
            },
            locus: None,
        };
        let cause = package_composition_cause(&node, refusal);
        assert!(matches!(
            cause,
            RunCause::NativeStop(Stop::ValueLimit {
                limit: LimitKind::IntegerBits,
                bound: 0,
                needed: Needed::Exact(1),
            })
        ));
        // A cancellation of the projection is the run's cancellation.
        let cancelled = PackageCompositionRefusal::Stopped {
            stop: Stop::Cancelled {
                cause: filament_exact::CancelCause::Deadline,
            },
            locus: None,
        };
        let cause = package_composition_cause(&node, cancelled);
        assert_eq!(cause.code().as_str(), "cancelled");
        let RunCause::SpineRun(refusal) = cause else {
            panic!("a cancelled projection keeps its typed run stop");
        };
        assert!(matches!(
            *refusal,
            fsl_replay::spine::RunRefusal::Cancelled(filament_exact::CancelCause::Deadline)
        ));
        assert!(matches!(
            package_composition_cause(&node, PackageCompositionRefusal::Member),
            RunCause::AnalyzeFault
        ));
    }
}

/// The request document `bytes` hold: its shape, members and items, before any
/// file it names is opened. The items are open from here on (FR-620).
/// One typed analyze request and its exact borrowed inner document. A closure
/// wrapper must be consumed by its dedicated route; [`decode`] refuses to
/// erase the wrapper metadata into ordinary analyze execution.
struct DecodedAnalyzeRequest<'a> {
    request: wire::AnalyzeRequest,
    raw: &'a serde_json::value::RawValue,
    closure: Option<wire::AnalyzeClosure>,
}

#[implements("FR-620-AC-23", "FR-620-AC-24")]
fn decode_parts<'a>(
    bytes: &'a [u8],
    family: super::request_shape::Family,
) -> Result<DecodedAnalyzeRequest<'a>> {
    let malformed = |cause| match cause {
        RunCause::Json(error) => invalid("request", error.to_string()),
        cause => cause,
    };
    super::request_shape::admit(family, bytes)?;
    let document: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_slice(bytes).map_err(malformed)?;
    let selected_format = document
        .get("format")
        .and_then(|format| serde_json::from_str::<String>(format.get()).ok());
    let closure_format = fsl_foundation::wire_format::WireFormat::AnalyzeClosureRequest.as_str();
    let (raw, closure) = if selected_format.as_deref() == Some(closure_format) {
        let envelope: Object<wire::AnalyzeClosureEnvelope<'_>> =
            serde_json::from_slice(bytes).map_err(|error| invalid("closure", error.to_string()))?;
        (envelope.0.request, Some(envelope.0.closure))
    } else {
        let envelope: Object<wire::Envelope<'_>> =
            serde_json::from_slice(bytes).map_err(malformed)?;
        let expected = match family {
            super::request_shape::Family::Prove => {
                fsl_foundation::wire_format::WireFormat::ProveRequest
            }
            _ => fsl_foundation::wire_format::WireFormat::AnalyzeRequest,
        };
        if envelope.0.format != expected.as_str() {
            return Err(super::request_shape::not_read(expected, &envelope.0.format));
        }
        (envelope.0.request, None)
    };
    validate_protocol_options(raw).map_err(malformed)?;
    let request: Object<wire::AnalyzeRequest> =
        serde_json::from_str(raw.get()).map_err(malformed)?;
    let mut request = request.0;
    wire::RequestKind::validate(&request)?;
    validate_items(request.items.as_deref())?;
    Ok(DecodedAnalyzeRequest {
        request,
        raw,
        closure,
    })
}

fn decode(bytes: &[u8], family: super::request_shape::Family) -> Result<wire::AnalyzeRequest> {
    let decoded = decode_parts(bytes, family)?;
    if decoded.closure.is_some() {
        return Err(invalid(
            "closure",
            "native-analyze-closure/1 requires its dedicated command route",
        ));
    }
    let _inner_request = decoded.raw;
    Ok(decoded.request)
}

#[cfg(test)]
mod closure_request_decode_tests {
    use super::{decode, decode_parts, require_closure_request, ProviderOptions, RunCause};

    #[test]
    #[ix_trace_rs::trace("FR-620-AC-23", "FR-620-AC-24")]
    fn supplied_closure_cannot_enter_the_ordinary_analyze_decoder() {
        let request = br#"{"format":"native-analyze-closure/1","request":{"program":{"source":{"file":"p.native","authority":"a","identity":"i","document":"d","formal_revision":1}}},"closure":{"mode":"check","artifact":{"file":"proof.json"},"checker":"ordinary"}}"#;
        let Err(RunCause::AnalyzeRequest { member, reason }) =
            decode(request, super::super::request_shape::Family::Analyze)
        else {
            panic!("supplied closure must use the dedicated command route")
        };
        assert_eq!(member, "closure");
        assert!(reason.contains("dedicated command route"));
    }

    #[test]
    #[ix_trace_rs::trace("FR-620-AC-24")]
    fn closure_preflight_requires_an_available_checker_and_the_linked_inventory() {
        for (engine_set, checker, eligible) in [
            ("linked", "ordinary", true),
            ("linked", "compact", false),
            ("empty", "ordinary", false),
        ] {
            let bytes = serde_json::to_vec(&serde_json::json!({
                "format": "native-analyze-closure/1",
                "request": {
                    "engine_set": engine_set,
                    "program": {"source": {
                        "file": "p.native", "authority": "a", "identity": "i",
                        "document": "d", "formal_revision": 1,
                    }},
                    "items": [{"claim": "I", "backend": "en-1"}],
                },
                "closure": {"mode": "check", "artifact": {"file": "proof.json"}, "checker": checker},
            }))
            .unwrap();
            let decoded =
                decode_parts(&bytes, super::super::request_shape::Family::Analyze).unwrap();
            let result = require_closure_request(
                &decoded.request,
                &decoded.closure.unwrap(),
                &[],
                &ProviderOptions::default(),
            );
            if eligible {
                result.unwrap();
            } else {
                assert!(matches!(
                    result,
                    Err(RunCause::AnalyzeNotYetImplemented { .. })
                ));
            }
        }
    }
}

pub(super) fn prove_explicit_member_count(bytes: &[u8]) -> Result<usize> {
    Ok(decode(bytes, super::request_shape::Family::Prove)?
        .items
        .map_or(0, |items| items.len()))
}

/// What settles the items an interruption left open (FR-620): the items the
/// request names, and the registry and limits their document states. A
/// request that omits `items` has none until its default items are derived.
struct OpenRequest {
    items: Vec<fsl_analyze::analyze::document::OpenItem>,
    engines: Engines,
    limits: AnalyzeLimits,
    operation: fsl_replay::Operation,
}

impl OpenRequest {
    fn new(
        items: Option<&[ItemSelection]>,
        engines: &Engines,
        limits: &AnalyzeLimits,
        operation: fsl_replay::Operation,
    ) -> Self {
        Self {
            items: fsl_analyze::analyze::document::OpenItem::of_selections(
                items.unwrap_or_default(),
            ),
            engines: engines.clone(),
            limits: *limits,
            operation,
        }
    }

    /// The open items of the request `bytes` hold; `None` when they decode to
    /// no request, which leaves no item.
    fn of_bytes(
        bytes: &[u8],
        family: super::request_shape::Family,
        providers: Vec<Engine>,
        options: &ProviderOptions,
        caller: &CommandLimits,
        operation: fsl_replay::Operation,
    ) -> Option<Self> {
        let decoded = decode_parts(bytes, family).ok()?;
        if let Some(closure) = decoded.closure {
            require_closure_request(&decoded.request, &closure, &providers, options).ok()?;
        }
        let mut request = decoded.request;
        let engine_set = read_engine_set(request.engine_set.take()).ok()?;
        let engines =
            engines_with(providers, &request_provider_options(engine_set, options)).ok()?;
        let limits = request_limits(&request, caller);
        Some(Self::new(
            request.items.as_deref(),
            &engines,
            &limits,
            operation,
        ))
    }

    /// `cause` settled as one `incomplete` record per open item when it is the
    /// interruption `cancel` carries, and `cause` itself otherwise.
    /// A record `ledger` already holds for an item is kept.
    #[implements("FR-276-AC-1", "FR-276-AC-4", "FR-276-AC-7", "FR-620-AC-21")]
    fn settle(
        &self,
        cancel: &Cancel,
        cause: RunCause,
        ledger: &SettledLedger,
    ) -> Result<SettledRun> {
        let resolved = ledger.holds_open_items();
        let open = !self.items.is_empty() || resolved;
        match cancel.cause() {
            Some(source) if open && is_interruption(&cause) => {
                use fsl_foundation::stop_record::StopRecord;

                let stop = match cause {
                    RunCause::SpineRun(refusal) => match *refusal {
                        fsl_replay::spine::RunRefusal::Stopped(record)
                            if record.location.is_none() && record.call_stack.is_empty() =>
                        {
                            *record
                        }
                        refusal => return Err(RunCause::SpineRun(Box::new(refusal))),
                    },
                    _ => StopRecord::interruption(source),
                };
                let items = if resolved {
                    Vec::new()
                } else {
                    self.items.clone()
                };
                fsl_analyze::analyze::document::settle_open_items_after_interruption(
                    items,
                    stop,
                    &self.engines,
                    &self.limits,
                    self.operation,
                    ledger,
                )
                .map_err(document_cause)
            }
            _ => Err(cause),
        }
    }
}

/// Whether `cause` is a cancellation or a deadline, as the refusal of that
/// code or as the portable stop record a settled run carries.
fn is_interruption(cause: &RunCause) -> bool {
    if matches!(
        cause,
        RunCause::NativeStop(filament_exact::Stop::Cancelled { .. })
    ) || cause.code() == fsl_foundation::Code::Cancelled
    {
        return true;
    }
    let RunCause::SpineRun(refusal) = cause else {
        return false;
    };
    matches!(refusal.as_ref(), fsl_replay::spine::RunRefusal::Stopped(record)
        if fsl_foundation::stop_record::interruption(record).is_some())
}

/// The handle a request file is read under. Items are open once the request
/// decodes, so an interruption the caller already holds does not stop the
/// read, whose size the request limit bounds; a later one does.
fn request_cancel(cancel: &Cancel) -> Cancel {
    if cancel.cause().is_some() {
        Cancel::new()
    } else {
        cancel.clone()
    }
}

/// Read the request file of an `analyze` or `prove` and run `action` over it,
/// under [`request_cancel`]. A file that was never read holds no open item, so
/// an interruption already held is then the outcome (FR-620).
#[implements("FR-276-AC-7", "FR-620-AC-21")]
fn with_open_request<T>(
    operation: fsl_replay::Operation,
    path: &Path,
    request_bytes: usize,
    cancel: &Cancel,
    action: impl FnOnce(&Path, &[u8]) -> Result<T>,
) -> std::result::Result<T, Box<RunError>> {
    let mut read = false;
    let result = super::with_request_limits(
        operation,
        path,
        request_bytes,
        &request_cancel(cancel),
        |directory, bytes| {
            read = true;
            action(directory, bytes)
        },
    );
    if !read && cancel.cause().is_some() {
        super::read_request(operation, path, request_bytes, cancel)?;
    }
    result
}

/// The request's inputs and the intake that read them, which still charges
/// the libraries and domain packages compilation reads.
#[implements("FR-636-AC-10")]
#[implements("FR-636-AC-11")]
#[implements("FR-964-AC-5", "FR-964-AC-6")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
fn read<'d>(
    directory: &'d Path,
    bytes: &[u8],
    limits: RunLimits,
    caller: &CommandLimits,
    family: super::request_shape::Family,
    exec: &Exec<'_>,
) -> Result<Readout<'d>> {
    read_with_capture(directory, bytes, limits, caller, family, exec, None)
}

fn read_with_capture<'d>(
    directory: &'d Path,
    bytes: &[u8],
    limits: RunLimits,
    caller: &CommandLimits,
    family: super::request_shape::Family,
    exec: &Exec<'_>,
    capture: Option<CaptureBudget>,
) -> Result<Readout<'d>> {
    let request = decode(bytes, family)?;
    admit_decoded_request(
        directory, bytes, request, limits, caller, family, exec, capture,
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "Both wire formats use the original analyze intake once their envelope has been checked."
)]
fn admit_decoded_request<'d>(
    directory: &'d Path,
    bytes: &[u8],
    mut request: wire::AnalyzeRequest,
    limits: RunLimits,
    caller: &CommandLimits,
    family: super::request_shape::Family,
    exec: &Exec<'_>,
    capture: Option<CaptureBudget>,
) -> Result<Readout<'d>> {
    let dependent_bytes = limits.dependent_bytes;
    if family != super::request_shape::Family::Analyze && request.engine_set.is_some() {
        return Err(invalid(
            "engine_set",
            "engine_set is an analyze-only request member",
        ));
    }
    let engine_set = read_engine_set(request.engine_set.take())?;
    let certification = read_certification_override(request.require_certified.take())?;
    if capture.is_some() {
        require_protocol_capture(&request, engine_set)?;
    }
    if let Some(package) = &request.package {
        let (admitted, mut intake) =
            admit_package(directory, dependent_bytes, &request, package, caller, exec)?;
        let memory = read_memory(&request.memory)?;
        let members = Box::new(read_run_members(&request, &mut intake, caller)?);
        return Ok(Readout::Package(Box::new(PackageSelection {
            bounds: intake.bounds().clone(),
            storage: intake.storage().clone(),
            engine_set,
            admitted,
            members,
            memory,
            items: request.items,
            deadline_ms: request.deadline_ms,
            certification_override: certification,
            boundary: request.boundary,
            diagnostics: request.diagnostics,
            request: bytes.to_vec(),
        })));
    }
    let integer_division = request_integer_division(request.integer_division.take())?;
    let Some(program) = &request.program else {
        return Err(invalid("program", "a program or package is required"));
    };
    let memory = read_memory(&request.memory)?;
    let mut intake = intake_with_limit(
        directory,
        FileCounts {
            programs: request.libraries.len().saturating_add(1),
            models: request.models.len(),
            observations: request.documents.len(),
            extensions: request.extensions.len(),
        },
        dependent_bytes,
        Some(DependentLimit::CallerConfigured),
        Some(exec),
    )?;
    intake.capture = capture;
    let source = intake.source(&program.source, "program.source")?;
    require_native_header(source.source())?;
    let RunMembers {
        documents,
        population_paths,
        mut subject,
        limits,
        invocation,
        source_observation,
    } = read_run_members(&request, &mut intake, caller)?;
    subject.memory.clone_from(&memory);
    let compile = wire::CompileRequest {
        deadline_ms: None,
        models: Some(request.models),
        program: wire::CompileProgram {
            sources: Vec::new(),
            extraction: false,
        },
        refinement_internals: request.refinement_internals,
        libraries: Some(request.libraries),
        extensions: request.extensions,
        clocks: (!request.clocks.is_empty()).then_some(request.clocks),
        output: None,
        handoff: None,
        integer_division: None,
        call_site: None,
        check_mode: filament_semantic_value::checking::CheckMode::Linked,
    };
    Ok(Readout::Source(
        Box::new(AnalyzeInput {
            engine_set,
            source,
            compile,
            documents,
            population_paths,
            subject,
            memory,
            items: request.items,
            limits,
            deadline_ms: request.deadline_ms,
            certification_override: certification,
            integer_division,
            invocation,
            source_observation,
            boundary: request.boundary,
            diagnostics: request.diagnostics,
            request: bytes.to_vec(),
        }),
        intake,
    ))
}

fn require_protocol_capture(
    request: &wire::AnalyzeRequest,
    engine_set: Option<EngineSet>,
) -> Result<()> {
    if request.package.is_some() || request.program.is_none() {
        return Err(invalid(
            "program",
            "prepared finite replay requires a program source",
        ));
    }
    if engine_set.is_some_and(|set| set != EngineSet::Linked) {
        return Err(invalid(
            "engine_set",
            "prepared finite replay requires the linked registry",
        ));
    }
    if !matches!(request.items.as_deref(), Some([item]) if item.kind.as_deref() == Some("finite-replay") && item.trace.is_some())
    {
        return Err(invalid(
            "items",
            "prepared finite replay requires one item with a supplied trace",
        ));
    }
    Ok(())
}

/// Admit the shared source/package members of `native-generate/1` through the
/// existing Analyze request reader and its bounded `Intake`. The generation
/// item list is removed before this call because its FR-290 shape is owned by
/// the generate lifecycle, not by Analyze's item reader.
#[implements("FR-280-AC-12", "FSpec-FR-834-AC-9")]
#[implements("FR-620-AC-22")]
pub(super) fn admit_generate_inputs(
    directory: &Path,
    document: &serde_json::Value,
    limits: RunLimits,
    caller: &CommandLimits,
    exec: &Exec<'_>,
) -> Result<super::generate::GenerateAdmittedInputs> {
    let cancel = exec.bounds().cancel();
    let mut analyze_document = fsl_foundation::unique_json::Deep::copy(document);
    let Some(envelope) = analyze_document.as_object_mut() else {
        return Err(invalid("request", "request document must be an object"));
    };
    envelope.insert(
        "format".to_owned(),
        serde_json::Value::String(
            fsl_foundation::wire_format::WireFormat::AnalyzeRequest
                .as_str()
                .to_owned(),
        ),
    );
    let Some(request) = envelope
        .get_mut("request")
        .and_then(serde_json::Value::as_object_mut)
    else {
        return Err(invalid("request", "request must be an object"));
    };
    request.remove("items");
    let bytes = fsl_foundation::unique_json::Deep::text_of(&analyze_document)?;
    let readout = read(
        directory,
        &bytes,
        limits,
        caller,
        super::request_shape::Family::Analyze,
        exec,
    )?;
    match readout {
        Readout::Source(input, mut intake) => {
            let model_selections = input.compile.models.unwrap_or_default();
            let mut model_sources = Vec::new();
            for (index, model) in model_selections.iter().enumerate() {
                model_sources
                    .push(intake.source(&model.source, &format!("models[{index}].source"))?);
            }
            let package_input = super::package_input_from_selected_models(
                &intake,
                &model_selections,
                &model_sources,
            );
            let package_input = package_input.map_err(|cause| match cause {
                RunCause::ClauseRequest { member, reason } if member == "models" => {
                    RunCause::AnalyzeRequest { member, reason }
                }
                cause => cause,
            })?;
            let models = model_selections
                .into_iter()
                .zip(model_sources)
                .map(|(model, source)| super::generate::GenerateModelSource {
                    format: model.format,
                    source,
                })
                .collect();
            let mut libraries = Vec::new();
            for (index, library) in input
                .compile
                .libraries
                .unwrap_or_default()
                .into_iter()
                .enumerate()
            {
                let source =
                    intake.source(&library.source, &format!("libraries[{index}].source"))?;
                let integer_division = super::read_integer_division(
                    library.integer_division.as_ref(),
                    &format!("libraries[{index}].integer_division"),
                )?;
                libraries.push(super::generate::GenerateLibrarySource {
                    identity: library.identity,
                    source,
                    refinement_internals: library.refinement_internals,
                    integer_division,
                });
            }
            let extension_catalog =
                super::extension_catalog(&input.compile.extensions, &mut intake)?;
            let dependency_input =
                fsl_replay::spine::DependencyInput::new(libraries.iter().map(|library| {
                    fsl_replay::spine::SuppliedLibrary {
                        identity: library.identity.clone(),
                        source: library.source.source().identity().clone(),
                        path: library.source.source().path().to_owned(),
                        bytes: library.source.source().text().as_bytes().to_vec(),
                    }
                }))
                .and_then(|dependencies| {
                    dependencies.with_refinement_internals(libraries.iter().filter_map(|library| {
                        library
                            .refinement_internals
                            .clone()
                            .map(|value| (library.identity.clone(), value))
                    }))
                })
                .and_then(|dependencies| {
                    dependencies.with_integer_division(libraries.iter().filter_map(|library| {
                        library
                            .integer_division
                            .map(|law| (library.identity.clone(), law))
                    }))
                })
                .map_err(|refusal| invalid("libraries", refusal.to_string()))?;
            let profile_limits = fsl_semantics::library::bundle::ResolvedPackageLimits::default();
            let parsed_program = if fsl_model_intake::is_model_unit_source(
                input.source.source().text().as_bytes(),
            ) {
                None
            } else {
                Some(
                    fsl_replay::spine::parse_selecting_extensions_context(
                        &fsl_replay::spine::ParseRequest {
                            source: input.source.source().identity(),
                            path: input.source.source().path(),
                            bytes: input.source.source().text().as_bytes(),
                        },
                        fsl_replay::spine::ProfileCatalogInput {
                            catalog: &extension_catalog,
                            limits: profile_limits,
                        },
                        caller.spine().source,
                        cancel,
                        intake.parser_context(),
                    )
                    .map(|parsed| parsed.into_value()),
                )
            };
            let boundary = super::generate::GenerateBoundary::parse(input.boundary.as_deref())
                .ok_or_else(|| {
                    invalid(
                        "boundary",
                        "boundary must be `model-state` or `observe-only`",
                    )
                })?;
            Ok(super::generate::GenerateAdmittedInputs::Source(Box::new(
                super::generate::GenerateSourceInputs {
                    bounds: intake.bounds().clone(),
                    storage: intake.storage().clone(),
                    package_name: super::package_name(input.source.source().identity()),
                    spine_limits: caller.spine(),
                    program: input.source,
                    parsed_program,
                    models,
                    libraries,
                    dependency_input,
                    package_input,
                    documents: input.documents,
                    subject: input.subject,
                    memory: input.memory,
                    limits: input.limits,
                    deadline_ms: input.deadline_ms,
                    invocation: input.invocation,
                    source_observation: input.source_observation,
                    certification: input.certification_override,
                    boundary,
                    diagnostics: input.diagnostics,
                    refinement_internals: input.compile.refinement_internals,
                    integer_division: input.integer_division,
                    extension_catalog,
                    profile_limits,
                    clocks: input.compile.clocks,
                    check_mode: input.compile.check_mode,
                },
            )))
        }
        Readout::Package(selection) => {
            let PackageSelection {
                bounds,
                storage,
                engine_set: _,
                admitted,
                members,
                memory,
                deadline_ms,
                certification_override,
                boundary,
                diagnostics,
                ..
            } = *selection;
            let boundary = super::generate::GenerateBoundary::parse(boundary.as_deref())
                .ok_or_else(|| {
                    invalid(
                        "boundary",
                        "boundary must be `model-state` or `observe-only`",
                    )
                })?;
            let members = *members;
            Ok(super::generate::GenerateAdmittedInputs::Package(Box::new(
                super::generate::GeneratePackageInputs {
                    bounds,
                    storage,
                    package_name: admitted.package.name().to_owned(),
                    package: std::sync::Arc::new(admitted.package),
                    package_bytes: admitted.package_bytes,
                    identity_rows: std::sync::Arc::new(admitted.identities),
                    equality_rows: admitted.equality.map(std::sync::Arc::new),
                    dependencies: admitted.dependencies,
                    package_input: admitted.supplied,
                    hybrid_read: None,
                    definition_catalog: admitted.definition_catalog,
                    models: admitted.model_sources,
                    documents: members.documents,
                    subject: members.subject,
                    memory,
                    limits: members.limits,
                    deadline_ms,
                    invocation: members.invocation,
                    source_observation: members.source_observation,
                    certification: certification_override,
                    boundary,
                    diagnostics,
                    identity_bytes: admitted.identity_bytes,
                    equality_bytes: admitted.equality_bytes,
                },
            )))
        }
    }
}

/// Validate the outer realizability carrier before typed item deserialization.
#[implements("FR-636-AC-10")]
#[implements("FR-636-AC-11")]
fn validate_protocol_options(raw_request: &serde_json::value::RawValue) -> Result<()> {
    let request: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
        serde_json::from_str(raw_request.get())?;
    let Some(items) = request.get("items") else {
        return Ok(());
    };
    let items: Option<Vec<&serde_json::value::RawValue>> = serde_json::from_str(items.get())?;
    let Some(items) = items else { return Ok(()) };
    for (position, item) in items.iter().enumerate() {
        let item: std::collections::BTreeMap<String, &serde_json::value::RawValue> =
            serde_json::from_str(item.get())?;
        let kind = item
            .get("kind")
            .and_then(|kind| serde_json::from_str::<String>(kind.get()).ok())
            .and_then(|kind| fsl_semantics::check::capability_from_wire(&kind).ok());
        if kind == Some(filament_checked::model::capability::Capability::Realizability) {
            for member in ["premises", "assumptions"] {
                if item.contains_key(member) {
                    return Err(invalid(
                        &format!("/items/{position}/{member}"),
                        "composition member is not valid on a realizability item",
                    ));
                }
            }
        }
        let Some(options) = item.get("options") else {
            continue;
        };
        let Ok(options) = serde_json::from_str::<
            std::collections::BTreeMap<String, &serde_json::value::RawValue>,
        >(options.get()) else {
            continue;
        };
        for member in ["role_knowledge", "environment"] {
            if options
                .get(member)
                .is_some_and(|value| serde_json::from_str::<String>(value.get()).is_err())
            {
                return Err(invalid(
                    &format!("/items/{position}/options/{member}"),
                    "premise option must be a string",
                ));
            }
        }
    }
    Ok(())
}

/// FR-620 "Reading": `require_certified` selects the certification policy.
#[implements("FR-1052-AC-7")]
pub(super) fn read_certification(member: Option<serde_json::Value>) -> Result<CertificationPolicy> {
    Ok(read_certification_override(member)?.unwrap_or(CertificationPolicy::AdmitAny))
}

/// FR-1052: retain whether the request explicitly selected a certification
/// policy so an assurance profile can supply the absent-member default.
pub(super) fn read_certification_override(
    member: Option<serde_json::Value>,
) -> Result<Option<CertificationPolicy>> {
    match member {
        None => Ok(None),
        Some(serde_json::Value::Bool(false)) => Ok(Some(CertificationPolicy::AdmitAny)),
        Some(serde_json::Value::Bool(true)) => Ok(Some(CertificationPolicy::RequireCertified)),
        Some(_) => Err(invalid(
            "require_certified",
            "require_certified must be a boolean",
        )),
    }
}

/// Read the `native-analyze/1` request at `path`, compile its program,
/// resolve its items, have `negotiate` settle them, run them under `cancel`
/// and its deadline, and return FR-621's document with its FR-285 exit code.
///
/// # Errors
///
/// A whole-request refusal (FR-624): the request stage's, a compile stage's,
/// or the subject binding's and source provision's; the caller writes its
/// `analyze` refusal document.
pub fn analyze(
    path: &Path,
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> std::result::Result<RunResult, Box<RunError>> {
    analyze_with_limits(
        path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        negotiate,
        cancel,
    )
}

/// [`analyze`] under the caller's request and dependent-file byte ceilings.
///
/// # Errors
///
/// As [`analyze`].
pub fn analyze_with_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    cancel: &Cancel,
) -> std::result::Result<RunResult, Box<RunError>> {
    analyze_with_providers_and_limits(
        path,
        limits,
        caller,
        negotiate,
        Vec::new(),
        &ProviderOptions::default(),
        cancel,
    )
}

/// [`analyze`] with the caller's started process providers (FR-635 "One rule
/// for every provider-routing entry"): each an [`Engine::external`] engine
/// over its `Process` descriptor and the handle its items are sent over.
/// Before negotiation, the providers register in the starting registry
/// selected by `options.engine_set` (FR-964). The default [`EngineSet::Linked`]
/// starts with `Engines::fsl()`, so default options and no providers give
/// the same registry as [`analyze`]. [`EngineSet::Empty`] starts with no
/// preloaded engine. Every provider request carries the run's FSpec FR-462
/// limits from `options`.
///
/// # Errors
///
/// As [`analyze`]; and `invalid-request` naming `providers` when a provider
/// repeats a registered `BackendId`, before any item runs.
pub fn analyze_with_providers(
    path: &Path,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
) -> std::result::Result<RunResult, Box<RunError>> {
    analyze_with_providers_and_limits(
        path,
        RunLimits::default(),
        &CommandLimits::analyze(),
        negotiate,
        providers,
        options,
        cancel,
    )
}

/// [`analyze_with_providers`] under the caller's request and dependent-file
/// byte ceilings and `caller`'s settings.
///
/// # Errors
///
/// As [`analyze_with_providers`]; and `invalid-request` naming `limits` when
/// `caller` was built for another operation, before any work.
#[implements("FR-620-AC-18")]
pub fn analyze_with_providers_and_limits(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
) -> std::result::Result<RunResult, Box<RunError>> {
    let registered = providers.clone();
    with_analyze_execution_or(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        cancel,
        None,
        Some(|execution, closure| execution.run_closure(closure)),
        |execution| execution.execute(),
        |bytes, cause, ledger| {
            settle_unadmitted_analyze(bytes, cause, ledger, registered, options, caller, cancel)
                .map(Ok)
        },
    )?
}

fn settle_unadmitted_analyze(
    bytes: &[u8],
    cause: RunCause,
    ledger: &SettledLedger,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    caller: &CommandLimits,
    cancel: &Cancel,
) -> Result<RunResult> {
    let Some(open) = OpenRequest::of_bytes(
        bytes,
        super::request_shape::Family::Analyze,
        providers,
        options,
        caller,
        fsl_replay::Operation::Analyze,
    ) else {
        return Err(cause);
    };
    let settled = open.settle(cancel, cause, ledger)?;
    Ok(analyze_run_result(settled, crate::Sources::default()))
}

fn analyze_run_result(settled: SettledRun, sources: crate::Sources) -> RunResult {
    RunResult {
        exit_code: settled.exit_code,
        value: NativeResult::analyze_document(settled.document),
        outcome: None,
        requirements: None,
        sources,
    }
}

/// An ordinary analyze request opened before process provider setup. Execution
/// uses this same bounded document and deadline.
pub struct OpenedProcessAnalyze<'a> {
    path: &'a Path,
    bytes: Vec<u8>,
    request: wire::AnalyzeRequest,
    limits: RunLimits,
    caller: &'a CommandLimits,
    cancel: &'a Cancel,
    deadline: deadline::RouteDeadline<'a>,
}

/// Open an ordinary analyze request before a host starts process providers.
/// Native closure requests require the linked registry.
///
/// # Errors
/// Returns the original bounded intake or wire refusal, or an unsupported
/// closure request, before the host can start a provider.
#[implements("FR-620-AC-23", "FR-620-AC-24")]
pub fn preflight_process_analyze<'a>(
    path: &'a Path,
    limits: RunLimits,
    caller: &'a CommandLimits,
    cancel: &'a Cancel,
) -> std::result::Result<OpenedProcessAnalyze<'a>, Box<RunError>> {
    let operation = fsl_replay::Operation::Analyze;
    let refusal = |cause| RunError::unlocated(operation, cause);
    caller
        .require(super::limits::LimitedOperation::Analyze)
        .map_err(|mismatch| refusal(invalid("limits", mismatch.to_string())))?;
    let deadline = deadline::RouteDeadline::start(
        cancel,
        Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
    );
    let bytes = super::read_request(
        operation,
        path,
        limits.request_bytes,
        &request_cancel(cancel),
    )
    .map_err(|cause| match super::poll_input_cancel(cancel, path) {
        Ok(()) => cause,
        Err(stop) => refusal(stop),
    })?;
    super::runtime_sources::validate_bytes(&bytes).map_err(refusal)?;
    deadline.shorten(deadline::request_milliseconds(&bytes).map_err(refusal)?);
    let DecodedAnalyzeRequest {
        request, closure, ..
    } = decode_parts(&bytes, super::request_shape::Family::Analyze).map_err(refusal)?;
    if closure.is_some() {
        return Err(refusal(closure_unsupported(
            " outside the linked engine inventory".to_owned(),
        )));
    }
    Ok(OpenedProcessAnalyze {
        path,
        bytes,
        request,
        limits,
        caller,
        cancel,
        deadline,
    })
}

impl OpenedProcessAnalyze<'_> {
    /// Analyze the original opened request using the admitted provider inventory.
    ///
    /// # Errors
    /// Preserves the normal analyze intake and execution refusals.
    pub fn execute(
        self,
        negotiate: &mut dyn Negotiate,
        providers: Vec<Engine>,
        options: &ProviderOptions,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        let Self {
            path,
            bytes,
            request,
            limits,
            caller,
            cancel,
            deadline,
        } = self;
        let directory = path.parent().unwrap_or(Path::new("."));
        let registered = providers.clone();
        deadline.run(|deadline| {
            run_open_analyze(
                OpenAnalyzeInput {
                    directory,
                    bytes: &bytes,
                    limits,
                    caller,
                    cancel,
                    deadline,
                },
                Some(request),
                negotiate,
                providers,
                options,
                None,
                None,
                None,
                |execution| execution.execute(),
                |bytes, cause, ledger| {
                    settle_unadmitted_analyze(
                        bytes, cause, ledger, registered, options, caller, cancel,
                    )
                    .map(Ok)
                },
            )
            .map_err(|cause| RunError::unlocated(fsl_replay::Operation::Analyze, cause))?
        })
    }
}

/// Admit one analyze command and visit its selected operation before execution.
///
/// The callback runs within the original intake and source lifetime. Its result
/// may carry a caller-owned operational error without converting it to an outcome.
///
/// # Errors
/// Returns the same intake, compiler, provider-registration and admission refusals
/// as [`analyze_with_providers_and_limits`], before invoking the callback.
#[implements("FR-620-AC-18")]
#[allow(
    clippy::too_many_arguments,
    reason = "The established analyze command arguments plus one scoped visitor preserve direct ownership and call-site parity."
)]
#[implements("FR-620-AC-20")]
#[implements("FR-287-AC-15")]
pub fn with_analyze_execution<R>(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
) -> std::result::Result<R, Box<RunError>> {
    with_analyze_execution_or(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        cancel,
        None,
        None,
        visit,
        |_, cause, _| Err(cause),
    )
}

/// Visit the original admitted command while observing intake and preparation.
///
/// The observer must leave execution controls unchanged. To time execution,
/// the visitor can use [`AnalyzeExecution::execute_observing_native_and_phases`].
///
/// # Errors
/// Preserves the same errors as [`with_analyze_execution`].
#[allow(clippy::too_many_arguments)]
pub fn with_analyze_execution_observing_phases<R>(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    phases: AnalyzePhaseObserver<'_>,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
) -> std::result::Result<R, Box<RunError>> {
    with_analyze_execution_or(
        path,
        limits,
        caller,
        negotiate,
        providers,
        options,
        cancel,
        Some(phases),
        None,
        visit,
        |_, cause, _| Err(cause),
    )
}

/// [`with_analyze_execution`] with the result of a request that fails before
/// `visit` runs, read from the request's bytes and the cause.
#[allow(
    clippy::too_many_arguments,
    reason = "The one admission path forwards the original limits, provider and cancellation inputs."
)]
fn with_analyze_execution_or<R>(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    phases: Option<AnalyzePhaseObserver<'_>>,
    closure_visit: Option<fn(AnalyzeExecution<'_>, ClosureInput<'_, '_>) -> R>,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
    unadmitted: impl FnOnce(&[u8], RunCause, &SettledLedger) -> Result<R>,
) -> std::result::Result<R, Box<RunError>> {
    caller
        .require(super::limits::LimitedOperation::Analyze)
        .map_err(|mismatch| {
            Box::new(RunError::new(
                fsl_replay::Operation::Analyze,
                invalid("limits", mismatch.to_string()),
                crate::Sources::default(),
            ))
        })?;
    let operation = fsl_replay::Operation::Analyze;
    with_route_deadline(
        cancel,
        Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
        |deadline| {
            let intake = AnalyzePhase::Intake.begin(phases);
            with_open_request(
                operation,
                path,
                limits.request_bytes,
                cancel,
                |directory, bytes| {
                    run_open_analyze(
                        OpenAnalyzeInput {
                            directory,
                            bytes,
                            limits,
                            caller,
                            cancel,
                            deadline,
                        },
                        None,
                        negotiate,
                        providers,
                        options,
                        phases,
                        intake,
                        closure_visit,
                        visit,
                        unadmitted,
                    )
                },
            )
        },
    )
}

struct OpenAnalyzeInput<'a> {
    directory: &'a Path,
    bytes: &'a [u8],
    limits: RunLimits,
    caller: &'a CommandLimits,
    cancel: &'a Cancel,
    deadline: &'a deadline::RouteDeadline<'a>,
}

#[allow(
    clippy::too_many_arguments,
    reason = "Run the bounded document under its admitted caller, provider, and timing owners."
)]
fn run_open_analyze<R>(
    input: OpenAnalyzeInput<'_>,
    request: Option<wire::AnalyzeRequest>,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    phases: Option<AnalyzePhaseObserver<'_>>,
    intake: Option<fsl_analyze::analyze::AnalyzePhaseInterval<'_>>,
    closure_visit: Option<fn(AnalyzeExecution<'_>, ClosureInput<'_, '_>) -> R>,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
    unadmitted: impl FnOnce(&[u8], RunCause, &SettledLedger) -> Result<R>,
) -> Result<R> {
    let OpenAnalyzeInput {
        directory,
        bytes,
        limits,
        caller,
        cancel,
        deadline,
    } = input;
    let ledger = SettledLedger::default();
    let run = || -> Result<R> {
        deadline.shorten(deadline::request_milliseconds(bytes)?);
        let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
        let family = super::request_shape::Family::Analyze;
        let (request, closure) = match request {
            Some(request) => (request, None),
            None => {
                let decoded = decode_parts(bytes, family)?;
                (decoded.request, decoded.closure)
            }
        };
        let closure = match closure {
            Some(closure) => {
                let visit = closure_visit.ok_or_else(|| {
                    invalid(
                        "closure",
                        "the caller needs a dedicated closure continuation",
                    )
                })?;
                require_closure_request(&request, &closure, &providers, options)?;
                Some((closure, visit))
            }
            None => None,
        };
        let readout = admit_decoded_request(
            directory,
            bytes,
            request,
            limits,
            caller,
            family,
            &route_exec(&bounds),
            None,
        )?;
        drop(intake);
        let preparation = AnalyzePhase::Preparation.begin(phases);
        if let Some((closure, visit)) = closure {
            let Readout::Source(input, mut intake) = readout else {
                return Err(RunCause::AnalyzeFault);
            };
            return run_input_with_intake(
                &mut intake,
                *input,
                caller,
                negotiate,
                providers,
                options,
                cancel,
                deadline,
                fsl_replay::Operation::Analyze,
                &ledger,
                |execution, intake| {
                    drop(preparation);
                    visit(
                        execution,
                        ClosureInput {
                            intake,
                            request: closure,
                            ledger: &ledger,
                            poll_deadline: &|checkpoint| deadline.poll_at(checkpoint),
                        },
                    )
                },
            );
        }
        let visit = move |execution: AnalyzeExecution<'_>| {
            drop(preparation);
            visit(execution)
        };
        match readout {
            Readout::Source(input, mut intake) => run_input_with(
                &mut intake,
                *input,
                caller,
                negotiate,
                providers,
                options,
                cancel,
                deadline,
                fsl_replay::Operation::Analyze,
                &ledger,
                visit,
            ),
            Readout::Package(selection) => run_package_with(
                *selection,
                negotiate,
                providers,
                options,
                cancel,
                deadline,
                fsl_replay::Operation::Analyze,
                &ledger,
                visit,
            ),
        }
    };
    run().or_else(|cause| unadmitted(bytes, cause, &ledger))
}

/// The scoped command execution over its original admitted source owners.
pub struct AnalyzeExecution<'a> {
    admitted: AdmittedAnalyze<'a, RunCause>,
    sources: crate::Sources,
    cancel: &'a Cancel,
    open: &'a OpenRequest,
    request_bytes: &'a [u8],
    recovery_request_digest: OnceCell<[u8; 32]>,
    inputs: execution::AnalyzeInputs<'a>,
}

mod closure_artifact;
pub(super) mod deadline;
mod execution;
mod protocol_replay;
pub use protocol_replay::{prepare_protocol_replay, PreparedProtocolReplay};

#[cfg(test)]
pub(crate) fn actual_missing_stream_prove_run() -> SettledRun {
    execution::outcome_read_tests::actual_missing_stream_run()
}
pub(super) mod persisted;
pub use execution::AnalyzeMeaningError;
pub use persisted::{
    AnalyzeCompute, AnalyzeFacts, AnalyzeFinishError, AnalyzeReadContext, AnalyzeReadError,
    AnalyzeReadLimits, AnalyzeValue,
};

impl<'a> AnalyzeExecution<'a> {
    /// The registry and selected effective request items of this operation.
    #[implements("FR-620-AC-19")]
    pub fn selection(&self) -> &AnalyzeSelection<'_> {
        self.admitted.selection()
    }

    fn run_closure(
        self,
        source: ClosureInput<'_, '_>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        let sources = self.sources.clone();
        let (open, cancel, ledger) = (self.open, self.cancel, source.ledger);
        self.run_closure_inner(source)
            .or_else(|cause| {
                open.settle(cancel, cause, ledger)
                    .map(|settled| analyze_run_result(settled, sources.clone()))
            })
            .map_err(|cause| {
                Box::new(RunError::new(
                    fsl_replay::Operation::Analyze,
                    cause,
                    sources,
                ))
            })
    }

    #[implements("FR-620-AC-24", "FR-621-AC-53", "FR-621-AC-54")]
    fn run_closure_inner(self, source: ClosureInput<'_, '_>) -> Result<RunResult> {
        use fsl_analyze::analyze::SuppliedModelClosureLimits;
        use fsl_foundation::Setting;

        let selection = self
            .selection()
            .supplied_model_closure_selection()
            .map_err(|cause| closure_unsupported(format!(": {cause}")))?;
        let ClosureInput {
            intake,
            request,
            poll_deadline,
            ..
        } = source;
        let limits = request.check_limits;
        let setting = |name: Setting| {
            self.inputs
                .limits
                .engines
                .get(name)
                .or(name.default_bound())
                .ok_or(RunCause::AnalyzeFault)
        };
        let input_bytes = setting(Setting::CertificateCheckMaxCertificateBytes)?;
        let workspace_bytes = setting(Setting::CertificateCheckMaxWorkingBytes)?;
        let file_bytes = limits
            .as_ref()
            .and_then(|limits| limits.input_bytes)
            .map_or(input_bytes, |given| input_bytes.min(given.get()));
        let root = self.inputs.limits.route_root(self.cancel);
        let exec = root.exec();
        let meaning = self
            .request_meaning_digest(input_bytes, workspace_bytes, &exec)
            .map_err(|cause| match cause {
                super::RecoveryRefusal::Stopped(stop) => super::ctx_stop(&exec, stop),
                super::RecoveryRefusal::Limit => closure_artifact_limit(
                    Setting::CertificateCheckMaxWorkingBytes,
                    workspace_bytes,
                ),
                other => invalid("closure.meaning", other.to_string()),
            })?;

        let overrides =
            limits
                .as_ref()
                .map_or_else(SuppliedModelClosureLimits::default, |limits| {
                    SuppliedModelClosureLimits {
                        check_states: limits.check_states.map(std::num::NonZeroU64::get),
                        check_transitions: limits.check_transitions.map(std::num::NonZeroU64::get),
                    }
                });
        let rows = selection.effective_limits(overrides).limits.max_states;
        let path = intake.directory.join(&request.artifact.file);
        let storage = filament_exact::StorageBudget::new(
            filament_exact::StorageClass::Builder,
            workspace_bytes,
        );
        if matches!(request.mode, wire::AnalyzeClosureMode::Emit) {
            let accepted = std::cell::Cell::new(None);
            let (_, execute) = self
                .admitted
                .into_emitting_observable_parts()
                .map_err(|(_, cause)| closure_unsupported(format!(": {cause}")))?;
            let settled = execute(None, None, &accepted, overrides)?;
            if let Some(closure) = accepted.into_inner() {
                let certified = settled.records.iter().any(|record| {
                    record.request_index() == selection.request_index
                        && matches!(
                            record.value(),
                            fsl_replay::TerminalValue::Proved {
                                certification: fsl_replay::Certification::Certified,
                                ..
                            }
                        )
                });
                if certified {
                    let encoded = closure_artifact::write(
                        &closure,
                        &meaning,
                        input_bytes,
                        exec.bounds(),
                        &storage,
                    )
                    .map_err(closure_artifact_cause)?;
                    super::output_file::write_new_file_cancellable(
                        &path,
                        encoded.as_bytes(),
                        self.cancel,
                        &|| poll_deadline(deadline::DeadlineCheckpoint::FileStaging),
                        &|| poll_deadline(deadline::DeadlineCheckpoint::RunPublication),
                    )?;
                }
            }
            return Ok(analyze_run_result(settled, self.sources));
        }
        let file_ceiling = usize::try_from(file_bytes).unwrap_or(usize::MAX);
        let read_ceiling = file_ceiling.min(intake.remaining);
        let bytes =
            super::read_file_with_cancel(&path, read_ceiling, self.cancel).map_err(|cause| {
                match cause {
                    RunCause::Limit(IntakeLimitKind::FileBytes)
                        if file_ceiling < intake.remaining =>
                    {
                        closure_artifact_limit(
                            Setting::CertificateCheckMaxCertificateBytes,
                            file_bytes,
                        )
                    }
                    RunCause::Limit(IntakeLimitKind::FileBytes) => intake.dependent_bytes_refusal(),
                    other => other,
                }
            })?;
        intake.admit_dependent_bytes(bytes.len())?;
        let certificate = closure_artifact::read(
            &bytes,
            &meaning,
            file_bytes,
            filament_exact::length_amount(rows),
            exec.bounds(),
            &storage,
        )
        .map_err(closure_artifact_cause)?;
        let (_, execute) = self
            .admitted
            .into_supplied_observable_parts()
            .map_err(|(_, cause)| closure_unsupported(format!(": {cause}")))?;
        let settled = execute(None, None, certificate.certificate(), overrides)?;
        Ok(analyze_run_result(settled, self.sources))
    }

    fn settle_prove_observed(
        self,
        ledger: &SettledLedger,
        deadline: &deadline::RouteDeadline<'_>,
        observer: Option<&mut dyn FnMut(super::ProveAdmission<'_, '_>) -> bool>,
    ) -> Result<(SettledRun, crate::Sources)> {
        if let Some(observer) = observer {
            let members = ledger.prove_members().ok_or(RunCause::AnalyzeFault)?;
            let check_stop = || {
                deadline.poll();
                match self.cancel.cause() {
                    Some(cause) => Err(RunCause::NativeStop(filament_exact::Stop::Cancelled {
                        cause,
                    })),
                    None => Ok(()),
                }
            };
            check_stop()?;
            let accepted = observer(super::ProveAdmission {
                members: &members,
                selection: self.selection(),
                execution: &self,
                ledger,
            });
            let stopped = check_stop();
            if !accepted {
                return stopped.and(Err(RunCause::AnalyzeFault));
            }
            if let Err(cause) = stopped {
                drop(members);
                drop(self.admitted);
                return self
                    .open
                    .settle(self.cancel, cause, ledger)
                    .map(|run| (run, self.sources));
            }
        }
        self.settle_prove()
    }

    /// Execute the existing owner settlement once and finish its command result.
    ///
    /// # Errors
    /// Preserves the original execution cause and admitted sources.
    #[implements("FR-620-AC-18")]
    pub fn execute(self) -> std::result::Result<RunResult, Box<RunError>> {
        self.execute_with_route_observer(None, None)
    }

    /// Execute once and observe entry into native Analyze item adapters.
    ///
    /// An invocation may return a refusal before performing backend computation.
    /// Prepared refusal reports and provider tool execution are not observed.
    /// The callback must leave execution controls unchanged.
    ///
    /// # Errors
    /// Returns the same errors as [`Self::execute`].
    pub fn execute_observing_native(
        self,
        observe: fsl_analyze::analyze::NativeAnalyzeObserver<'_>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        self.execute_with_native_observer(observe, None)
    }

    /// Execute once with native invocation and elapsed boundary observations.
    ///
    /// Evaluation is measured for native adapters. The observer receives
    /// each measured interval separately and must leave execution controls unchanged.
    ///
    /// # Errors
    /// Returns the same errors as [`Self::execute`].
    pub fn execute_observing_native_and_phases(
        self,
        observe: fsl_analyze::analyze::NativeAnalyzeObserver<'_>,
        phases: AnalyzePhaseObserver<'_>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        self.execute_with_native_observer(observe, Some(phases))
    }

    /// Execute once with shared item-runner receipts and phase observations.
    ///
    /// The observer must leave execution controls unchanged. Some refusals
    /// and specialized paths do not enter the shared runner at all.
    ///
    /// # Errors
    /// Returns the same errors as [`Self::execute`].
    pub fn execute_observing_routes_and_phases(
        self,
        observer: super::AnalyzeRouteObserver<'_>,
        phases: AnalyzePhaseObserver<'_>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        self.execute_with_route_observer(Some(observer), Some(phases))
    }

    fn execute_with_native_observer(
        self,
        observe: fsl_analyze::analyze::NativeAnalyzeObserver<'_>,
        phases: Option<AnalyzePhaseObserver<'_>>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        self.execute_with_route_observer(
            Some(&mut |receipt: super::AnalyzeRouteObservation<'_>| {
                if let (super::AnalyzeRouteStage::NativeEntry, Some(backend)) =
                    (receipt.stage, receipt.backend)
                {
                    observe(fsl_analyze::analyze::NativeAnalyzeInvocation {
                        request_index: receipt.request_index,
                        backend,
                    });
                }
            }),
            phases,
        )
    }

    fn execute_with_route_observer(
        self,
        observer: Option<super::AnalyzeRouteObserver<'_>>,
        phases: Option<AnalyzePhaseObserver<'_>>,
    ) -> std::result::Result<RunResult, Box<RunError>> {
        let (reader, compute) = self.into_parts();
        let result = compute.execute_with_observer(observer, phases)?;
        let _settlement = AnalyzePhase::Settlement.begin(phases);
        reader
            .validate_original_recording_result(&result)
            .map_err(|error| reader.recording_result_error(error))?;
        Ok(result)
    }

    #[implements("FSpec-FR-833-AC-2", "FSpec-FR-331-AC-81")]
    fn settle_prove(self) -> Result<(SettledRun, crate::Sources)> {
        let (selection, settled) = self.admitted.execute()?;
        let reader = AnalyzeReadContext::new(
            std::rc::Rc::new(selection),
            self.sources.clone(),
            self.cancel,
            self.inputs,
            std::rc::Rc::new(persisted::AnalyzeSession::new()),
        );
        reader
            .verify_prove_induction(&settled)
            .map_err(RunCause::AnalyzeOutcomeRead)?;
        Ok((settled, self.sources))
    }

    /// The caller's original cancellation handle.
    #[implements("FR-620-AC-21")]
    pub fn cancel(&self) -> &Cancel {
        self.cancel
    }

    /// Separate the original one-shot execution from its retained reader/finish context.
    #[implements("FR-621-AC-34")]
    #[implements("FR-620-AC-19", "FR-621-AC-36")]
    pub fn into_parts(self) -> (AnalyzeReadContext<'a>, AnalyzeCompute<'a>) {
        let (selection, execute) = self.admitted.into_observable_parts();
        let session = std::rc::Rc::new(persisted::AnalyzeSession::new());
        let registry = selection.registry();
        let value = self.inputs.limits.value;
        let selection = std::rc::Rc::new(selection);
        (
            AnalyzeReadContext::new(
                selection.clone(),
                self.sources.clone(),
                self.cancel,
                self.inputs,
                session.clone(),
            ),
            AnalyzeCompute::new(
                execute,
                self.sources,
                self.cancel,
                value,
                session,
                registry,
                selection,
            ),
        )
    }

    /// Canonical effective request meaning, including actual admitted content.
    /// Physical intake paths and tool inventory are absent; logical source labels remain.
    /// Resource ceilings use exact decimal text in the projection.
    /// Request-backed items and a complete original emission are required.
    /// Ordinary execution remains available when the projection returns `Unavailable`.
    ///
    /// # Errors
    /// Returns the original projection/encoding refusal or the caller's byte bound.
    #[implements("FR-620-AC-19")]
    pub fn canonical_request(
        &self,
        max_bytes: u64,
    ) -> std::result::Result<Vec<u8>, AnalyzeMeaningError> {
        self.inputs
            .canonical_request(self.admitted.selection(), &self.sources, max_bytes)
    }

    pub(super) fn project_prove_recovery(
        &self,
        ledger: &SettledLedger,
        binding: super::RecoveryBinding,
        limits: super::RecoveryLimits,
        exec: &fsl_analyze::analyze::document::EvalContext<'_>,
    ) -> std::result::Result<super::EncodedRecovery, super::RecoveryRefusal> {
        if self.prove_recovery_binding(binding.run) != binding {
            return Err(super::RecoveryRefusal::Association);
        }
        let own_package_bytes = match &self.inputs.package {
            execution::Package::Source(_) => self
                .selection()
                .source_emission()
                .ok_or(super::RecoveryRefusal::UnavailableProjection(
                    "the admitted source emission",
                ))?
                .package()
                .bytes(),
            execution::Package::Admitted(_, bytes, _, _) => *bytes,
        };
        let canonical =
            self.request_meaning_digest(limits.meaning_bytes, limits.workspace_bytes, exec)?;
        ledger.project_prove_recovery(
            binding,
            canonical,
            self.inputs.selections.len(),
            self.selection(),
            own_package_bytes,
            &self.open.engines,
            &self.open.limits,
            limits,
            exec,
        )
    }

    fn request_meaning_digest(
        &self,
        meaning_bytes: u64,
        workspace_bytes: u64,
        exec: &fsl_analyze::analyze::document::EvalContext<'_>,
    ) -> std::result::Result<[u8; 32], super::RecoveryRefusal> {
        struct MeaningStorage {
            lease: filament_exact::StorageLease,
            ceiling: u64,
            refused: Option<super::RecoveryRefusal>,
        }
        impl filament_canonical::Reservation for MeaningStorage {
            fn reserve(
                &mut self,
                growth: usize,
            ) -> std::result::Result<(), filament_canonical::ReservationDenied> {
                let result = self
                    .lease
                    .bytes()
                    .checked_add(filament_exact::length_amount(growth))
                    .filter(|total| *total <= self.ceiling)
                    .ok_or(super::RecoveryRefusal::Limit)
                    .and_then(|total| {
                        self.lease
                            .resize(total)
                            .map_err(super::RecoveryRefusal::Stopped)
                    });
                result.map_err(|cause| {
                    self.refused = Some(cause);
                    filament_canonical::ReservationDenied
                })
            }
        }

        let count = self
            .selection()
            .requests()
            .len()
            .saturating_add(self.sources.as_slice().len())
            .saturating_add(self.inputs.documents.iter().count());
        // The working metadata borrows package/content bytes. The canonical
        // writer separately admits its actual buffer growth before encoding.
        let workspace = filament_exact::length_amount(self.request_bytes.len())
            .checked_mul(64)
            .and_then(|bytes| {
                bytes.checked_add(filament_exact::length_amount(count).saturating_mul(512))
            })
            .and_then(|bytes| bytes.checked_add(16 * 1024))
            .filter(|bytes| *bytes <= workspace_bytes)
            .ok_or(super::RecoveryRefusal::Limit)?;
        let mut storage = MeaningStorage {
            lease: exec
                .builder()
                .reserve(workspace)
                .map_err(super::RecoveryRefusal::Stopped)?,
            ceiling: workspace_bytes,
            refused: None,
        };
        self.inputs
            .recovery_meaning_digest(self.selection(), &self.sources, meaning_bytes, &mut storage)
            .map_err(|error| {
                storage.refused.unwrap_or_else(|| match error {
                    AnalyzeMeaningError::Canonical(error) => {
                        super::RecoveryRefusal::CanonicalMeaning(error)
                    }
                    _ => super::RecoveryRefusal::UnavailableProjection(
                        "the complete effective request",
                    ),
                })
            })
    }

    pub(super) fn prove_recovery_binding(&self, run: [u8; 32]) -> super::RecoveryBinding {
        use sha2::{Digest, Sha256};

        super::RecoveryBinding {
            run,
            request_sha256: *self
                .recovery_request_digest
                .get_or_init(|| Sha256::digest(self.request_bytes).into()),
        }
    }

    pub(super) fn opened_request_bytes(&self) -> &[u8] {
        self.request_bytes
    }

    /// The existing nominal package identity as canonical structural JSON text.
    /// This is the existing name/lock identity, never a content digest.
    ///
    /// # Errors
    /// Returns a missing native emission or canonical projection refusal.
    #[implements("FR-620-AC-19")]
    pub fn package_identity(
        &self,
        max_bytes: u64,
    ) -> std::result::Result<String, AnalyzeMeaningError> {
        self.inputs
            .package_identity(self.admitted.selection(), max_bytes)
    }
}

#[allow(
    clippy::too_many_arguments,
    reason = "The Prove entry forwards the command limits and original provider and cancellation inputs."
)]
#[implements("FSpec-FR-833-AC-2")]
#[implements("FR-287-AC-15")]
pub(super) fn run_prove(
    path: &Path,
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    certification_override: Option<fsl_replay::CertificationPolicy>,
    observer: Option<&mut dyn FnMut(super::ProveAdmission<'_, '_>) -> bool>,
) -> std::result::Result<(SettledRun, crate::Sources), Box<RunError>> {
    require_prove_limits(caller)?;
    let operation = fsl_replay::Operation::Prove;
    with_route_deadline(
        cancel,
        Duration::from_millis(limits.deadline_ms(caller.deadline_ms())),
        |deadline| {
            with_open_request(
                operation,
                path,
                limits.request_bytes,
                cancel,
                |directory, bytes| {
                    run_prove_bytes(
                        directory,
                        bytes,
                        limits,
                        caller,
                        negotiate,
                        providers,
                        options,
                        certification_override,
                        observer,
                        deadline,
                        deadline::request_milliseconds(bytes)?,
                    )
                },
            )
        },
    )
}

pub(super) fn require_prove_limits(
    caller: &CommandLimits,
) -> std::result::Result<(), Box<RunError>> {
    caller
        .require(super::limits::LimitedOperation::Prove)
        .map_err(|mismatch| {
            Box::new(RunError {
                operation: fsl_replay::Operation::Prove,
                recording_retained: None,
                cause: invalid("limits", mismatch.to_string()),
                sources: crate::Sources::default(),
            })
        })
}

#[allow(
    clippy::too_many_arguments,
    reason = "Both prove entry points share the original intake and routing inputs."
)]
pub(super) fn run_prove_bytes(
    directory: &Path,
    bytes: &[u8],
    limits: RunLimits,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    certification_override: Option<fsl_replay::CertificationPolicy>,
    observer: Option<&mut dyn FnMut(super::ProveAdmission<'_, '_>) -> bool>,
    deadline: &deadline::RouteDeadline<'_>,
    request_milliseconds: Option<u64>,
) -> Result<(SettledRun, crate::Sources)> {
    let operation = fsl_replay::Operation::Prove;
    let registered = providers.clone();
    let cancel = deadline.cancel();
    let observed = observer.is_some();
    let ledger = if observed {
        SettledLedger::observing_prove()
    } else {
        SettledLedger::default()
    };
    let run = || -> Result<(SettledRun, crate::Sources)> {
        deadline.shorten(request_milliseconds);
        let bounds = route_bounds(fsl_replay_base::limits::default_value_limits(), cancel);
        let (input, mut intake) = match read(
            directory,
            bytes,
            limits,
            caller,
            super::request_shape::Family::Prove,
            &route_exec(&bounds),
        )? {
            Readout::Source(mut input, intake) => {
                input.certification_override = apply_certification_override(
                    certification_override,
                    input.certification_override,
                );
                prepare_prove_options(input.items.as_mut(), directory);
                (*input, intake)
            }
            Readout::Package(mut selection) => {
                selection.certification_override = apply_certification_override(
                    certification_override,
                    selection.certification_override,
                );
                prepare_prove_options(selection.items.as_mut(), directory);
                return run_package_with(
                    *selection,
                    negotiate,
                    providers,
                    options,
                    cancel,
                    deadline,
                    operation,
                    &ledger,
                    |execution| execution.settle_prove_observed(&ledger, deadline, observer),
                )?;
            }
        };
        run_input_with(
            &mut intake,
            input,
            caller,
            negotiate,
            providers,
            options,
            cancel,
            deadline,
            operation,
            &ledger,
            |execution| execution.settle_prove_observed(&ledger, deadline, observer),
        )?
    };
    run().or_else(|cause| {
        if observed {
            return Err(cause);
        }
        let family = super::request_shape::Family::Prove;
        match OpenRequest::of_bytes(bytes, family, registered, options, caller, operation) {
            Some(open) => open
                .settle(cancel, cause, &ledger)
                .map(|settled| (settled, crate::Sources::default())),
            None => Err(cause),
        }
    })
}

/// The caller's explicit prove override precedes the request's already
/// validated `require_certified` member; an absent caller value preserves it.
#[implements("FSpec-FR-833-AC-14")]
pub(super) fn apply_certification_override(
    caller: Option<fsl_replay::CertificationPolicy>,
    request: Option<fsl_replay::CertificationPolicy>,
) -> Option<fsl_replay::CertificationPolicy> {
    caller.or(request)
}

/// Resolve authored paths and materialize defaults without deciding whether
/// the selected backend accepts the options. FR-290 routing and the selected
/// manifest own that decision inside the shared item negotiator.
#[implements("FSpec-FR-833-AC-24", "FSpec-FR-833-AC-26")]
#[implements("FSpec-FR-833-AC-27", "FSpec-FR-833-AC-29")]
fn prepare_prove_options(items: Option<&mut Vec<ItemSelection>>, request_dir: &Path) {
    let Some(items) = items else { return };
    for (index, item) in items.iter_mut().enumerate() {
        item.prove_pointer_index = Some(index);
        item.prove_request_dir = Some(request_dir.to_path_buf());
    }
}

/// The run's registry: the engines `options.engine_set` selects with the
/// caller's providers registered beside them, under the run's provider
/// `options`.
#[implements("FR-964-AC-3")]
#[implements("FR-964-AC-4")]
pub(super) fn engines_with(providers: Vec<Engine>, options: &ProviderOptions) -> Result<Engines> {
    let linked = match options.engine_set {
        EngineSet::Linked => crate::linked::linked_engines().map_err(|_| RunCause::AnalyzeFault)?,
        EngineSet::Empty => Engines::default(),
    };
    let mut engines = linked.under(*options);
    for provider in providers {
        engines.with(provider).map_err(|duplicate| {
            invalid(
                "providers",
                format!(
                    "a configured provider repeats the registered backend {}",
                    duplicate.backend.as_str()
                ),
            )
        })?;
    }
    Ok(engines)
}

#[implements("FR-964-AC-6")]
fn read_engine_set(member: Option<serde_json::Value>) -> Result<Option<EngineSet>> {
    member
        .map(|value| {
            if !value.is_string() {
                return Err(invalid(
                    "engine_set",
                    "engine_set must be `linked` or `empty`",
                ));
            }
            serde_json::from_value(value)
                .map_err(|_| invalid("engine_set", "engine_set must be `linked` or `empty`"))
        })
        .transpose()
}

#[implements("FR-964-AC-5")]
fn request_provider_options(
    selection: Option<EngineSet>,
    options: &ProviderOptions,
) -> ProviderOptions {
    ProviderOptions {
        engine_set: selection.unwrap_or(options.engine_set),
        ..*options
    }
}

#[cfg(test)]
mod engine_selection_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-964-AC-5", "FSpec-FR-520-AC-21")]
    fn the_request_selector_preserves_provider_limits_and_absent_caller_selection() {
        for starting in [EngineSet::Empty, EngineSet::Linked] {
            let mut options = ProviderOptions {
                engine_set: starting,
                ..ProviderOptions::default()
            };
            options.provider_limits.deadline_ms = 250;
            assert_eq!(request_provider_options(None, &options), options);
            for selected in [EngineSet::Empty, EngineSet::Linked] {
                let effective = request_provider_options(Some(selected), &options);
                assert_eq!(effective.engine_set, selected);
                assert_eq!(effective.provider_limits, options.provider_limits);
            }
        }
    }

    #[test]
    #[trace("FR-964-AC-6", "FSpec-FR-520-AC-21")]
    fn only_the_two_engine_set_spellings_are_admitted() {
        assert_eq!(read_engine_set(None).unwrap(), None);
        assert_eq!(
            read_engine_set(Some(serde_json::json!("empty"))).unwrap(),
            Some(EngineSet::Empty)
        );
        assert_eq!(
            read_engine_set(Some(serde_json::json!("linked"))).unwrap(),
            Some(EngineSet::Linked)
        );
        for value in [
            serde_json::Value::Null,
            serde_json::json!(true),
            serde_json::json!({}),
            serde_json::json!({"empty":null}),
            serde_json::json!({"linked":null}),
            serde_json::json!("other"),
        ] {
            let Err(RunCause::AnalyzeRequest { member, .. }) = read_engine_set(Some(value)) else {
                panic!("invalid selector must refuse")
            };
            assert_eq!(member, "engine_set");
        }
    }
}

#[implements("FR-621-AC-31")]
#[implements("FR-620-AC-18")]
#[allow(
    clippy::too_many_arguments,
    reason = "The existing source-intake arguments plus a scoped visitor retain the original stack-owned native context."
)]
#[implements("FR-620-AC-19", "FR-620-AC-20")]
#[implements("FR-964-AC-5")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
fn run_input_with<R>(
    intake: &mut super::Intake<'_>,
    input: AnalyzeInput,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    deadline: &deadline::RouteDeadline<'_>,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
) -> Result<R> {
    run_input_with_intake(
        intake,
        input,
        caller,
        negotiate,
        providers,
        options,
        cancel,
        deadline,
        operation,
        ledger,
        |execution, _| visit(execution),
    )
}

#[allow(
    clippy::too_many_arguments,
    reason = "Share one source admission with continuations that need the original intake allowance."
)]
fn run_input_with_intake<R>(
    intake: &mut super::Intake<'_>,
    input: AnalyzeInput,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    providers: Vec<Engine>,
    options: &ProviderOptions,
    cancel: &Cancel,
    deadline: &deadline::RouteDeadline<'_>,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
    visit: impl FnOnce(AnalyzeExecution<'_>, &mut super::Intake<'_>) -> R,
) -> Result<R> {
    // The registry is fixed before the program is read, so a provider that
    // cannot register refuses the request before any stage runs.
    let effective_options = request_provider_options(input.engine_set, options);
    let options = &effective_options;
    let engines = engines_with(providers, options)?;
    let selected = AdmittedSourceInputs::read(&input.compile, intake, None)?;
    let context = SourceCheckContext::from_intake(intake);
    let sources = crate::Sources::from_sources(intake.sources.iter().cloned());
    run_admitted_input_with(
        input,
        selected,
        &context,
        sources,
        caller,
        negotiate,
        &engines,
        options,
        cancel,
        deadline,
        operation,
        ledger,
        |execution| visit(execution, intake),
    )
}

struct ClosureInput<'i, 'd> {
    intake: &'i mut super::Intake<'d>,
    request: wire::AnalyzeClosure,
    ledger: &'i SettledLedger,
    poll_deadline: &'i dyn Fn(deadline::DeadlineCheckpoint),
}

fn closure_unsupported(detail: String) -> RunCause {
    RunCause::AnalyzeNotYetImplemented {
        member: "closure",
        detail,
        locus: None,
        item: None,
    }
}

fn closure_artifact_limit(setting: fsl_foundation::Setting, bound: u64) -> RunCause {
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::StageLimitExceeded,
        cause: Some(setting.kind().catalog_cause().to_owned()),
        pointer: Some("/closure/artifact/file".to_owned()),
        message: format!(
            "closure artifact reached the {} bound of {bound}",
            setting.name()
        ),
    }
}

fn closure_artifact_cause(cause: closure_artifact::ArtifactError) -> RunCause {
    use closure_artifact::ArtifactError;
    use fsl_foundation::Setting;
    use fsl_replay_base::result::CauseCodecError;

    match cause {
        ArtifactError::Stopped(stop) | ArtifactError::Authority(CauseCodecError::Stopped(stop)) => {
            super::stop_cause(stop, |stop| {
                fsl_foundation::stop_record::StopRecord::from_kernel(
                    stop,
                    Setting::CertificateCheckMaxWorkingBytes.name(),
                )
                .map(Box::new)
            })
        }
        ArtifactError::Rows { limit } => {
            closure_artifact_limit(Setting::ModelCheckMaxStates, limit)
        }
        ArtifactError::Bytes { limit, .. } => {
            closure_artifact_limit(Setting::CertificateCheckMaxCertificateBytes, limit)
        }
        ArtifactError::Allocation(requested)
        | ArtifactError::Canonical(filament_canonical::ReadError::Allocation { requested })
        | ArtifactError::Encoding(filament_canonical::Error::Allocation { requested }) => {
            RunCause::NativeConstruction {
                requested,
                location: None,
            }
        }
        other => invalid("closure.artifact.file", other.to_string()),
    }
}

fn require_closure_request(
    request: &wire::AnalyzeRequest,
    closure: &wire::AnalyzeClosure,
    providers: &[Engine],
    options: &ProviderOptions,
) -> Result<()> {
    if matches!(closure.checker, wire::AnalyzeClosureChecker::Compact) {
        return Err(closure_unsupported(
            " for the required compact checker".to_owned(),
        ));
    }
    let selected = read_engine_set(request.engine_set.clone())?;
    let resolved = request_provider_options(selected, options);
    if resolved.engine_set != EngineSet::Linked
        || providers
            .iter()
            .any(|engine| engine.origin() == fsl_route::ProviderOrigin::Process)
    {
        return Err(closure_unsupported(
            " outside the linked engine inventory".to_owned(),
        ));
    }
    if request.package.is_some()
        || request.program.is_none()
        || !matches!(request.items.as_deref(), Some([_]))
    {
        return Err(closure_unsupported(
            " without one explicit source claim".to_owned(),
        ));
    }
    Ok(())
}

#[allow(
    clippy::too_many_arguments,
    reason = "Share the existing scoped analyzer execution and its native authorities."
)]
fn run_admitted_input_with<R>(
    input: AnalyzeInput,
    selected: AdmittedSourceInputs,
    context: &SourceCheckContext,
    admitted_sources: crate::Sources,
    caller: &CommandLimits,
    negotiate: &mut dyn Negotiate,
    engines: &Engines,
    options: &ProviderOptions,
    cancel: &Cancel,
    deadline: &deadline::RouteDeadline<'_>,
    operation: fsl_replay::Operation,
    ledger: &SettledLedger,
    visit: impl FnOnce(AnalyzeExecution<'_>) -> R,
) -> Result<R> {
    let AnalyzeInput {
        engine_set: _,
        source,
        compile,
        documents,
        population_paths,
        subject,
        memory,
        items,
        limits,
        deadline_ms,
        certification_override,
        integer_division,
        invocation,
        source_observation,
        boundary: _,
        diagnostics: _,
        request,
    } = input;
    let routed = RoutedItems {
        bounds: context.bounds.clone(),
        storage: context.storage.clone(),
        request,
        documents,
        population_paths,
        subject,
        memory,
        items,
        limits,
        deadline_ms,
        certification: certification_override,
        invocation,
        source_observation,
    };
    let open = OpenRequest::new(routed.items.as_deref(), engines, &routed.limits, operation);
    let sources = std::slice::from_ref(&source);
    check_admitted_sources(
        &compile,
        None,
        context,
        selected,
        sources,
        false,
        caller.spine(),
        integer_division,
        super::SourceClockSelections::Available,
        |checked, selections, _, packages, libraries, _, _, _, catalog, _| {
            let units = std::iter::once(&source).chain(libraries);
            with_settled_items(
                checked.package(),
                &packages,
                units,
                selections,
                Some(catalog),
                &routed,
                &Settle {
                    negotiator: std::cell::RefCell::new(negotiate),
                    engines,
                    cancel,
                    deadline: Some(deadline),
                    ledger,
                    stopped: None,
                },
                operation,
                |admitted| {
                    visit(AnalyzeExecution {
                        admitted: admitted.map_settlement(|settled| {
                            settled.or_else(|cause| open.settle(cancel, cause, ledger))
                        }),
                        cancel,
                        open: &open,
                        request_bytes: &routed.request,
                        recovery_request_digest: OnceCell::new(),
                        sources: admitted_sources.with_counterexample_operations(checked.package()),
                        inputs: execution::AnalyzeInputs::source(
                            checked.package(),
                            &routed,
                            options,
                        ),
                    })
                },
            )
        },
    )
}

/// The FR-620 items of one request and what they read besides the compiled
/// program: an analyze request's, or a monitor request's provider-routed
/// `items` (FR-644).
pub(super) struct RoutedItems {
    /// The request's value bounds shared by all package projections.
    pub bounds: filament_exact::Bounds,
    /// The request's storage owner shared by all package projections.
    pub storage: filament_exact::StorageBudget,
    /// The supplied documents, each under its own identity.
    pub documents: DocumentProvision,
    /// Original file spellings for finite population admission diagnostics.
    pub population_paths: PopulationPaths,
    /// The request's default model subject.
    pub subject: SubjectSelection,
    /// The request's `memory` member (FSL FR-1033, FR-219).
    pub memory: Vec<fsl_eval::simulation::protocol::MemorySelection>,
    /// The caller's items; `None` for FR-620's default items.
    pub items: Option<Vec<ItemSelection>>,
    /// The limits every item of the run shares.
    pub limits: AnalyzeLimits,
    /// The run's deadline in milliseconds.
    pub deadline_ms: Option<u64>,
    /// Which proofs settle `proved` (FR-1052).
    pub certification: Option<CertificationPolicy>,
    /// The caller-selected function invocation identity, when required.
    pub invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    /// The caller-selected source observation identity for function replay.
    pub source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
    pub request: Vec<u8>,
}

/// The FR-620 settlement of `routed` over the compiled `package`: each item
/// resolved against `settle`'s registry, negotiated by its negotiator, the
/// in-process items run on the linked engines and the provider items sent
/// through one FR-950 request per backend (FR-635), all under its cancel
/// handle and the run's deadline. `units` are the request's units in
/// request order, the program then each library as listed.
///
/// # Errors
///
/// A whole-request refusal (FR-624) of the subject binding or source
/// provision, or an internal fault.
#[implements("FR-480-AC-2")]
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-18")]
pub(super) fn settle_items<'u>(
    package: &fsl_package::CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    units: impl IntoIterator<Item = &'u FormalSource>,
    selections: &[fsl_package_base::TemporalClockSelection],
    routed: &RoutedItems,
    settle: &Settle<'_, '_>,
) -> Result<SettledRun> {
    with_settled_items(
        package,
        packages,
        units,
        selections,
        None,
        routed,
        settle,
        fsl_replay::Operation::Analyze,
        |admitted| admitted.execute().map(|(_, result)| result),
    )?
}

/// Whether `items` select only admitted relation, refinement, universal
/// hyper, exact probabilistic, loop-proof, timed state-graph, or claimless
/// simulation families, and name nothing the package route reads differently
/// (FR-940-AC-65). A loop-proof item also needs a caller-selected named
/// invocation because the package route refuses a protocol item without one.
#[implements("FR-940-AC-65")]
fn selects_only_admitted_families(
    package: &fsl_package::CheckedPackage,
    items: Option<&[ItemSelection]>,
    invocation_named: bool,
) -> bool {
    let graph = package.checker_record();
    let Some(items) = items.filter(|items| !items.is_empty()) else {
        return false;
    };
    graph.source_packages().is_empty()
        && items.iter().all(|item| {
            admitted_simulation(item)
                || (invocation_named && loop_proof_item(graph, item))
                || relation_refinement_or_hyper_item(graph, item)
        })
}

/// Whether `item` is a claimless `simulation` item (FR-634) with nothing but
/// its `simulation` settings, so both routes run it through the same simulator.
#[implements("FR-940-AC-65")]
fn admitted_simulation(item: &ItemSelection) -> bool {
    item.claim.is_none()
        && item.kind.as_deref() == Some(fsl_analyze::analyze::document::SIMULATION_KIND)
        && item.simulation.is_some()
        && item.backend.is_none()
        && item.required.is_none()
        && item.temporal.is_none()
        && item.probabilistic.is_none()
        && item.hybrid.is_none()
        && item.check.is_none()
        && item.options.is_none()
        && item.reductions.is_none()
        && item.correspondence.is_none()
        && item.premises.is_none()
        && item.assessed_root.is_none()
        && item.trace.is_none()
        && item.traces.is_none()
        && item.recording.is_none()
        && item.effect_decisions.is_none()
        && item.population.is_none()
        && item.assessment.is_none()
}

/// Whether `item` selects a refinement, a step relation, a universal hyper or
/// an exact probabilistic claim that the admitted package route reads as source.
fn relation_refinement_or_hyper_item(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    item: &ItemSelection,
) -> bool {
    let Some(claim) = item.claim.as_deref() else {
        return false;
    };
    let names_family = graph
        .checked()
        .refinements()
        .iter()
        .any(|refinement| refinement.name() == claim)
        || graph
            .checked()
            .step_relations()
            .iter()
            .any(|relation| relation.name() == claim)
        || graph
            .checked()
            .hyper_clauses()
            .iter()
            .any(|hyper| hyper.name() == claim && admitted_universal_hyper(hyper))
        || admitted_exact_probability(graph, claim, item);
    let abstract_agrees = item
        .temporal
        .as_ref()
        .and_then(|temporal| temporal.abstract_subject.as_ref())
        .is_none_or(|subject| {
            graph
                .checked()
                .refinements()
                .iter()
                .zip(graph.refinement_facts())
                .any(|(refinement, facts)| {
                    refinement.name() == claim
                        && facts.abstract_model_selection().identity == subject.identity
                })
        });
    names_family
        && abstract_agrees
        && (item.probabilistic.is_none()
            || graph
                .checked()
                .probabilistic_model()
                .claims()
                .iter()
                .any(|checked| checked.name() == claim))
        && item.hybrid.is_none()
        && item.reductions.is_none()
        && item.correspondence.is_none()
        && item.premises.is_none()
        && item.assessed_root.is_none()
        && item.trace.is_none()
        && item.traces.is_none()
        && item.recording.is_none()
        && item.effect_decisions.is_none()
        && item.population.is_none()
        && item.assessment.is_none()
        && item.simulation.is_none()
}

#[cfg(test)]
mod admitted_simulation_tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[trace("FR-940-AC-65")]
    #[test]
    fn the_simulation_gate_excludes_own_temporal_and_unrouted_options() {
        let admitted = wire::decode_item_selection(json!({
            "kind": "simulation",
            "simulation": {"mode": "enumerate"}
        }))
        .expect("a claimless simulation item");
        assert!(admitted_simulation(&admitted));

        let own_temporal = wire::decode_item_selection(json!({
            "kind": "simulation",
            "temporal": {},
            "simulation": {"mode": "enumerate"}
        }))
        .expect("a simulation item with an own temporal member");
        assert!(own_temporal.temporal.is_some());
        assert!(!admitted_simulation(&own_temporal));

        let unrouted_option = wire::decode_item_selection(json!({
            "kind": "simulation",
            "options": {"unrouted": "value"},
            "simulation": {"mode": "enumerate"}
        }))
        .expect("a simulation item with an option and no backend");
        assert!(!admitted_simulation(&unrouted_option));
    }
}

/// Whether `item` selects the loop proof (invariant or termination) of a
/// repeat of a declared protocol (`Protocol::path`), as the source resolution
/// does: the named control is a repeat that carries a loop proof, a
/// termination item names an unbounded repeat, and no `max_depth` is set.
///
/// The package settlement builds the whole protocol's program and writes a
/// refusal of any of its controls as a finished item, with no fallback, where
/// the source settlement runs the protocol. A protocol with a predicate join
/// or a `relationship` correlation therefore stays on the source settlement.
/// Protocol analysis, freedom and supplied-replay items stay there too.
#[implements("FR-940-AC-65")]
fn loop_proof_item(graph: &fsl_semantics::check::SourceCheckedGraph, item: &ItemSelection) -> bool {
    use filament_checked::model::protocol::CheckedJoinPolicy;
    use fsl_analyze::analyze::document::ItemKindSelection;
    let Some((owner, path)) = item
        .claim
        .as_deref()
        .and_then(|claim| claim.split_once("::"))
    else {
        return false;
    };
    let Some(temporal) = item.temporal.as_ref() else {
        return false;
    };
    let Some(kind @ (ItemKindSelection::LoopInvariant | ItemKindSelection::LoopTermination)) =
        temporal.item_kind
    else {
        return false;
    };
    // A per-item subject controls which protocol is bound by the source
    // resolver. The admitted path may read the same loop proof only when that
    // subject explicitly names this claim's protocol; an absent protocol is
    // a source-side missing-member disposition, and a different protocol is
    // an unknown claim.
    let subject_agrees = temporal.subject.as_ref().is_none_or(|subject| {
        subject
            .protocol
            .as_ref()
            .is_some_and(|selected| selected.protocol == owner)
    });
    let Some(checked) = graph.checked().protocol(owner) else {
        return false;
    };
    let path = path.split("::").collect::<Vec<_>>();
    let Some(control) = checked.controls().controls().iter().find(|control| {
        control
            .path()
            .iter()
            .map(String::as_str)
            .eq(path.iter().copied())
    }) else {
        return false;
    };
    let Some(repeat) = checked
        .slots()
        .repeats()
        .iter()
        .find(|repeat| repeat.node() == control.node() && repeat.loop_proof().is_some())
    else {
        return false;
    };
    subject_agrees
        && (kind == ItemKindSelection::LoopInvariant || repeat.maximum().is_none())
        && temporal.max_depth.is_none()
        && checked
            .parallels()
            .iter()
            .all(|parallel| !matches!(parallel.policy(), CheckedJoinPolicy::Predicate { .. }))
        && checked.relationships().is_empty()
        && item.probabilistic.is_none()
        && item.hybrid.is_none()
        && item.reductions.is_none()
        && item.correspondence.is_none()
        && item.premises.is_none()
        && item.assessed_root.is_none()
        && item.traces.is_none()
        && item.simulation.is_none()
}

/// Whether `items` select only state-graph claims over a timed model of
/// `package` and name nothing the admitted package route reads differently:
/// the timed family whose admitted facts (time sources, clocks, resets,
/// urgency) qualify the program route for the package settlement
/// (FR-940-AC-65). Each claim is checked on its own: its `over` object type
/// must be an object of a timed model with a static clock dimension, so an
/// untimed model's claim beside a timed model stays on the source settlement.
/// Temporal clauses (the package route negotiates their options and
/// witness-sampling members differently), a `max_clocks` limit (the package
/// route unroutes it where the source runs it under the clock budget), hybrid
/// items, derived time-lock and race items, and probabilistic claims keep the
/// source settlement, as does an item that sets `item_kind`, `profile`,
/// `subject`, `max_depth` or another member the package route reads
/// differently.
#[implements("FR-940-AC-65")]
fn selects_only_timed_claims(
    package: &fsl_package::CheckedPackage,
    items: Option<&[ItemSelection]>,
) -> bool {
    let graph = package.checker_record();
    let Some(items) = items.filter(|items| !items.is_empty()) else {
        return false;
    };
    graph.source_packages().is_empty()
        && items.iter().all(|item| {
            let Some(claim) = item.claim.as_deref() else {
                return false;
            };
            let timed_state_graph = graph
                .checked()
                .state_graph_claims()
                .iter()
                .filter(|graph_claim| graph_claim.name() == claim)
                .any(|graph_claim| {
                    graph_claim.over().is_some_and(|over| {
                        graph
                            .checked()
                            .timed_models()
                            .iter()
                            .any(|timed| timed.dimension(over.object()).is_some())
                    })
                })
                && !graph
                    .checked()
                    .temporal_clauses()
                    .iter()
                    .any(|clause| clause.clause().name() == claim);
            timed_state_graph
                && item.temporal.as_ref().is_none_or(|temporal| {
                    temporal.item_kind.is_none()
                        && temporal.profile.is_none()
                        && temporal.subject.is_none()
                        && temporal.abstract_subject.is_none()
                        && temporal.max_depth.is_none()
                        && temporal.max_history.is_none()
                        && temporal.stutter_closure.is_none()
                        && temporal.smt_encoding.is_none()
                        && temporal
                            .limits
                            .is_none_or(|limits| limits.max_clocks.is_none())
                })
                && item.probabilistic.is_none()
                && item.hybrid.is_none()
                && item.reductions.is_none()
                && item.correspondence.is_none()
                && item.premises.is_none()
                && item.assessed_root.is_none()
                && item.trace.is_none()
                && item.traces.is_none()
                && item.recording.is_none()
                && item.population.is_none()
                && item.assessment.is_none()
                && item.simulation.is_none()
        })
}

/// Whether `item` names the probabilistic claim `claim` of `graph` and asks for
/// exact evidence, the one default both routes share: the source settlement
/// decides a claim with no stated evidence exactly only when the claim admits
/// no other evidence, so only such a claim (or an explicit `exact`) reaches the
/// admitted package route, whose probabilistic item is exact. Statistical
/// evidence, another kind, a temporal selection and an option with no backend
/// keep the source settlement.
#[implements("FR-940-AC-65")]
fn admitted_exact_probability(
    graph: &fsl_semantics::check::SourceCheckedGraph,
    claim: &str,
    item: &ItemSelection,
) -> bool {
    let Some(checked) = graph
        .checked()
        .probabilistic_model()
        .claims()
        .iter()
        .find(|checked| checked.name() == claim)
    else {
        return false;
    };
    let exact = match item
        .probabilistic
        .as_ref()
        .and_then(|member| member.get("evidence"))
    {
        Some(evidence) => evidence.as_str() == Some("exact"),
        None => fsl_semantics::check::claim_exact_only(checked),
    };
    // An option is sent only to the backend the item names (FR-967): the source
    // settlement refuses an option with no backend, which the package route
    // would run past.
    let options_routed = item.backend.is_some()
        || item
            .options
            .as_ref()
            .is_none_or(std::collections::BTreeMap::is_empty);
    exact
        && options_routed
        && item.temporal.is_none()
        && item
            .kind
            .as_deref()
            .is_none_or(|kind| kind == "probabilistic-satisfaction")
}

/// Whether `hyper` is the universal infinite-trace form the admitted package
/// route settles, aligned on a projection (`align skip`) or not and with or
/// without a `match` block: its other forms and profiles settle `unsupported`
/// there where the source settlement runs them.
fn admitted_universal_hyper(hyper: &filament_checked::model::hyper::CheckedHyperClause) -> bool {
    use filament_checked::model::hyper::HyperForm;
    use filament_checked::model::temporal::TemporalProfile;
    matches!(
        hyper.form(),
        Some(HyperForm::Universal | HyperForm::ProjectionAligned)
    ) && matches!(
        hyper.profile(),
        TemporalProfile::InfiniteTrace | TemporalProfile::EventPositionFalseExtension
    )
}

/// The outcome of [`over_admitted_package`].
pub(super) enum AdmittedAttempt<R> {
    /// The package settlement ran to its outcome.
    Settled(Result<R>),
    /// The package has no complete read-back or its forms do not cover the
    /// request: the source settlement runs, with `visit` untouched.
    Fallback(std::collections::BTreeMap<filament_exact::NodeKey, Option<u64>>),
}

/// FR-940-AC-65: relation, refinement, universal hyper, exact probabilistic,
/// loop-proof and timed state-graph items settle over the strict read-back of
/// the program's own emission through the same package settlement a package
/// selection reaches, under one native allowance, request cancellation and
/// deadline. The source settlement keeps what that read-back does not carry
/// (FR-940-AC-61, AC-66): an emission only its graph survives, a read the
/// source reports itself, a loop proof the package reader cannot project, or
/// request the package forms do not cover yet.
#[implements("FR-940-AC-65")]
#[allow(clippy::too_many_arguments)]
fn settle_over_admitted_package<R>(
    package: &fsl_package::CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    selections: &[fsl_package_base::TemporalClockSelection],
    catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
    routed: &RoutedItems,
    settle: &Settle<'_, '_>,
    route_ctx: &mut fsl_eval::context::EvalContext<'_>,
    visit: &mut Option<impl FnOnce(AdmittedAnalyze<'_, RunCause>) -> R>,
) -> AdmittedAttempt<R> {
    over_admitted_package(
        package,
        packages,
        catalog,
        routed,
        settle,
        route_ctx,
        match super::settle::admitted_read_of(
            package,
            selections,
            packages,
            routed.limits,
            settle.cancel,
        ) {
            Ok(read) => read,
            Err(cause) => return AdmittedAttempt::Settled(Err(cause)),
        },
        |run, protocol_ordinals, route_ctx| {
            let name = run.package.package().name().to_owned();
            let settled = with_admitted_package_and_checkpoint(
                run,
                &mut *settle.negotiator(),
                settle.cancel,
                fsl_replay::Operation::Analyze,
                &|index| settle.checkpoint(index),
                settle.ledger,
                |admitted| {
                    let visit = visit.take().expect("the visitor runs once");
                    visit(admitted.map_settlement(|result| {
                        let mut settled = result
                            .map_err(|failure| package_run_cause(failure, &name, route_ctx))?;
                        settled
                            .bind_effect_decisions(
                                routed.items.as_deref().unwrap_or_default(),
                                &routed.documents,
                                route_ctx,
                            )
                            .map_err(document_cause)?;
                        settled.bind_run(&routed.request).map_err(document_cause)?;
                        Ok(settled)
                    }))
                },
            );
            match settled {
                Ok(value) => AdmittedAttempt::Settled(Ok(value)),
                Err(failure) if input_refusal::admitted_forms_do_not_cover(&failure) => {
                    AdmittedAttempt::Fallback(protocol_ordinals)
                }
                Err(failure) => {
                    AdmittedAttempt::Settled(Err(package_run_cause(failure, &name, route_ctx)))
                }
            }
        },
    )
}

/// The package run of `routed` over `read`, the strict read-back of
/// `package`'s own emission, with one native allowance and the request's
/// subject, documents, items and certification; `run` decides it. A read-back
/// the package route cannot make, or a loop proof it cannot project, is a
/// [`AdmittedAttempt::Fallback`] its caller decides.
#[implements("FR-940-AC-65", "FR-644-AC-35")]
pub(super) fn over_admitted_package<R>(
    package: &fsl_package::CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    catalog: &fsl_semantics::library::bundle::DefinitionCatalog,
    routed: &RoutedItems,
    settle: &Settle<'_, '_>,
    route_ctx: &mut fsl_eval::context::EvalContext<'_>,
    read: Option<fsl_package::AdmittedPackageRead<'_>>,
    run: impl FnOnce(
        PackageRun<'_>,
        std::collections::BTreeMap<filament_exact::NodeKey, Option<u64>>,
        &mut fsl_eval::context::EvalContext<'_>,
    ) -> AdmittedAttempt<R>,
) -> AdmittedAttempt<R> {
    let Some(read) = read else {
        return AdmittedAttempt::Fallback(std::collections::BTreeMap::new());
    };
    let protocol_ordinals = match source_protocol_control_ordinals(
        package,
        &read,
        route_ctx.bounds(),
        route_ctx.builder(),
    ) {
        Ok(ordinals) => ordinals,
        Err(stop) => return AdmittedAttempt::Settled(Err(super::ctx_stop(route_ctx, stop))),
    };
    // The witness joins of the pass share the caller's one join allowance.
    let join = routed.limits.read.native_join_owner();
    let supply = match fsl_package::source_supply(&read, route_ctx.bounds(), &join) {
        Ok(supply) => supply,
        Err(refusal) => return AdmittedAttempt::Settled(Err(super::settle::supply_cause(refusal))),
    };
    let equality = match supply.equality_bytes(&read, route_ctx.bounds(), &join) {
        Ok(bytes) => bytes,
        Err(refusal) => return AdmittedAttempt::Settled(Err(super::settle::supply_cause(refusal))),
    };
    let bare = match supply.bare(&read, route_ctx.bounds(), &join) {
        Ok(bare) => bare,
        Err(refusal) => return AdmittedAttempt::Settled(Err(dependency_join_cause(refusal))),
    };
    // The package program refuses a loop proof it cannot project as a finished
    // item, where the source settlement runs it: that request keeps the source.
    match package_loop_proofs_unreadable(&bare, routed.items.as_deref(), route_ctx) {
        Ok(true) => return AdmittedAttempt::Fallback(protocol_ordinals),
        Ok(false) => {}
        Err(cause) => return AdmittedAttempt::Settled(Err(cause)),
    }
    let subject = routed.subject.clone();
    let binding = subject.binding(packages, &routed.documents);
    run(
        PackageRun {
            package: &bare,
            package_bytes: read.canonical_bytes(),
            supply: fsl_replay::HandoffSupply {
                dependencies: supply.dependencies(),
                identities: supply.identity_bytes(),
                equality: Some(&equality),
                definition_catalog: catalog,
            },
            subject,
            binding,
            items: routed.items.as_deref(),
            engines: settle.engines,
            limits: routed.limits,
            certification: CertificationPolicy::for_profile_selected(
                routed.certification,
                package.checker_record().assurance_profile_selected(),
            ),
            invocation: routed.invocation.clone(),
            source_observation: routed.source_observation.clone(),
        },
        protocol_ordinals,
        route_ctx,
    )
}

/// Build the source-keyed ordinal map from the exact admitted package that
/// the package route attempted. Its control ids include templates and
/// structural branch/case declarations omitted from the compact source ids.
#[implements("FR-1048-AC-4")]
fn source_protocol_control_ordinals(
    package: &fsl_package::CheckedPackage,
    read: &fsl_package::AdmittedPackageRead<'_>,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> std::result::Result<
    std::collections::BTreeMap<filament_exact::NodeKey, Option<u64>>,
    filament_exact::Stop,
> {
    use fsl_package::AnalysisView;

    let view = fsl_package::BarePackage::new(read.admitted());
    let mut ordinals = std::collections::BTreeMap::new();
    for name in package.protocol_order() {
        let Ok(Some(execution)) = view.protocol_execution_named(name) else {
            continue;
        };
        let Some(source_protocol) = package.checked().protocol(name) else {
            continue;
        };
        let Some(source_keys) = package.checker_record().checked().protocol_node_keys(name) else {
            continue;
        };
        for control in execution.controls {
            let admitted_key = view.node_key(&control.node.node_id, bounds, storage)?;
            let source_control = admitted_key
                .as_ref()
                .and_then(|admitted_key| {
                    source_keys
                        .nodes()
                        .iter()
                        .find_map(|(id, key)| (key == admitted_key).then_some(id))
                        .and_then(|id| {
                            source_protocol
                                .controls()
                                .controls()
                                .iter()
                                .find(|candidate| candidate.node() == *id)
                        })
                })
                .or_else(|| {
                    let mut matches =
                        source_protocol
                            .controls()
                            .controls()
                            .iter()
                            .filter(|candidate| {
                                candidate
                                    .path()
                                    .iter()
                                    .map(String::as_str)
                                    .eq(control.path.iter().map(String::as_str))
                            });
                    let unique = matches.next()?;
                    matches.next().is_none().then_some(unique)
                });
            let Some(source_control) = source_control else {
                // Preserve an explicit ambiguity marker for matching source
                // controls. The resolver must refuse instead of substituting
                // a compact source ordinal for an unknown emitted identity.
                for candidate in source_protocol
                    .controls()
                    .controls()
                    .iter()
                    .filter(|candidate| {
                        candidate
                            .path()
                            .iter()
                            .map(String::as_str)
                            .eq(control.path.iter().map(String::as_str))
                    })
                {
                    if let Some(key) = source_keys.nodes().get(&candidate.node()) {
                        ordinals.entry(key.clone()).or_insert(None);
                    }
                }
                continue;
            };
            let Some(key) = source_keys.nodes().get(&source_control.node()) else {
                continue;
            };
            let Ok(ordinal) = u64::try_from(control.id.index()) else {
                continue;
            };
            ordinals.insert(key.clone(), Some(ordinal));
        }
    }
    Ok(ordinals)
}

#[implements("FR-620-AC-18")]
#[allow(
    clippy::too_many_arguments,
    reason = "The existing source-settlement arguments plus a scoped visitor retain the original native owners."
)]
#[implements("FR-620-AC-19")]
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
#[implements("FR-507-AC-1", "FR-627-AC-4")]
#[implements("FR-940-AC-65")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
#[implements("FR-224-AC-9")]
fn with_settled_items<'u, R>(
    package: &fsl_package::CheckedPackage,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    units: impl IntoIterator<Item = &'u FormalSource>,
    selections: &[fsl_package_base::TemporalClockSelection],
    catalog: Option<&fsl_semantics::library::bundle::DefinitionCatalog>,
    routed: &RoutedItems,
    settle: &Settle<'_, '_>,
    operation: fsl_replay::Operation,
    visit: impl FnOnce(AdmittedAnalyze<'_, RunCause>) -> R,
) -> Result<R> {
    let bounds = fsl_replay_spine::route::route_bounds(routed.limits.value, settle.cancel);
    let mut route_ctx = package_route_ctx(&bounds, &routed.storage);
    let mut visit = Some(visit);
    let mut protocol_ordinals = std::collections::BTreeMap::new();
    let mut package_route_attempted = false;
    let source_loops = source_has_loop_proofs(package, &routed.subject);
    if let (Some(catalog), fsl_replay::Operation::Analyze) = (catalog, operation) {
        if selects_only_admitted_families(
            package,
            routed.items.as_deref(),
            routed
                .invocation
                .as_ref()
                .is_some_and(filament_semantic_value::value_path::InvocationDocumentRef::is_named),
        ) || selects_only_timed_claims(package, routed.items.as_deref())
        {
            package_route_attempted = true;
            let attempt = settle_over_admitted_package(
                package,
                packages,
                selections,
                catalog,
                routed,
                settle,
                &mut route_ctx,
                &mut visit,
            );
            match attempt {
                AdmittedAttempt::Settled(outcome) => return outcome,
                AdmittedAttempt::Fallback(ordinals) => {
                    settle.ledger.clear();
                    protocol_ordinals = ordinals;
                }
            }
        }
    }
    if !package_route_attempted && source_loops {
        if let Some(read) = super::settle::admitted_read_of(
            package,
            selections,
            packages,
            routed.limits,
            settle.cancel,
        )? {
            protocol_ordinals = source_protocol_control_ordinals(
                package,
                &read,
                route_ctx.bounds(),
                route_ctx.builder(),
            )
            .map_err(|stop| super::ctx_stop(&route_ctx, stop))?;
        }
    }
    let visit = visit.expect("the visitor is unspent until a settlement takes it");
    let mut provision = SourceProvision::default().with_temporal_selections(selections.to_vec());
    let mut labels = Vec::new();
    for read in units {
        labels.push(read.source().reference().clone());
        provision.insert(
            read.source().reference(),
            read.source().text().as_bytes().to_vec(),
        );
    }
    let mut registry = fsl_route::Registry::new();
    for descriptor in settle.engines.registrations() {
        registry
            .register(descriptor.clone())
            .map_err(|_| RunCause::AnalyzeFault)?;
    }
    check_memory(package, &routed.memory)?;
    let binding = routed
        .subject
        .binding_with_source_packages(
            packages,
            &routed.documents,
            package.checker_record().source_packages(),
        )
        .map_err(|ambiguity| RunCause::AnalyzePackage {
            code: fsl_foundation::diagnostic::Code::AmbiguousDeclaration,
            cause: Some("ambiguous-name".to_owned()),
            pointer: None,
            message: ambiguity.to_string(),
        })?;
    let subject = &routed.subject;
    let mut route_ctx = package_route_ctx(&routed.bounds, &routed.storage);
    let mut resolved = resolve_items_with_protocol_ordinals(
        ItemResolutionSubject { package, subject },
        routed.items.as_deref(),
        &registry,
        &labels,
        &binding,
        &routed.limits,
        &protocol_ordinals,
        &mut route_ctx,
    );
    routed
        .limits
        .engines
        .admit_source_items(
            package,
            &binding,
            routed.items.as_deref().unwrap_or_default(),
            &resolved,
        )
        .map_err(admission_cause)?;
    for item in &mut resolved {
        if let ResolvedItem::Claim(claim) = item {
            if let Some(fsl_analyze::analyze::ItemForm::FiniteHyper(form)) = &mut claim.item.form {
                form.population_path = claim
                    .item
                    .options
                    .traces
                    .as_ref()
                    .and_then(|reference| routed.population_paths.get(reference))
                    .cloned();
            }
        }
    }
    let model = fsl_eval::simulation::model::ModelCheckInput::source(package);
    let requires_function_target = resolved.iter().any(|resolved| match resolved {
        ResolvedItem::Claim(claim) => fsl_analyze::analyze::claim_requires_function_invocation(
            &model,
            &binding,
            &claim.item,
            fsl_analyze::analyze::claim_item_family(package, &claim.item),
        ),
        ResolvedItem::SelectionStopped(..)
        | ResolvedItem::Simulation(_)
        | ResolvedItem::Composition(_)
        | ResolvedItem::SettledClaim { .. }
        | ResolvedItem::Settled { .. } => false,
    });
    if requires_function_target && routed.invocation.is_none() {
        return Err(invalid(
            "invocation",
            "a selected function-target replay requires the caller-selected invocation DocumentRef",
        ));
    }
    if requires_function_target && routed.source_observation.is_none() {
        return Err(invalid(
            "source_observation",
            "a selected function-target replay requires the caller-selected source observation identity",
        ));
    }
    let root = routed.limits.route_root(settle.cancel);
    let mut owner = root.exec();
    let run = AnalyzeRun {
        selections: routed.items.as_deref().unwrap_or_default(),
        package,
        binding,
        provision,
        items: resolved,
        engines: settle.engines,
        limits: routed.limits,
        certification: CertificationPolicy::for_profile_selected(
            routed.certification,
            package.checker_record().assurance_profile_selected(),
        ),
        invocation: routed.invocation.clone(),
        source_observation: routed.source_observation.clone(),
    };
    with_admitted_source_and_checkpoint(
        run,
        &registry,
        &mut *settle.negotiator(),
        &mut owner,
        operation,
        catalog,
        &|index| settle.checkpoint(index),
        settle.ledger,
        |admitted| {
            visit(admitted.map_settlement(|result| {
                let mut settled = result.map_err(document_cause)?;
                if operation == fsl_replay::Operation::Prove {
                    settled = execution::normalize(settled).map_err(document_cause)?;
                }
                settled
                    .bind_effect_decisions(
                        routed.items.as_deref().unwrap_or_default(),
                        &routed.documents,
                        &route_ctx,
                    )
                    .map_err(document_cause)?;
                settled.bind_run(&routed.request).map_err(document_cause)?;
                Ok(settled)
            }))
        },
    )
    .map_err(document_cause)
}

fn source_has_loop_proofs(
    package: &fsl_package::CheckedPackage,
    subject: &SubjectSelection,
) -> bool {
    subject
        .protocol
        .as_ref()
        .and_then(|selection| package.checked().protocol(&selection.protocol))
        .is_some_and(|protocol| {
            protocol
                .slots()
                .repeats()
                .iter()
                .any(|repeat| repeat.loop_proof().is_some())
        })
}

#[implements("FR-620-AC-21")]
#[implements("FR-531-AC-68")]
fn document_cause(error: AnalyzeDocumentError) -> RunCause {
    match error {
        AnalyzeDocumentError::RecordingPreparation(failure) => {
            RunCause::RecordingResultRead(AnalyzeReadError::RecordingPreparation(failure))
        }
        AnalyzeDocumentError::Refused(refusal) if is_emitter_cancellation_refusal(&refusal) => {
            analyze_document_cause(AnalyzeDocumentError::Refused(refusal))
        }
        AnalyzeDocumentError::Refused(refusal) => admission_cause(*refusal),
        other => analyze_document_cause(other),
    }
}

#[implements("FR-531-AC-68")]
fn is_emitter_cancellation_refusal(refusal: &fsl_analyze::analyze::AnalyzeRefusal) -> bool {
    matches!(
        refusal,
        fsl_analyze::analyze::AnalyzeRefusal::Emission(
            fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal)
        ) if is_emitter_stop_cancellation(refusal)
    )
}

#[implements("FR-531-AC-68")]
fn is_emitter_stop_cancellation(refusal: &fsl_package::EmitRefusal) -> bool {
    match refusal {
        fsl_package::EmitRefusal::Cancelled { .. } => true,
        fsl_package::EmitRefusal::Stopped(stop) => {
            matches!(stop.as_ref(), filament_exact::Stop::Cancelled { .. })
        }
        _ => false,
    }
}

#[cfg(test)]
mod source_emitter_document_cause_tests {
    use super::document_cause;
    use super::super::RunCause;
    use filament_exact::{CancelCause, Stop};
    use fsl_analyze::analyze::{AnalyzeRefusal, GraphUnavailable};
    use fsl_analyze::analyze::document::AnalyzeDocumentError;
    use fsl_package::EmitRefusal;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-531-AC-68")]
    fn document_cause_keeps_both_emitter_cancel_encodings_out_of_admission() {
        for refusal in [
            EmitRefusal::Cancelled {
                cause: CancelCause::Requested,
            },
            EmitRefusal::Stopped(Box::new(Stop::Cancelled {
                cause: CancelCause::Requested,
            })),
        ] {
            let cause = document_cause(AnalyzeDocumentError::from(AnalyzeRefusal::Emission(
                GraphUnavailable::EmitRefused(Box::new(refusal)),
            )));
            assert!(matches!(
                cause,
                RunCause::AnalyzeEmission(GraphUnavailable::EmitRefused(refusal))
                    if matches!(
                        refusal.as_ref(),
                        EmitRefusal::Cancelled { cause: CancelCause::Requested }
                    ) || matches!(
                        refusal.as_ref(),
                        EmitRefusal::Stopped(stop)
                            if matches!(
                                stop.as_ref(),
                                Stop::Cancelled { cause: CancelCause::Requested }
                            )
                    )
            ));
        }
    }
}

/// FR-850 "Admission": a request that selects `package` is read by the strict
/// checked-package reader against the supplied domain packages, and refuses
/// before any item resolves when a compile member sits beside it, the reader
/// refuses the bytes, a recorded domain package is not supplied, or a
/// supplied one is not recorded.
#[implements("FR-110-AC-16")]
#[ix_trace_rs::string_edge]
fn admit_package<'d>(
    directory: &'d Path,
    dependent_bytes: usize,
    request: &wire::AnalyzeRequest,
    package: &wire::HandoffSelection,
    caller: &CommandLimits,
    exec: &Exec<'_>,
) -> Result<(AdmittedHandoff, super::Intake<'d>)> {
    if request.program.is_some() {
        return Err(invalid(
            "program",
            "a program cannot be selected beside a package",
        ));
    }
    if !request.libraries.is_empty() {
        return Err(invalid(
            "libraries",
            "a package already holds its dependency selections",
        ));
    }
    if request.refinement_internals.is_some() {
        return Err(invalid(
            "refinement_internals",
            "a package is already compiled",
        ));
    }
    if request.integer_division.is_some() {
        return Err(invalid("integer_division", "a package is already compiled"));
    }
    if !request.clocks.is_empty() {
        return Err(invalid("clocks", "a package already records its clocks"));
    }
    let mut intake = intake_with_limit(
        directory,
        FileCounts {
            // The handoff's package, identity and equality files.
            programs: 2,
            models: request.models.len(),
            observations: request.documents.len(),
            extensions: request.extensions.len(),
        },
        dependent_bytes,
        Some(DependentLimit::CallerConfigured),
        Some(exec),
    )?;
    let handoff = handoff_directory(&package.directory)?;
    // FR-850 "Admission": an absent handoff directory or package file is a
    // package refusal, not an I/O failure.
    if !directory.join(&handoff).is_dir() {
        return Err(witness_refusal(
            &handoff,
            "missing-file",
            "the request names no handoff directory there",
        ));
    }
    let bytes = super::handoff::read_file(&mut intake, &handoff, PACKAGE_FILE, false)?;
    if request
        .models
        .iter()
        .any(|model| !super::is_model_input_format(model))
    {
        return Err(RunCause::CompleteSelection(
            super::CompleteSelection::NativeModels,
        ));
    }
    let documents = request
        .models
        .iter()
        .enumerate()
        .map(|(index, model)| intake.source(&model.source, &format!("models[{index}].source")))
        .collect::<Result<Vec<_>>>()?;
    let supplied = super::package_input_from_selected_models(&intake, &request.models, &documents)
        .map_err(|cause| match cause {
            RunCause::ClauseRequest { member, reason } if member == "models" => {
                RunCause::AnalyzeRequest { member, reason }
            }
            cause => cause,
        })?;
    let model_sources = request
        .models
        .iter()
        .zip(documents)
        .map(|(model, source)| super::generate::GenerateModelSource {
            format: model.format.clone(),
            source,
        })
        .collect();
    let definition_catalog = super::extension_catalog(&request.extensions, &mut intake)?;
    let loaded = super::handoff::admit(
        &mut intake,
        &handoff,
        bytes,
        &supplied,
        &definition_catalog,
        caller.spine().imports,
    )
    .map_err(super::handoff::AdmissionFailure::for_analyze)?;
    Ok((
        AdmittedHandoff {
            package: loaded.package,
            identities: loaded.identities,
            equality: loaded.equality,
            budget: loaded.budget,
            definition_catalog,
            supplied,
            package_bytes: loaded.bytes,
            identity_bytes: loaded.identity_bytes,
            equality_bytes: loaded.equality_bytes,
            dependencies: loaded.dependencies,
            model_sources,
        },
        intake,
    ))
}

/// The FR-517 files a `package` selection reads from its handoff directory.
const PACKAGE_FILE: &str = "checked-package.json";

/// The admitted handoff of a `package` request: the package the strict
/// reader admitted, its identity rows and its equality rows when present.
struct AdmittedHandoff {
    dependencies: Vec<fsl_package::DependencyArtifact>,
    package: filament_contract_model::CheckedPackageV2,
    identities: fsl_package::ReadIdentityRows,
    equality: Option<fsl_package::ReadEqualityRows>,
    budget: fsl_eval::simulation::model::ReferenceExecution,
    definition_catalog: fsl_semantics::library::bundle::DefinitionCatalog,
    /// The request's domain packages, bound to the package's model
    /// selections.
    supplied: fsl_semantics::model::intake::ModelPackageInput,
    /// The admitted package's bytes, which replay reads (FR-850).
    package_bytes: Vec<u8>,
    /// The handoff's identity file bytes, which replay reads.
    identity_bytes: Vec<u8>,
    /// The handoff's equality file bytes, when present.
    equality_bytes: Option<Vec<u8>>,
    /// The selected model sources already read to admit the package supply.
    model_sources: Vec<super::generate::GenerateModelSource>,
}

/// The handoff directory a `package` selection names, beneath the request's
/// directory.
fn handoff_directory(directory: &str) -> Result<String> {
    use std::path::Component;
    let path = Path::new(directory);
    if directory.is_empty()
        || path.components().any(|component| {
            matches!(
                component,
                Component::ParentDir | Component::RootDir | Component::Prefix(_)
            )
        })
    {
        return Err(invalid(
            "package.directory",
            "must name a directory beneath the request directory",
        ));
    }
    Ok(directory.trim_end_matches('/').to_owned())
}

/// FR-850 "Admission": a handoff witness file that is absent or refused.
fn witness_refusal(file: &str, cause: &str, detail: &str) -> RunCause {
    RunCause::AnalyzePackage {
        code: fsl_foundation::Code::InvalidPackage,
        cause: Some(cause.to_owned()),
        pointer: None,
        message: format!("invalid_package/{cause}: {file}: {detail}"),
    }
}

/// FSL FR-1033 "Reading `memory`": each entry is a closed object with exactly
/// `parallel` and `model`, the model `sc`, `tso` or `ra`; a malformed one
/// refuses the whole request naming the member by its pointer.
fn read_memory(
    entries: &[serde_json::Value],
) -> Result<Vec<fsl_eval::simulation::protocol::MemorySelection>> {
    use filament_semantic_value::memory::MemoryModelName;

    entries
        .iter()
        .enumerate()
        .map(|(position, entry)| {
            let Some(object) = entry.as_object() else {
                return Err(invalid(
                    &format!("/memory/{position}"),
                    "a memory entry is an object",
                ));
            };
            if let Some(member) = object
                .keys()
                .find(|member| !matches!(member.as_str(), "parallel" | "model"))
            {
                return Err(invalid(
                    &format!("/memory/{position}/{member}"),
                    "a memory entry holds only parallel and model",
                ));
            }
            let parallel = object
                .get("parallel")
                .and_then(serde_json::Value::as_str)
                .ok_or_else(|| {
                    invalid(
                        &format!("/memory/{position}/parallel"),
                        "a memory entry names its parallel as a string",
                    )
                })?;
            let model = match object.get("model").and_then(serde_json::Value::as_str) {
                Some("sc") => MemoryModelName::Sc,
                Some("tso") => MemoryModelName::Tso,
                Some("ra") => MemoryModelName::Ra,
                _ => {
                    return Err(invalid(
                        &format!("/memory/{position}/model"),
                        "a memory model is sc, tso or ra",
                    ));
                }
            };
            Ok(fsl_eval::simulation::protocol::MemorySelection {
                parallel: parallel.to_owned(),
                model,
            })
        })
        .collect()
}

/// FSL FR-1033 "Reading `memory`": an entry naming no outermost `parallel`
/// of a protocol of the package (a nested `parallel`, an attempt, a protocol
/// the package does not declare), and two entries naming one `parallel`,
/// refuse the request before any item runs.
fn check_memory(
    package: &fsl_package::CheckedPackage,
    memory: &[fsl_eval::simulation::protocol::MemorySelection],
) -> Result<()> {
    check_memory_using(memory, |protocol, entries| {
        package
            .checked()
            .protocol(protocol)
            .map(|checked| ResolvedMemory::resolve(checked, entries))
    })
}

/// Admit every request memory entry before resolving any item, using the
/// selected route's protocol facts and the same refusal pointers.
fn check_memory_using(
    memory: &[MemorySelection],
    resolve: impl Fn(
        &str,
        &[MemorySelection],
    ) -> Option<std::result::Result<ResolvedMemory, MemorySelectionRefusal>>,
) -> Result<()> {
    let refused = |member: String, reason: String| RunCause::AnalyzeMemory { member, reason };
    let mut protocols: Vec<&str> = Vec::new();
    for (position, entry) in memory.iter().enumerate() {
        let protocol = entry.parallel.split("::").next().unwrap_or_default();
        if resolve(protocol, &[]).is_none() {
            return Err(refused(
                format!("/memory/{position}/parallel"),
                format!("{} names no protocol of the package", entry.parallel),
            ));
        }
        if !protocols.contains(&protocol) {
            protocols.push(protocol);
        }
    }
    for protocol in protocols {
        let entries: Vec<_> = memory
            .iter()
            .filter(|entry| entry.parallel.split("::").next() == Some(protocol))
            .cloned()
            .collect();
        if let Some(Err(refusal)) = resolve(protocol, &entries) {
            let member = memory
                .iter()
                .position(|entry| entries.first().is_some_and(|first| first == entry))
                .map_or_else(
                    || "/memory".to_owned(),
                    |position| format!("/memory/{position}"),
                );
            return Err(refused(member, refusal.to_string()));
        }
    }
    Ok(())
}

/// The members FR-620 reads beside the program or package selection: the
/// supplied documents under their own identities, the request's default
/// model subject and the limits every item of the run shares.
struct RunMembers {
    documents: DocumentProvision,
    population_paths: PopulationPaths,
    subject: SubjectSelection,
    limits: AnalyzeLimits,
    invocation: Option<filament_semantic_value::value_path::InvocationDocumentRef>,
    source_observation: Option<fsl_semantics::model::observation::DocumentRef>,
}

/// Read `request`'s [`RunMembers`] through `intake`, refusing a malformed
/// or unprovisioned document, trace or recording and an incomplete
/// universe as FR-620 states.
#[implements("FR-1050-AC-9")]
#[implements("FSpec-FR-520-AC-11")]
#[implements("FR-620-AC-17")]
#[implements("FR-620-AC-22")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
/// The limits every item of `request` shares under the caller's own.
fn request_limits(request: &wire::AnalyzeRequest, caller: &CommandLimits) -> AnalyzeLimits {
    let effective_deadline = request.deadline_ms.map_or(caller.deadline_ms(), |given| {
        given.min(caller.deadline_ms())
    });
    let mut limits = analyze_limits(&request.limits, Some(effective_deadline));
    caller.apply_to_analyze(&mut limits);
    limits.diagnostics = request
        .diagnostics
        .map(|diagnostics| diagnostics.load_buffering);
    limits
}

fn read_run_members(
    request: &wire::AnalyzeRequest,
    intake: &mut super::Intake<'_>,
    caller: &CommandLimits,
) -> Result<RunMembers> {
    let (documents, population_paths) =
        read_documents(intake, &request.documents, request.items.as_deref())?;
    let limits = request_limits(request, caller);
    refuse_engine_conflict(request.items.as_deref(), &limits)?;
    let subject = read_subject(request.subject.clone(), &documents)?;
    if let Some(protocol) = &subject.protocol {
        protocol
            .validate_quire_assignments()
            .map_err(|reason| invalid("subject.protocol.roles", reason.message()))?;
    }
    Ok(RunMembers {
        documents,
        population_paths,
        subject,
        limits,
        invocation: request.invocation_document_ref()?,
        source_observation: request.source_observation_ref()?,
    })
}

/// FR-255 "Caller limits and item limits": an item that states an engine limit
/// in its own member while the caller also set that setting is refused
/// `invalid-request` naming the item's member and the setting, so no run
/// depends on which of the two bounds wins (as FR-312 and FR-1015 refuse).
pub(super) fn refuse_engine_conflict(
    items: Option<&[ItemSelection]>,
    limits: &AnalyzeLimits,
) -> Result<()> {
    limits.engines.admit_bounds().map_err(admission_cause)?;
    match limits.engines.conflict(items.unwrap_or_default()) {
        Some(conflict) => Err(engine_conflict(conflict)),
        None => Ok(()),
    }
}

/// A run refusal as the command writes it: a caller limit one item also
/// states, or one no item can carry, is `invalid-request`.
#[implements("FR-255-AC-49")]
#[implements("FR-255-AC-71")]
fn admission_cause(refusal: fsl_analyze::analyze::AnalyzeRefusal) -> RunCause {
    use fsl_analyze::analyze::AnalyzeRefusal;
    match refusal {
        AnalyzeRefusal::HybridProcessPreparation(original) => {
            input_refusal::preparation_cause(*original)
        }
        AnalyzeRefusal::EngineConflict { position, setting } => {
            engine_conflict((position, setting))
        }
        AnalyzeRefusal::CallerBound { setting, .. } => invalid(setting.name(), refusal.to_string()),
        AnalyzeRefusal::UnsupportedSpill => invalid(
            fsl_foundation::Setting::ModelCheckSpillMemoryCeilingBytes.name(),
            refusal.to_string(),
        ),
        other => RunCause::AnalyzeRefused(Box::new(other)),
    }
}

/// The refusal of the item at `position` stating a limit the caller set too.
fn engine_conflict((position, setting): (usize, fsl_foundation::Setting)) -> RunCause {
    invalid(
        &format!("items[{position}]"),
        format!(
            "states a limit the caller also set with `--limit {}`; give it once",
            setting.name()
        ),
    )
}

/// FR-620's item checks that need no compiled program: `recording` and
/// `population` belong to a global-conformance item, and FR-634's
/// `simulation` member to a simulation item alone.
pub(super) fn validate_items(items: Option<&[ItemSelection]>) -> Result<()> {
    fsl_analyze::analyze::document::effect_decision::selections(items.unwrap_or_default())
        .map_err(|error| invalid(&error.pointer, error.message))?;
    for (position, item) in items.unwrap_or_default().iter().enumerate() {
        if item.kind.as_deref()
            == Some(capability_wire(
                filament_checked::model::capability::Capability::Composition,
            ))
        {
            if let Some(premises) = &item.premises {
                validate_composition_premises(position, premises)
                    .map_err(|defect| invalid(defect.pointer(), defect.message()))?;
            }
        }
        if item.recording.is_some()
            && item.kind.as_deref()
                != Some(capability_wire(
                    filament_checked::model::capability::Capability::GlobalConformance,
                ))
        {
            return Err(invalid(
                &format!("/items/{position}/recording"),
                "recording is only valid on a global-conformance item",
            ));
        }
        if item.assessment.is_some() && item.recording.is_none() {
            return Err(invalid(
                &format!("/items/{position}/assessment"),
                "assessment requires a recording",
            ));
        }
        if let Some(population) = &item.population {
            if item.kind.as_deref()
                != Some(capability_wire(
                    filament_checked::model::capability::Capability::GlobalConformance,
                ))
            {
                return Err(invalid(
                    &format!("/items/{position}/population"),
                    "population is only valid on a global-conformance item",
                ));
            }
            if item.recording.is_none() {
                return Err(invalid(
                    &format!("/items/{position}/population"),
                    "population requires a recording",
                ));
            }
            validate_activated_population(position, population)
                .map_err(|defect| invalid(defect.pointer(), defect.message()))?;
            serde_json::from_value::<Vec<fsl_analyze::analyze::document::ActivatedRolePopulation>>(
                population.clone(),
            )
            .map_err(|error| {
                invalid(&format!("/items/{position}/population"), error.to_string())
            })?;
        }
    }
    // FR-634: a `simulation` item names no claim and carries its
    // `simulation` member, and only it does; `seed` and `samples` belong to
    // `sample` only.
    for (position, item) in items.unwrap_or_default().iter().enumerate() {
        let simulation =
            item.kind.as_deref() == Some(fsl_analyze::analyze::document::SIMULATION_KIND);
        match (&item.simulation, simulation) {
            (Some(_), false) => {
                return Err(invalid(
                    &format!("/items/{position}/simulation"),
                    "simulation is only valid on a simulation item",
                ));
            }
            (None, true) => {
                return Err(invalid(
                    &format!("/items/{position}/simulation"),
                    "a simulation item carries its simulation member",
                ));
            }
            (Some(settings), true) => {
                if item.claim.is_some() {
                    return Err(invalid(
                        &format!("/items/{position}/claim"),
                        "a simulation item settles no claim",
                    ));
                }
                if let Some(member) = settings.misplaced_member() {
                    return Err(invalid(
                        &format!("/items/{position}/simulation/{member}"),
                        format!("{member} belongs to a sample simulation only"),
                    ));
                }
            }
            (None, false) => {}
        }
    }
    Ok(())
}

type PopulationPaths = std::collections::BTreeMap<DocumentRef, std::sync::Arc<str>>;

/// Read the supplied `documents` through `intake`, each under its declared
/// or stated identity (FR-821), and refuse an item `trace` or `recording`
/// naming no provisioned document (FR-636). Invocation documents keep their
/// two-label identity in the bytes; the separate Analyze request reference
/// carries the four-label identity while document provision uses its
/// authority/identity key.
#[implements("FR-620-AC-17", "FR-071-AC-33")]
#[implements("FSpec-FR-520-AC-15", "FSpec-FR-739-AC-3")]
#[implements("FR-941-AC-12")]
pub(super) fn read_documents(
    intake: &mut super::Intake<'_>,
    selections: &[wire::DocumentFileSelection],
    items: Option<&[ItemSelection]>,
) -> Result<(DocumentProvision, PopulationPaths)> {
    let mut documents = DocumentProvision::new();
    let populations: std::collections::BTreeSet<_> = items
        .unwrap_or_default()
        .iter()
        .filter_map(|item| item.traces.as_ref().map(|traces| traces.reference()))
        .collect();
    let mut population_paths = PopulationPaths::new();
    let mut recording_documents = std::collections::BTreeSet::new();
    let selected =
        fsl_analyze::analyze::document::effect_decision::selections(items.unwrap_or_default())
            .map_err(|error| invalid(&error.pointer, error.message))?;
    let mut receipt_documents = std::collections::BTreeMap::new();
    for (item, entries) in selected.iter().enumerate() {
        for (position, reference) in entries.iter().enumerate() {
            receipt_documents
                .entry(reference)
                .or_insert((item, position));
        }
    }
    for (position, document) in selections.iter().enumerate() {
        let bytes = intake.file(&document.file, intake.remaining)?;
        // Receipt identities are provision metadata, so even malformed JSON
        // reaches the receipt reader without an uncharged second file read.
        let wrapper = document.identity.as_ref().and_then(|value| {
            serde_json::from_value::<fsl_analyze::analyze::document::DocumentSelection>(
                value.clone(),
            )
            .ok()
        });
        if let Some((reference, (item, selector))) = wrapper
            .as_ref()
            .and_then(|reference| receipt_documents.get_key_value(reference))
        {
            fsl_analyze::analyze::document::effect_decision::validate(
                &bytes, *item, *selector, reference,
            )
            .map_err(receipt_failure)?;
        }
        let (format, declared_identity) = if let Some(arena) =
            fsl_analyze::analyze::document::effect_decision::receipt_document(&bytes)
                .map_err(receipt_failure)?
        {
            // Opaque receipt objects never enter a recursive Value parser,
            // even when no item selected this provisioned receipt.
            let root = arena.root();
            let format = root.get("format").and_then(|node| match node.node() {
                filament_canonical::Node::String(value) => Some(value.to_owned()),
                _ => None,
            });
            let identity = root
                .get("identity")
                .map(|node| receipt_identity(node, &format!("/documents/{position}/identity")))
                .transpose()?;
            (format, identity)
        } else {
            let parsed: serde_json::Value = serde_json::from_slice(&bytes).map_err(|error| {
                invalid(
                    &format!("/documents/{position}"),
                    format!("{} is not a JSON document: {error}", document.file),
                )
            })?;
            let format = parsed
                .get("format")
                .and_then(serde_json::Value::as_str)
                .map(str::to_owned);
            let identity = parsed
                .get("identity")
                .map(|value| provisioned_identity(position, format.as_deref(), value, false))
                .transpose()?;
            (format, identity)
        };
        if format.as_deref() == Some(SuppliedTrace::FORMAT) && declared_identity.is_none() {
            return Err(invalid(
                &format!("/documents/{position}/identity"),
                "a supplied protocol trace must declare its identity",
            ));
        }
        let stated_identity = document
            .identity
            .as_ref()
            .map(|value| provisioned_identity(position, format.as_deref(), value, true))
            .transpose()?;
        if format.as_deref() == Some("filament.state.snapshot/v1") && document.identity.is_some() {
            return Err(invalid(
                &format!("/documents/{position}/identity"),
                "a supplied snapshot uses its declared identity and cannot state a wrapper identity",
            ));
        }
        if let (Some(declared), Some(stated)) = (&declared_identity, &stated_identity) {
            if declared != stated {
                return Err(invalid(
                    &format!("/documents/{position}/identity"),
                    format!(
                        "stated identity {{{}, {}}} contradicts declared identity {{{}, {}}}",
                        stated.authority, stated.identity, declared.authority, declared.identity
                    ),
                ));
            }
        }
        let Some(identity) = declared_identity.as_ref().or(stated_identity.as_ref()) else {
            return Err(invalid(
                &format!("/documents/{position}"),
                format!("{} declares no identity and none was stated", document.file),
            ));
        };
        let reference = fsl_semantics::model::observation::DocumentRef {
            authority: identity.authority.clone(),
            identity: identity.identity.clone(),
        };
        if format.as_deref()
            == Some(fsl_foundation::wire_format::WireFormat::ProtocolRecording.as_str())
        {
            recording_documents.insert((reference.authority.clone(), reference.identity.clone()));
        }
        if populations.contains(&reference) {
            population_paths.insert(reference.clone(), document.file.as_str().into());
        }
        if documents.insert(reference, bytes).is_some() {
            return Err(invalid(
                &format!("/documents/{position}"),
                format!("{} repeats a provisioned document identity", document.file),
            ));
        }
    }
    // FR-636: a `trace` naming no provisioned document refuses the request.
    for (position, trace) in items
        .unwrap_or_default()
        .iter()
        .enumerate()
        .filter_map(|(position, item)| item.trace.as_ref().map(|trace| (position, trace)))
    {
        if !documents.contains_key(&trace.reference()) {
            return Err(invalid(
                "items",
                format!(
                    "items[{position}].trace {{{}, {}}} names no provisioned document",
                    trace.authority, trace.identity
                ),
            ));
        }
    }
    for (position, recording) in
        items
            .unwrap_or_default()
            .iter()
            .enumerate()
            .filter_map(|(position, item)| {
                item.recording
                    .as_ref()
                    .map(|recording| (position, recording))
            })
    {
        let identity = recording.reference();
        if !recording_documents.contains(&(identity.authority.clone(), identity.identity.clone())) {
            return Err(invalid(
                &format!("/items/{position}/recording"),
                format!(
                    "recording {{{}, {}}} does not name a provisioned protocol recording",
                    recording.authority, recording.identity,
                ),
            ));
        }
    }
    for (reference, (item, selector)) in receipt_documents {
        if !documents.contains_key(&reference.reference()) {
            return Err(invalid(
                &format!("/items/{item}/effect_decisions/{selector}"),
                "effect decision names no provisioned document",
            ));
        }
    }
    Ok((documents, population_paths))
}

/// Why a provisioned document's own `identity` member does not read.
#[derive(Debug, thiserror::Error)]
enum DocumentIdentityError {
    #[error(transparent)]
    Shape(#[from] serde_json::Error),
    #[error("invocation identity must be a JSON object")]
    ExpectedObject,
    #[error("invocation identity labels must be nonempty")]
    EmptyLabel,
}

#[implements("FR-941-AC-12")]
fn provisioned_identity(
    position: usize,
    format: Option<&str>,
    value: &serde_json::Value,
    wrapper: bool,
) -> std::result::Result<fsl_analyze::analyze::document::DocumentSelection, RunCause> {
    if format == Some(SuppliedTrace::FORMAT) {
        return SuppliedTrace::read_identity(value).map_err(|defect| {
            invalid(
                &format!("/documents/{position}{}", defect.path()),
                format!("document identity is malformed: {}", defect.cause()),
            )
        });
    }
    read_provisioned_document_identity(if wrapper { None } else { format }, value).map_err(
        |error| {
            invalid(
                &format!("/documents/{position}/identity"),
                format!("document identity is malformed: {error}"),
            )
        },
    )
}

fn read_provisioned_document_identity(
    format: Option<&str>,
    value: &serde_json::Value,
) -> std::result::Result<fsl_analyze::analyze::document::DocumentSelection, DocumentIdentityError> {
    if format == Some("filament.state.invocation/v1") {
        if !value.is_object() {
            return Err(DocumentIdentityError::ExpectedObject);
        }
        let selection = serde_json::from_value::<fsl_analyze::analyze::document::DocumentSelection>(
            value.clone(),
        )?;
        if selection.authority.is_empty() || selection.identity.is_empty() {
            return Err(DocumentIdentityError::EmptyLabel);
        }
        Ok(selection)
    } else {
        Ok(serde_json::from_value(value.clone())?)
    }
}

#[cfg(test)]
mod provisioned_invocation_identity_tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    #[test]
    #[trace("FR-071-AC-33", "FR-620-AC-17")]
    fn invocation_document_identity_is_a_closed_nonempty_object_pair() {
        let format = Some("filament.state.invocation/v1");
        let selected = read_provisioned_document_identity(
            format,
            &json!({"authority": "agent-ix", "identity": "ix://test/run"}),
        )
        .expect("canonical invocation document identity");
        assert_eq!(selected.authority, "agent-ix");
        assert_eq!(selected.identity, "ix://test/run");

        for malformed in [
            json!(["agent-ix", "ix://test/run"]),
            json!({"authority": "agent-ix"}),
            json!({"authority": "", "identity": "ix://test/run"}),
            json!({"authority": "agent-ix", "identity": "ix://test/run", "extra": "x"}),
            json!({"authority": "agent-ix", "identity": "ix://test/run", "revision_namespace": "test", "revision": "1"}),
        ] {
            let refusal = provisioned_identity(1, format, &malformed, false)
                .expect_err("malformed invocation document identity must refuse");
            assert!(
                matches!(refusal, RunCause::AnalyzeRequest { ref member, ref reason }
                    if member == "/documents/1/identity"
                        && reason.starts_with("document identity is malformed:")),
                "unexpected refusal for {malformed}: {refusal:?}"
            );
        }

        // The four-label request reference is an independent wire contract.
        let request = json!({"authority": "agent-ix", "identity": "ix://test/run", "revision_namespace": "test", "revision": "1"});
        assert!(serde_json::from_value::<wire::InvocationSelection>(request).is_ok());
    }
}

/// The limits every item of the run shares: FR-620's `limits` over the
/// unbounded defaults, and the run's deadline.
pub(super) fn analyze_limits(
    request: &wire::AnalyzeRequestLimitOverrides,
    deadline_ms: Option<u64>,
) -> AnalyzeLimits {
    let mut limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    limits.subject.observation = request.observation.resolve();
    limits.subject.normalization = request.normalization.resolve();
    limits.deadline =
        DeadlineSupply::Milliseconds(deadline_ms.unwrap_or(deadline::DEFAULT_DEADLINE_MS));
    limits
}

/// The request's model subject: `subject` completed by the default subject
/// over `documents`, or that default.
pub(super) fn read_subject(
    subject: Option<SubjectSelection>,
    documents: &DocumentProvision,
) -> Result<SubjectSelection> {
    // FR-620: an explicit `subject.universes` refuses an unprovisioned or
    // incomplete reference; the default subject's universes are the complete
    // populations its snapshots declare, so it refuses neither.
    let default_subject = SubjectSelection::default_over(documents);
    Ok(match subject {
        // A subject that states only its `protocol` keeps the default model
        // parts (FSL FR-1033).
        Some(subject) => {
            let subject = subject.completed_by(&default_subject);
            subject
                .check_universes(documents)
                .map_err(RunCause::AnalyzeUniverse)?;
            subject
        }
        None => default_subject,
    })
}

#[cfg(test)]
mod diagnostic_grant_intake_tests;

/// Preserve the native error from the same semantic projection boundary.
#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-531-AC-68")]
pub(super) fn analyze_document_cause(error: AnalyzeDocumentError) -> RunCause {
    use fsl_replay::spine::NativeRunResultError;
    use fsl_replay::{CauseCodecError, IncompleteProjectionNativeFailure};
    match error {
        AnalyzeDocumentError::Refused(refusal) => match *refusal {
            fsl_analyze::analyze::AnalyzeRefusal::Emission(
                fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal),
            ) if is_emitter_stop_cancellation(refusal.as_ref()) => RunCause::AnalyzeEmission(
                fsl_analyze::analyze::GraphUnavailable::EmitRefused(refusal),
            ),
            refusal => RunCause::AnalyzeRefused(Box::new(refusal)),
        },
        AnalyzeDocumentError::ReferenceOutput(error) => reference_output_cause(error),
        AnalyzeDocumentError::OutcomeRead(error) => {
            RunCause::AnalyzeOutcomeRead(AnalyzeReadError::Outcome(error))
        }
        AnalyzeDocumentError::NativeConstruction(outcome) => native_construction_cause(*outcome),
        AnalyzeDocumentError::NativeConstructionShared(outcome) => {
            native_construction_shared_cause(outcome)
        }
        AnalyzeDocumentError::Accounting(_) => RunCause::AnalyzeFault,
        // A bound or an interruption of the run's own work is the run's stop.
        AnalyzeDocumentError::Stopped { record, .. } => {
            RunCause::SpineRun(Box::new(fsl_replay::spine::RunRefusal::Stopped(record)))
        }
        AnalyzeDocumentError::Kernel(stop) => input_stop_cause(
            stop,
            "analyze admission kernel operation stopped".to_owned(),
        ),
        AnalyzeDocumentError::CauseCodec(error) => {
            RunCause::clause_output(NativeRunResultError::Witness(error))
        }
        AnalyzeDocumentError::OutputAdmission(failure) => RunCause::clause_output(
            NativeRunResultError::Witness(CauseCodecError::IncompleteProjectionAdmission(failure)),
        ),
        AnalyzeDocumentError::IncompleteProjection(state) => {
            RunCause::clause_output(NativeRunResultError::IncompleteProjection(state))
        }
        AnalyzeDocumentError::IncompleteProjectionAllocation { requested } => {
            RunCause::clause_output(NativeRunResultError::Witness(
                CauseCodecError::IncompleteProjectionNative(
                    IncompleteProjectionNativeFailure::Allocation { requested },
                ),
            ))
        }
        AnalyzeDocumentError::IncompleteProjectionCapacity { requested } => {
            RunCause::clause_output(NativeRunResultError::Witness(
                CauseCodecError::IncompleteProjectionNative(
                    IncompleteProjectionNativeFailure::Capacity { requested },
                ),
            ))
        }
        AnalyzeDocumentError::Fault | AnalyzeDocumentError::TemporalSmtOutcome(_) => {
            RunCause::AnalyzeFault
        }
        AnalyzeDocumentError::Identity(error) => match super::identity_cause(error) {
            Ok(cause) => cause,
            Err(stop) => RunCause::NativeStop(stop),
        },
        AnalyzeDocumentError::RecordingPreparation(failure) => {
            RunCause::RecordingResultRead(AnalyzeReadError::RecordingPreparation(failure))
        }
    }
}

#[implements("FR-262-AC-14")]
pub(super) fn native_construction_shared_cause(
    outcome: std::sync::Arc<fsl_eval::simulation::model::ClauseOutcome>,
) -> RunCause {
    RunCause::NativeConstructionShared(outcome)
}

pub(super) fn native_construction_cause(
    outcome: fsl_eval::simulation::model::ClauseOutcome,
) -> RunCause {
    match outcome {
        fsl_eval::simulation::model::ClauseOutcome::Allocation {
            requested,
            location,
        } => RunCause::NativeConstruction {
            requested,
            location,
        },
        _ => RunCause::AnalyzeFault,
    }
}

/// FR-1048-AC-4: whether the package program of a selected loop-proof item
/// would refuse one of its repeats' proof expressions. It builds the whole
/// protocol and writes that refusal as a finished item with no fallback, so
/// the request stays with the source settlement, which runs the proof.
#[implements("FR-940-AC-65")]
fn package_loop_proofs_unreadable(
    bare: &fsl_package::BarePackage<'_>,
    items: Option<&[ItemSelection]>,
    route_ctx: &fsl_eval::context::EvalContext<'_>,
) -> std::result::Result<bool, RunCause> {
    use fsl_analyze::analyze::document::ItemKindSelection;
    use fsl_package::protocol_view::ControlOperation;
    use fsl_package::{AnalysisView, CheckedTerm, ProtocolProofKind};

    fn member<'a>(term: &'a CheckedTerm, selected: &str) -> Option<&'a CheckedTerm> {
        let terms = match term {
            CheckedTerm::Application { arguments, .. } => arguments,
            CheckedTerm::Aggregate { members, .. } => members,
            _ => return None,
        };
        terms.iter().find_map(|term| match term {
            CheckedTerm::Binding { name, value, .. } if &**name == selected => Some(&**value),
            _ => None,
        })
    }

    let mut unreadable = false;
    for item in items.into_iter().flatten() {
        let loop_item = item
            .temporal
            .as_ref()
            .and_then(|temporal| temporal.item_kind)
            .is_some_and(|kind| {
                matches!(
                    kind,
                    ItemKindSelection::LoopInvariant | ItemKindSelection::LoopTermination
                )
            });
        let Some(owner) = item
            .claim
            .as_deref()
            .and_then(|claim| claim.split("::").next())
            .filter(|_| loop_item)
        else {
            continue;
        };
        let form = match bare.protocol_execution_named(owner) {
            Ok(Some(form)) => form,
            Ok(None) => return Ok(true),
            Err(refusal) => {
                return Err(RunCause::AnalyzePackage {
                    code: fsl_foundation::Code::InvalidPackage,
                    cause: Some("established-invariant-broken".to_owned()),
                    pointer: None,
                    message: refusal.to_string(),
                });
            }
        };
        for control in form
            .controls
            .iter()
            .filter(|control| control.operation == ControlOperation::Repeat)
        {
            let Some(CheckedTerm::Aggregate { members, .. }) = member(&control.node.body, "proof")
            else {
                continue;
            };
            if members.is_empty() {
                continue;
            }
            let Some(key) = bare
                .node_key(
                    &control.node.node_id,
                    route_ctx.bounds(),
                    route_ctx.builder(),
                )
                .map_err(|stop| super::ctx_stop(route_ctx, stop))?
            else {
                return Err(RunCause::AnalyzePackage {
                    code: fsl_foundation::Code::InvalidPackage,
                    cause: Some("established-invariant-broken".to_owned()),
                    pointer: None,
                    message: "selected repeat has an admitted node identity".to_owned(),
                });
            };
            for kind in [ProtocolProofKind::Invariant, ProtocolProofKind::Variant] {
                if let Err(failure) =
                    bare.select_protocol_proof(&key, kind, route_ctx.bounds(), route_ctx.builder())
                {
                    if let Some(stop) = failure.stop() {
                        return Err(super::ctx_stop(route_ctx, stop.clone()));
                    }
                    match loop_proof_projection_requires_fallback(failure) {
                        Ok(()) => unreadable = true,
                        Err(failure) => {
                            let refusal = fsl_eval::simulation::model::PendingPackageForm::World(
                                Box::new(failure),
                            );
                            return Err(package_input_refusal(
                                refusal,
                                bare.package().name(),
                                |stop| super::ctx_stop(route_ctx, stop),
                            ));
                        }
                    }
                }
            }
        }
    }
    Ok(unreadable)
}

/// Only a typed projection refusal or an absent proof member keeps this item
/// with the source route; faults and all other selection failures are errors.
#[implements("FR-940-AC-65")]
fn loop_proof_projection_requires_fallback(
    failure: fsl_package::BareSelectionFailure,
) -> std::result::Result<(), fsl_package::BareSelectionFailure> {
    match failure {
        fsl_package::BareSelectionFailure::Unsupported(_)
        | fsl_package::BareSelectionFailure::Slot(
            fsl_package::SlotSelectionFailure::MissingMember { .. },
        ) => Ok(()),
        failure => Err(failure),
    }
}

#[cfg(test)]
mod loop_proof_projection_fallback_tests;

#[cfg(test)]
mod probability_policy_fallback_tests;
