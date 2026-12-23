// SPDX-License-Identifier: AGPL-3.0-or-later
//! The explicit driver process and native corpus/compiler adapters.

use fsl_semantics::check::capability_wire;
use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};
use std::process::Command;

use filament_checked::model::capability::Capability;
use filament_exact::{Cancel, Value as RuntimeValue};
use fsl_analyze::analyze::document::{
    resolve_items, ItemSelection, ResolvedItem, SubjectSelection,
};
use fsl_analyze::analyze::{AnalyzeLimits, DeadlineSupply, Engines, ItemForm, SubjectBinding};
use fsl_foundation::wire_format::WireFormat;
use fsl_foundation::{BackendId, SourceIdentity};
use fsl_replay::spine::{self, CheckedUnit, DependencyInput, ParseRequest};
use fsl_replay::value_check::{ValueCheckVerdict, ValueTarget};
use fsl_route::Registry;
use fsl_semantics::model::intake::ModelPackageInput;
use fsl_semantics::model::observation::DocumentProvision;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use super::{CandidateRecord, Entry, Item, Negotiated, Provider, Recheck, Settlement};
use crate::error::{Error, Result};
use crate::Outcome;
use fsl_qualification::qualification::{self as corpus, ConsumerType, InputKind, Vector};

pub(super) struct Driver {
    executable: PathBuf,
    registry: Registry,
    outcome_schema: jsonschema::JSONSchema,
}

fn refusal(message: impl Into<String>) -> Error {
    Error::QualificationRefusal(format!("backend-agreement: {}", message.into()))
}

impl Driver {
    pub(super) fn new(executable: &Path) -> Result<Self> {
        if !executable.is_absolute() {
            return Err(refusal("FSL must be an absolute executable path"));
        }
        let engines = Engines::fsl().map_err(|error| refusal(error.to_string()))?;
        let mut registry = Registry::new();
        for descriptor in engines.registrations() {
            registry
                .register(descriptor.clone())
                .map_err(|error| refusal(error.to_string()))?;
        }
        let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1)
            .map_err(|error| refusal(error.to_string()))?;
        let outcome_schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .compile(&schema)
            .map_err(|error| refusal(error.to_string()))?;
        Ok(Self {
            executable: executable.to_path_buf(),
            registry,
            outcome_schema,
        })
    }

    #[ix_trace_rs::string_edge]
    fn read_response(
        &self,
        item: &Item<'_>,
        backend: &BackendId,
        bytes: &[u8],
    ) -> Result<CandidateRecord> {
        let document: Value = serde_json::from_slice(bytes).map_err(|error| {
            refusal(format!(
                "{} emitted no analyze outcome: {error}",
                backend.as_str()
            ))
        })?;
        if let Err(mut errors) = self.outcome_schema.validate(&document) {
            let reason = errors
                .next()
                .map(|error| error.to_string())
                .unwrap_or_default();
            return Err(refusal(format!(
                "driver emitted an invalid outcome document: {reason}"
            )));
        }
        if document.get("format").and_then(Value::as_str) != Some(WireFormat::Outcome.as_str())
            || document.get("operation").and_then(Value::as_str) != Some("analyze")
        {
            return Err(refusal("driver emitted an unrelated outcome document"));
        }
        let [record] = document
            .get("items")
            .and_then(Value::as_array)
            .map(Vec::as_slice)
            .unwrap_or_default()
        else {
            return Err(refusal("driver did not return the one requested item"));
        };
        let bounds = filament_exact::Bounds::new(item.limits.value, Cancel::new());
        let context = agreement_context(&bounds, item.limits);
        let expected = item
            .claim
            .item
            .request_item_wire(&item.claim.subject, context.bounds(), context.builder())
            .map_err(|error| match error {
                fsl_analyze::analyze::document::RequestItemWireError::Stopped(stop) => {
                    match context.portable_stop(stop, None) {
                        Ok(record) => Error::QualificationStopped(record),
                        Err(stop) => refusal(format!(
                            "requested item encoding refused outside a stop: {stop:?}"
                        )),
                    }
                }
                error @ fsl_analyze::analyze::document::RequestItemWireError::Json(_) => {
                    refusal(format!("cannot encode requested item identity: {error:?}"))
                }
            })?;
        let echo = record
            .get("request")
            .ok_or_else(|| refusal("driver omitted the request echo"))?;
        if record.get("claim_name").and_then(Value::as_str) != Some(item.claim.claim_name.as_str())
            || record.get("request_index").and_then(Value::as_u64) != Some(0)
            || echo.get("request_index").and_then(Value::as_u64) != Some(0)
            || echo.get("claim") != expected.get("claim")
            || echo.get("kind") != expected.get("kind")
            || echo.get("extent") != expected.get("extent")
            || echo.get("backend").and_then(Value::as_str) != Some(backend.as_str())
        {
            return Err(refusal(
                "driver response does not match the requested claim, capability, extent, backend or single-item index",
            ));
        }
        let terminal = record
            .get("record")
            .ok_or_else(|| refusal("driver omitted the terminal record"))?;
        let disposition =
            if terminal.get("settled_by").and_then(Value::as_str) == Some("disposition") {
                match (
                    terminal.get("result").and_then(Value::as_str),
                    record.get("category").and_then(Value::as_str),
                ) {
                    (_, Some("refusal")) => Negotiated::InvalidRequest,
                    (Some("unsupported"), Some("unsupported")) => {
                        if terminal.pointer("/diagnostic/code").and_then(Value::as_str)
                            == Some("requires_bound")
                        {
                            Negotiated::RequiresBound
                        } else {
                            Negotiated::Unsupported
                        }
                    }
                    _ => {
                        return Err(refusal(
                            "driver returned an unrecognized negotiated disposition",
                        ));
                    }
                }
            } else {
                if terminal.get("backend").and_then(Value::as_str) != Some(backend.as_str()) {
                    return Err(refusal("driver's terminal record names another backend"));
                }
                Negotiated::Supported
            };
        Ok(CandidateRecord {
            backend: backend.as_str().to_owned(),
            disposition,
            record: Some(record.clone()),
            declared_domain: declared_domain(item)?,
            replay: None,
            not_compared: None,
        })
    }
}

impl Provider for Driver {
    fn registry(&self) -> &Registry {
        &self.registry
    }

    fn preflight(&self, backends: &[BackendId]) -> Result<()> {
        let output = Command::new(&self.executable)
            .arg("--version")
            .output()
            .map_err(|error| {
                refusal(format!(
                    "backends {backends:?}: tool {}: {error}",
                    self.executable.display()
                ))
            })?;
        if !output.status.success() || output.stdout.is_empty() {
            return Err(refusal(format!(
                "backends {backends:?}: tool {} did not report its version",
                self.executable.display()
            )));
        }
        Ok(())
    }

    #[ix_trace_rs::string_edge]
    fn execute(&self, item: &Item<'_>, backend: &BackendId) -> Result<CandidateRecord> {
        let mut request = item.request.clone();
        request["request"]["items"] = json!([{
            "claim": item.claim.claim_name,
            "kind": capability_wire(item.claim.item.kind),
            "backend": backend.as_str(),
        }]);
        let directory = tempfile::tempdir().map_err(|error| refusal(error.to_string()))?;
        let path = directory.path().join("analyze.json");
        fs::write(
            &path,
            serde_json::to_vec(&request).map_err(|error| refusal(error.to_string()))?,
        )
        .map_err(|error| refusal(error.to_string()))?;
        let mut command = Command::new(&self.executable);
        command.arg("analyze").arg(path).args(["--format", "json"]);
        for setting in item.overrides {
            command.args(["--limit", setting]);
        }
        let output = command
            .output()
            .map_err(|error| refusal(error.to_string()))?;
        self.read_response(item, backend, &output.stdout)
    }

    fn replay(&self, item: &Item<'_>, record: &CandidateRecord) -> Recheck {
        recheck(item, record)
    }
}

/// FR-448-AC-4: re-check a refutation by the resolved item's kind, never by
/// the payload a backend supplied. Each arm is one function over the same
/// `Recheck` vocabulary; a kind with no arm yet is a typed refusal, which the
/// gate leaves not compared and never counts as agreement.
#[implements("FR-448-AC-4", "FR-448-AC-9")]
fn recheck(item: &Item<'_>, record: &CandidateRecord) -> Recheck {
    match (&item.claim.item.kind, &item.claim.item.form) {
        (Capability::TemporalSatisfaction, Some(ItemForm::Temporal(form)))
            if super::model::is_model_formula(form) =>
        {
            super::model::recheck_model(item, form, record)
        }
        (Capability::TemporalSatisfaction, Some(ItemForm::Temporal(form)))
            if form.protocol.is_some() =>
        {
            super::protocol::recheck_protocol(item, form, record)
        }
        (Capability::TemporalSatisfaction, Some(ItemForm::Hybrid(_))) => {
            super::hybrid::recheck_hybrid(item, record)
        }
        // Undefined-evaluation and derived temporal items have no replay arm
        // yet; refuse them explicitly instead of treating their payload as a
        // model formula.
        (Capability::TemporalSatisfaction, _) => Recheck::Refused {
            code: "evaluator_unsupported".to_owned(),
            cause: "not-a-value-target".to_owned(),
        },
        _ => recheck_value(item, record),
    }
}

fn declared_domain(item: &Item<'_>) -> Result<Option<Vec<super::DomainBound>>> {
    use fsl_replay::value_check::ValueCheckSelection;
    let cancel = Cancel::new();
    let bounds = filament_exact::Bounds::new(item.limits.value, cancel);
    let context = agreement_context(&bounds, item.limits);
    let stopped = |stop| match context.portable_stop(stop, None) {
        Ok(record) => Error::QualificationStopped(record),
        Err(stop) => {
            refusal(format!("qualification operation refused outside a stop: {stop:?}"))
        }
    };
    let target = match ValueTarget::select(
        item.checked.package(),
        &item.claim.claim_name,
        &item.claim.item.claim,
        context.bounds(),
        context.builder(),
    ) {
        Ok(target) => target,
        Err(ValueCheckSelection::NoForm | ValueCheckSelection::MissingNode) => return Ok(None),
        Err(ValueCheckSelection::Stopped(stop)) => {
            return Err(Error::QualificationStopped(Box::new(stop)))
        }
        Err(ValueCheckSelection::Fault(fault)) => return Err(refusal(format!("{fault:?}"))),
    };
    let mut domains = Vec::new();
    for parameter in target.parameters() {
        if let fsl_replay::value_check::ParameterDomain::Integers(Some(interval)) =
            parameter.domain()
        {
            domains.push(super::DomainBound {
                parameter: fsl_foundation::node_wire::node_key_to_json(
                    &parameter.wire(),
                    context.bounds(),
                    context.builder(),
                )
                .map_err(stopped)?,
                lower: interval
                    .lower()
                    .to_decimal_text(context.bounds(), context.builder())
                    .map_err(stopped)?
                    .as_str()
                    .to_owned(),
                upper: interval
                    .upper()
                    .to_decimal_text(context.bounds(), context.builder())
                    .map_err(stopped)?
                    .as_str()
                    .to_owned(),
            });
        }
    }
    Ok((!domains.is_empty()).then_some(domains))
}

pub(super) fn agreement_context<'a>(
    bounds: &'a filament_exact::Bounds,
    limits: &fsl_replay::CallerLimits,
) -> fsl_eval::context::EvalContext<'a> {
    fsl_eval::context::EvalContext::route_root(
        bounds,
        filament_eval::StorageLimits {
            builder_bytes: limits.engines.storage[3],
            ..filament_eval::StorageLimits::default()
        },
        fsl_eval::context::StorageSettings {
            builder: "storage.builder_bytes",
            pending: "storage.pending_bytes",
        },
    )
}

fn recheck_value(item: &Item<'_>, record: &CandidateRecord) -> Recheck {
    let refused = |cause: &str| Recheck::Refused {
        code: "evaluator_unsupported".to_owned(),
        cause: cause.to_owned(),
    };
    let cancel = Cancel::new();
    let bounds = filament_exact::Bounds::new(item.limits.value, cancel);
    let mut context = agreement_context(&bounds, item.limits);
    let target = match ValueTarget::select(
        item.checked.package(),
        &item.claim.claim_name,
        &item.claim.item.claim,
        context.bounds(),
        context.builder(),
    ) {
        Ok(target) => target,
        Err(fsl_replay::value_check::ValueCheckSelection::Stopped(stop)) => {
            return recheck_stop_record(&stop)
        }
        Err(fsl_replay::value_check::ValueCheckSelection::Fault(fault)) => {
            return Recheck::Fault {
                detail: format!("{fault:?}"),
            };
        }
        Err(_) => return refused("not-a-value-target"),
    };
    let Some(counterexample) = record
        .record
        .as_ref()
        .and_then(|record| record.get("counterexample"))
    else {
        return Recheck::Inconclusive;
    };
    let assignments = match fsl_replay::read_assignment_counterexample(
        counterexample,
        context.bounds(),
        context.builder(),
    ) {
        Ok(Ok(assignments)) => assignments,
        Ok(Err(_)) => return refused("counterexample-not-assignments"),
        Err(stop) => return recheck_kernel_stop(stop),
    };
    let mut values = Vec::new();
    for parameter in target.parameters() {
        let Some(assignment) = assignments
            .iter()
            .find(|entry| entry.parameter == parameter.wire())
        else {
            return refused("witness-value-not-supported");
        };
        let value = match &assignment.value {
            fsl_replay::WitnessValue::Integer(value) => filament_exact::Integer::parse_canonical(
                &value.to_string(),
                context.bounds(),
                context.builder(),
            )
            .map(RuntimeValue::Integer),
            fsl_replay::WitnessValue::ExactInteger(value) => value
                .checked_copy(context.bounds(), context.builder())
                .map(RuntimeValue::Integer),
            fsl_replay::WitnessValue::Boolean(value) => Ok(RuntimeValue::Boolean(*value)),
            _ => return refused("witness-value-not-supported"),
        };
        match value {
            Ok(value) => values.push(value),
            Err(stop) => return recheck_kernel_stop(stop),
        }
    }
    match target.evaluate(&values, &mut context) {
        Ok(ValueCheckVerdict::Violated(expected)) => {
            match target.replay(&values, &expected, &mut context) {
                Ok(Ok(Some(_))) => Recheck::ReproducedWithEvaluatedWitness,
                Ok(Ok(None)) => Recheck::Inconclusive,
                Ok(Err(stop)) => recheck_replay_stop(stop),
                Err(fault) => Recheck::Fault {
                    detail: format!("{fault:?}"),
                },
            }
        }
        Ok(ValueCheckVerdict::Holds | ValueCheckVerdict::NotDecisive) => Recheck::Inconclusive,
        Ok(ValueCheckVerdict::Stopped(stop)) => recheck_replay_stop(stop),
        // The reference evaluation ran past `value_check.max_cases`: a typed
        // exhaustion naming that setting, not an undecided replay.
        Ok(ValueCheckVerdict::CaseLimit) => Recheck::Refused {
            code: "resource_exhausted".to_owned(),
            cause: fsl_replay::ModelCheckLimit::ValueCheckMaxCases
                .setting()
                .to_owned(),
        },
        Ok(_) => refused("replay-undecided"),
        Err(fault) => Recheck::Fault {
            detail: format!("{fault:?}"),
        },
    }
}

pub(super) fn recheck_kernel_stop(stop: filament_exact::Stop) -> Recheck {
    use filament_exact::{PhysicalStop, Stop};
    let (code, cause) = match stop {
        Stop::Cancelled { cause } => (
            "cancelled",
            fsl_foundation::stop_record::StopCause::from(cause).as_str(),
        ),
        Stop::ValueLimit { limit, .. } => (
            "resource_exhausted",
            fsl_foundation::stop_record::limit_setting(limit),
        ),
        Stop::Physical(PhysicalStop::WorkspaceLimit { class, .. }) => (
            "resource_exhausted",
            fsl_eval::simulation::ExpansionLimit::Storage(class).limit_name(),
        ),
        Stop::Physical(PhysicalStop::Allocation { .. }) => {
            ("resource_exhausted", "allocation-failed")
        }
        Stop::Physical(PhysicalStop::Capacity { .. }) => {
            ("resource_exhausted", "reservation-size-overflow")
        }
        Stop::Semantic(cause) => {
            return Recheck::Fault {
                detail: format!("{cause:?}"),
            }
        }
    };
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

fn recheck_replay_stop(stop: fsl_replay::outcome::Stop) -> Recheck {
    use fsl_replay::outcome::Stop;
    let (code, cause) = match stop {
        Stop::Cancelled(cause) => {
            return recheck_kernel_stop(filament_exact::Stop::Cancelled { cause })
        }
        Stop::Limit(limit) => ("stage_limit_exceeded", limit.setting().name()),
        Stop::Stopped(record) => return recheck_stop_record(&record),
    };
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

pub(super) fn recheck_stop_record(record: &fsl_foundation::stop_record::StopRecord) -> Recheck {
    use fsl_foundation::stop_record::StopCause;
    let (code, cause) = match record.cause {
        StopCause::Cancelled | StopCause::Deadline => ("cancelled", record.cause.as_str()),
        StopCause::StorageLimit => (
            "resource_exhausted",
            record.setting.unwrap_or(record.cause.as_str()),
        ),
        cause => (
            "stage_limit_exceeded",
            record.setting.unwrap_or(cause.as_str()),
        ),
    };
    Recheck::Refused {
        code: code.to_owned(),
        cause: cause.to_owned(),
    }
}

struct CompiledVector {
    vector: String,
    capability: String,
    checked: CheckedUnit,
    claims: Vec<fsl_analyze::analyze::document::ResolvedClaim>,
    request: Value,
    unresolved: Vec<Entry>,
    packages: ModelPackageInput,
    documents: DocumentProvision,
}

#[implements("FR-940-AC-77")]
#[implements("FR-224-AC-9")]
fn retain_resolution(
    vector: &Vector,
    resolved: Vec<ResolvedItem>,
) -> (
    Vec<fsl_analyze::analyze::document::ResolvedClaim>,
    Vec<Entry>,
) {
    let mut claims = Vec::new();
    let mut entries = Vec::new();
    let settled = |claim_name: Option<String>, mut record: Box<fsl_replay::TerminalRecord>| {
        let written = fsl_replay::OutcomeItem::from_terminal(&mut record);
        let failed =
            written.category() == filament_semantic_value::catalog::Category::InternalFailure;
        (
            record.request_index().get(),
            json!({"reason":"settled-before-negotiation","claim_name":claim_name,"record":written}),
            failed,
        )
    };
    for item in resolved {
        let (index, detail, tool_failure) = match item {
            ResolvedItem::SelectionStopped(stop, bound) => {
                let refusal =
                    fsl_analyze::analyze::AnalyzeRefusal::ProtocolSelection { stop, bound };
                let failure = json!({"diagnostics":refusal.document().diagnostics()});
                return (
                    Vec::new(),
                    vec![failed_vector(vector, Settlement::NotCompared, failure)],
                );
            }
            ResolvedItem::Claim(claim) => {
                claims.push(*claim);
                continue;
            }
            ResolvedItem::Settled {
                claim_name, record, ..
            } => settled(claim_name, record),
            ResolvedItem::SettledClaim { claim, record } => settled(Some(claim.claim_name), record),
            ResolvedItem::Simulation(item) => (
                item.index.get(),
                json!({"reason":"simulation-is-not-a-verification-item"}),
                false,
            ),
            ResolvedItem::Composition(mut item) => {
                let written = item
                    .settled
                    .as_mut()
                    .map(|record| fsl_replay::OutcomeItem::from_terminal(record));
                let failed = written.as_ref().is_some_and(|written| {
                    written.category()
                        == filament_semantic_value::catalog::Category::InternalFailure
                });
                (
                    item.claim.item.request_index.get(),
                    json!({"reason":"composition-replay-not-supported","claim_name":item.claim.claim_name,"record":written}),
                    failed,
                )
            }
        };
        entries.push(Entry {
            vector: vector.id.clone(),
            request_index: Some(index),
            capability: vector.capability_id.clone(),
            settlement: if tool_failure {
                Settlement::ToolFailure
            } else {
                Settlement::NotCompared
            },
            candidates: Vec::new(),
            failure: Some(detail),
        });
    }
    if claims.is_empty() && entries.is_empty() {
        entries.push(failed_vector(
            vector,
            Settlement::NotCompared,
            json!({"reason":"no-resolved-verification-item"}),
        ));
    }
    (claims, entries)
}

fn failed_vector(vector: &Vector, settlement: Settlement, failure: Value) -> Entry {
    Entry {
        vector: vector.id.clone(),
        request_index: None,
        capability: vector.capability_id.clone(),
        settlement,
        candidates: Vec::new(),
        failure: Some(failure),
    }
}

fn compile(
    vector: &Vector,
    root: &Path,
    limits: &fsl_replay::CallerLimits,
    registry: &Registry,
    items: Option<&[ItemSelection]>,
) -> std::result::Result<CompiledVector, Box<Entry>> {
    let mut inputs = Vec::new();
    for input in &vector.input.files {
        let path = fs::canonicalize(root.join(&input.path)).map_err(|error| {
            Box::new(failed_vector(
                vector,
                Settlement::ToolFailure,
                json!({"path":input.path,"io":error.to_string()}),
            ))
        })?;
        if !path.starts_with(root) {
            return Err(Box::new(failed_vector(
                vector,
                Settlement::ToolFailure,
                json!({"path":input.path,"io":"input escapes corpus root"}),
            )));
        }
        let bytes = fs::read(&path).map_err(|error| {
            Box::new(failed_vector(
                vector,
                Settlement::ToolFailure,
                json!({"path":input.path,"io":error.to_string()}),
            ))
        })?;
        inputs.push((input, path, bytes));
    }
    let sources = inputs
        .iter()
        .filter(|(input, _, _)| input.kind == InputKind::Source)
        .collect::<Vec<_>>();
    let [source] = sources.as_slice() else {
        return Err(Box::new(failed_vector(
            vector,
            Settlement::ToolFailure,
            json!({"input":"expected one source file"}),
        )));
    };
    let bounds = filament_exact::Bounds::new(limits.value, Cancel::new());
    let mut context = agreement_context(&bounds, limits);
    let source_identity = SourceIdentity::new("agent-ix", &source.0.path);
    let compile_error = |error: spine::FrontEndFailure| {
        use fsl_foundation::diagnostic::StageFailure;
        let settlement = match &error {
            StageFailure::Cancelled(_)
            | StageFailure::Stopped(_)
            | StageFailure::Limit(_)
            | StageFailure::LimitWithPayload(..) => Settlement::NotCompared,
            StageFailure::Fault(_) => Settlement::ToolFailure,
            StageFailure::Refused(_) | StageFailure::RefusedWithPayload(..) => {
                Settlement::NotCompiled
            }
        };
        let detail = match corpus::gate_front_end_failure(error) {
            Ok(actual) => actual,
            Err(error) => error,
        };
        Box::new(failed_vector(vector, settlement, detail))
    };
    let parsed = spine::parse(
        &ParseRequest {
            source: &source_identity,
            path: &source.0.path,
            bytes: &source.2,
        },
        limits.spine.source,
        bounds.cancel(),
    )
    .map_err(compile_error)?
    .into_value();
    let packages = fsl_model_intake::package_input(
        inputs
            .iter()
            .filter(|(input, _, _)| input.kind == InputKind::Model)
            .map(|(_, _, bytes)| bytes.as_slice()),
        context.bounds(),
        context.builder(),
    )
    .map_err(|error| {
        use fsl_semantics::model::intake::ReadFailure;
        let (settlement, detail) = match error {
            ReadFailure::Refused(refusal) => (
                Settlement::NotCompiled,
                json!({"model":format!("{refusal:?}")}),
            ),
            ReadFailure::Stopped(stop) => (
                Settlement::NotCompared,
                json!({"model": recheck_kernel_stop(stop)}),
            ),
        };
        Box::new(failed_vector(vector, settlement, detail))
    })?;
    let models = spine::select(
        &parsed,
        &packages,
        limits.spine.model,
        context.bounds(),
        context.builder(),
    )
    .map_err(compile_error)?
    .into_value();
    let checked = spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            source.0.path.clone(),
            &models,
            &DependencyInput::default(),
            limits.spine,
            context.bounds(),
            context.builder(),
        ),
    )
    .map_err(compile_error)?
    .into_value();
    let documents = DocumentProvision::default();
    let binding = SubjectBinding {
        universe_selectors: Vec::new(),
        packages: &packages,
        snapshots: &documents,
        initial: Vec::new(),
        universes: Vec::new(),
    };
    let subject = SubjectSelection::default_over(&documents);
    let resolved = resolve_items(
        checked.package(),
        &subject,
        items,
        registry,
        &[checked.source().reference().clone()],
        &binding,
        &AnalyzeLimits::published(DeadlineSupply::Unbounded),
        &mut context,
    );
    let (claims, unresolved) = retain_resolution(vector, resolved);
    let models = inputs.iter().filter(|(input,_,_)| input.kind == InputKind::Model).map(|(input,path,_)| json!({"format":"semantic-ir/2.0.0","source":{"file":path,"authority":"agent-ix","identity":input.path,"document":input.path,"formal_revision":1}})).collect::<Vec<_>>();
    let request = json!({"format":WireFormat::AnalyzeRequest.as_str(),"request":{
        "program":{"source":{"file":source.1,"authority":"agent-ix","identity":source.0.path,"document":source.0.path,"formal_revision":1}},"models":models,
    }});
    Ok(CompiledVector {
        vector: vector.id.clone(),
        capability: vector.capability_id.clone(),
        checked,
        claims,
        request,
        unresolved,
        packages,
        documents,
    })
}

fn panic_detail(payload: Box<dyn std::any::Any + Send>) -> String {
    payload
        .downcast_ref::<String>()
        .cloned()
        .or_else(|| {
            payload
                .downcast_ref::<&str>()
                .map(|message| (*message).to_owned())
        })
        .unwrap_or_else(|| "backend operation panicked with a non-text payload".to_owned())
}

pub(super) fn execute(operands: &[OsString], provider: &dyn Provider) -> Result<Outcome> {
    execute_with_items(operands, provider, &std::collections::BTreeMap::new())
}

pub(super) fn execute_with_items(
    operands: &[OsString],
    provider: &dyn Provider,
    items: &std::collections::BTreeMap<String, Vec<ItemSelection>>,
) -> Result<Outcome> {
    if items.values().flatten().any(|item| item.backend.is_some()) {
        return Err(refusal("item selection must leave the backend unnamed"));
    }
    let fspec = crate::published_fspec::directory("proposals/");
    let prepared = corpus::prepare(fspec.path(), operands)?;
    if items.keys().any(|id| {
        !prepared
            .corpus
            .vectors
            .iter()
            .any(|vector| &vector.id == id)
    }) {
        return Err(refusal("item selection names an unknown corpus vector"));
    }
    let mut compiled = Vec::new();
    let mut entries = Vec::new();
    for vector in &prepared.corpus.vectors {
        if !prepared.scope_ids.contains(&vector.capability_id)
            || !vector
                .applicability
                .consumer_types
                .contains(&ConsumerType::Language)
        {
            continue;
        }
        // The audit boundary records a panic and continues with a fresh vector;
        // it never repairs compiler state or reuses a partial result.
        match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            compile(
                vector,
                &prepared.corpus_root,
                &prepared.limits,
                provider.registry(),
                items.get(&vector.id).map(Vec::as_slice),
            )
        })) {
            Ok(Ok(vector)) => compiled.push(vector),
            Ok(Err(entry)) => entries.push(*entry),
            Err(payload) => entries.push(failed_vector(
                vector,
                Settlement::ToolFailure,
                json!({"panic":panic_detail(payload)}),
            )),
        }
    }
    let backends = compiled
        .iter()
        .flat_map(|vector| &vector.claims)
        .filter(|claim| claim.item.candidates.len() >= 2)
        .flat_map(|claim| {
            claim
                .item
                .candidates
                .iter()
                .map(|candidate| candidate.id().clone())
        })
        .collect::<BTreeSet<_>>();
    if backends.is_empty() {
        return Err(refusal("no-comparable-item"));
    }
    provider.preflight(&backends.into_iter().collect::<Vec<_>>())?;
    for vector in compiled {
        entries.extend(vector.unresolved);
        for claim in &vector.claims {
            let item = Item {
                checked: &vector.checked,
                claim,
                request: &vector.request,
                limits: &prepared.limits,
                overrides: &prepared.args.limits,
                packages: &vector.packages,
                documents: &vector.documents,
            };
            let mut candidates = Vec::new();
            let mut failure = None;
            if claim.item.candidates.len() < 2 {
                entries.push(Entry {
                    vector: vector.vector.clone(),
                    request_index: Some(claim.item.request_index.get()),
                    capability: vector.capability.clone(),
                    settlement: Settlement::NotCompared,
                    candidates: Vec::new(),
                        failure: Some(json!({"reason":"fewer-than-two-candidates","candidates":claim.item.candidates.iter().map(|candidate| candidate.id().as_str()).collect::<Vec<_>>()})),
                });
                continue;
            }
            for backend in &claim.item.candidates {
                match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                    provider.execute(&item, backend.id())
                })) {
                    Ok(Ok(mut candidate)) => {
                        if candidate.record.as_ref().is_some_and(|record| {
                            record
                                .pointer("/record/result")
                                .or_else(|| record.get("result"))
                                == Some(&json!("refuted"))
                        }) {
                            candidate.replay = Some(
                                match std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
                                    provider.replay(&item, &candidate)
                                })) {
                                    Ok(replay) => replay,
                                    Err(payload) => Recheck::Fault {
                                        detail: panic_detail(payload),
                                    },
                                },
                            );
                        }
                        candidates.push(candidate);
                    }
                    Ok(Err(error)) => {
                        failure = Some(
                            json!({"backend":backend.id().as_str(),"failure":error.to_string()}),
                        )
                    }
                    Err(payload) => {
                        failure = Some(
                            json!({"backend":backend.id().as_str(),"panic":panic_detail(payload)}),
                        )
                    }
                }
            }
            let bounds = filament_exact::Bounds::new(prepared.limits.value, Cancel::new());
            let context = agreement_context(&bounds, &prepared.limits);
            let mut settlement =
                super::compare(&mut candidates, context.bounds(), context.builder())
                    .map_err(|stop| match context.portable_stop(stop, None) {
                        Ok(record) => Error::QualificationStopped(record),
                        Err(stop) => {
                            refusal(format!(
                                "qualification comparison refused outside a stop: {:?}",
                                stop
                            ))
                        }
                    })?;
            if failure.is_some() && settlement != Settlement::Conflict {
                settlement = Settlement::ToolFailure;
            }
            entries.push(Entry {
                vector: vector.vector.clone(),
                request_index: Some(claim.item.request_index.get()),
                capability: vector.capability.clone(),
                settlement,
                candidates,
                failure,
            });
        }
    }
    super::report(entries, prepared.args.text)
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;

    use fsl_analyze::analyze::document::{
        OverSelection, ProtocolSelection, ReferenceSelection, RoleSelection, TemporalSelection,
    };
    use ix_trace_rs::trace;

    fn compare(candidates: &mut [CandidateRecord]) -> Settlement {
        let limits = fsl_replay::CallerLimits::default();
        let bounds = filament_exact::Bounds::new(limits.value, Cancel::new());
        let mut context = agreement_context(&bounds, &limits);
        super::super::compare(candidates, context.bounds(), context.builder())
            .expect("test comparison stays within default bounds")
    }

    const REFUTED: &[u8] =
        include_bytes!("../../tests/fixtures/backend-agreement-native-refuted.json");
    const UNSUPPORTED: &[u8] =
        include_bytes!("../../tests/fixtures/backend-agreement-native-unsupported.json");

    fn with_item(test: impl FnOnce(&Driver, &Item<'_>)) {
        let directory = tempfile::tempdir().unwrap();
        fs::write(directory.path().join("source.native"),
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Claim using v(x: Int[0,10]): Boolean pure { x < 0 }\n").unwrap();
        let vector: Vector = serde_json::from_value(json!({
            "id":"native", "capability_id":"V1-TOOL-004", "class":"positive",
            "subject":{"consumer_type":"language","operation":"compile"},
            "applicability":{"consumer_types":["language"]},
            "input":{"files":[{"kind":"source","path":"source.native"}]},
            "expected":{"disposition":"value","value":{}}
        }))
        .unwrap();
        let driver = Driver::new(Path::new("/unused/fsl")).unwrap();
        let limits = fsl_replay::CallerLimits::default();
        let root = directory.path().canonicalize().unwrap();
        let compiled = compile(&vector, &root, &limits, driver.registry(), None).unwrap();
        // This decoder fixture is an explicit native analyze request. A pure
        // Boolean function has no automatic scalar proof obligation.
        let documents = DocumentProvision::default();
        let packages = fsl_semantics::model::intake::ModelPackageInput::default();
        let subject = SubjectSelection::default_over(&documents);
        let binding = SubjectBinding {
            universe_selectors: Vec::new(),
            packages: &packages,
            snapshots: &documents,
            initial: Vec::new(),
            universes: Vec::new(),
        };
        let selection = [fsl_analyze::analyze::document::ItemSelection {
            claim: Some("Claim".to_owned()),
            kind: Some("value-validity".to_owned()),
            ..Default::default()
        }];
        let bounds = filament_exact::Bounds::new(limits.value, Cancel::new());
        let mut context = agreement_context(&bounds, &limits);
        let mut resolved = resolve_items(
            compiled.checked.package(),
            &subject,
            Some(&selection),
            driver.registry(),
            &[compiled.checked.source().reference().clone()],
            &binding,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &mut context,
        );
        assert_eq!(resolved.len(), 1, "the native request names one claim");
        let Some(ResolvedItem::Claim(claim)) = resolved.pop() else {
            panic!("the explicitly requested Boolean claim resolves")
        };
        let item = Item {
            checked: &compiled.checked,
            claim: &claim,
            request: &compiled.request,
            limits: &limits,
            overrides: &[],
            packages: &packages,
            documents: &documents,
        };
        test(&driver, &item);
    }

    const COUNTER_SOURCE: &[u8] =
        include_bytes!("../../../fsl-conformance/cases/counter-step.native");
    const COUNTER_PACKAGE: &[u8] =
        include_bytes!("../../../fsl-conformance/cases/counter-step-package.json");
    const COUNTER_START: &[u8] =
        include_bytes!("../../../fsl-conformance/cases/counter-step-v0.json");

    const PROTOCOL_COUNTER_SOURCE: &[u8] = br#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile t0 = "filament.temporal.infinite-trace/v1";
profile pp = "filament.protocol.finite-global/v1";
model M = "test/counter-step";
protocol Flow using pp over (c: M::Counter) on origin {
    role R on M::Counter;
    role S on M::Counter;
    channel Msg from R to S carries Boolean ordering unordered delivery exactly-once-premise capacity symbolic(Bound) overflow block;
    run sequence Main { }
    finish End as (done: Boolean) { true };
}
temporal P using t0 over (c: M::Counter) clock "model-steps" on origin {
    always holds(c.value < 0)
}
"#;

    /// The counter model whose clause `P` is broken at value 2, compiled by the
    /// gate's own spine and resolved over its default subject, with the one
    /// real counterexample the model checker finds for it.
    fn with_model_item(
        limits: fsl_replay::CallerLimits,
        test: impl FnOnce(&Driver, &Item<'_>, Value),
    ) {
        let fixture_limits = fsl_replay::CallerLimits::default();
        let bounds = filament_exact::Bounds::new(fixture_limits.value, Cancel::new());
        let cancel = bounds.cancel();
        let mut context = agreement_context(&bounds, &fixture_limits);
        let identity = SourceIdentity::new("agent-ix", "counter-step.native");
        let parsed = spine::parse(
            &ParseRequest {
                source: &identity,
                path: "counter-step.native",
                bytes: COUNTER_SOURCE,
            },
            limits.spine.source,
            cancel,
        )
        .unwrap()
        .into_value();
        let packages =
            fsl_model_intake::package_input([COUNTER_PACKAGE], &bounds, context.builder()).unwrap();
        let models = spine::select(
            &parsed,
            &packages,
            limits.spine.model,
            &bounds,
            context.builder(),
        )
        .unwrap()
        .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "counter-step.native".to_owned(),
                &models,
                &DependencyInput::default(),
                limits.spine,
                &bounds,
                context.builder(),
            ),
        )
        .unwrap()
        .into_value();
        let mut documents = DocumentProvision::default();
        documents.insert(
            fsl_semantics::model::observation::document_reference(COUNTER_START).unwrap(),
            COUNTER_START.to_vec(),
        );
        let driver = Driver::new(Path::new("/unused/fsl")).unwrap();
        let subject = SubjectSelection::default_over(&documents);
        let binding = subject.binding(&packages, &documents);
        let selection = [fsl_analyze::analyze::document::ItemSelection {
            claim: Some("P".to_owned()),
            kind: Some("temporal-satisfaction".to_owned()),
            ..Default::default()
        }];
        let mut resolve_claim = || {
            let mut resolved = resolve_items(
                checked.package(),
                &subject,
                Some(&selection),
                driver.registry(),
                &[checked.source().reference().clone()],
                &binding,
                &AnalyzeLimits::published(DeadlineSupply::Unbounded),
                &mut context,
            );
            assert_eq!(resolved.len(), 1, "the request names one clause");
            let Some(ResolvedItem::Claim(claim)) = resolved.pop() else {
                panic!("the clause resolves")
            };
            claim
        };
        let claim = resolve_claim();
        let Some(ItemForm::Temporal(form)) = resolve_claim().item.form else {
            panic!("a clause resolves with its temporal form")
        };
        // The checker's own counterexample, as a backend writes it.
        let provision = fsl_analyze::analyze::SourceProvision::single(
            checked.source().reference(),
            checked.source().text().as_bytes(),
        );
        let clause = fsl_analyze::analyze::ClauseSubject::from_provision(
            &fsl_analyze::analyze::RunInput::source(checked.package()),
            binding.clone(),
            AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &provision,
            &claim.item.claim,
            fsl_analyze::analyze::ClauseExplorationLimits {
                limits: form.limits.limits,
                max_depth: form.max_depth,
                max_candidates: form.max_candidates,
            },
            form.proof_bounds
                .iter()
                .map(|bound| bound.checked_copy(&bounds, context.builder()))
                .collect::<std::result::Result<Vec<_>, _>>()
                .expect("the fixture proof bounds fit the current context"),
        )
        .unwrap()
        .configured(form);
        let mut engines = Engines::default();
        engines
            .with(fsl_analyze::analyze::Engine::model_check().unwrap())
            .unwrap();
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                // This output owner builds the fixture counterexample; the
                // caller limit under test is applied later by Driver::replay.
                projected_nodes: fixture_limits.spine.package.emit().projected_nodes,
            },
        );
        let records = fsl_analyze::analyze::analyze_items(
            &engines,
            vec![clause.item(fsl_foundation::RequestIndex::new(0))],
            cancel,
            &context,
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_owner,
        )
        .expect("the caller-funded model analysis settles");
        let (_, found) = fsl_analyze::analyze::split_records(records, checked.package(), &context);
        let wire = found[0]
            .wire
            .clone()
            .expect("the found counterexample is spelled");
        let item = Item {
            checked: &checked,
            claim: &claim,
            request: &Value::Null,
            limits: &limits,
            overrides: &[],
            packages: &packages,
            documents: &documents,
        };
        test(&driver, &item, wire);
    }

    fn with_protocol_item(test: impl FnOnce(&Driver, &Item<'_>, Value)) {
        let limits = fsl_replay::CallerLimits::default();
        let bounds = filament_exact::Bounds::new(limits.value, Cancel::new());
        let mut context = agreement_context(&bounds, &limits);
        let identity = SourceIdentity::new("agent-ix", "protocol-counter.native");
        let parsed = spine::parse(
            &ParseRequest {
                source: &identity,
                path: "protocol-counter.native",
                bytes: PROTOCOL_COUNTER_SOURCE,
            },
            limits.spine.source,
            bounds.cancel(),
        )
        .unwrap()
        .into_value();
        let packages =
            fsl_model_intake::package_input([COUNTER_PACKAGE], &bounds, context.builder()).unwrap();
        let models = spine::select(
            &parsed,
            &packages,
            limits.spine.model,
            &bounds,
            context.builder(),
        )
        .unwrap()
        .into_value();
        let checked = spine::check(
            &parsed,
            fsl_replay::spine::UnitCheckOptions::new(
                "protocol-counter.native".to_owned(),
                &models,
                &DependencyInput::default(),
                limits.spine,
                &bounds,
                context.builder(),
            ),
        )
        .unwrap()
        .into_value();
        let mut documents = DocumentProvision::default();
        documents.insert(
            fsl_semantics::model::observation::document_reference(COUNTER_START).unwrap(),
            COUNTER_START.to_vec(),
        );
        let mut subject = SubjectSelection::default_over(&documents);
        subject.protocol = Some(ProtocolSelection {
            protocol: "Flow".to_owned(),
            over: Some(OverSelection {
                reference: ReferenceSelection {
                    population: fsl_semantics::model::key::PopulationKey::decode(
                        "ix://test/counter-step/counters".to_owned(),
                    ),
                    key: "c1".to_owned(),
                },
            }),
            roles: BTreeMap::from([
                (
                    "R".to_owned(),
                    RoleSelection {
                        kind: "model-binding".to_owned(),
                        selection: "test/counter-step".to_owned(),
                        expected_role_spec: None,
                        selected_scope: None,
                        quire_assignment: None,
                    },
                ),
                (
                    "S".to_owned(),
                    RoleSelection {
                        kind: "model-binding".to_owned(),
                        selection: "test/counter-step".to_owned(),
                        expected_role_spec: None,
                        selected_scope: None,
                        quire_assignment: None,
                    },
                ),
            ]),
            capacities: BTreeMap::from([("Bound".to_owned(), "1".to_owned())]),
        });
        let driver = Driver::new(Path::new("/unused/fsl")).unwrap();
        let binding = subject.binding(&packages, &documents);
        let selection = [ItemSelection {
            claim: Some("P".to_owned()),
            kind: Some("temporal-satisfaction".to_owned()),
            temporal: Some(TemporalSelection {
                subject: Some(subject.clone()),
                ..Default::default()
            }),
            ..Default::default()
        }];
        let mut resolved = resolve_items(
            checked.package(),
            &subject,
            Some(&selection),
            driver.registry(),
            &[checked.source().reference().clone()],
            &binding,
            &AnalyzeLimits::published(DeadlineSupply::Unbounded),
            &mut context,
        );
        assert_eq!(resolved.len(), 1, "the protocol request names one claim");
        let Some(ResolvedItem::Claim(claim)) = resolved.pop() else {
            panic!("the protocol formula resolves")
        };
        let Some(ItemForm::Temporal(form)) = &claim.item.form else {
            panic!("the protocol formula has a temporal form")
        };
        assert!(
            form.protocol.is_some(),
            "the selected protocol is bound: {:?}",
            form.protocol
        );
        let protocol_binding = form
            .protocol
            .as_ref()
            .expect("the temporal item selected a protocol");
        let over_binding = protocol_binding
            .over
            .as_ref()
            .expect("the protocol fixture binds its over reference");
        let over_population = binding
            .universes
            .iter()
            .find(|universe| universe.population.node == over_binding.0)
            .expect("the protocol over population is in the subject universe")
            .population
            .clone();
        let over = fsl_eval::model_subject::ModelInstance {
            population: over_population,
            key: over_binding.1.clone(),
        };
        let simulation = fsl_eval::simulation::model::ModelSimulationRequest {
            input: fsl_eval::simulation::model::ModelCheckInput::source(checked.package()),
            packages: &packages,
            snapshots: &documents,
            initial: binding.initial.clone(),
            universes: binding.universes.clone(),
            limits: fsl_eval::simulation::model::SubjectRunLimits {
                normalization: limits.spine.model,
                observation: limits.observation,
                expansion: fsl_eval::simulation::model::ExpansionLimits {
                    max_candidates: form.max_candidates,
                },
                emit: limits.spine.package.emit(),
            },
        };
        let system =
            fsl_eval::simulation::model::ModelSystem::new(simulation.clone(), &mut context)
                .unwrap();
        let clause = checked
            .package()
            .checked()
            .temporal_clauses()
            .iter()
            .find(|clause| {
                clause.identity() == claim.item.claim.node()
                    && clause.claim() == claim.item.claim.origin()
            })
            .expect("the selected temporal clause is in the checked package");
        let letters = system
            .clause_letters_with_identity(clause, system.identity_limits(), &context)
            .expect("the protocol formula has usable letters");
        let protocol = checked
            .package()
            .checked()
            .protocol(&protocol_binding.protocol)
            .expect("the selected protocol is in the checked package");
        let memory = fsl_eval::simulation::protocol::ResolvedMemory::resolve(
            protocol,
            &protocol_binding.memory,
        )
        .expect("the protocol memory selection resolves");
        let protocol_subject = fsl_eval::model_subject::ProtocolSubject {
            model: fsl_eval::model_subject::ModelSubject {
                simulation: simulation.clone(),
                proof_bounds: form
                    .proof_bounds
                    .iter()
                    .map(|bound| bound.checked_copy(&bounds, context.builder()))
                    .collect::<std::result::Result<Vec<_>, _>>()
                    .expect("the fixture proof bounds fit the current context"),
            },
            protocol: protocol_binding.protocol.clone(),
            over: over.clone(),
            roles: protocol_binding.roles.clone(),
            capacities: protocol_binding.capacities.clone(),
            memory: memory.clone(),
        };
        let outcome = fsl_analyze::model_check::check_protocol(
            fsl_analyze::model_check::ProtocolCheckRequest {
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
                workers: 1,
                temporal_clock_selections: &[],
                subject: protocol_subject,
                item: fsl_replay::ModelCheckItem::Clause {
                    clause: clause.clause(),
                    letters: &letters,
                },
                constraint: None,
                max_depth: form.max_depth,
                max_store_buffer: form.max_store_buffer,
                max_messages: form.max_messages,
                max_live_instances: form.max_live_instances,
                limits: form.limits,
                ignore_memory_constraints: false,
            },
            &mut context,
        )
        .expect("the protocol subject checks");
        let fsl_replay::ModelCheckOutcome::Violated { counterexample, .. } = outcome else {
            panic!("the false protocol formula is refuted: {outcome:?}")
        };
        let over_reference = fsl_eval::simulation::protocol::over_reference(
            simulation.clone(),
            &protocol_binding.protocol,
            &over,
            &mut context,
        )
        .expect("the protocol over reference resolves")
        .expect("the fixture supplies the selected protocol object");
        let wire = fsl_replay::protocol_temporal_wire(
            &counterexample,
            &fsl_replay::outcome::ProtocolWire {
                protocol: protocol_binding.protocol.clone(),
                over: over_reference,
                roles: protocol_binding
                    .roles
                    .iter()
                    .map(|role| (role.role.clone(), role.model.clone()))
                    .collect(),
                capacities: protocol_binding
                    .capacities
                    .iter()
                    .map(|capacity| (capacity.name.clone(), capacity.value))
                    .collect(),
                max_live_instances: form.max_live_instances,
            },
            Some(&claim.item.claim),
        )
        .expect("the protocol counterexample is spelled");
        let item = Item {
            checked: &checked,
            claim: &claim,
            request: &Value::Null,
            limits: &limits,
            overrides: &[],
            packages: &packages,
            documents: &documents,
        };
        test(&driver, &item, wire);
    }

    fn refuted(backend: &str, counterexample: Value) -> CandidateRecord {
        CandidateRecord {
            backend: backend.to_owned(),
            disposition: Negotiated::Supported,
            record: Some(json!({
                "category": "violation",
                "record": {"result": "refuted", "settled_by": "engine", "backend": backend},
                "counterexample": counterexample,
            })),
            declared_domain: None,
            replay: None,
            not_compared: None,
        }
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1", "FR-448-AC-4")]
    #[implements("FR-448-AC-1", "FR-448-AC-4")]
    fn a_model_item_refuted_by_two_backends_is_reproduced_and_agrees() {
        with_model_item(fsl_replay::CallerLimits::default(), |driver, item, wire| {
            let mut backends = ["en-1", "other"].map(|name| {
                let mut candidate = refuted(name, wire.clone());
                candidate.replay = Some(driver.replay(item, &candidate));
                candidate
            });
            for candidate in &backends {
                assert_eq!(
                    candidate.replay,
                    Some(Recheck::ReproducedWithEvaluatedWitness),
                    "{wire}"
                );
            }
            assert_eq!(compare(&mut backends), Settlement::Agree);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1", "FR-448-AC-4")]
    #[implements("FR-448-AC-1", "FR-448-AC-4")]
    fn a_protocol_item_reproduces_and_rejects_a_tampered_capacity() {
        with_protocol_item(|driver, item, wire| {
            assert_eq!(
                wire.pointer("/subject/capacities/Bound"),
                Some(&json!("1")),
                "the native counterexample carries the bound capacity: {wire}"
            );
            let mut honest = ["en-1", "other"].map(|name| {
                let mut candidate = refuted(name, wire.clone());
                candidate.replay = Some(driver.replay(item, &candidate));
                candidate
            });
            for candidate in &honest {
                assert_eq!(
                    candidate.replay,
                    Some(Recheck::ReproducedWithEvaluatedWitness),
                    "{wire}"
                );
            }
            assert_eq!(compare(&mut honest), Settlement::Agree);

            let mut tampered = wire.clone();
            tampered["subject"]["capacities"]["Bound"] = json!("2");
            let mut honest = refuted("en-1", wire);
            honest.replay = Some(driver.replay(item, &honest));
            let mut forged = refuted("other", tampered);
            forged.replay = Some(driver.replay(item, &forged));
            assert_eq!(honest.replay, Some(Recheck::ReproducedWithEvaluatedWitness));
            assert_eq!(forged.replay, Some(Recheck::Inconclusive));
            let mut pair = [honest, forged];
            assert_eq!(compare(&mut pair), Settlement::Conflict);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-4")]
    #[implements("FR-448-AC-4")]
    fn a_tampered_post_state_does_not_reproduce_and_the_item_conflicts() {
        with_model_item(fsl_replay::CallerLimits::default(), |driver, item, wire| {
            let mut tampered = wire.clone();
            let steps = tampered["prefix"].as_array_mut().expect("a finite prefix");
            assert!(steps.len() >= 2, "{wire}");
            // Two steps swap their post-states: each is a real state, but no
            // longer the one its step reaches.
            let (first, last) = (0, steps.len() - 1);
            let held = steps[first]["post_state"].clone();
            steps[first]["post_state"] = steps[last]["post_state"].clone();
            steps[last]["post_state"] = held;
            assert_ne!(tampered, wire);
            let mut honest = refuted("en-1", wire);
            honest.replay = Some(driver.replay(item, &honest));
            let mut forged = refuted("other", tampered);
            forged.replay = Some(driver.replay(item, &forged));
            assert_eq!(honest.replay, Some(Recheck::ReproducedWithEvaluatedWitness));
            assert!(
                matches!(
                    forged.replay,
                    Some(Recheck::Inconclusive | Recheck::Refused { .. })
                ),
                "{:?}",
                forged.replay
            );
            let mut pair = [honest, forged];
            assert_ne!(compare(&mut pair), Settlement::Agree);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-9")]
    #[implements("FR-448-AC-9")]
    fn a_zero_value_limit_refuses_the_replay_and_the_item_is_not_compared() {
        let mut limits = fsl_replay::CallerLimits::default();
        limits.value.value_occurrences = 0;
        with_model_item(limits, |driver, item, wire| {
            let mut backends = ["en-1", "other"].map(|name| {
                let mut candidate = refuted(name, wire.clone());
                candidate.replay = Some(driver.replay(item, &candidate));
                candidate
            });
            for candidate in &backends {
                assert!(
                    matches!(&candidate.replay, Some(Recheck::Refused { .. })),
                    "{:?}",
                    candidate.replay
                );
            }
            assert_eq!(compare(&mut backends), Settlement::NotCompared);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-1", "FR-448-AC-2", "FR-448-AC-4")]
    fn native_driver_items_use_the_authoritative_category_and_replay() {
        with_item(|driver, item| {
            let document: Value = serde_json::from_slice(REFUTED).unwrap();
            let backend = BackendId::new("value-checker");
            let mut refutation = driver.read_response(item, &backend, REFUTED).unwrap();
            assert_eq!(refutation.record.as_ref().unwrap(), &document["items"][0]);
            assert!(refutation
                .record
                .as_ref()
                .unwrap()
                .pointer("/record/category")
                .is_none());
            assert!(refutation
                .record
                .as_ref()
                .unwrap()
                .pointer("/record/request_index")
                .is_none());
            refutation.replay = Some(driver.replay(item, &refutation));
            assert_eq!(
                refutation.replay,
                Some(Recheck::ReproducedWithEvaluatedWitness)
            );
            let mut agreeing = [refutation.clone(), refutation.clone()];
            assert_eq!(compare(&mut agreeing), Settlement::Agree);

            let mut wrong_proof = refutation.clone();
            let record = wrong_proof.record.as_mut().unwrap();
            record["category"] = json!("success");
            record["record"]["result"] = json!("proved");
            record["record"]["basis"] = json!({"type":"exhaustive"});
            record.as_object_mut().unwrap().remove("counterexample");
            wrong_proof.replay = None;
            let mut conflicting = [refutation, wrong_proof];
            assert_eq!(compare(&mut conflicting), Settlement::Conflict);

            let unsupported = driver
                .read_response(item, &BackendId::new("en-1"), UNSUPPORTED)
                .unwrap();
            assert_eq!(unsupported.disposition, Negotiated::Unsupported);
            let mut uncomparable = [unsupported, conflicting[1].clone()];
            assert_eq!(compare(&mut uncomparable), Settlement::NotCompared);
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-2", "FR-448-AC-5")]
    fn native_driver_rejects_foreign_claims_capabilities_extents_and_indices() {
        with_item(|driver, item| {
            let original: Value = serde_json::from_slice(REFUTED).unwrap();
            for (pointer, replacement) in [
                ("/items/0/claim_name", json!("OtherClaim")),
                ("/items/0/request/claim/node/package", json!("foreign")),
                ("/items/0/request/kind", json!("operation-contract")),
                (
                    "/items/0/request/extent",
                    json!({"classification":"unbounded","finite_bound_available":true}),
                ),
                ("/items/0/request_index", json!(1)),
                ("/items/0/request/request_index", json!(1)),
                ("/items/0/request/backend", json!("other-backend")),
                ("/items/0/record/backend", json!("other-backend")),
            ] {
                let mut document = original.clone();
                *document.pointer_mut(pointer).unwrap() = replacement;
                assert!(
                    driver
                        .read_response(
                            item,
                            &BackendId::new("value-checker"),
                            &serde_json::to_vec(&document).unwrap()
                        )
                        .is_err(),
                    "accepted a changed identity at {pointer}"
                );
            }
        });
    }

    #[test]
    #[trace("TC-1193", "FR-448-AC-8")]
    fn already_settled_resolution_records_are_retained() {
        let vector: Vector = serde_json::from_value(json!({
            "id":"settled", "capability_id":"V1-TOOL-004", "class":"positive",
            "subject":{"consumer_type":"language","operation":"compile"},
            "applicability":{"consumer_types":["language"]},"input":{"files":[]},
            "expected":{"disposition":"value","value":{}}
        }))
        .unwrap();
        let record = fsl_replay::TerminalRecord::disposition_invalid_request(
            fsl_foundation::RequestIndex::new(7),
            filament_semantic_value::catalog::CatalogCode::new(
                "invalid_capability",
                "unknown-claim",
            ),
            serde_json::Map::new(),
        );
        let (claims, entries) = retain_resolution(
            &vector,
            vec![ResolvedItem::Settled {
                claim_name: Some("Absent".into()),
                scoped: false,
                record: Box::new(record),
            }],
        );
        assert!(claims.is_empty());
        assert_eq!(entries.len(), 1);
        assert_eq!(entries[0].request_index, Some(7));
        assert_eq!(entries[0].settlement, Settlement::NotCompared);
        assert_eq!(
            entries[0].failure.as_ref().unwrap()["record"]["diagnostic"]["code"],
            "invalid_capability"
        );
    }
}
