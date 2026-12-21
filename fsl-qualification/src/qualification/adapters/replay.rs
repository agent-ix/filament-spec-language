// SPDX-License-Identifier: AGPL-3.0-or-later
//! The corpus replay adapter: a corpus `replay-request` file, validated
//! against the published schema, is read by the one FSpec FR-336 replay
//! request reader (`fsl_command::replay_request`, FR-862) and replayed.

use std::path::{Component, Path};

use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::unique_json::{self, Deep};
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay::settle::replay_result_function_json;
use fsl_replay::{CauseCodecError, OutcomeDiagnostic, OutcomeLocus, ReplayRefusal};
use fsl_replay_base::limits::ValueLimitsExt;
use ix_trace_rs::implements;
use serde_json::Value;

use super::{document, from_document, Execution, Failure, InputKind, Inputs};

impl From<fsl_command::replay_request::RequestDefect> for Failure {
    fn from(defect: fsl_command::replay_request::RequestDefect) -> Self {
        Failure::decode(defect.pointer(), defect.message())
    }
}

#[implements("FR-350-AC-11", "FSpec-FR-331-AC-87")]
#[implements("FR-350-AC-86")]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    root: &Path,
    limits: &fsl_replay::CallerLimits,
    overrides: &[String],
    schema: &jsonschema::JSONSchema,
    cancel: &fsl_replay::Cancel,
) -> Result<Execution, Failure> {
    let (request_file, bytes) = inputs.one(InputKind::ReplayRequest)?;
    drop(document(bytes, schema)?);
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let documents = inputs
        .files
        .iter()
        .filter(|(file, _)| {
            matches!(
                file.kind,
                InputKind::Model | InputKind::ObjectContext | InputKind::Population
            )
        })
        .map(|(_, bytes)| bytes.clone())
        .collect();
    let mut request = fsl_command::replay_request::read(
        bytes,
        limits.replay.input_bytes,
        &bounds,
        exec.builder(),
        |path, pointer| corpus_bytes(inputs, root, path, pointer),
        documents,
    )
    .map_err(|error| match error {
        fsl_command::replay_request::ReplayRequestReadError::Request(defect) => {
            Failure::from(defect)
        }
        fsl_command::replay_request::ReplayRequestReadError::Stopped(stop) => {
            super::kernel_stop_failure(&exec, stop)
        }
        fsl_command::replay_request::ReplayRequestReadError::Provider(failure) => failure,
    })?;
    if let Some((path, error)) = inputs.unreadable_bytes.first() {
        return Err(Failure::io(path, error));
    }
    for operand in overrides {
        let Some((name, _)) = operand.split_once('=') else {
            continue;
        };
        let setting = Setting::from_name(name);
        let bound = setting.and_then(|setting| {
            limits
                .bounds()
                .into_iter()
                .find(|(candidate, _)| *candidate == setting)
                .map(|(_, bound)| bound)
        });
        if let Some(bound) = bound {
            if fsl_replay::StageLimits::default()
                .with_named(name, bound)
                .is_ok()
            {
                request.stage_limits.insert(name.to_owned(), bound);
            }
        }
    }
    let packages = fsl_model_intake::package_input_from_documents(
        request.documents.iter().map(Vec::as_slice),
        &bounds,
        exec.builder(),
    )
    .map_err(|error| match error {
        fsl_model_intake::ReadFailure::Stopped(stop) => super::kernel_stop_failure(&exec, stop),
        error => Failure::decode("", format!("model package intake: {error:?}")),
    })?;
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_package_base::internal::output_admission_limits(&limits.spine.package.emit()),
    );
    let replay_request = fsl_replay::decode_replay_request(request, limits.replay);
    let output_value_limits = replay_request
        .as_ref()
        .map(|request| request.value_limits())
        .unwrap_or(limits.value);
    let output_bounds = fsl_replay_spine::route::route_bounds(output_value_limits, cancel);
    let output_storage = filament_exact::StorageBudget::new(
        filament_exact::StorageClass::Workspace,
        limits.spine.package.emit().use_location_storage,
    );
    let result = replay_bounded(
        replay_request,
        &packages,
        limits.replay,
        &output_bounds,
        &mut output_owner,
        &output_storage,
    );
    let output_exec =
        fsl_replay_spine::route::route_ctx(&output_bounds, filament_eval::StorageLimits::default());
    let wire_limits = WireLimits::new(&output_bounds, output_exec.builder());
    let mut outcome_document = None;
    let actual = match &result {
        Ok(result) => {
            let row =
                match replay_result_function_json(result, Some(&mut output_owner), &wire_limits) {
                    Ok(row) => row,
                    Err(error) => return Err(codec_failure(error, &output_exec)),
                };
            let row =
                unique_json::read(row.as_bytes()).map_err(|error| Failure::decode("", error))?;
            outcome_document = Some(fsl_replay::OutcomeDocument::from_replay_with_row(
                result,
                row.into_inner(),
            ));
            let row =
                match replay_result_function_json(result, Some(&mut output_owner), &wire_limits) {
                    Ok(row) => row,
                    Err(error) => return Err(codec_failure(error, &output_exec)),
                };
            Some(replay_value(&row)?)
        }
        Err(refusal @ (ReplayRefusal::Package(_) | ReplayRefusal::PackageWithIdentity { .. })) => {
            // Corpus diagnostics locate the embedded package in its request;
            // the retained operation bytes keep the native artifact locus.
            let locus = refusal.pointer().map(|pointer| OutcomeLocus::Document {
                document: None,
                path: Some(request_file.path.clone()),
                pointer: pointer.into_owned(),
                object: None,
                member: None,
            });
            let diagnostic = OutcomeDiagnostic::new(
                refusal.cause(),
                refusal.code().as_str(),
                locus,
                refusal.to_string(),
            );
            Some(Deep::new(
                serde_json::to_value(diagnostic)
                    .map_err(|error| Failure::decode("", error.to_string()))?,
            ))
        }
        Err(ReplayRefusal::Stopped(record)) => {
            return Err(
                match Failure::stopped(
                    record.as_ref().clone(),
                    &output_bounds,
                    output_exec.builder(),
                ) {
                    Ok(failure) => failure,
                    Err(stop) => Failure::unclassified_kernel_stop(stop),
                },
            );
        }
        Err(_) => None,
    };
    let document =
        outcome_document.unwrap_or_else(|| fsl_replay::OutcomeDocument::from_replay(&result));
    let mut execution = from_document(document, actual)?;
    if result.as_ref().is_ok_and(|result| {
        result.stop().is_some()
            || result.pre_call_limit().is_some_and(|stop| {
                matches!(
                    stop.cause,
                    filament_semantic_value::supplied_stop::SuppliedCause::Limit(_)
                        | filament_semantic_value::supplied_stop::SuppliedCause::Cancelled(_)
                )
            })
    }) {
        execution.partition = super::Partition::Incomplete;
    }
    Ok(execution)
}

fn codec_failure(error: CauseCodecError, exec: &fsl_eval::context::EvalContext<'_>) -> Failure {
    match error {
        CauseCodecError::Stopped(stop)
        | CauseCodecError::ProofBasisIdentityCopy(stop)
        | CauseCodecError::ValueWire(fsl_foundation::value_wire::ValueWireError::Stopped(stop)) => {
            super::kernel_stop_failure(exec, stop)
        }
        error => Failure::decode("", error.to_string()),
    }
}

fn replay_bounded(
    request: Result<fsl_replay::ReplayRequest, fsl_command::replay_request::ReplayRequestRefusal>,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
    limits: fsl_replay::ReplayLimits,
    bounds: &filament_exact::Bounds,
    output_owner: &mut fsl_foundation::budget::OutputAdmission,
    storage: &filament_exact::StorageBudget,
) -> Result<fsl_replay::ReplayResult, ReplayRefusal> {
    let mut exec =
        fsl_replay_spine::route::route_ctx(bounds, filament_eval::StorageLimits::default());
    fsl_replay::replay(fsl_replay::ReplayJob::new(
        request,
        packages,
        limits,
        &mut exec,
        output_owner,
        storage,
    ))
}

/// A corpus byte provision row's file: a listed, readable bytes input whose
/// path is relative to, and resolves inside, the corpus root.
fn corpus_bytes(
    inputs: &Inputs<'_>,
    root: &Path,
    path: &str,
    pointer: &str,
) -> Result<Vec<u8>, Failure> {
    let relative = Path::new(path);
    if relative.is_absolute()
        || relative
            .components()
            .any(|component| !matches!(component, Component::Normal(_)))
    {
        return Err(Failure::decode(
            pointer,
            "byte path is not relative to the corpus",
        ));
    }
    let bytes = inputs
        .files
        .iter()
        .find(|(file, _)| file.kind == InputKind::Bytes && file.path == path)
        .map(|(_, bytes)| bytes.clone())
        .ok_or_else(|| {
            Failure::decode(pointer, "byte path is not a listed, readable bytes input")
        })?;
    let resolved = std::fs::canonicalize(root.join(relative))
        .map_err(|error| Failure::decode(pointer, error.to_string()))?;
    if !resolved.starts_with(root) {
        return Err(Failure::decode(pointer, "byte path escapes the corpus"));
    }
    Ok(bytes)
}

#[implements("FR-350-AC-11")]
fn replay_value(row: &str) -> Result<Deep, Failure> {
    let row = unique_json::read(row.as_bytes()).map_err(|error| Failure::decode("", error))?;
    // Moved, not written through `json!`, which would walk the row again.
    let results = Value::Array(vec![row.into_inner()]);
    Ok(Deep::new(Value::Object(
        std::iter::once(("results".to_owned(), results)).collect(),
    )))
}

#[cfg(test)]
mod depth_tests {
    use ix_trace_rs::trace;

    #[trace("TC-1325", "FR-350-AC-11")]
    #[test]
    fn malformed_typed_witnesses_at_depth_keep_the_decode_partition() {
        let mut schema: serde_json::Value = serde_json::from_slice(
            filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
                .expect("pinned FSpec publishes the corpus schema"),
        )
        .expect("the selected schema is JSON");
        let alternatives = schema["$defs"]["WitnessValue"]["oneOf"]
            .as_array()
            .expect("the published discriminated alternatives")
            .len();
        assert_eq!(
            super::super::guard_witness_alternatives(&mut schema),
            alternatives
        );
        let schema = jsonschema::JSONSchema::options()
            .with_draft(jsonschema::Draft::Draft202012)
            .with_document("urn:filament:conformance-corpus:v1".to_owned(), schema)
            .compile(
                &serde_json::json!({"$ref":"urn:filament:conformance-corpus:v1#/$defs/WitnessValue"}),
            )
            .expect("the actual published witness schema compiles");
        let mut valid = br#"{"kind":"sequence","elements":["#.repeat(192);
        valid.extend_from_slice(br#"{"kind":"boolean","value":true}"#);
        valid.extend_from_slice(&b"]}".repeat(192));
        let admitted = super::super::document(&valid, &schema)
            .unwrap_or_else(|_| panic!("a schema-valid deep witness remains admitted"));
        drop(admitted);
        let mut bytes = br#"{"kind":"sequence","elements":["#.repeat(192);
        bytes.extend_from_slice(br#"{"kind":"boolean","value":"not-a-boolean"}"#);
        bytes.extend_from_slice(&b"]}".repeat(192));
        let failure = match super::super::document(&bytes, &schema) {
            Ok(value) => {
                drop(value);
                panic!("a mistyped witness leaf must refuse after deep JSON admission");
            }
            Err(failure) => failure,
        };
        assert_eq!(failure.cause, Some("corpus-decode"));
        assert!(!failure.message.contains("recursion limit"));
    }
}
