// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public-operation adapters for the corpus-owned inputs of FR-350.

use std::collections::BTreeMap;
use std::fs;
use std::ops::ControlFlow;
use std::path::{Component, Path, PathBuf};

use filament_semantic_value::catalog::Category;
use fsl_foundation::diagnostic::StageFailure;
use fsl_foundation::unique_json::{self, Deep};
use fsl_foundation::wire_format::WireFormat;
use fsl_foundation::{Setting, SettingLimits};
use fsl_replay::spine;
use fsl_replay::{Cancel, OutcomeDocument};
use fsl_replay_base::limits::ValueLimitsExt;
use fsl_semantics::model::observation;
use ix_trace_rs::implements;
use serde::Serialize;
use serde_json::{json, Value};

use super::{ConsumerType, InputFile, InputKind, Operation, Vector};

/// The output stage's own bound on projected nodes in one result.
pub(super) const OUTPUT_PROJECTED_NODES: u64 = 1_000_000;

mod composition_analysis;
#[cfg(test)]
mod corpus_subject_tests;
mod decided_contracts;
mod evidence_attachment;
mod export;
mod export_bindings;
mod incremental_monitor;
mod library_subjects;
mod linked_protocol;
mod native_analyze;
mod native_monitor;
mod native_run;
mod parse_cst;
mod planner_settlement;
mod protocol_analysis;
mod protocol_refinement;
mod qualify_corpus;
mod read_result;
mod recording_analysis;
mod refinement_gate;
mod replay;
#[cfg(all(test, feature = "test-support"))]
mod residual_tests;
mod runtime_authority;
mod runtime_authority_observation;
mod runtime_i11;
mod runtime_query;
mod runtime_query_components_input;
mod runtime_query_context_input;
mod runtime_query_input;
mod specialized_run;

/// Caller-owned capabilities shared by every adapter in one dispatch.
#[derive(Clone, Copy)]
pub(super) struct Dispatch<'a> {
    pub(super) analysis: Option<&'a dyn crate::qualify::NativeAnalysis>,
    pub(super) cancel: &'a Cancel,
}

#[cfg(test)]
mod runtime_owner_lifetime_tests;

pub(super) use runtime_i11::{
    requires_caller as requires_i11_caller, with_settlement as execute_i11_with_settlement,
};
pub(super) use specialized_run::requires_host as requires_specialized_host;

/// Whether a library-level adapter executes the pair (QSL-4219).
pub(super) fn claims(consumer: ConsumerType, operation: &Operation) -> bool {
    library_subjects::claims(consumer, operation)
}

pub(super) struct Schemas {
    fspec: PathBuf,
    call: jsonschema::JSONSchema,
    replay: jsonschema::JSONSchema,
}

impl Schemas {
    /// The FSpec checkout whose published schema this runner reads.
    pub(super) fn fspec(&self) -> &Path {
        &self.fspec
    }

    pub(super) fn new(fspec: &Path, corpus: &Value) -> crate::error::Result<Self> {
        let path = fspec.join("proposals/checked-package-v2/schema.json");
        let bytes = fs::read(&path).map_err(|error| {
            crate::error::Error::QualificationRefusal(format!("{}: {error}", path.display()))
        })?;
        let package: Value = serde_json::from_slice(&bytes).map_err(|error| {
            crate::error::Error::QualificationRefusal(format!("{}: {error}", path.display()))
        })?;
        let mut corpus = corpus.clone();
        guard_witness_alternatives(&mut corpus);
        let compile = |name| {
            jsonschema::JSONSchema::options()
                .with_draft(jsonschema::Draft::Draft202012)
                .with_document(
                    "urn:filament:checked-package:v2".to_owned(),
                    package.clone(),
                )
                .with_document(
                    "urn:filament:conformance-corpus:v1".to_owned(),
                    corpus.clone(),
                )
                .compile(
                    &json!({"$ref": format!("urn:filament:conformance-corpus:v1#/$defs/{name}")}),
                )
                .map_err(|error| crate::error::Error::QualificationRefusal(error.to_string()))
        };
        Ok(Self {
            fspec: fspec.to_path_buf(),
            call: compile("CallInput")?,
            replay: compile("ReplayRequest")?,
        })
    }
}

/// Guard recursive alternatives by a discriminator the published schema
/// already requires. Each original arm implies its guard, so this preserves
/// oneOf's accepted documents and multiplicity while avoiding traversal of
/// unrelated collection arms when a deep value has an invalid leaf.
#[ix_trace_rs::string_edge]
fn guard_witness_alternatives(corpus: &mut Value) -> usize {
    let Some(alternatives) = corpus
        .pointer_mut("/$defs/WitnessValue/oneOf")
        .and_then(Value::as_array_mut)
    else {
        return 0;
    };
    let mut guarded = 0;
    for arm in alternatives {
        if arm.get("type").and_then(Value::as_str) != Some("object")
            || !arm
                .get("required")
                .and_then(Value::as_array)
                .is_some_and(|members| members.iter().any(|member| member == "kind"))
        {
            continue;
        }
        let Some(kind) = arm.pointer("/properties/kind").cloned() else {
            continue;
        };
        let original = std::mem::replace(arm, Value::Null);
        *arm = json!({"if":{"type":"object", "required":["kind"], "properties":{"kind":kind}}, "then":original, "else":false});
        guarded += 1;
    }
    guarded
}

#[derive(Debug, Serialize)]
pub(super) struct Failure {
    code: &'static str,
    cause: Option<&'static str>,
    pointer: String,
    message: String,
    #[serde(skip_serializing_if = "Option::is_none")]
    stopped: Option<Stopped>,
}

#[derive(Debug, Serialize)]
pub(super) struct Stopped {
    #[serde(rename = "type")]
    kind: &'static str,
    cause: String,
    setting: Option<&'static str>,
    bound: Option<u64>,
    needed: Option<NeededStop>,
    location: Option<StopLocation>,
    call_stack: Vec<StopFrame>,
    position: Option<StopPosition>,
    #[serde(skip_serializing_if = "Option::is_none")]
    unclassified_kernel_stop: Option<String>,
}

#[derive(Debug, Serialize)]
struct NeededStop {
    amount: Option<u64>,
    kind: &'static str,
    unit: &'static str,
}

#[derive(Debug, Serialize)]
struct StopLocation {
    node: String,
    occurrence: StopOccurrence,
}

#[derive(Debug, Serialize)]
struct StopOccurrence {
    role: String,
    ordinal: u64,
}

#[derive(Debug, Serialize)]
struct StopFrame {
    callee: String,
    location: Option<StopLocation>,
}

#[derive(Debug, Serialize)]
struct StopPosition {
    kind: &'static str,
    index: u64,
}

impl Failure {
    fn decode(pointer: impl Into<String>, message: impl ToString) -> Self {
        Self {
            code: "qualification_input",
            cause: Some("corpus-decode"),
            pointer: pointer.into(),
            message: message.to_string(),
            stopped: None,
        }
    }

    fn io(path: &str, message: impl Into<String>) -> Self {
        Self {
            code: "input-io",
            cause: Some("input-io"),
            pointer: path.to_owned(),
            message: message.into(),
            stopped: None,
        }
    }

    pub(super) fn panic(payload: Box<dyn std::any::Any + Send>) -> Self {
        let message = payload
            .downcast_ref::<String>()
            .map(String::as_str)
            .or_else(|| payload.downcast_ref::<&str>().copied())
            .unwrap_or("operation panicked with a non-text payload");
        Self {
            code: "qualification_fault",
            cause: Some("panic"),
            pointer: String::new(),
            message: message.to_owned(),
            stopped: None,
        }
    }

    pub(super) fn stopped(
        record: fsl_foundation::stop_record::StopRecord,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        let location = record
            .location
            .map(|location| stop_location(location, bounds, storage))
            .transpose()?;
        let call_stack = record
            .call_stack
            .into_iter()
            .map(|frame| {
                Ok(StopFrame {
                    callee: frame.callee,
                    location: frame
                        .location
                        .map(|location| stop_location(location, bounds, storage))
                        .transpose()?,
                })
            })
            .collect::<Result<Vec<_>, filament_exact::Stop>>()?;
        Ok(Self {
            code: "qualification_stopped",
            cause: None,
            pointer: "/bound".to_owned(),
            message: "bounded inspection stopped".to_owned(),
            stopped: Some(Stopped {
                kind: "stopped",
                cause: record.cause.as_str().to_owned(),
                setting: record.setting,
                bound: record.bound,
                needed: record.needed.map(|needed| {
                    use filament_exact::Needed;
                    let (kind, amount) = match needed.amount {
                        Needed::Exact(amount) => ("exact", Some(amount)),
                        Needed::AtLeast(amount) => ("at-least", Some(amount)),
                        Needed::Unrepresentable => ("unrepresentable", None),
                    };
                    NeededStop {
                        amount,
                        kind,
                        unit: needed.unit.as_str(),
                    }
                }),
                location,
                call_stack,
                position: record.position.map(|position| StopPosition {
                    kind: position.kind,
                    index: position.index,
                }),
                unclassified_kernel_stop: None,
            }),
        })
    }

    pub(super) fn unclassified_kernel_stop(stop: filament_exact::Stop) -> Self {
        Self {
            code: "qualification_stopped",
            cause: None,
            pointer: "/bound".to_owned(),
            message: "bounded inspection stopped before a portable stop record could be formed"
                .to_owned(),
            stopped: Some(Stopped {
                kind: "unclassified-kernel-stop",
                cause: "unclassified".to_owned(),
                setting: None,
                bound: None,
                needed: None,
                location: None,
                call_stack: Vec::new(),
                position: None,
                unclassified_kernel_stop: Some(format!("{stop:?}")),
            }),
        }
    }
}

pub(super) fn kernel_stop_failure(
    exec: &fsl_eval::context::EvalContext<'_>,
    stop: filament_exact::Stop,
) -> Failure {
    match exec.portable_stop(stop, None) {
        Ok(record) => match Failure::stopped(*record, exec.bounds(), exec.builder()) {
            Ok(failure) => failure,
            Err(stop) => Failure::unclassified_kernel_stop(stop),
        },
        Err(not_stop) => Failure::unclassified_kernel_stop(not_stop.0),
    }
}

fn stop_location(
    location: filament_exact::Location,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<StopLocation, filament_exact::Stop> {
    let node = fsl_foundation::node_wire::node_key_to_text(location.node(), bounds, storage)?;
    let occurrence = location.occurrence();
    Ok(StopLocation {
        node: node.as_str().to_owned(),
        occurrence: StopOccurrence {
            role: occurrence.role().as_str().to_owned(),
            ordinal: occurrence.ordinal(),
        },
    })
}

#[derive(Debug)]
pub(super) enum Partition {
    Result,
    Unsupported,
    Incomplete,
    ToolFailure,
}

#[derive(Debug)]
pub(super) struct Execution {
    pub(super) actual: Deep,
    pub(super) bytes: Option<Vec<u8>>,
    pub(super) partition: Partition,
}

struct Inputs<'a> {
    files: Vec<(&'a InputFile, Vec<u8>)>,
    unreadable_bytes: Vec<(&'a str, String)>,
}

impl<'a> Inputs<'a> {
    fn read(vector: &'a Vector, root: &Path) -> Result<Self, Failure> {
        Self::read_files(
            &vector.input.files,
            root,
            vector.subject.operation == Operation::Replay,
        )
    }

    fn read_files(
        files: &'a [InputFile],
        root: &Path,
        allow_unreadable_bytes: bool,
    ) -> Result<Self, Failure> {
        let mut inputs = Vec::new();
        let mut unreadable_bytes = Vec::new();
        for file in files {
            let read = || -> Result<Vec<u8>, Failure> {
                let path = fs::canonicalize(root.join(&file.path))
                    .map_err(|error| Failure::io(&file.path, error.to_string()))?;
                if !path.starts_with(root) {
                    return Err(Failure::io(
                        &file.path,
                        "input resolves outside the corpus root",
                    ));
                }
                fs::read(path).map_err(|error| Failure::io(&file.path, error.to_string()))
            };
            match read() {
                Ok(bytes) => inputs.push((file, bytes)),
                Err(error) if file.kind == InputKind::Bytes && allow_unreadable_bytes => {
                    unreadable_bytes.push((file.path.as_str(), error.message))
                }
                Err(error) => return Err(error),
            }
        }
        Ok(Self {
            files: inputs,
            unreadable_bytes,
        })
    }

    fn one(&self, kind: InputKind) -> Result<(&InputFile, &[u8]), Failure> {
        let mut files = self.files.iter().filter(|(file, _)| file.kind == kind);
        let Some((file, bytes)) = files.next() else {
            return Err(Failure::decode(
                "/input/files",
                format!("missing {kind:?} input"),
            ));
        };
        if files.next().is_some() {
            return Err(Failure::decode(
                "/input/files",
                format!("more than one {kind:?} input"),
            ));
        }
        Ok((file, bytes))
    }

    fn native_compile_request(&self) -> Result<Option<(&InputFile, &[u8])>, Failure> {
        let mut request = None;
        for (file, bytes) in &self.files {
            if file.kind != InputKind::Input {
                continue;
            }
            let Ok(document) = unique_json::read(bytes) else {
                continue;
            };
            if document.get("format").and_then(Value::as_str)
                != Some(WireFormat::CompileRequest.as_str())
            {
                continue;
            }
            if request.is_some() {
                return Err(Failure::decode(
                    "/input/files",
                    "more than one native-compile/1 request input",
                ));
            }
            request = Some((*file, bytes.as_slice()));
        }
        Ok(request)
    }

    fn models(&self) -> impl Iterator<Item = &[u8]> {
        self.files
            .iter()
            .filter(|(file, _)| file.kind == InputKind::Model)
            .map(|(_, bytes)| bytes.as_slice())
    }
}

pub(super) fn admits_monitor_batch(
    root: &Path,
    input: &super::Input,
) -> Result<bool, crate::UnbuildableCause> {
    for file in &input.files {
        safe_input_path(&file.path, "/input/files")
            .map_err(|_| crate::UnbuildableCause::UnsafePath(file.path.clone()))?;
    }
    let root = fs::canonicalize(root)
        .map_err(|_| crate::UnbuildableCause::UnreadableFile(root.display().to_string()))?;
    let inputs = Inputs::read_files(&input.files, &root, false)
        .map_err(|failure| crate::UnbuildableCause::UnreadableFile(failure.pointer))?;
    Ok(native_monitor::is_valid_batch(&inputs))
}

/// Execute a corpus native-compile request through the public command route.
#[implements("FR-660-AC-3")]
fn compile_native_request(
    inputs: &Inputs<'_>,
    request_file: &InputFile,
    request_bytes: &[u8],
) -> Result<Execution, Failure> {
    let directory = listed_request_directory(inputs, request_file, request_bytes, &[])?;
    let request_path = directory.path().join(&request_file.path);
    match fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&request_path)) {
        Ok(outcome) => {
            let bytes = outcome.package_bytes();
            let actual = serde_json::from_slice(bytes)
                .map_err(|error| Failure::decode("", error.to_string()))?;
            Ok(Execution {
                actual: Deep::new(actual),
                bytes: Some(bytes.to_vec()),
                partition: Partition::Result,
            })
        }
        Err(error) => {
            let mut actual = error
                .value()
                .map_err(|encode| Failure::decode("", encode.to_string()))?;
            if let Some(locus) = actual
                .pointer_mut("/details/locus")
                .and_then(Value::as_object_mut)
            {
                let temporary_operand = request_path.to_string_lossy();
                if locus.get("operand").and_then(Value::as_str) == Some(temporary_operand.as_ref())
                {
                    locus.insert(
                        "operand".to_owned(),
                        Value::String(request_file.path.clone()),
                    );
                }
            }
            if let Some(locus) = actual.pointer("/details/locus").cloned() {
                if let Some(object) = actual.as_object_mut() {
                    object.insert("locus".to_owned(), locus);
                }
            }
            Ok(Execution {
                actual: Deep::new(actual),
                bytes: None,
                partition: partition(error.category()),
            })
        }
    }
}

/// Stage a public product request with only its explicitly listed dependencies.
#[implements(
    "FR-350-AC-26",
    "FR-350-AC-27",
    "FR-350-AC-73",
    "FR-350-AC-78",
    "FR-350-AC-80"
)]
fn listed_request_directory(
    inputs: &Inputs<'_>,
    request_file: &InputFile,
    request_bytes: &[u8],
    additional_references: &[String],
) -> Result<tempfile::TempDir, Failure> {
    let request_relative = safe_input_path(&request_file.path, "/input/files")?;
    let _ = unique_json::read(request_bytes).map_err(|message| {
        Failure::decode("/input/files", format!("invalid native request: {message}"))
    })?;
    let request: Value = serde_json::from_slice(request_bytes).map_err(|error| {
        Failure::decode("/input/files", format!("invalid native request: {error}"))
    })?;

    let mut referenced_files = Vec::new();
    collect_file_references(&request, &mut referenced_files);
    referenced_files.extend_from_slice(additional_references);
    let mut available_files = std::collections::BTreeSet::new();
    for (file, _) in &inputs.files {
        let path = safe_input_path(&file.path, "/input/files")?;
        if !available_files.insert(path) {
            return Err(Failure::decode(
                "/input/files",
                "duplicate listed input path",
            ));
        }
    }
    let request_directory = request_relative.parent().unwrap_or(Path::new(""));
    if let Some(package) = request
        .get("format")
        .and_then(Value::as_str)
        .filter(|format| {
            *format == fsl_foundation::wire_format::WireFormat::AnalyzeRequest.as_str()
        })
        .and_then(|_| request.pointer("/request/package"))
    {
        let directory = package
            .get("directory")
            .and_then(Value::as_str)
            .ok_or_else(|| {
                Failure::decode(
                    "/request/package/directory",
                    "requires a listed package directory",
                )
            })?;
        let directory = safe_input_path(directory, "/request/package/directory")?;
        let resolved = request_directory.join(directory);
        if !available_files
            .iter()
            .any(|path| path != &resolved && path.starts_with(&resolved))
        {
            return Err(Failure::decode(
                "/request/package/directory",
                "native request references an unlisted package handoff",
            ));
        }
    }
    for referenced in referenced_files {
        let referenced = safe_input_path(&referenced, "/request")?;
        let resolved = request_directory.join(referenced);
        if !available_files.contains(&resolved) {
            return Err(Failure::decode(
                "/request",
                format!(
                    "native request references unlisted input {}",
                    resolved.display()
                ),
            ));
        }
    }

    let directory = tempfile::tempdir()
        .map_err(|error| Failure::io("temporary directory", error.to_string()))?;
    for (file, bytes) in &inputs.files {
        let relative = safe_input_path(&file.path, "/input/files")?;
        let path = directory.path().join(relative);
        if let Some(parent) = path.parent() {
            fs::create_dir_all(parent)
                .map_err(|error| Failure::io(&file.path, error.to_string()))?;
        }
        fs::write(path, bytes).map_err(|error| Failure::io(&file.path, error.to_string()))?;
    }

    Ok(directory)
}

#[implements("FR-350-AC-26", "FR-350-AC-27")]
fn safe_input_path(value: &str, pointer: &str) -> Result<PathBuf, Failure> {
    let path = Path::new(value);
    if path.as_os_str().is_empty()
        || path.is_absolute()
        || path
            .components()
            .any(|component| !matches!(component, Component::Normal(_)))
    {
        return Err(Failure::decode(
            pointer,
            format!("input path {value:?} is not a safe relative path"),
        ));
    }
    Ok(path.to_path_buf())
}

#[implements("FR-356-AC-10", "FR-350-AC-26", "FR-350-AC-27")]
fn collect_file_references(value: &Value, references: &mut Vec<String>) {
    struct FileReferences<'a>(&'a mut Vec<String>);

    impl<'v> filament_walk::Walk for FileReferences<'v> {
        type Node = (Option<&'v str>, &'v Value);
        type Frame = ();
        type Stop = std::convert::Infallible;

        #[implements("FR-356-AC-10")]
        fn enter(
            &mut self,
            (name, value): Self::Node,
            children: &mut filament_walk::Children<'_, Self::Node>,
        ) -> ControlFlow<Self::Stop> {
            if name == Some("file") {
                if let Some(file) = value.as_str() {
                    self.0.push(file.to_owned());
                }
            }
            match value {
                Value::Array(values) => children.extend(values.iter().map(|value| (None, value))),
                Value::Object(object) => children.extend(
                    object
                        .iter()
                        .map(|(name, value)| (Some(name.as_str()), value)),
                ),
                Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
            }
            ControlFlow::Continue(())
        }

        #[implements("FR-356-AC-10")]
        fn exit(&mut self, (): ()) -> ControlFlow<Self::Stop> {
            ControlFlow::Continue(())
        }
    }

    let ControlFlow::Continue(()) =
        filament_walk::walk(&mut FileReferences(references), (None, value));
}

fn document(bytes: &[u8], schema: &jsonschema::JSONSchema) -> Result<Deep, Failure> {
    let value = unique_json::read(bytes).map_err(|message| Failure::decode("", message))?;
    if let Err(mut errors) = schema.validate(&value) {
        if let Some(error) = errors.next() {
            let mut pointer = error.instance_path.to_string();
            if let jsonschema::error::ValidationErrorKind::Required { property } = &error.kind {
                if let Some(property) = property.as_str() {
                    pointer.push('/');
                    pointer.push_str(property);
                }
            }
            return Err(Failure::decode(
                pointer,
                format!(
                    "input does not match the published schema at {}",
                    error.schema_path
                ),
            ));
        }
    }
    Ok(value)
}

fn unsigned(value: &Value, pointer: &str) -> Result<u64, Failure> {
    let text = value
        .as_str()
        .ok_or_else(|| Failure::decode(pointer, "expected an unsigned decimal string"))?;
    let number = text
        .parse::<u64>()
        .map_err(|_| Failure::decode(pointer, "unsigned decimal is outside u64"))?;
    if number.to_string() != text {
        return Err(Failure::decode(pointer, "noncanonical unsigned decimal"));
    }
    Ok(number)
}

fn text<'a>(value: &'a Value, pointer: &str) -> Result<&'a str, Failure> {
    value
        .as_str()
        .ok_or_else(|| Failure::decode(pointer, "expected a string"))
}

fn array<'a>(value: &'a Value, pointer: &str) -> Result<&'a [Value], Failure> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| Failure::decode(pointer, "expected an array"))
}

fn object<'a>(
    value: &'a Value,
    pointer: &str,
) -> Result<&'a serde_json::Map<String, Value>, Failure> {
    value
        .as_object()
        .ok_or_else(|| Failure::decode(pointer, "expected an object"))
}

fn from_document(document: OutcomeDocument, actual: Option<Deep>) -> Result<Execution, Failure> {
    let partition = partition(document.category());
    let bytes = fsl_command::outcome_format::outcome_document_bytes(&document)
        .map_err(|error| Failure::decode("", error.to_string()))?;
    let encoded: Value =
        serde_json::from_slice(&bytes).map_err(|error| Failure::decode("", error.to_string()))?;
    let actual = actual.unwrap_or_else(|| {
        match encoded["diagnostics"]
            .as_array()
            .and_then(|diagnostics| diagnostics.first())
        {
            Some(diagnostic) => Deep::copy(diagnostic),
            None => Deep::copy(&encoded["result"]),
        }
    });
    Ok(Execution {
        actual,
        bytes: Some(bytes),
        partition,
    })
}

fn partition(category: Category) -> Partition {
    match category {
        Category::Unsupported => Partition::Unsupported,
        Category::Incomplete => Partition::Incomplete,
        Category::InternalFailure => Partition::ToolFailure,
        Category::Success
        | Category::Violation
        | Category::Undefined
        | Category::Refusal
        | Category::Pending
        | Category::Inconclusive
        | Category::Indeterminate => Partition::Result,
    }
}

fn compile_refusal(refusal: &fsl_replay::ReplayRefusal) -> Result<Execution, Failure> {
    let diagnostic = match refusal {
        fsl_replay::ReplayRefusal::Recompile { refusal, .. } => {
            fsl_replay::OutcomeDiagnostic::from_compile_refusal(refusal)
        }
        fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => {
            fsl_replay::OutcomeDiagnostic::from_compile_refusal(refusal)
        }
        _ => fsl_replay::OutcomeDiagnostic::new(
            refusal.cause(),
            refusal.code().as_str(),
            None,
            refusal.to_string(),
        ),
    };
    let mut actual =
        serde_json::to_value(diagnostic).map_err(|error| Failure::decode("", error.to_string()))?;
    let stop = match refusal {
        fsl_replay::ReplayRefusal::Recompile { refusal, .. }
        | fsl_replay::ReplayRefusal::RecompileWithProtocolResults { refusal, .. } => {
            refusal.stop_record()
        }
        _ => None,
    };
    if let Some(stop) = stop {
        actual["stop"] = serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
            .map_err(|error| Failure::decode("", error.to_string()))?;
    }
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: partition(refusal.code().category()),
    })
}

#[implements(
    "FR-350-AC-26",
    "FR-350-AC-8",
    "FR-350-AC-27",
    "FR-350-AC-32",
    "FR-350-AC-33",
    "FR-350-AC-34",
    "FR-350-AC-35",
    "FR-350-AC-36",
    "FR-350-AC-66",
    "FR-350-AC-67",
    "FR-350-AC-68"
)]
#[implements("FR-350-AC-77", "FR-350-AC-78", "FR-350-AC-79", "FR-350-AC-80")]
#[implements("FR-350-AC-86")]
fn execute(
    vector: &Vector,
    root: &Path,
    limits: &fsl_replay::CallerLimits,
    overrides: &[String],
    schemas: &Schemas,
    dispatch: Dispatch<'_>,
    inputs: &Inputs<'_>,
) -> Result<Execution, Failure> {
    let Dispatch { analysis, cancel } = dispatch;
    let parser_context = fsl_cst::ParserContext::new();
    match (vector.subject.consumer_type, &vector.subject.operation) {
        (ConsumerType::Runtime, Operation::Replay) => {
            replay::execute(inputs, root, limits, overrides, &schemas.replay, cancel)
        }
        (ConsumerType::Runtime, Operation::Run) => {
            if let Some((file, bytes)) = native_monitor::request(inputs)? {
                return native_monitor::execute(inputs, file, bytes, overrides, analysis, cancel);
            }
            if let Some((file, bytes)) =
                native_run::request(inputs, fsl_foundation::wire_format::WireFormat::RunRequest)?
            {
                let document = fsl_foundation::unique_json::read(bytes)
                    .map_err(|message| Failure::decode("/input/files", message))?;
                if specialized_run::selects(&document)
                    || crate::lowering_run_input::selects(&document)
                {
                    return specialized_run::execute(
                        inputs, file, bytes, overrides, analysis, cancel,
                    );
                }
                native_run::execute(inputs, file, bytes, overrides, cancel)
            } else {
                run(inputs, limits, overrides, &schemas.call, cancel)
            }
        }
        (ConsumerType::Runtime, Operation::Analyze) => {
            let (file, bytes) = native_run::request(
                inputs,
                fsl_foundation::wire_format::WireFormat::AnalyzeRequest,
            )?
            .ok_or_else(|| {
                Failure::decode(
                    "/input/files",
                    "analyze requires one native-analyze/1 request",
                )
            })?;
            native_analyze::execute(inputs, file, bytes, overrides, analysis, cancel)
        }
        (ConsumerType::Language, Operation::Compile) => {
            if let Some((request_file, request_bytes)) = inputs.native_compile_request()? {
                return compile_native_request(inputs, request_file, request_bytes);
            }
            let (source, bytes) = inputs.one(InputKind::Source)?;
            let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
            let exec = fsl_replay_spine::route::route_ctx(
                &bounds,
                filament_eval::StorageLimits::default(),
            );
            let packages = fsl_model_intake::package_input(
                inputs.models(),
                &bounds,
                exec.builder(),
            )
            .map_err(|error| match error {
                fsl_model_intake::ReadFailure::Stopped(stop) => kernel_stop_failure(&exec, stop),
                error => Failure::decode("/input/files", format!("{error:?}")),
            })?;
            let route_exec = fsl_replay_spine::route::route_exec(&bounds);
            match fsl_replay::compile_package(
                fsl_replay::CompileRequest::new(
                    fsl_replay::CompileUnit {
                        source: fsl_foundation::SourceIdentity::new("agent-ix", &source.path),
                        package_name: "qualification".to_owned(),
                        path: &source.path,
                        bytes,
                    },
                    &packages,
                    &spine::DependencyInput::default(),
                    fsl_replay::StageLimits::from_iter(limits.spine.bounds()),
                    limits.replay,
                ),
                &route_exec,
            ) {
                Ok(compiled) => Ok(Execution {
                    actual: Deep::new(
                        serde_json::from_slice(compiled.package().bytes())
                            .map_err(|error| Failure::decode("", error.to_string()))?,
                    ),
                    bytes: Some(compiled.package().bytes().to_vec()),
                    partition: Partition::Result,
                }),
                Err(fsl_replay::ReplayRefusal::Stopped(record)) => {
                    Err(
                        Failure::stopped(*record, &bounds, route_exec.storage().budget())
                            .unwrap_or_else(Failure::unclassified_kernel_stop),
                    )
                }
                Err(refusal) => compile_refusal(&refusal),
            }
        }
        (ConsumerType::Tool, Operation::Format) => {
            let (source, bytes) = inputs.one(InputKind::Source)?;
            let result = fsl_cst::parse(
                &parser_context,
                fsl_foundation::SourceIdentity::new("agent-ix", &source.path),
                &source.path,
                bytes,
                limits.spine.source,
            );
            match result {
                Ok(parsed) => match fsl_cst::format::format_with_limits(&parsed, limits.format) {
                    Ok(formatted) => Ok(Execution {
                        actual: Deep::new(json!(formatted)),
                        bytes: Some(formatted.into_bytes()),
                        partition: Partition::Result,
                    }),
                    Err(refusal) => diagnostic(refusal.diagnostic()),
                },
                Err(refusal) => diagnostic(&refusal),
            }
        }
        (consumer, operation) => library_subjects::execute(
            inputs, consumer, operation, overrides, dispatch, schemas, limits,
        )
        .unwrap_or_else(|| {
            Err(Failure::decode(
                "/subject",
                "subject has no FSL public operation",
            ))
        }),
    }
}

fn diagnostic(diagnostic: &fsl_cst::diagnostic::CompleteDiagnostic) -> Result<Execution, Failure> {
    Ok(Execution {
        actual: Deep::new(
            json!({"code": diagnostic.code.as_str(), "cause": diagnostic.cause.as_str(), "locus": diagnostic.region.as_ref().map(|region| fsl_replay::OutcomeLocus::Region { source: region.source().clone(), start: region.start(), end: region.end() }), "message": diagnostic.message}),
        ),
        bytes: None,
        partition: partition(diagnostic.code.category()),
    })
}

pub(super) fn front_end_failure(failure: spine::FrontEndFailure) -> Result<Execution, Failure> {
    match failure {
        StageFailure::RefusedWithPayload(refusal, _) => {
            front_end_failure(StageFailure::Refused(*refusal))
        }
        StageFailure::Refused(refusal) => {
            let stop = refusal.stop_record();
            let refusal = spine::RunRefusal::Compile(refusal);
            let mut execution = from_document(
                OutcomeDocument::from_run_refusal(fsl_replay::Operation::Execute, &refusal),
                None,
            )?;
            if let Some(stop) = stop {
                execution.actual["stop"] =
                    serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
                        .map_err(|error| Failure::decode("", error.to_string()))?;
            }
            Ok(execution)
        }
        StageFailure::Limit(limit) | StageFailure::LimitWithPayload(limit, _) => front_end_failure(
            StageFailure::Refused(Box::new(spine::CompileRefusal::Limit(limit))),
        ),
        StageFailure::Cancelled(cause) => Err(Failure::unclassified_kernel_stop(
            filament_exact::Stop::Cancelled { cause },
        )),
        StageFailure::Stopped(stop) => Err(Failure::unclassified_kernel_stop(stop)),
        StageFailure::Fault(fault) => from_document(
            OutcomeDocument::from_run_refusal(
                fsl_replay::Operation::Execute,
                &spine::RunRefusal::Fault(fault),
            ),
            None,
        ),
    }
}

#[implements("FSpec-FR-331-AC-87")]
#[implements("FR-350-AC-86")]
fn run(
    inputs: &Inputs<'_>,
    limits: &fsl_replay::CallerLimits,
    overrides: &[String],
    schema: &jsonschema::JSONSchema,
    cancel: &Cancel,
) -> Result<Execution, Failure> {
    let (source, bytes) = inputs.one(InputKind::Source)?;
    let (_, call_bytes) = inputs.one(InputKind::Call)?;
    let call_input = document(call_bytes, schema)?;
    let function = text(&call_input["function"], "/function")?;
    let source_identity = fsl_foundation::SourceIdentity::new("agent-ix", &source.path);
    let bounds = fsl_replay_spine::route::route_bounds(limits.value, cancel);
    let exec = fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
    let packages = match fsl_model_intake::package_input(inputs.models(), &bounds, exec.builder()) {
        Ok(packages) => packages,
        Err(fsl_model_intake::ReadFailure::Stopped(stop)) => {
            return Err(kernel_stop_failure(&exec, stop));
        }
        Err(fsl_model_intake::ReadFailure::Refused(refusal)) => {
            return compile_refusal(&fsl_replay::ReplayRefusal::DomainPackages(Box::new(
                refusal,
            )))
        }
    };
    let parsed = match spine::parse(
        &spine::ParseRequest {
            source: &source_identity,
            path: &source.path,
            bytes,
        },
        limits.spine.source,
        cancel,
    ) {
        Ok(parsed) => parsed.into_value(),
        Err(failure) => return front_end_failure(failure),
    };
    let selected = match spine::select(
        &parsed,
        &packages,
        limits.spine.model,
        &bounds,
        exec.builder(),
    ) {
        Ok(selected) => selected.into_value(),
        Err(failure) => return front_end_failure(failure),
    };
    let checked = match spine::check(
        &parsed,
        fsl_replay::spine::UnitCheckOptions::new(
            "qualification".to_owned(),
            &selected,
            &spine::DependencyInput::default(),
            limits.spine,
            &bounds,
            exec.builder(),
        ),
    ) {
        Ok(checked) => checked.into_value(),
        Err(failure) => return front_end_failure(failure),
    };
    let emitted = match spine::package(&checked, limits.spine.package, cancel) {
        Ok(emitted) => emitted.into_value(),
        Err(failure) => return front_end_failure(failure),
    };
    let wire_graph = fsl_replay::WireGraph::read_package_bytes_bounded(
        emitted.package().bytes(),
        &bounds,
        exec.builder(),
    )
    .map_err(|error| match error {
        fsl_package::wire_id::BoundedWireGraphError::Stop(stop) => kernel_stop_failure(&exec, stop),
        error => Failure::decode("/input/files", format!("{error:?}")),
    })?;
    let mut objects = fsl_replay::ObjectEnvironment::new(Default::default());
    let mut snapshot = None;
    let snapshots = inputs
        .files
        .iter()
        .filter(|(file, _)| matches!(file.kind, InputKind::ObjectContext | InputKind::Population))
        .collect::<Vec<_>>();
    if let Some((_, bytes)) = snapshots.first() {
        let selected_document = observation::document_reference(bytes).ok_or_else(|| {
            Failure::decode(
                "/input/files",
                "object context is not an identified snapshot",
            )
        })?;
        let provision = snapshots
            .iter()
            .map(|(_, bytes)| {
                observation::document_reference(bytes)
                    .map(|reference| (reference, bytes.to_vec()))
                    .ok_or_else(|| {
                        Failure::decode(
                            "/input/files",
                            "object context is not an identified snapshot",
                        )
                    })
            })
            .collect::<Result<BTreeMap<_, _>, _>>()?;
        let models = selected
            .models()
            .iter()
            .map(|model| model.view.model_selection().clone())
            .collect::<Vec<_>>();
        let required = array(&call_input["arguments"], "/arguments")?
            .iter()
            .filter_map(|argument| required_population_name(argument).transpose())
            .map(|name| name.map(str::to_owned))
            .collect::<Result<Vec<_>, _>>()?;
        objects = match observation::admit_trace_snapshot(
            &models,
            checked.package().checked().scope().types(),
            &packages,
            limits.spine.model,
            &provision,
            &selected_document,
            limits.observation,
            &required,
            &bounds,
            exec.builder(),
        ) {
            Ok((objects, _)) => objects,
            Err(failure) => return admission_failure(failure, &exec),
        };
        snapshot = Some(
            unique_json::read(bytes).map_err(|message| Failure::decode("/input/files", message))?,
        );
    }
    let signature = checked.package().checked().functions().callable(function);
    let values = array(&call_input["arguments"], "/arguments")?;
    let mut arguments = Vec::new();
    if let Some(signature) = signature {
        for (index, value) in values.iter().enumerate() {
            let (parameter, parameter_type) =
                signature.parameters().get(index).ok_or_else(|| {
                    Failure::decode(
                        format!("/arguments/{index}"),
                        "argument has no declared parameter",
                    )
                })?;
            if let filament_exact::ValueType::Population(maximum) = parameter_type {
                use fsl_semantics_model::model::population::{
                    admit_binding_bounded, BoundedAdmissionOutcome,
                };
                let pointer = format!("/arguments/{index}");
                let name = text(&value["name"], &pointer)?;
                let provenance = objects
                    .population_node(&fsl_semantics::model::key::PopulationKey::decode(
                        name.to_owned(),
                    ))
                    .and_then(|node| objects.population_provenance(node))
                    .ok_or_else(|| Failure::decode(&pointer, "population was not admitted"))?;
                let key = provenance.declaration();
                let model = selected
                    .models()
                    .iter()
                    .find(|model| model.view.population(key).is_some())
                    .ok_or_else(|| Failure::decode(&pointer, "population has no selected model"))?;
                let row = snapshot
                    .as_ref()
                    .and_then(|snapshot| snapshot["populations"].as_array())
                    .and_then(|rows| rows.iter().find(|row| row["population"] == name))
                    .ok_or_else(|| Failure::decode(&pointer, "population snapshot is absent"))?;
                let member_order = array(&row["objects"], &pointer)?
                    .iter()
                    .map(|member| text(&member["key"], &pointer))
                    .collect::<Result<Vec<_>, _>>()?;
                let document = match observation::admitted_population_document(
                    &model.view,
                    checked.package().checked().scope().types(),
                    &objects,
                    &fsl_semantics::model::key::PopulationKey::decode(name.to_owned()),
                    &member_order,
                    &bounds,
                    exec.builder(),
                ) {
                    Ok(document) => document,
                    Err(failure) => return admission_failure(failure, &exec),
                };
                let binding = match admit_binding_bounded(
                    &model.view,
                    &document,
                    key,
                    fsl_semantics::model::dispatch::GeneralizationClosure::Closed,
                    *maximum,
                    &limits.admission,
                    &bounds,
                    exec.builder(),
                ) {
                    Ok(BoundedAdmissionOutcome::Admitted(binding)) => binding,
                    Err(stop) => return Err(kernel_stop_failure(&exec, stop)),
                    Ok(BoundedAdmissionOutcome::Fault(fault)) => {
                        return admission_failure(
                            fsl_semantics::model::observation::AdmissionFailure::Fault(fault),
                            &exec,
                        )
                    }
                    Ok(BoundedAdmissionOutcome::Refused(refusal))
                    | Ok(BoundedAdmissionOutcome::UnknownClosure(refusal)) => {
                        return Ok(Execution {
                            actual: Deep::new(
                                json!({"code":refusal.code.as_str(), "cause":refusal.catalog_code().cause(), "fields":refusal.cause.catalog_fields()}),
                            ),
                            bytes: None,
                            partition: if refusal.code
                                == fsl_foundation::diagnostic::Code::IncompletePopulation
                            {
                                Partition::Incomplete
                            } else {
                                Partition::Result
                            },
                        });
                    }
                    Ok(BoundedAdmissionOutcome::Incomplete(incomplete)) => {
                        return Ok(Execution {
                            actual: Deep::new(json!({
                                "kind": "stopped",
                                "stop": serde_json::to_value(
                                    incomplete.wire(|_| serde_json::Value::Null),
                                )
                                .unwrap_or(serde_json::Value::Null),
                            })),
                            bytes: None,
                            partition: Partition::Incomplete,
                        });
                    }
                };
                objects = std::mem::take(&mut objects)
                    .with_population(binding)
                    .map_err(|_| {
                        Failure::decode(
                            &pointer,
                            "population binding conflicts with an earlier argument",
                        )
                    })?;
            }
            arguments.push(spine::CallArgument {
                parameter: parameter.clone(),
                value: call_value(value, &objects, &wire_graph, index, &exec)?,
            });
        }
    }
    let mut value_limits = limits.value;
    for (name, value) in object(&call_input["value_limits"], "/value_limits")? {
        let setting_name = format!("value.{name}");
        let setting = Setting::from_name(&setting_name).ok_or_else(|| {
            Failure::decode(format!("/value_limits/{name}"), "unknown value limit")
        })?;
        if !value_limits.set_bound(setting, unsigned(value, &format!("/value_limits/{name}"))?) {
            return Err(Failure::decode(
                format!("/value_limits/{name}"),
                "the setting is not a value limit",
            ));
        }
    }
    for operand in overrides {
        if let Some((name, _)) = operand.split_once('=') {
            if let Some(setting) = Setting::from_name(name) {
                if let Some((_, bound)) = limits
                    .value
                    .bounds()
                    .into_iter()
                    .find(|(candidate, _)| *candidate == setting)
                {
                    value_limits.set_bound(setting, bound);
                }
            }
        }
    }
    let mut call = spine::Call::new(
        function.to_owned(),
        arguments,
        value_limits,
        Default::default(),
    );
    // FR-350 compares the public entry's typed result; FR-100/FR-650
    // require FR-181 canonical completed values. Keep the corpus input
    // adapter above separate from the runtime owner's result writer.
    call.canonical_values = true;
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: OUTPUT_PROJECTED_NODES,
        },
    );
    let result = spine::run(fsl_replay::RunRequest::new(
        fsl_replay::CompileUnit {
            source: source_identity,
            package_name: "qualification".to_owned(),
            path: &source.path,
            bytes,
        },
        &packages,
        &spine::DependencyInput::default(),
        limits.spine,
        &call,
        &objects,
        cancel,
    ));
    let mut result = match result {
        Ok(execution) => Ok(execution.outcome),
        Err(refusal) => match *refusal {
            spine::RunRefusal::Cancelled(cause) => {
                return Err(kernel_stop_failure(
                    &exec,
                    filament_exact::Stop::Cancelled { cause },
                ));
            }
            spine::RunRefusal::Stopped(record) => {
                return Err(Failure::stopped(*record, exec.bounds(), exec.builder())
                    .unwrap_or_else(Failure::unclassified_kernel_stop));
            }
            refusal => Err(Box::new(refusal)),
        },
    };
    let wire_limits = fsl_foundation::identity_text::WireLimits::new(exec.bounds(), exec.builder());
    let document =
        match OutcomeDocument::from_run(&mut result, Some((&mut output_owner, &wire_limits))) {
            Ok(document) => document,
            Err(
                fsl_replay::CauseCodecError::Stopped(stop)
                | fsl_replay::CauseCodecError::ProofBasisIdentityCopy(stop)
                | fsl_replay::CauseCodecError::IdentityComparison(stop)
                | fsl_replay::CauseCodecError::ValueWire(
                    fsl_foundation::value_wire::ValueWireError::Stopped(stop),
                ),
            ) => return Err(kernel_stop_failure(&exec, stop)),
            Err(error) => OutcomeDocument::new(
                fsl_replay::Operation::Execute,
                None,
                error.catalog().0.category(),
            )
            .with_diagnostics(vec![
                fsl_replay::OutcomeDiagnostic::from_cause_codec_error(&error),
            ]),
        };
    from_document(document, None)
}

fn admission_failure(
    failure: observation::AdmissionFailure,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<Execution, Failure> {
    let partition = match &failure {
        observation::AdmissionFailure::Refused(_) => Partition::Result,
        observation::AdmissionFailure::Incomplete(_) => Partition::Incomplete,
        observation::AdmissionFailure::Fault(_) => Partition::ToolFailure,
        observation::AdmissionFailure::Stopped(_) | observation::AdmissionFailure::Recorded(_) => {
            Partition::Incomplete
        }
    };
    match failure {
        observation::AdmissionFailure::Refused(record)
        | observation::AdmissionFailure::Incomplete(record) => Ok(Execution {
            actual: Deep::new(
                json!({
                    "code": record.catalog.code(),
                    "cause": record.catalog.cause(),
                    "fields": record
                        .fields
                        .into_iter()
                        .map(|(name, value)| (name.to_owned(), Value::String(value)))
                        .collect::<serde_json::Map<String, Value>>(),
                    "path": record
                        .path
                        .iter()
                        .map(|step| match step {
                            observation::PathStep::Field(name) => {
                                json!({"kind":"field", "name":name})
                            }
                            observation::PathStep::OptionValue => {
                                json!({"kind":"option-value"})
                            }
                            observation::PathStep::Index(index) => {
                                json!({"kind":"index", "index":index})
                            }
                        })
                        .collect::<Vec<_>>(),
                }),
            ),
            bytes: None,
            partition,
        }),
        observation::AdmissionFailure::Fault(fault) => Ok(Execution {
            actual: Deep::new(
                json!({"code": fault.catalog_code().code(), "cause": fault.catalog_code().cause()}),
            ),
            bytes: None,
            partition: Partition::ToolFailure,
        }),
        observation::AdmissionFailure::Stopped(stop) => Err(kernel_stop_failure(exec, stop)),
        observation::AdmissionFailure::Recorded(stop) => Ok(Execution {
            actual: Deep::new(json!({
                "kind": "stopped",
                "stop": serde_json::to_value(stop.wire(|_| serde_json::Value::Null))
                    .unwrap_or(serde_json::Value::Null),
            })),
            bytes: None,
            partition: Partition::Incomplete,
        }),
    }
}

fn wire_graph_failure(
    exec: &fsl_eval::context::EvalContext<'_>,
    pointer: &str,
    error: fsl_package::wire_id::WireGraphError,
) -> Failure {
    use fsl_package::wire_id::{
        StructuralKeyMaterializationError, WireGraphError, WireGraphPreparationError, WireIdError,
    };
    match error {
        WireGraphError::Cancelled(cause) => {
            kernel_stop_failure(exec, filament_exact::Stop::Cancelled { cause })
        }
        WireGraphError::Materialization(StructuralKeyMaterializationError::Stopped {
            stop,
            ..
        })
        | WireGraphError::Preparation(WireGraphPreparationError::Stopped(stop))
        | WireGraphError::Id(WireIdError::Stopped(stop)) => kernel_stop_failure(exec, stop),
        error => return Failure::decode(pointer, error.to_string()),
    }
}

/// Read only the corpus argument tag needed by snapshot completeness admission.
/// Runtime execution receives the owner's admitted population binding later.
#[ix_trace_rs::string_edge]
fn required_population_name(argument: &Value) -> Result<Option<&str>, Failure> {
    if text(&argument["kind"], "/arguments")? == "population" {
        text(&argument["name"], "/arguments").map(Some)
    } else {
        Ok(None)
    }
}

/// Decode a corpus CallInput value into the native Value vocabulary. Reference
/// and population identities resolve only through the already admitted owners.
#[ix_trace_rs::string_edge]
fn call_value(
    value: &Value,
    objects: &fsl_replay::ObjectEnvironment,
    graph: &fsl_replay::WireGraph,
    index: usize,
    exec: &fsl_eval::context::EvalContext<'_>,
) -> Result<fsl_replay::Value, Failure> {
    let pointer = format!("/arguments/{index}");
    match text(&value["kind"], &pointer)? {
        "boolean" => value["value"]
            .as_bool()
            .map(fsl_replay::Value::Boolean)
            .ok_or_else(|| Failure::decode(pointer, "expected a Boolean")),
        "integer" => {
            let spelling = text(&value["decimal"], &pointer)?;
            let integer =
                fsl_replay::Integer::parse_canonical(spelling, exec.bounds(), exec.builder())
                    .map_err(|stop| kernel_stop_failure(exec, stop))?;
            Ok(fsl_replay::Value::Integer(integer))
        }
        "population" => {
            let name = text(&value["name"], &pointer)?;
            let binding = objects
                .population_binding(&fsl_semantics::model::key::PopulationKey::decode(
                    name.to_owned(),
                ))
                .ok_or_else(|| Failure::decode(&pointer, "population was not admitted"))?;
            Ok(fsl_replay::Value::Population(binding.population_id()))
        }
        "reference" => {
            let universe = graph
                .key_of_value(&value["universe"], exec.bounds(), exec.builder())
                .map_err(|error| wire_graph_failure(exec, &pointer, error))?;
            let object_type = graph
                .key_of_value(&value["type"], exec.bounds(), exec.builder())
                .map_err(|error| wire_graph_failure(exec, &pointer, error))?;
            let identity = text(&value["object_identity"], &pointer)?;
            for reference in objects.references() {
                if reference.universe().root_type() != &universe
                    || reference.object().as_str() != identity
                {
                    continue;
                }
                let original = reference.object_type().original();
                let admitted_type = fsl_semantics::model::key::model_node_key(
                    original.package(),
                    "model",
                    "object_type",
                    original.node(),
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(|stop| kernel_stop_failure(exec, stop))?;
                if admitted_type == object_type {
                    return Ok(fsl_replay::Value::Reference(reference.clone()));
                }
            }
            Err(Failure::decode(
                &pointer,
                "reference is absent from the admitted object context",
            ))
        }
        _ => Err(Failure::decode(pointer, "unknown corpus input value")),
    }
}

#[cfg(test)]
mod schema_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-1325", "FR-350-AC-11", "FR-350-AC-14")]
    fn required_kind_guards_preserve_published_witness_admission_and_oneof_ambiguity() {
        let original: Value = serde_json::from_slice(
            filament_specification::published_file("proposals/conformance-corpus-v1/schema.json")
                .expect("pinned FSpec publishes the corpus schema"),
        )
        .unwrap();
        let mut guarded = original.clone();
        let alternatives = original["$defs"]["WitnessValue"]["oneOf"]
            .as_array()
            .unwrap()
            .len();
        assert_eq!(guard_witness_alternatives(&mut guarded), alternatives);
        let compile = |schema| {
            jsonschema::JSONSchema::options()
                .with_draft(jsonschema::Draft::Draft202012)
                .with_document("urn:filament:conformance-corpus:v1".to_owned(), schema)
                .compile(&json!({"$ref":"urn:filament:conformance-corpus:v1#/$defs/WitnessValue"}))
                .unwrap()
        };
        let original = compile(original);
        let guarded = compile(guarded);
        for value in [
            Value::Null,
            json!(true),
            json!({}),
            json!({"kind":"boolean", "value":true}),
            json!({"kind":"boolean", "value":"true"}),
            json!({"kind":"integer", "decimal":"9007199254740993"}),
            json!({"kind":"sequence", "elements":[]}),
            json!({"kind":"sequence", "elements":[{"kind":"boolean", "value":true}]}),
            json!({"kind":"sequence", "elements":[{"kind":"boolean", "value":"invalid"}]}),
            json!({"kind":"option", "value":null}),
            json!({"kind":"option", "value":{"kind":"boolean", "value":false}}),
            json!({"kind":"set", "elements":[], "extra":true}),
            json!({"kind":"unknown", "elements":[]}),
            json!({"elements":[]}),
        ] {
            assert_eq!(
                original.is_valid(&value),
                guarded.is_valid(&value),
                "{value}"
            );
        }
        let arm =
            json!({"type":"object", "required":["kind"], "properties":{"kind":{"const":"same"}}});
        let mut ambiguous = json!({"$defs":{"WitnessValue":{"oneOf":[arm.clone(), arm]}}});
        let unguarded = compile(ambiguous.clone());
        assert_eq!(guard_witness_alternatives(&mut ambiguous), 2);
        let guarded = compile(ambiguous);
        let value = json!({"kind":"same"});
        assert!(!unguarded.is_valid(&value));
        assert!(
            !guarded.is_valid(&value),
            "guards must not select the first matching arm"
        );
    }
}

#[cfg(test)]
mod native_compile_request_tests {
    use super::*;
    use ix_trace_rs::trace;

    #[trace("FR-660-AC-3", "TC-1741")]
    #[test]
    fn native_compile_vector_uses_request_extensions_and_corpus_operand() {
        let corpus = tempfile::tempdir().expect("corpus scratch directory");
        let inputs_directory = corpus.path().join("inputs");
        fs::create_dir(&inputs_directory).expect("fixture input directory");
        fs::write(
            inputs_directory.join("src-016-refusal.native"),
            "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nprofile r = \"ext.retention\";\nfunction malformedExtension using v(): Integer pure { 1 }\n",
        )
        .expect("write source fixture");
        fs::write(
            inputs_directory.join("src-016-refusal-compile.json"),
            br#"{"format":"native-compile/1","request":{"extensions":[{"authority":"agent-ix","capabilities":[],"depends_on":[],"file":"retention-definition-missing-member.json","identity":"ext.retention"}],"models":[],"program":{"source":{"authority":"agent-ix","document":"src-016-refusal","file":"src-016-refusal.native","formal_revision":1,"identity":"inputs/src-016-refusal.native"}}}}"#,
        )
        .expect("write native-compile request");
        fs::write(
            inputs_directory.join("retention-definition-missing-member.json"),
            br#"{"grammar_schema":{"productions":[{"clauses":["subject","days"],"keyword":"retention"}]}}"#,
        )
        .expect("write missing-member extension definition");

        let vector: Vector = serde_json::from_value(json!({
            "id":"V1-SRC-016-refusal",
            "capability_id":"V1-SRC-016",
            "class":"refusal",
            "subject":{"consumer_type":"language","operation":"compile"},
            "applicability":{"consumer_types":["language"]},
            "input":{"files":[
                {"kind":"source","path":"inputs/src-016-refusal.native"},
                {"kind":"input","path":"inputs/src-016-refusal-compile.json"},
                {"kind":"input","path":"inputs/retention-definition-missing-member.json"}
            ]},
            "expected":{"disposition":"refusal","code":"invalid_package","cause":"missing-member","details":{"locus":{"kind":"input","operand":"inputs/src-016-refusal-compile.json","member":"retention-definition-missing-member.json","pointer":"/typed_node_schema"}}}
        }))
        .expect("decode SRC-016 corpus vector");
        let inputs = Inputs::read(&vector, corpus.path())
            .unwrap_or_else(|_| panic!("read listed corpus inputs"));
        let (request_file, request_bytes) = inputs
            .native_compile_request()
            .unwrap_or_else(|_| panic!("recognize request input"))
            .unwrap_or_else(|| panic!("native-compile request is present"));
        let execution = compile_native_request(&inputs, request_file, request_bytes)
            .unwrap_or_else(|_| panic!("run the public native-compile entry point"));
        let actual = &execution.actual;

        assert_eq!(actual["code"], "invalid_package", "{actual:?}");
        assert_eq!(actual["cause"], "missing-member", "{actual:?}");
        assert_eq!(actual["stage"], "assembly", "{actual:?}");
        assert_eq!(
            actual["details"]["locus"],
            json!({
                "kind":"input",
                "operand":"inputs/src-016-refusal-compile.json",
                "member":"retention-definition-missing-member.json",
                "pointer":"/typed_node_schema"
            }),
            "{actual:?}"
        );
        assert_eq!(actual["locus"], actual["details"]["locus"], "{actual:?}");
    }
}

#[cfg(test)]
mod file_reference_tests {
    use super::{collect_file_references, Deep, Value};
    use ix_trace_rs::trace;
    use serde_json::json;

    fn recursive(value: &Value, references: &mut Vec<String>) {
        match value {
            Value::Array(values) => {
                for value in values {
                    recursive(value, references);
                }
            }
            Value::Object(object) => {
                for (name, value) in object {
                    if name == "file" {
                        if let Some(file) = value.as_str() {
                            references.push(file.to_owned());
                        }
                    }
                    recursive(value, references);
                }
            }
            Value::Null | Value::Bool(_) | Value::Number(_) | Value::String(_) => {}
        }
    }

    fn generated(seed: &mut u64, depth: usize) -> Value {
        *seed = seed.wrapping_mul(6364136223846793005).wrapping_add(1);
        match *seed % if depth == 0 { 5 } else { 8 } {
            0 => Value::Null,
            1 => Value::Bool(*seed & 8 != 0),
            2 => Value::from(*seed % 100),
            3 => Value::String("not-a-file-member".to_owned()),
            4 => json!({"file":"duplicate.native"}),
            5 => Value::Array(vec![generated(seed, depth - 1), generated(seed, depth - 1)]),
            6 => {
                let child = generated(seed, depth - 1);
                json!({"a":child, "file":"duplicate.native", "z":generated(seed, depth - 1)})
            }
            _ => {
                json!({"file":generated(seed, depth - 1), "files":["not-a-file-member"], "File":"wrong-case"})
            }
        }
    }

    #[test]
    #[trace("FR-356-AC-10")]
    fn file_reference_walk_matches_recursive_order_on_generated_inputs() {
        let mut seed = 0x9e3779b97f4a7c15;
        for _ in 0..400 {
            let value = generated(&mut seed, 7);
            let mut actual = vec!["already-collected".to_owned()];
            let mut expected = actual.clone();
            collect_file_references(&value, &mut actual);
            recursive(&value, &mut expected);
            assert_eq!(actual, expected, "{value:?}");
        }
    }

    #[test]
    #[trace("FR-356-AC-10")]
    fn file_reference_walk_keeps_duplicates_and_selects_only_exact_string_members() {
        let value = json!([
            {"file":"first.native"},
            {"file":null},
            {"file":false},
            {"file":42},
            {"file":[{"file":"duplicate.native"}, {"file":"duplicate.native"}, "ignored.native"]},
            {"file":{"file":"nested.native"}},
            {"File":"wrong-case.native", "files":"wrong-name.native"},
            "ignored.native",
            {"file":""},
            {"file":"last.native"}
        ]);
        let mut actual = vec!["prefix.native".to_owned()];
        collect_file_references(&value, &mut actual);
        assert_eq!(
            actual,
            [
                "prefix.native",
                "first.native",
                "duplicate.native",
                "duplicate.native",
                "nested.native",
                "",
                "last.native"
            ]
        );
    }

    #[test]
    #[trace("FR-356-AC-10")]
    fn file_reference_walk_handles_deep_mixed_containers_on_a_small_stack() {
        const DEPTH: usize = 100_000;
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let mut value = json!({"file":"deepest.native"});
                for level in 0..DEPTH {
                    value = if level % 2 == 0 {
                        Value::Array(vec![value, json!({"file":"array-tail.native"})])
                    } else {
                        let mut object = serde_json::Map::new();
                        object.insert("a_child".to_owned(), value);
                        object.insert(
                            "file".to_owned(),
                            Value::String("object-tail.native".to_owned()),
                        );
                        Value::Object(object)
                    };
                }
                let value = Deep::new(value);
                let mut actual = Vec::new();
                collect_file_references(&value, &mut actual);
                assert_eq!(actual.len(), DEPTH + 1);
                assert_eq!(actual[0], "deepest.native");
                for (index, file) in actual[1..].iter().enumerate() {
                    assert_eq!(
                        file,
                        if index % 2 == 0 {
                            "array-tail.native"
                        } else {
                            "object-tail.native"
                        }
                    );
                }
                drop(value);
            })
            .expect("thread starts")
            .join()
            .expect("collector and existing Deep disposal fit a 512 KiB stack");
    }
}

#[implements("FR-1061-AC-6", "FR-1062-AC-3", "FR-1063-AC-3")]
fn panic_to_tool<T>(run: impl FnOnce() -> Result<T, Failure>) -> Result<T, Failure> {
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(run))
        .unwrap_or_else(|payload| Err(Failure::panic(payload)))
}

/// Owner-native values outlive the callback that constructs the full report.
#[implements("FR-1062-AC-3", "FR-1063-AC-2", "FR-1063-AC-3")]
#[implements("FR-563-AC-22")]
#[implements("FR-350-AC-86")]
pub(super) fn with_settlement<R>(
    vector: &Vector,
    root: &Path,
    limits: &fsl_replay::CallerLimits,
    overrides: &[String],
    schemas: &Schemas,
    dispatch: Dispatch<'_>,
    settle: impl Fn(Result<Execution, Failure>) -> R,
) -> R {
    let inputs = match panic_to_tool(|| Inputs::read(vector, root)) {
        Ok(inputs) => inputs,
        Err(failure) => return settle(Err(failure)),
    };
    if vector.subject.consumer_type == ConsumerType::Runtime
        && vector.subject.operation == Operation::Run
    {
        // The monitor owner identifies JSON Lines and snapshot auxiliaries
        // before a different request owner tries to decode them as envelopes.
        match panic_to_tool(|| native_monitor::request(&inputs)) {
            Err(failure) => return settle(Err(failure)),
            Ok(Some(_)) => {
                return settle(panic_to_tool(|| {
                    execute(vector, root, limits, overrides, schemas, dispatch, &inputs)
                }));
            }
            Ok(None) => {}
        }
        match panic_to_tool(|| runtime_authority::request(&inputs)) {
            Err(failure) => return settle(Err(failure)),
            Ok(Some((file, bytes))) => {
                return runtime_authority::with_settlement(
                    &inputs,
                    file,
                    bytes,
                    &vector.expected,
                    limits.spine,
                    dispatch.cancel,
                    |execution, _, _| settle(execution),
                )
            }
            Ok(None) => {}
        }
        match panic_to_tool(|| runtime_query::request(&inputs)) {
            Err(failure) => return settle(Err(failure)),
            Ok(Some((file, bytes))) => {
                return runtime_query::with_settlement(
                    &inputs,
                    file,
                    bytes,
                    &vector.expected,
                    |execution, _, _, _| settle(execution),
                )
            }
            Ok(None) => {}
        }
    }
    let result =
        panic_to_tool(|| execute(vector, root, limits, overrides, schemas, dispatch, &inputs));
    settle(result)
}
