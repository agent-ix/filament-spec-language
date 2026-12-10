// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed recording result subtrees; byte admission establishes no lifecycle authority.

use super::{Code, ConformanceAttemptOutcomeOutput, OutcomeReadError};
use fsl_foundation::{WorkflowInstanceKey, WorkflowKeyCode};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::collections::BTreeSet;

/// The native lifecycle owner's unchanged five summary spellings.
#[derive(
    Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize, filament_canonical::FixedShape,
)]
#[serde(rename_all = "kebab-case")]
pub enum ConformanceRecoveryOutcome {
    /// No registration activated.
    Untriggered,
    /// An authentic activated registration still has its live thread.
    Pending,
    /// Every activated registration recovered.
    Recovered,
    /// Recovered and unsuccessful registrations coexist.
    PartiallyRecovered,
    /// Activated registrations exist and none recovered.
    Unrecovered,
}

/// One original workflow instance's final authoritative native summary.
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize, filament_canonical::FixedShape)]
#[serde(deny_unknown_fields)]
pub struct ConformanceInstanceRecoveryOutput {
    /// The original runtime's exact authority-qualified opaque key.
    pub instance: WorkflowInstanceKey,
    /// The native lifecycle result, independent of attempt labels.
    pub outcome: ConformanceRecoveryOutcome,
}

/// Catalog causes for an invalid recording result.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum RecordingResultCause {
    /// A required member is absent.
    MissingMember,
    /// A closed subtree contains an undeclared member.
    UnknownMember,
    /// A present value violates its contract.
    InvalidValue,
}

impl RecordingResultCause {
    /// The catalog spelling, independent of display messages.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::MissingMember => "missing-member",
            Self::UnknownMember => "unknown-member",
            Self::InvalidValue => "invalid-value",
        }
    }

    /// Every recording-result cause.
    pub const fn all() -> &'static [Self] {
        &[Self::MissingMember, Self::UnknownMember, Self::InvalidValue]
    }

    /// Resolve an exact catalog spelling.
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|cause| cause.as_str() == code)
    }
}

impl std::fmt::Display for RecordingResultCause {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.as_str())
    }
}

fn failure(cause: RecordingResultCause, pointer: &str) -> OutcomeReadError {
    OutcomeReadError::Recording {
        cause,
        pointer: pointer.to_owned(),
        locus: String::new(),
    }
}

#[implements("FR-990-AC-20", "FR-621-AC-42")]
pub(super) fn read_in_document(
    value: &Value,
    carrying: &Value,
    document: &Value,
    locus: &str,
) -> Result<(), OutcomeReadError> {
    read_with_context(value, carrying, Some(document)).map_err(|error| match error {
        OutcomeReadError::Recording { cause, pointer, .. } => OutcomeReadError::Recording {
            cause,
            pointer,
            locus: locus.to_owned(),
        },
        error => error,
    })
}

fn invalid(pointer: &str) -> OutcomeReadError {
    failure(RecordingResultCause::InvalidValue, pointer)
}

fn child(pointer: &str, member: &str) -> String {
    format!("{pointer}/{}", member.replace('~', "~0").replace('/', "~1"))
}

fn object<'a>(value: &'a Value, pointer: &str) -> Result<&'a Map<String, Value>, OutcomeReadError> {
    value.as_object().ok_or_else(|| invalid(pointer))
}

fn closed(
    value: &Map<String, Value>,
    names: &[&str],
    pointer: &str,
) -> Result<(), OutcomeReadError> {
    for member in value.keys() {
        if !names.contains(&member.as_str()) {
            return Err(failure(
                RecordingResultCause::UnknownMember,
                &child(pointer, member),
            ));
        }
    }
    Ok(())
}

fn required<'a>(
    value: &'a Map<String, Value>,
    name: &str,
    pointer: &str,
) -> Result<&'a Value, OutcomeReadError> {
    value
        .get(name)
        .ok_or_else(|| failure(RecordingResultCause::MissingMember, &child(pointer, name)))
}

fn array<'a>(value: &'a Value, pointer: &str) -> Result<&'a [Value], OutcomeReadError> {
    value
        .as_array()
        .map(Vec::as_slice)
        .ok_or_else(|| invalid(pointer))
}

fn index(value: &Value, pointer: &str) -> Result<usize, OutcomeReadError> {
    value
        .as_u64()
        .filter(|value| *value <= 9_007_199_254_740_991)
        .and_then(|value| usize::try_from(value).ok())
        .ok_or_else(|| invalid(pointer))
}

fn member_text<'a>(
    value: &'a Map<String, Value>,
    name: &str,
    pointer: &str,
) -> Result<&'a str, OutcomeReadError> {
    required(value, name, pointer)?
        .as_str()
        .ok_or_else(|| invalid(&child(pointer, name)))
}

fn key(value: &Value, pointer: &str) -> Result<WorkflowInstanceKey, OutcomeReadError> {
    WorkflowInstanceKey::read(value).map_err(|error| {
        failure(
            match error.code() {
                WorkflowKeyCode::MissingMember => RecordingResultCause::MissingMember,
                WorkflowKeyCode::UnknownMember => RecordingResultCause::UnknownMember,
                _ => RecordingResultCause::InvalidValue,
            },
            &format!("{pointer}{}", error.pointer()),
        )
    })
}

/// Validate a recording item or its terminal payload using only wire facts.
///
/// The containing heterogeneous item stays open. Original observation bounds,
/// exact labels and native lifecycle provenance require the retained operation.
/// Generic invalid-input diagnostics never establish the evidence-refusal exception.
///
/// # Errors
/// Returns `invalid_result` with a typed catalog cause and entry-relative pointer.
#[implements(
    "FSpec-FR-059-AC-15",
    "FSpec-FR-059-AC-17",
    "FR-990-AC-16",
    "FR-990-AC-17",
    "FR-990-AC-18",
    "FR-990-AC-20"
)]
pub fn read_recording_result_entry(value: &Value) -> Result<(), OutcomeReadError> {
    read_with_context(value, value, None)
}

#[implements("FR-990-AC-20", "FR-621-AC-42")]
fn read_with_context(
    value: &Value,
    carrying: &Value,
    failure_document: Option<&Value>,
) -> Result<(), OutcomeReadError> {
    let Some(entry) = value.as_object() else {
        return Ok(());
    };
    if !is_recording_result_entry(entry) {
        return Ok(());
    }
    if carrying.get("recording").is_some() && entry.get("recording") != carrying.get("recording") {
        return Err(invalid("/recording"));
    }
    let identity = object(required(entry, "recording", "")?, "/recording")?;
    closed(identity, &["authority", "identity"], "/recording")?;
    for name in ["authority", "identity"] {
        if member_text(identity, name, "/recording")?.is_empty() {
            return Err(invalid(&child("/recording", name)));
        }
    }
    let closure = object(required(entry, "closure", "")?, "/closure")?;
    closed(closure, &["state", "producer", "premises"], "/closure")?;
    let state = member_text(closure, "state", "/closure")?;
    if !["closed", "open", "incomplete", "contradicted"].contains(&state) {
        return Err(invalid("/closure/state"));
    }
    if member_text(closure, "producer", "/closure")? != "recording" {
        return Err(invalid("/closure/producer"));
    }
    for (position, premise) in array(
        required(closure, "premises", "/closure")?,
        "/closure/premises",
    )?
    .iter()
    .enumerate()
    {
        let at = format!("/closure/premises/{position}");
        let premise = object(premise, &at)?;
        closed(premise, &["kind", "node", "instance", "role_instance"], &at)?;
        if !["execution", "branch", "workflow"].contains(&member_text(premise, "kind", &at)?) {
            return Err(invalid(&child(&at, "kind")));
        }
        if let Some(instance) = premise.get("instance") {
            key(instance, &child(&at, "instance"))?;
        }
        if let Some(role) = premise.get("role_instance") {
            read_role(role, &child(&at, "role_instance"))?;
        }
    }
    read_payload(entry, "", false, carrying, failure_document)?;
    if entry.contains_key("request_index")
        && entry.contains_key("record")
        && !entry.contains_key("accounting")
    {
        let applicable = failure_document.is_some_and(failure_frame)
            && classify_payload(entry, "", false, carrying, failure_document)?;
        if !applicable {
            return Err(failure(RecordingResultCause::MissingMember, "/accounting"));
        }
    }
    if let Some(prefixes) = entry.get("prefixes") {
        for (position, prefix) in array(prefixes, "/prefixes")?.iter().enumerate() {
            let pointer = format!("/prefixes/{position}");
            let prefix = object(prefix, &pointer)?;
            closed(
                prefix,
                &[
                    "observations",
                    "label",
                    "obligations",
                    "instance_recovery",
                    "cause",
                    "diagnostic",
                ],
                &pointer,
            )?;
            index(
                required(prefix, "observations", &pointer)?,
                &child(&pointer, "observations"),
            )?;
            read_payload(prefix, &pointer, true, carrying, failure_document)?;
        }
    }
    Ok(())
}

#[implements("FR-990-AC-20", "FR-621-AC-38", "FR-621-AC-42")]
pub(crate) fn is_recording_result_entry(entry: &Map<String, Value>) -> bool {
    (entry.contains_key("recording")
        && entry
            .keys()
            .any(|member| member != "recording" && is_recording_result_member(member)))
        || entry
            .get("closure")
            .and_then(|closure| closure.get("producer"))
            .and_then(Value::as_str)
            == Some("recording")
}

pub(crate) fn is_recording_result_member(name: &str) -> bool {
    matches!(
        name,
        "obligations"
            | "closure"
            | "global"
            | "max_messages"
            | "projections"
            | "recording"
            | "prefixes"
            | "instance_recovery"
    )
}

#[implements(
    "FR-990-AC-16",
    "FR-990-AC-17",
    "FR-990-AC-18",
    "FR-990-AC-19",
    "FR-990-AC-20",
    "FSpec-FR-059-AC-17"
)]
fn read_payload(
    entry: &Map<String, Value>,
    pointer: &str,
    prefix: bool,
    carrying: &Value,
    failure_document: Option<&Value>,
) -> Result<(), OutcomeReadError> {
    let rows_pointer = child(pointer, "obligations");
    for (position, row) in array(required(entry, "obligations", pointer)?, &rows_pointer)?
        .iter()
        .enumerate()
    {
        read_row(
            row,
            &format!("{rows_pointer}/{position}"),
            entry
                .get("closure")
                .and_then(|value| value.get("state"))
                .and_then(Value::as_str)
                == Some("closed"),
        )?;
    }
    // A disposition's record repeats the entry's diagnostic (FR-621); the two
    // are one diagnostic.
    if let (Some(own), Some(recorded)) = (
        entry.get("diagnostic"),
        entry
            .get("record")
            .and_then(|record| record.get("diagnostic")),
    ) {
        if own != recorded {
            return Err(invalid(&child(&child(pointer, "record"), "diagnostic")));
        }
    }
    let partial = classify_payload(entry, pointer, prefix, carrying, failure_document)?;
    // An incremental aggregate is represented by its ordered prefix list.
    // It has no whole-record global/recovery summary until a complete
    // assessment exists; each prefix is validated separately below.
    let prefix_aggregate = !prefix
        && entry.contains_key("prefixes")
        && !entry.contains_key("global")
        && !entry.contains_key("instance_recovery");
    if partial {
        // The record is checked whether or not it holds the terminal. A record
        // that is itself a recording entry is read as one by the document reader.
        let record = entry
            .get("record")
            .and_then(Value::as_object)
            .filter(|record| !prefix && !is_recording_result_entry(record));
        for member in [
            "global",
            "instance_recovery",
            "basis",
            "certification",
            "certificate",
            "evidence",
            "decisive",
            "witness",
            "counterexample",
            "replay",
        ] {
            if entry.contains_key(member) {
                return Err(invalid(&child(pointer, member)));
            }
            if record.is_some_and(|record| record.contains_key(member)) {
                return Err(invalid(&child(&child(pointer, "record"), member)));
            }
        }
    } else if let Some(summaries) = entry.get("instance_recovery") {
        read_summaries(summaries, &child(pointer, "instance_recovery"))?;
    } else if !prefix_aggregate {
        return Err(failure(
            RecordingResultCause::MissingMember,
            &child(pointer, "instance_recovery"),
        ));
    }
    if !prefix && !partial && !prefix_aggregate {
        let global_pointer = child(pointer, "global");
        let global = object(required(entry, "global", pointer)?, &global_pointer)?;
        closed(
            global,
            &["label", "basis", "complete", "cause"],
            &global_pointer,
        )?;
        for name in ["label", "basis"] {
            member_text(global, name, &global_pointer)?;
        }
        if !required(global, "complete", &global_pointer)?.is_boolean() {
            return Err(invalid(&child(&global_pointer, "complete")));
        }
    }
    Ok(())
}

#[implements("FR-990-AC-20")]
fn terminal<'a>(
    entry: &'a Map<String, Value>,
    pointer: &str,
    prefix: bool,
) -> (&'a Map<String, Value>, String) {
    if !prefix {
        if let Some(record) = entry
            .get("record")
            .and_then(Value::as_object)
            .filter(|record| {
                // A record holding only the entry's repeated diagnostic is not
                // the terminal: the entry's own members are.
                let members = ["result", "cause", "diagnostic"];
                record.contains_key("result")
                    || record.contains_key("cause")
                    || (record.contains_key("diagnostic")
                        && !members.iter().any(|member| entry.contains_key(*member)))
            })
        {
            return (record, child(pointer, "record"));
        }
    }
    (entry, pointer.to_owned())
}

#[implements("FR-990-AC-19", "FR-990-AC-20")]
fn closed_diagnostic<'a>(
    terminal: &'a Map<String, Value>,
    pointer: &str,
) -> Result<&'a Map<String, Value>, OutcomeReadError> {
    let at = child(pointer, "diagnostic");
    let diagnostic = object(required(terminal, "diagnostic", pointer)?, &at)?;
    closed(diagnostic, &["code", "cause", "detail"], &at)?;
    for member in ["code", "cause"] {
        member_text(diagnostic, member, &at)?;
    }
    object(required(diagnostic, "detail", &at)?, &child(&at, "detail"))?;
    Ok(diagnostic)
}

#[implements("FR-990-AC-19", "FR-990-AC-20", "FR-621-AC-42")]
fn classify_payload(
    entry: &Map<String, Value>,
    pointer: &str,
    prefix: bool,
    carrying: &Value,
    failure_document: Option<&Value>,
) -> Result<bool, OutcomeReadError> {
    let (terminal, at) = terminal(entry, pointer, prefix);
    let result = terminal
        .get(if prefix { "label" } else { "result" })
        .and_then(Value::as_str);
    let cause = terminal.get("cause");
    let kind = cause
        .and_then(|cause| cause.get("kind"))
        .and_then(Value::as_str);
    if result == Some("declined") && kind == Some("incomplete-input") {
        closed_diagnostic(terminal, &at)?;
        return Ok(true);
    }
    let category = carrying.get("category").and_then(Value::as_str);
    let native_stop = match (result, category, kind) {
        (Some("incomplete"), Some("incomplete"), Some("cancelled")) => {
            let cause = object(required(terminal, "cause", &at)?, &child(&at, "cause"))?;
            closed(cause, &["kind", "source"], &child(&at, "cause"))?;
            let source = member_text(cause, "source", &child(&at, "cause"))?;
            if !matches!(source, "requested" | "deadline") {
                return Err(invalid(&child(&child(&at, "cause"), "source")));
            }
            true
        }
        (Some("declined"), Some("refusal"), Some("refused")) => {
            cause
                .and_then(|cause| cause.get("code"))
                .and_then(Value::as_str)
                == Some("stage_limit_exceeded")
        }
        (Some("incomplete"), Some("incomplete"), Some("limit-reached")) => {
            let cause = object(required(terminal, "cause", &at)?, &child(&at, "cause"))?;
            if cause.len() == 1 {
                true
            } else {
                let cause_pointer = child(&at, "cause");
                closed(
                    cause,
                    &["kind", "limit", "value", "setting"],
                    &cause_pointer,
                )?;
                if member_text(cause, "limit", &cause_pointer)? != "input_bytes" {
                    return Err(invalid(&child(&cause_pointer, "limit")));
                }
                index(
                    required(cause, "value", &cause_pointer)?,
                    &child(&cause_pointer, "value"),
                )?;
                if member_text(cause, "setting", &cause_pointer)? != "identity.input_bytes" {
                    return Err(invalid(&child(&cause_pointer, "setting")));
                }
                true
            }
        }
        (Some("failed"), Some("internal-failure"), Some("established-invariant-broken")) => {
            cause
                .and_then(|cause| cause.get("code"))
                .and_then(Value::as_str)
                == Some("runtime_invariant")
        }
        _ => false,
    };
    if native_stop {
        if terminal.contains_key("diagnostic") {
            closed_diagnostic(terminal, &at)?;
        }
        return Ok(true);
    }
    if !prefix
        && result.is_none()
        && cause.is_none()
        && acquisition_display(carrying, failure_document)?
    {
        return Ok(true);
    }
    let recording_refusal = result == Some("declined")
        && kind == Some("invalid-input")
        && category == Some("refusal")
        && cause
            .and_then(|cause| cause.get("code"))
            .and_then(Value::as_str)
            == Some(Code::InvalidRuntimeInput.as_str());
    let selection_refusal = result.is_none()
        && cause.is_none()
        && category == Some("refusal")
        && (prefix
            || carrying
                .get("record")
                .and_then(|record| record.get("settled_by"))
                .and_then(Value::as_str)
                == Some("disposition"));
    if result == Some("unsupported")
        && category == Some("unsupported")
        && cause.is_none()
        && (prefix
            || carrying
                .get("record")
                .and_then(|record| record.get("settled_by"))
                .and_then(Value::as_str)
                == Some("disposition"))
    {
        let diagnostic = closed_diagnostic(terminal, &at)?;
        if diagnostic.get("code").and_then(Value::as_str)
            == Some(Code::UnsupportedConstruct.as_str())
            && diagnostic.get("cause").and_then(Value::as_str) == Some("not-yet-implemented")
        {
            return Ok(true);
        }
    }
    if recording_refusal || selection_refusal {
        let diagnostic = closed_diagnostic(terminal, &at)?;
        if evidence_diagnostic(carrying, diagnostic, recording_refusal, &at)? {
            return Ok(true);
        }
        return Err(failure(RecordingResultCause::MissingMember, "/diagnostics"));
    }
    if prefix {
        member_text(entry, "label", pointer)?;
    }
    Ok(false)
}

#[implements("FR-990-AC-20")]
fn valid_pointer(pointer: &str) -> bool {
    if !pointer.is_empty() && !pointer.starts_with('/') {
        return false;
    }
    let mut bytes = pointer.bytes();
    while let Some(byte) = bytes.next() {
        if byte == b'~' && !matches!(bytes.next(), Some(b'0' | b'1')) {
            return false;
        }
    }
    true
}

#[implements("FR-990-AC-20")]
fn evidence_diagnostic(
    carrying: &Value,
    terminal: &Map<String, Value>,
    recording: bool,
    pointer: &str,
) -> Result<bool, OutcomeReadError> {
    let expected_code = if recording {
        Code::InvalidRuntimeInput.as_str()
    } else {
        Code::InvalidRequest.as_str()
    };
    if terminal.get("code").and_then(Value::as_str) != Some(expected_code)
        || !matches!(
            terminal.get("cause").and_then(Value::as_str),
            Some("invalid-value" | "missing-member" | "unknown-member")
        )
    {
        return Ok(false);
    }
    let Some(diagnostics) = carrying.get("diagnostics").and_then(Value::as_array) else {
        return Ok(false);
    };
    for (index, diagnostic) in diagnostics.iter().enumerate() {
        let Some(locus) = diagnostic
            .get("locus")
            .filter(|locus| locus.get("kind").and_then(Value::as_str) == Some("document"))
        else {
            continue;
        };
        let diagnostic_pointer = format!("/diagnostics/{index}");
        for (member, expected) in [
            ("code", terminal.get("code")),
            ("cause", terminal.get("cause")),
            ("details", terminal.get("detail")),
        ] {
            if diagnostic.get(member) != expected {
                return Err(invalid(&child(&diagnostic_pointer, member)));
            }
        }
        let diagnostic_object = object(diagnostic, &diagnostic_pointer)?;
        closed(
            diagnostic_object,
            &[
                "code",
                "cause",
                "details",
                "locus",
                "message",
                "construct",
                "declaration",
                "hint",
                "label",
                "profile",
                "text",
                "selection",
            ],
            &diagnostic_pointer,
        )?;
        member_text(diagnostic_object, "message", &diagnostic_pointer)?;
        let at = format!("/diagnostics/{index}/locus");
        closed(
            object(locus, &at)?,
            &["kind", "document", "path", "pointer", "object", "member"],
            &at,
        )?;
        let document = locus.get("document").filter(|document| !document.is_null());
        if if recording {
            document != carrying.get("recording")
        } else {
            document.is_some()
        } {
            return Err(invalid(&child(&at, "document")));
        }
        if locus
            .get("path")
            .is_some_and(|path| !path.is_null() && !path.is_string())
        {
            return Err(invalid(&child(&at, "path")));
        }
        let actual = locus
            .get("pointer")
            .and_then(Value::as_str)
            .ok_or_else(|| invalid(&child(&at, "pointer")))?;
        if !valid_pointer(actual) {
            return Err(invalid(&child(&at, "pointer")));
        }
        if recording {
            if let Some(pointer) = terminal
                .get("detail")
                .and_then(|detail| detail.get("pointer"))
            {
                if pointer.as_str() != Some(actual) {
                    return Err(invalid(&child(&at, "pointer")));
                }
            }
        }
        if !recording {
            let member = terminal
                .get("detail")
                .and_then(|detail| detail.get("member"))
                .and_then(Value::as_str);
            let item_index = carrying.get("request_index").and_then(Value::as_u64);
            let attributed = item_index
                .is_some_and(|index| actual.starts_with(&format!("/request/items/{index}/")));
            if member != Some(actual) || !attributed {
                return Err(invalid(&child(
                    &child(&child(pointer, "diagnostic"), "detail"),
                    "member",
                )));
            }
        }
        return Ok(true);
    }
    Ok(false)
}

#[implements("FR-621-AC-42", "FR-990-AC-20")]
fn failure_frame(document: &Value) -> bool {
    if document.get("operation").and_then(Value::as_str) != Some("analyze")
        || document.get("last_stage") != Some(&Value::Null)
        || document.get("result") != Some(&Value::Null)
        || !document
            .get("artifacts")
            .and_then(Value::as_array)
            .is_some_and(Vec::is_empty)
        || !document
            .get("registry")
            .and_then(Value::as_array)
            .is_some_and(Vec::is_empty)
        || document
            .pointer("/aggregate/status")
            .and_then(Value::as_str)
            != Some("incomplete")
        || !document
            .pointer("/aggregate/gaps")
            .and_then(Value::as_array)
            .is_some_and(Vec::is_empty)
    {
        return false;
    }
    let Some(diagnostics) = document
        .get("diagnostics")
        .and_then(Value::as_array)
        .filter(|diagnostics| diagnostics.len() == 1)
    else {
        return false;
    };
    let diagnostic = &diagnostics[0];
    if diagnostic.get("locus") != Some(&Value::Null)
        || !diagnostic.get("details").is_some_and(Value::is_object)
    {
        return false;
    }
    let Some(code) = diagnostic
        .get("code")
        .and_then(Value::as_str)
        .and_then(Code::from_code)
    else {
        return false;
    };
    let admitted = matches!(
        code,
        Code::InvalidResult
            | Code::StageLimitExceeded
            | Code::ResourceExhausted
            | Code::Cancelled
            | Code::UnsupportedConstruct
            | Code::RuntimeInvariant
            | Code::OutputFailure
            | Code::UnknownRequiredFeature
            | Code::InvalidRuntimeInput
    );
    admitted && document.get("category").and_then(Value::as_str) == Some(code.category().as_str())
}

#[implements("FR-621-AC-42", "FR-990-AC-20")]
fn acquisition_display(
    carrying: &Value,
    document: Option<&Value>,
) -> Result<bool, OutcomeReadError> {
    let Some(document) = document.filter(|document| failure_frame(document)) else {
        return Ok(false);
    };
    if carrying.get("category") != document.get("category") {
        return Ok(false);
    }
    let Some(record) = carrying.get("record").and_then(Value::as_object) else {
        return Ok(false);
    };
    // FR-621: a disposition record carries its FR-272 diagnostic.
    if record.len() != 2
        || record.get("settled_by").and_then(Value::as_str) != Some("disposition")
        || record.get("diagnostic") != carrying.get("diagnostic")
    {
        return Ok(false);
    }
    let Some(diagnostic) = carrying.get("diagnostic").and_then(Value::as_object) else {
        return Ok(false);
    };
    closed(diagnostic, &["code", "cause", "detail"], "/diagnostic")?;
    member_text(diagnostic, "code", "/diagnostic")?;
    let detail = object(
        required(diagnostic, "detail", "/diagnostic")?,
        "/diagnostic/detail",
    )?;
    let outer = &document["diagnostics"][0];
    let expected_cause = outer.get("cause").filter(|cause| !cause.is_null());
    if diagnostic.get("code") != outer.get("code") || diagnostic.get("cause") != expected_cause {
        return Ok(false);
    }
    acquisition_detail(detail, &outer["details"])?;
    for member in [
        "result",
        "cause",
        "backend",
        "tool",
        "limits",
        "warnings",
        "fingerprint",
    ] {
        if carrying.get(member).is_some() {
            return Err(invalid(&child("", member)));
        }
    }
    let accounting = object(
        carrying
            .get("accounting")
            .ok_or_else(|| failure(RecordingResultCause::MissingMember, "/accounting"))?,
        "/accounting",
    )?;
    closed(accounting, &["request_index", "settled_by"], "/accounting")?;
    if required(accounting, "request_index", "/accounting")?
        != carrying
            .get("request_index")
            .ok_or_else(|| failure(RecordingResultCause::MissingMember, "/request_index"))?
    {
        return Err(invalid("/accounting/request_index"));
    }
    if member_text(accounting, "settled_by", "/accounting")? != "disposition" {
        return Err(invalid("/accounting/settled_by"));
    }
    Ok(true)
}

#[implements("FR-621-AC-42", "FR-990-AC-20")]
fn acquisition_detail(detail: &Map<String, Value>, outer: &Value) -> Result<(), OutcomeReadError> {
    let at = "/diagnostic/detail";
    let outer = object(outer, at)?;
    let locus = member_text(detail, "locus", at)?;
    let attributed = detail.contains_key("pointer");
    let expected_locus = if attributed {
        outer.get("locus").and_then(Value::as_str).unwrap_or("")
    } else {
        ""
    };
    if locus != expected_locus {
        return Err(invalid(&child(at, "locus")));
    }
    for (member, value) in detail {
        if member == "locus" {
            continue;
        }
        if outer.get(member) != Some(value)
            || (member == "value" && outer.contains_key("pointer") && !attributed)
        {
            return Err(invalid(&child(at, member)));
        }
    }
    for (member, value) in outer {
        if member == "locus"
            || member == "pointer"
            || (member == "value" && outer.contains_key("pointer"))
        {
            continue;
        }
        if detail.get(member) != Some(value) {
            return Err(failure(
                RecordingResultCause::MissingMember,
                &child(at, member),
            ));
        }
    }
    Ok(())
}

/// Shape applicability only; the original session must verify its retained Err.
#[implements("FR-621-AC-37", "FR-621-AC-38", "FR-621-AC-42", "FR-990-AC-20")]
pub(super) fn accounting_may_be_absent(
    item: &Value,
    document: &Value,
) -> Result<bool, OutcomeReadError> {
    let Some(entry) = item
        .as_object()
        .filter(|entry| is_recording_result_entry(entry))
    else {
        return Ok(false);
    };
    if !failure_frame(document) {
        return Ok(false);
    }
    classify_payload(entry, "", false, item, Some(document))
}

#[implements("FR-990-AC-15", "FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18")]
fn read_row(value: &Value, pointer: &str, is_closed: bool) -> Result<(), OutcomeReadError> {
    let row = object(value, pointer)?;
    let obligation_pointer = child(pointer, "obligation");
    let obligation = object(required(row, "obligation", pointer)?, &obligation_pointer)?;
    let kind = member_text(obligation, "kind", &obligation_pointer)?;
    if ![
        "causal-order",
        "enabledness",
        "channel-premise",
        "constraint",
        "control",
        "window",
        "compensation",
        "requirement",
        "closure",
    ]
    .contains(&kind)
    {
        return Err(invalid(&child(&obligation_pointer, "kind")));
    }
    // Missing evidence precedes malformed evidence and all other row members.
    if ["channel-premise", "window", "compensation"].contains(&kind) {
        required(row, "witness", pointer)?;
    }
    closed(
        row,
        &[
            "obligation",
            "verdict",
            "cause",
            "basis",
            "witness",
            "attempt_outcomes",
            "violations",
            "awaiting",
        ],
        pointer,
    )?;
    closed(
        obligation,
        &["kind", "node", "instance", "role_instance"],
        &obligation_pointer,
    )?;
    if let Some(node) = obligation.get("node") {
        if !node.as_str().is_some_and(|node| !node.is_empty()) {
            return Err(invalid(&child(&obligation_pointer, "node")));
        }
    }
    if let Some(instance) = obligation.get("instance") {
        key(instance, &child(&obligation_pointer, "instance"))?;
    }
    if obligation.contains_key("role_instance") && kind != "control" {
        return Err(invalid(&child(&obligation_pointer, "role_instance")));
    }
    if let Some(role) = obligation.get("role_instance") {
        read_role(role, &child(&obligation_pointer, "role_instance"))?;
    }
    let verdict = member_text(row, "verdict", pointer)?;
    if !["satisfied", "violated", "pending"].contains(&verdict) {
        return Err(invalid(&child(pointer, "verdict")));
    }
    if member_text(row, "basis", pointer)? != "observed" {
        return Err(invalid(&child(pointer, "basis")));
    }
    if verdict == "violated" {
        if ![
            "unexpected",
            "missing",
            "misordered",
            "duplicated",
            "wrongly-correlated",
        ]
        .contains(&member_text(row, "cause", pointer)?)
        {
            return Err(invalid(&child(pointer, "cause")));
        }
    } else if row.contains_key("cause") {
        return Err(invalid(&child(pointer, "cause")));
    }
    let mut witnesses = Vec::new();
    if let Some(witness) = row.get("witness") {
        let witness_pointer = child(pointer, "witness");
        let mut seen = BTreeSet::new();
        for (position, value) in array(witness, &witness_pointer)?.iter().enumerate() {
            let at = format!("{witness_pointer}/{position}");
            let observation = index(value, &at)?;
            if !seen.insert(observation) {
                return Err(invalid(&at));
            }
            witnesses.push(observation);
        }
    }
    if kind == "compensation" {
        // The endpoints may be the effect and selected commit even when their
        // indices are out of numeric order. Every interior representative is
        // an attempt/recovery observation and retains numeric presentation order.
        if witnesses.len() > 3 {
            for position in 2..witnesses.len() - 1 {
                if witnesses[position] <= witnesses[position - 1] {
                    return Err(invalid(&format!("{pointer}/witness/{position}")));
                }
            }
        }
        let attempts_pointer = child(pointer, "attempt_outcomes");
        let attempts = array(
            required(row, "attempt_outcomes", pointer)?,
            &attempts_pointer,
        )?;
        let mut seen = BTreeSet::new();
        let mut previous = None;
        for (position, value) in attempts.iter().enumerate() {
            let at = format!("{attempts_pointer}/{position}");
            let attempt = object(value, &at)?;
            closed(attempt, &["observation", "outcome"], &at)?;
            let observation = index(
                required(attempt, "observation", &at)?,
                &child(&at, "observation"),
            )?;
            let outcome = member_text(attempt, "outcome", &at)?;
            if !ConformanceAttemptOutcomeOutput::is_valid_outcome(outcome) {
                return Err(invalid(&child(&at, "outcome")));
            }
            if !seen.insert(observation) {
                return Err(invalid(&child(&at, "observation")));
            }
            let Some(witness_position) = witnesses.iter().position(|value| *value == observation)
            else {
                return Err(invalid(&child(&at, "observation")));
            };
            if previous.is_some_and(|previous| witness_position <= previous) {
                return Err(invalid(&child(&at, "observation")));
            }
            previous = Some(witness_position);
            let _: ConformanceAttemptOutcomeOutput =
                serde_json::from_value(value.clone()).map_err(|_| invalid(&at))?;
        }
        ordered(
            row,
            "violations",
            &[
                "registration-after-commit",
                "compensation-before-forward-effect",
                "compensation-after-commit",
                "retry-bound-exceeded",
            ],
            verdict == "violated",
            pointer,
        )?;
        if let Some(violations) = row.get("violations").and_then(Value::as_array) {
            let cause = if violations
                .iter()
                .any(|value| value.as_str() != Some("retry-bound-exceeded"))
            {
                "misordered"
            } else {
                "unexpected"
            };
            if member_text(row, "cause", pointer)? != cause {
                return Err(invalid(&child(pointer, "cause")));
            }
        }
        ordered(
            row,
            "awaiting",
            &[
                "registration",
                "forward-effect",
                "compensation-effect",
                "commit",
            ],
            verdict == "pending" && !is_closed,
            pointer,
        )?;
    } else {
        for member in ["attempt_outcomes", "violations", "awaiting"] {
            if row.contains_key(member) {
                return Err(invalid(&child(pointer, member)));
            }
        }
    }
    Ok(())
}

fn read_role(value: &Value, pointer: &str) -> Result<(), OutcomeReadError> {
    let role = object(value, pointer)?;
    closed(role, &["authority", "identity"], pointer)?;
    for member in ["authority", "identity"] {
        if member_text(role, member, pointer)?.is_empty() {
            return Err(invalid(&child(pointer, member)));
        }
    }
    Ok(())
}

fn ordered(
    row: &Map<String, Value>,
    name: &str,
    vocabulary: &[&str],
    allowed: bool,
    pointer: &str,
) -> Result<(), OutcomeReadError> {
    let Some(value) = row.get(name) else {
        return Ok(());
    };
    let pointer = child(pointer, name);
    if !allowed {
        return Err(invalid(&pointer));
    }
    let values = array(value, &pointer)?;
    if values.is_empty() {
        return Err(invalid(&pointer));
    }
    let mut previous = None;
    for (position, value) in values.iter().enumerate() {
        let at = format!("{pointer}/{position}");
        let Some(rank) = value
            .as_str()
            .and_then(|value| vocabulary.iter().position(|candidate| *candidate == value))
        else {
            return Err(invalid(&at));
        };
        if previous.is_some_and(|previous| rank <= previous) {
            return Err(invalid(&at));
        }
        previous = Some(rank);
    }
    Ok(())
}

#[implements("FSpec-FR-059-AC-15")]
fn read_summaries(value: &Value, pointer: &str) -> Result<(), OutcomeReadError> {
    let mut previous = None;
    for (position, value) in array(value, pointer)?.iter().enumerate() {
        let at = format!("{pointer}/{position}");
        let summary = object(value, &at)?;
        closed(summary, &["instance", "outcome"], &at)?;
        let instance = key(required(summary, "instance", &at)?, &child(&at, "instance"))?;
        if previous
            .as_ref()
            .is_some_and(|previous| &instance <= previous)
        {
            return Err(invalid(&child(&at, "instance")));
        }
        required(summary, "outcome", &at)?;
        let _: ConformanceInstanceRecoveryOutput =
            serde_json::from_value(value.clone()).map_err(|_| invalid(&child(&at, "outcome")))?;
        previous = Some(instance);
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::{read_recording_result_entry, OutcomeReadError, RecordingResultCause};
    use crate::read_outcome_document;
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    fn native_item(
        terminal: &mut crate::TerminalRecord,
        diagnostics: Vec<crate::OutcomeDiagnostic>,
    ) -> Value {
        typed_item(terminal, diagnostics, true)
    }

    fn typed_item(
        terminal: &mut crate::TerminalRecord,
        diagnostics: Vec<crate::OutcomeDiagnostic>,
        nest_terminal_members: bool,
    ) -> Value {
        use crate::outcome::{
            ConformanceClosureOutput, ConformanceRecordingIdentity, OutcomeItem,
            ProtocolConformanceOutput,
        };
        let item = OutcomeItem::from_terminal(terminal)
            .with_outcome_diagnostics(diagnostics)
            .with_protocol_conformance(ProtocolConformanceOutput {
                obligations: Vec::new(),
                closure: ConformanceClosureOutput {
                    state: "open".into(),
                    producer: "recording".into(),
                    premises: Vec::new(),
                },
                global: None,
                instance_recovery: None,
                max_messages: None,
                projections: None,
                recording: Some(ConformanceRecordingIdentity {
                    authority: "test".into(),
                    identity: "recording".into(),
                }),
                replay: None,
                prefixes: None,
            });
        let mut value = serde_json::to_value(item).expect("original typed item writes");
        if nest_terminal_members {
            // FR-621's native writer places these same terminal members in record.
            let mut record = value["record"]
                .as_object()
                .expect("typed settlement")
                .clone();
            for member in ["result", "cause", "diagnostic", "backend"] {
                if let Some(value) = value.as_object_mut().expect("typed item").remove(member) {
                    record.insert(member.into(), value);
                }
            }
            value["record"] = Value::Object(record);
        }
        value
    }

    fn analyze_document(item: Value) -> Value {
        json!({"format":"filament-outcome/1","operation":"analyze","last_stage":null,
            "category":item["category"],"items":[item],"diagnostics":[],"artifacts":[],"result":null,
            "aggregate":{"status":"incomplete","gaps":[]},"registry":[]})
    }

    #[trace("FR-990-AC-20", "FR-621-AC-42")]
    #[test]
    fn recording_identity_echo_without_result_payload_is_not_a_result_entry() {
        use crate::{
            BackendId, DeclineCode, OutcomeDiagnostic, ProofRefusalCause, RequestIndex,
            TerminalRecord,
        };
        use fsl_foundation::diagnostic::CatalogCode;

        let identity = json!({
            "recording": {"authority": "test", "identity": "recording"}
        });
        let mut terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        )
        .with_diagnostic_detail(serde_json::Map::new());
        let diagnostic = OutcomeDiagnostic::new(
            Some("invalid-value"),
            "invalid_runtime_input",
            None,
            "original request refused after recording identity admission",
        );
        let mut identity_item = native_item(&mut terminal, vec![diagnostic]);
        identity_item["recording"] = identity["recording"].clone();
        for member in [
            "obligations",
            "closure",
            "global",
            "max_messages",
            "projections",
            "replay",
            "prefixes",
            "instance_recovery",
        ] {
            identity_item
                .as_object_mut()
                .expect("native item")
                .remove(member);
        }
        read_recording_result_entry(&identity)
            .expect("identity-only refusal echo does not require result payload");
        let schema = crate::outcome::outcome_schema().expect("published outcome schema compiles");
        assert!(schema.is_valid(&analyze_document(identity_item)));

        let mut partial = identity;
        partial["obligations"] = json!([]);
        match read_recording_result_entry(&partial)
            .expect_err("any result payload requires the complete recording shape")
        {
            OutcomeReadError::Recording {
                cause,
                pointer,
                locus,
            } => {
                assert_eq!(cause, RecordingResultCause::MissingMember);
                assert_eq!(pointer, "/closure");
                assert!(locus.is_empty());
            }
            error => panic!("expected recording shape error, got {error}"),
        }
    }

    fn evidence_item(selection: bool) -> Value {
        use crate::{
            BackendId, DeclineCode, OutcomeDiagnostic, OutcomeLocus, ProofRefusalCause,
            RequestIndex, TerminalRecord,
        };
        use fsl_foundation::diagnostic::CatalogCode;
        let pointer = if selection {
            "/request/items/0/recording/selection"
        } else {
            "/observations/0/lifecycle"
        };
        let code = if selection {
            "invalid-request"
        } else {
            "invalid_runtime_input"
        };
        let detail = if selection {
            json!({"member":pointer})
        } else {
            json!({"pointer":pointer})
        }
        .as_object()
        .expect("details")
        .clone();
        let mut terminal = if selection {
            TerminalRecord::disposition_invalid_request(
                RequestIndex::new(0),
                CatalogCode::new(code, "invalid-value"),
                detail.clone(),
            )
        } else {
            TerminalRecord::declined_with(
                RequestIndex::new(0),
                BackendId::new("fsl-analyze"),
                ProofRefusalCause::InvalidInput,
                DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
                CatalogCode::new(code, "invalid-value"),
            )
            .with_diagnostic_detail(detail.clone())
        };
        let diagnostic = OutcomeDiagnostic::new(
            Some("invalid-value"),
            code,
            Some(OutcomeLocus::Document {
                document: if selection {
                    None
                } else {
                    Some(
                        fsl_foundation::source::provenance::RawSourceRef::new("test", "recording")
                            .expect("identity"),
                    )
                },
                path: Some(
                    if selection {
                        "invocation.json"
                    } else {
                        "recording.json"
                    }
                    .into(),
                ),
                pointer: pointer.into(),
                object: None,
                member: None,
            }),
            "original lifecycle input refused",
        )
        .with_details(Some(detail));
        native_item(&mut terminal, vec![diagnostic])
    }

    #[trace("FR-990-AC-20", "FR-621-AC-38")]
    #[test]
    fn recording_lifecycle_evidence_uses_nested_terminal_and_exact_document_correlation() {
        for selection in [false, true] {
            let item = evidence_item(selection);
            read_recording_result_entry(&item).expect("carrying diagnostic establishes shape only");
            let document = analyze_document(item.clone());
            let owned = crate::outcome::read_outcome_document_owned(document.clone())
                .expect("already materialized values use the same semantic phase");
            assert_eq!(owned.items()[0], item);
            let bytes = serde_json::to_vec(&document).expect("valid envelope writes");
            let read =
                read_outcome_document(&bytes).expect("native nested terminal shares classifier");
            assert_eq!(read.items()[0], item);
            if !selection {
                let schema = crate::outcome::outcome_schema().expect("published schema compiles");
                let mut changed = document.clone();
                changed["items"][0]["diagnostics"][0]["details"]["extra"] = json!(true);
                assert!(!schema.is_valid(&changed), "pointer detail stays closed");
                changed = document.clone();
                changed["items"][0]["diagnostics"][0]["code"] = json!("runtime_invariant");
                assert!(
                    !schema.is_valid(&changed),
                    "pointer detail needs its catalog"
                );
                changed = document.clone();
                changed["items"][0]["diagnostics"][0]["locus"]["document"] = Value::Null;
                assert!(
                    !schema.is_valid(&changed),
                    "recording pointer needs a Document reference"
                );
                let mut changed = item.clone();
                changed["record"]["diagnostic"]["detail"]["pointer"] = json!("/foreign");
                changed["diagnostics"][0]["details"]["pointer"] = json!("/foreign");
                refusal(
                    &changed,
                    RecordingResultCause::InvalidValue,
                    "/diagnostics/0/locus/pointer",
                );
            }
            let mut changed = item.clone();
            let mut prefix = json!({"observations":0,"obligations":[],"diagnostic":item["record"]["diagnostic"]});
            if !selection {
                prefix["label"] = item["record"]["result"].clone();
                prefix["cause"] = item["record"]["cause"].clone();
            }
            changed["prefixes"] = json!([prefix]);
            read_recording_result_entry(&changed)
                .expect("prefix borrows same original diagnostic correlation");
            changed["prefixes"][0]["instance_recovery"] = json!([]);
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/prefixes/0/instance_recovery",
            );
            changed = item.clone();
            changed["diagnostics"][0]["locus"]["document"] =
                json!({"authority":"test","identity":"foreign"});
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/diagnostics/0/locus/document",
            );
            changed = item.clone();
            changed["diagnostics"][0]["details"] = json!({"member":"/foreign"});
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/diagnostics/0/details",
            );
            changed = item.clone();
            changed["diagnostics"][0]["locus"]["pointer"] = json!("/bad~pointer");
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/diagnostics/0/locus/pointer",
            );
            changed = item.clone();
            changed.as_object_mut().expect("item").remove("diagnostics");
            refusal(
                &changed,
                RecordingResultCause::MissingMember,
                "/diagnostics",
            );
            changed = item.clone();
            changed["instance_recovery"] = json!([]);
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                "/instance_recovery",
            );
            if selection {
                let mut absent_document = item.clone();
                absent_document["diagnostics"][0]["locus"]
                    .as_object_mut()
                    .expect("Document locus")
                    .remove("document");
                read_outcome_document(
                    &serde_json::to_vec(&analyze_document(absent_document))
                        .expect("document writes"),
                )
                .expect("selection's absent Document reference has the same None applicability");
                assert!(item["record"].get("result").is_none());
                assert!(item["record"].get("cause").is_none());
                changed = item.clone();
                changed["record"]["diagnostic"]["detail"]["member"] =
                    json!("/request/items/1/recording/selection");
                changed["diagnostics"][0]["details"] =
                    changed["record"]["diagnostic"]["detail"].clone();
                refusal(
                    &changed,
                    RecordingResultCause::InvalidValue,
                    "/record/diagnostic/detail/member",
                );
            }
            let mut duplicated = document;
            duplicated["items"][0]["record"]["recording"] = item["recording"].clone();
            duplicated["items"][0]["record"]["closure"] = item["closure"].clone();
            duplicated["items"][0]["record"]["obligations"] = item["obligations"].clone();
            read_outcome_document(
                &serde_json::to_vec(&duplicated).expect("duplicate payload writes"),
            )
            .expect("duplicated terminal borrows original carrying diagnostics");
            duplicated["items"][0]["record"]["global"] =
                json!({"label":"proved","basis":"recording","complete":true});
            match read_outcome_document(&serde_json::to_vec(&duplicated).expect("mutant writes"))
                .expect_err("typed duplicate refusal precedes schema")
            {
                OutcomeReadError::Recording {
                    cause,
                    pointer,
                    locus,
                } => {
                    assert_eq!(cause, RecordingResultCause::InvalidValue);
                    assert_eq!(pointer, "/global");
                    assert_eq!(locus, "/items/0/record");
                }
                error => panic!("typed recording error expected: {error}"),
            }
        }
    }

    #[trace("FR-990-AC-20", "FR-621-AC-42")]
    #[test]
    fn recording_disposition_serializes_its_diagnostic_in_the_record_and_reads_back() {
        use crate::OutcomeLocus;
        let pointer = "/request/items/0/recording/selection";
        let mut terminal = crate::TerminalRecord::disposition_invalid_request(
            crate::RequestIndex::new(0),
            fsl_foundation::diagnostic::CatalogCode::new("invalid-request", "invalid-value"),
            [("member".to_owned(), json!(pointer))]
                .into_iter()
                .collect(),
        );
        let diagnostic = crate::OutcomeDiagnostic::new(
            Some("invalid-value"),
            "invalid-request",
            Some(OutcomeLocus::Document {
                document: None,
                path: Some("invocation.json".into()),
                pointer: pointer.into(),
                object: None,
                member: None,
            }),
            "recording selection refused",
        )
        .with_details(Some(
            json!({"member":pointer})
                .as_object()
                .expect("diagnostic details")
                .clone(),
        ));
        let item = typed_item(&mut terminal, vec![diagnostic], false);
        assert_eq!(
            item.pointer("/record/diagnostic/code"),
            Some(&json!("invalid-request")),
            "the record's terminal diagnostic must match the item projection"
        );
        read_recording_result_entry(&item)
            .expect("the exact producer-shaped recording disposition parses");

        // The item holds the terminal here; its record still carries no proof.
        for member in ["witness", "certificate", "basis", "evidence"] {
            let mut changed = item.clone();
            changed["record"][member] = json!([]);
            refusal(
                &changed,
                RecordingResultCause::InvalidValue,
                &format!("/record/{member}"),
            );
        }
    }

    #[trace("FR-990-AC-19", "FR-990-AC-20", "FR-621-AC-38")]
    #[test]
    fn recording_finite_native_stop_shapes_retain_actual_terminal_and_require_context_for_accounting_omission(
    ) {
        use crate::{
            BackendId, DeclineCode, IncompleteCause, ModelCheckLimit, ProofRefusalCause,
            RequestIndex, TerminalRecord,
        };
        use fsl_foundation::diagnostic::CatalogCode;
        let backend = || BackendId::new("fsl-analyze");
        let terminal = |cause| TerminalRecord::incomplete(RequestIndex::new(0), backend(), cause);
        let terminals = vec![
            terminal(IncompleteCause::Cancelled {
                source: crate::CancelCause::Requested,
            }),
            terminal(IncompleteCause::Cancelled {
                source: crate::CancelCause::Deadline,
            }),
            terminal(IncompleteCause::LimitReached {
                limit: ModelCheckLimit::IdentityInputBytes,
                value: 17,
                required: None,
            }),
            TerminalRecord::allocation_failed(RequestIndex::new(0), backend(), 127),
            terminal(IncompleteCause::ResourceExhausted),
            TerminalRecord::declined_with(
                RequestIndex::new(0),
                backend(),
                ProofRefusalCause::Refused,
                DeclineCode::Fsl(fsl_foundation::Code::StageLimitExceeded),
                CatalogCode::new(
                    "stage_limit_exceeded",
                    fsl_foundation::Setting::IdentityInputBytes
                        .kind()
                        .catalog_cause(),
                ),
            ),
            TerminalRecord::failed_with(
                RequestIndex::new(0),
                backend(),
                CatalogCode::new("runtime_invariant", "established-invariant-broken"),
            ),
        ];
        for mut terminal in terminals {
            let item = native_item(&mut terminal, Vec::new());
            let document = analyze_document(item.clone());
            let read = read_outcome_document(
                &serde_json::to_vec(&document).expect("complete native frame"),
            )
            .expect("finite original terminal shape");
            assert_eq!(read.items()[0]["record"], item["record"]);
            assert_eq!(read.items()[0]["accounting"], item["accounting"]);
            let mut omitted = item.clone();
            omitted.as_object_mut().expect("item").remove("accounting");
            refusal(&omitted, RecordingResultCause::MissingMember, "/accounting");
            let mut failure = analyze_document(omitted);
            failure["category"] = json!("refusal");
            failure["diagnostics"] = serde_json::to_value(vec![crate::OutcomeDiagnostic::new(
                Some("invalid-value"),
                "invalid_result",
                None,
                "original contextual acquisition refused",
            )
            .with_details(Some(
                json!({"pointer":"/items/0/record","locus":""})
                    .as_object()
                    .expect("details")
                    .clone(),
            ))])
            .expect("original diagnostic writes");
            let admitted =
                read_outcome_document(&serde_json::to_vec(&failure).expect("failure frame writes"))
                    .expect("failure display shape admits absence, without asserting actual Err");
            assert!(admitted.accounting(0).is_none());
            assert_eq!(admitted.items()[0]["record"], item["record"]);
            failure["items"][0]["accounting"] = Value::Null;
            assert!(
                read_outcome_document(&serde_json::to_vec(&failure).expect("mutant writes"))
                    .is_err()
            );
        }
        let mut complete_terminal = TerminalRecord::tested(RequestIndex::new(0), backend());
        let complete = native_item(&mut complete_terminal, Vec::new());
        refusal(
            &complete,
            RecordingResultCause::MissingMember,
            "/instance_recovery",
        );
        let mut ordinary = TerminalRecord::declined_with(
            RequestIndex::new(0),
            backend(),
            ProofRefusalCause::InvalidInput,
            DeclineCode::Fsl(fsl_foundation::Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "invalid-value"),
        )
        .with_diagnostic_detail(serde_json::Map::new());
        let item = native_item(&mut ordinary, Vec::new());
        refusal(&item, RecordingResultCause::MissingMember, "/diagnostics");
    }

    #[trace("FR-621-AC-37", "FR-621-AC-38", "FR-621-AC-42", "FR-990-AC-20")]
    #[test]
    fn recording_acquisition_display_requires_exact_disposition_accounting_and_carrying_failure_frame(
    ) {
        use crate::{OutcomeDiagnostic, RequestIndex, TerminalRecord};
        use fsl_foundation::diagnostic::CatalogCode;
        let detail = json!({"pointer":"/obligations/0/bad~0~1member","locus":"/items/0"})
            .as_object()
            .expect("original read details")
            .clone();
        let mut terminal = TerminalRecord::disposition_invalid_request(
            RequestIndex::new(0),
            CatalogCode::new("invalid_result", "unknown-member"),
            detail.clone(),
        );
        let mut item = native_item(&mut terminal, Vec::new());
        // FR-621: a disposition record carries its FR-272 diagnostic.
        item["diagnostic"] = item["record"]["diagnostic"].clone();
        assert_eq!(
            item["record"],
            json!({"settled_by":"disposition", "diagnostic": item["diagnostic"]})
        );
        assert_eq!(
            item["accounting"],
            json!({"request_index":0,"settled_by":"disposition"})
        );
        let mut document = analyze_document(item.clone());
        document["diagnostics"] = serde_json::to_value(vec![OutcomeDiagnostic::new(
            Some("unknown-member"),
            "invalid_result",
            None,
            "the original acquisition refused",
        )
        .with_details(Some(detail))])
        .expect("actual read diagnostic writes");
        let admitted =
            read_outcome_document(&serde_json::to_vec(&document).expect("full frame writes"))
                .expect("exact Complete-owner failure display shape");
        assert_eq!(admitted.items()[0]["diagnostic"], item["diagnostic"]);
        assert_eq!(admitted.items()[0]["accounting"], item["accounting"]);
        for (member, value, pointer) in [
            (
                "tool",
                json!({"name":"fake","version":"1"}),
                "/accounting/tool",
            ),
            ("request_index", json!(1), "/accounting/request_index"),
            ("settled_by", json!("result"), "/accounting/settled_by"),
        ] {
            let mut changed = document.clone();
            changed["items"][0]["accounting"][member] = value;
            match read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes"))
                .expect_err("strict acquisition accounting")
            {
                OutcomeReadError::Recording {
                    pointer: actual,
                    locus,
                    ..
                } => {
                    assert_eq!(actual, pointer);
                    assert_eq!(locus, "/items/0");
                }
                error => panic!("typed recording error expected: {error}"),
            }
        }
        let mut changed = document.clone();
        changed["items"][0]["diagnostic"]["detail"]["pointer"] = json!("/forged");
        changed["items"][0]["record"]["diagnostic"]["detail"]["pointer"] = json!("/forged");
        match read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes"))
            .expect_err("read detail must correlate")
        {
            OutcomeReadError::Recording { pointer, locus, .. } => {
                assert_eq!(pointer, "/diagnostic/detail/pointer");
                assert_eq!(locus, "/items/0");
            }
            error => panic!("typed recording error expected: {error}"),
        }
        changed = document.clone();
        changed["items"][0]
            .as_object_mut()
            .expect("item")
            .remove("accounting");
        assert!(
            read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err()
        );
        changed = document.clone();
        changed["items"][0]["backend"] = json!("forged-engine");
        assert!(
            read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err()
        );
        changed = document.clone();
        changed["diagnostics"] = json!([]);
        assert!(
            read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err()
        );
        changed = document.clone();
        changed["items"][0]["record"]
            .as_object_mut()
            .expect("record")
            .remove("diagnostic");
        assert!(
            read_outcome_document(&serde_json::to_vec(&changed).expect("mutant writes")).is_err(),
            "a disposition record without its diagnostic is not the display"
        );
        assert!(
            read_recording_result_entry(&item).is_err(),
            "a naked acquisition display cannot supply its carrying frame"
        );
    }

    fn unsupported_item() -> Value {
        use crate::{BackendId, RequestIndex, TerminalRecord};
        use fsl_foundation::diagnostic::CatalogCode;
        let mut terminal = TerminalRecord::disposition_unsupported_by(
            RequestIndex::new(0),
            Some(BackendId::new("fsl-analyze")),
            CatalogCode::new("unsupported_construct", "not-yet-implemented"),
            serde_json::Map::new(),
        );
        native_item(&mut terminal, Vec::new())
    }

    #[trace("FR-990-AC-20")]
    #[test]
    fn recording_byte_reader_admits_an_unsupported_item_without_summaries() {
        let item = unsupported_item();
        assert_eq!(item["record"]["result"], "unsupported");
        assert!(item["record"].get("cause").is_none());
        let document = analyze_document(item.clone());
        read_outcome_document(&serde_json::to_vec(&document).expect("native frame"))
            .expect("the unsupported disposition omits global and recovery summaries");

        let mut changed = item.clone();
        changed["instance_recovery"] = json!([]);
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/instance_recovery",
        );
        for (member, value) in [("code", "invalid_result"), ("cause", "invalid-value")] {
            let mut changed = item.clone();
            changed["record"]["diagnostic"][member] = json!(value);
            refusal(
                &changed,
                RecordingResultCause::MissingMember,
                "/instance_recovery",
            );
        }
        let mut changed = item;
        changed["record"]["settled_by"] = json!("result");
        refusal(
            &changed,
            RecordingResultCause::MissingMember,
            "/instance_recovery",
        );
    }

    #[trace("FR-990-AC-19", "FR-990-AC-20")]
    #[test]
    fn recording_byte_reader_admits_an_unsupported_prefix_without_summaries() {
        let mut item = unsupported_item();
        item["prefixes"] = json!([{
            "observations": 1,
            "label": "unsupported",
            "obligations": [],
            "diagnostic": item["record"]["diagnostic"].clone(),
        }]);
        read_outcome_document(
            &serde_json::to_vec(&analyze_document(item.clone())).expect("native frame"),
        )
        .expect("the unsupported prefix omits its summary");

        let mut changed = item.clone();
        changed["prefixes"][0]["instance_recovery"] = json!([]);
        refusal(
            &changed,
            RecordingResultCause::InvalidValue,
            "/prefixes/0/instance_recovery",
        );
        let mut changed = item.clone();
        changed["prefixes"][0]["diagnostic"]["cause"] = json!("invalid-value");
        refusal(
            &changed,
            RecordingResultCause::MissingMember,
            "/prefixes/0/instance_recovery",
        );
        let mut changed = item;
        changed["prefixes"][0]["label"] = json!("proved");
        refusal(
            &changed,
            RecordingResultCause::MissingMember,
            "/prefixes/0/instance_recovery",
        );
    }

    fn entry() -> Value {
        json!({
            "recording":{"authority":"test","identity":"recording"},
            "closure":{"state":"closed","producer":"recording","premises":[]},
            "global":{"label":"refuted","basis":"recording","complete":false},
            "obligations":[{
                "obligation":{"kind":"compensation","node":"P::Effect"},
                "verdict":"violated","cause":"missing","basis":"observed",
                "witness":[0,1,2,3],
                "attempt_outcomes":[{"observation":1,"outcome":"failed"},{"observation":3,"outcome":"successful"}]
            }],
            "instance_recovery":[{"instance":{"authority":"runtime","kind":"workflow-instance","identity":[0,255,128]},"outcome":"pending"}],
            "unrelated_extension":{"open":true}
        })
    }

    fn refusal(entry: &Value, cause: RecordingResultCause, pointer: &str) {
        match read_recording_result_entry(entry).expect_err("mutated recording result must refuse")
        {
            OutcomeReadError::Recording {
                cause: actual,
                pointer: actual_pointer,
                ..
            } => {
                assert_eq!(actual, cause);
                assert_eq!(actual_pointer, pointer);
            }
            error => panic!("expected typed recording contract error, got {error}"),
        }
    }

    #[trace("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18", "FSpec-FR-059-AC-15")]
    #[test]
    fn recording_byte_reader_retains_required_empty_evidence_and_does_not_claim_context() {
        let mut value = entry();
        read_recording_result_entry(&value).expect("exact interleaved wire evidence");
        value["obligations"][0]["attempt_outcomes"] = json!([]);
        value["obligations"][0]["witness"] = json!([]);
        read_recording_result_entry(&value).expect("required empty arrays stay present");
        value["obligations"][0]["attempt_outcomes"] =
            json!([{"observation":9000000,"outcome":"successful"}]);
        value["obligations"][0]["witness"] = json!([9000000]);
        read_recording_result_entry(&value)
            .expect("byte reader cannot establish original bound or label");
        let ordinary = json!({"obligations":[{"cause":"counterexample","basis":"explored"}]});
        read_recording_result_entry(&ordinary).expect("exploration has its separate vocabulary");
    }

    #[trace("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18")]
    #[test]
    fn recording_byte_reader_reports_required_evidence_before_malformed_row_content() {
        let mut value = entry();
        value["obligations"][0]
            .as_object_mut()
            .expect("row")
            .remove("witness");
        value["obligations"][0]["unknown/~"] = json!(null);
        value["obligations"][0]["attempt_outcomes"] = json!(null);
        refusal(
            &value,
            RecordingResultCause::MissingMember,
            "/obligations/0/witness",
        );
        value["obligations"][0]["witness"] = json!([]);
        refusal(
            &value,
            RecordingResultCause::UnknownMember,
            "/obligations/0/unknown~1~0",
        );
    }

    #[trace("FR-990-AC-17", "FR-990-AC-18")]
    #[test]
    fn recording_byte_reader_rejects_attempt_shape_duplicates_and_witness_order() {
        for (attempts, pointer) in [
            (json!(null), "/obligations/0/attempt_outcomes"),
            (
                json!([{"observation":-1,"outcome":"failed"}]),
                "/obligations/0/attempt_outcomes/0/observation",
            ),
            (
                json!([{"observation":1.5,"outcome":"failed"}]),
                "/obligations/0/attempt_outcomes/0/observation",
            ),
            (
                json!([{"observation":1,"outcome":"recovered"}]),
                "/obligations/0/attempt_outcomes/0/outcome",
            ),
            (
                json!([{"observation":1,"outcome":"failed"},{"observation":1,"outcome":"successful"}]),
                "/obligations/0/attempt_outcomes/1/observation",
            ),
            (
                json!([{"observation":3,"outcome":"failed"},{"observation":1,"outcome":"successful"}]),
                "/obligations/0/attempt_outcomes/1/observation",
            ),
            (
                json!([{"observation":99,"outcome":"failed"}]),
                "/obligations/0/attempt_outcomes/0/observation",
            ),
        ] {
            let mut value = entry();
            value["obligations"][0]["attempt_outcomes"] = attempts;
            refusal(&value, RecordingResultCause::InvalidValue, pointer);
        }
        let mut value = entry();
        value["obligations"][0]
            .as_object_mut()
            .expect("row")
            .remove("attempt_outcomes");
        refusal(
            &value,
            RecordingResultCause::MissingMember,
            "/obligations/0/attempt_outcomes",
        );
        value["obligations"][0]["attempt_outcomes"] = json!([]);
        value["obligations"][0]["obligation"]["kind"] = json!("window");
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/obligations/0/attempt_outcomes",
        );
    }

    #[trace("FR-990-AC-15", "FSpec-FR-059-AC-15")]
    #[test]
    fn recording_byte_reader_closes_summary_keys_and_compensation_subsets() {
        let mut value = entry();
        value["instance_recovery"][0]["instance"]["identity"] = json!([]);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/instance_recovery/0/instance/identity",
        );
        let mut value = entry();
        value["instance_recovery"][0]["outcome"] = json!("successful");
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/instance_recovery/0/outcome",
        );
        let mut value = entry();
        let summary = value["instance_recovery"][0].clone();
        value["instance_recovery"]
            .as_array_mut()
            .expect("summaries")
            .push(summary);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/instance_recovery/1/instance",
        );
        let mut value = entry();
        value["obligations"][0]["violations"] =
            json!(["retry-bound-exceeded", "registration-after-commit"]);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/obligations/0/violations/1",
        );
        value["obligations"][0]["violations"] = json!([]);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/obligations/0/violations",
        );
        value["obligations"][0]
            .as_object_mut()
            .expect("row")
            .remove("violations");
        value["obligations"][0]["awaiting"] = json!(["commit"]);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/obligations/0/awaiting",
        );
    }

    #[trace("FSpec-FR-059-AC-17", "FR-990-AC-16")]
    #[test]
    fn recording_byte_reader_distinguishes_explicit_incomplete_input_from_generic_invalid_input() {
        let mut value = entry();
        value
            .as_object_mut()
            .expect("item")
            .remove("instance_recovery");
        value.as_object_mut().expect("item").remove("global");
        value["diagnostic"] =
            json!({"code":"invalid_runtime_input","cause":"invalid-value","detail":{}});
        refusal(
            &value,
            RecordingResultCause::MissingMember,
            "/instance_recovery",
        );
        value["result"] = json!("declined");
        value["cause"] = json!({"kind":"incomplete-input","code":"invalid_runtime_input"});
        read_recording_result_entry(&value)
            .expect("explicit incomplete disposition retains raw rows only");
        value["instance_recovery"] = json!([]);
        refusal(
            &value,
            RecordingResultCause::InvalidValue,
            "/instance_recovery",
        );
    }

    #[trace("FR-990-AC-16", "FR-990-AC-18")]
    #[test]
    fn complete_outcome_reader_preserves_entry_pointer_and_outer_locus_before_schema_and_accounting(
    ) {
        let mut item = entry();
        item["obligations"][0]
            .as_object_mut()
            .expect("row")
            .remove("witness");
        let bytes = serde_json::to_vec(&json!({"items":[item]})).expect("JSON bytes");
        match read_outcome_document(&bytes)
            .expect_err("typed contract precedes missing envelope/accounting")
        {
            OutcomeReadError::Recording {
                cause,
                pointer,
                locus,
            } => {
                assert_eq!(cause, RecordingResultCause::MissingMember);
                assert_eq!(pointer, "/obligations/0/witness");
                assert_eq!(locus, "/items/0");
            }
            error => panic!("expected typed contract error, got {error}"),
        }
        let duplicated = br#"{"items":[{"recording":{},"recording":{},"obligations":[]}] }"#;
        assert!(matches!(
            read_outcome_document(duplicated),
            Err(OutcomeReadError::Canonical(_))
        ));
    }

    #[trace("FR-990-AC-19")]
    #[test]
    fn incremental_prefix_omission_requires_its_own_native_incomplete_terminal() {
        use crate::outcome::ConformancePrefixOutput;
        use crate::proof_result::{DeclineCode, ProofRefusalCause, TerminalRecord};
        use filament_semantic_value::catalog::CatalogCode;
        use fsl_foundation::{BackendId, Code, RequestIndex};
        let prefix = || ConformancePrefixOutput {
            observations: 1,
            label: "inconclusive".to_owned(),
            obligations: Vec::new(),
            instance_recovery: None,
            cause: None,
            diagnostic: None,
        };
        let mut terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::IncompleteInput,
            DeclineCode::Fsl(Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        )
        .with_diagnostic_detail(serde_json::Map::new());
        let projected = prefix()
            .with_incomplete_input(&mut terminal)
            .expect("actual native incomplete terminal");
        let wire = serde_json::to_value(projected).expect("prefix serializes");
        assert_eq!(wire["label"], "declined");
        assert_eq!(wire["cause"]["kind"], "incomplete-input");
        assert_eq!(wire["diagnostic"]["code"], "invalid_runtime_input");
        assert!(wire.get("instance_recovery").is_none());
        let mut tested =
            TerminalRecord::tested(RequestIndex::new(0), BackendId::new("fsl-analyze"));
        assert!(prefix().with_incomplete_input(&mut tested).is_none());
        let mut value = entry();
        value["prefixes"] = json!([wire]);
        read_recording_result_entry(&value)
            .expect("prefix's actual incomplete disposition permits omission");
        value["prefixes"][0]
            .as_object_mut()
            .expect("prefix")
            .remove("cause");
        refusal(
            &value,
            RecordingResultCause::MissingMember,
            "/prefixes/0/instance_recovery",
        );
    }

    #[trace("FR-990-AC-16", "FR-990-AC-18")]
    #[test]
    fn planner_recording_entry_uses_shared_contract_and_preserves_other_kinds() {
        use crate::planner::{read_result_entry, EntryCause, EntryOrigin};
        let mut value = entry();
        value["request_index"] = json!(0);
        value["backend"] = json!("fsl-analyze");
        value["kind"] = json!("global-conformance");
        value["result"] = json!("tested");
        value
            .as_object_mut()
            .expect("item")
            .remove("unrelated_extension");
        read_result_entry(&value, 4, EntryOrigin::FirstParty)
            .expect("validated recording fields admitted");
        value["obligations"][0]
            .as_object_mut()
            .expect("row")
            .remove("witness");
        let error = read_result_entry(&value, 4, EntryOrigin::FirstParty)
            .expect_err("shared missing witness");
        assert_eq!(error.item_index, 4);
        assert_eq!(error.cause, EntryCause::MissingMember);
        assert_eq!(error.pointer, "/obligations/0/witness");
        value["kind"] = json!("composition");
        let error = read_result_entry(&value, 4, EntryOrigin::FirstParty)
            .expect_err("composition does not admit recording members");
        assert_eq!(error.cause, EntryCause::UnknownMember);
        assert_ne!(error.pointer, "/obligations/0/witness");
    }

    #[trace("FR-990-AC-16", "FR-990-AC-18", "FR-990-AC-19")]
    #[test]
    fn published_schema_owns_closed_recording_children_and_omission_rules() {
        let schema = crate::outcome::outcome_schema().expect("published schema compiles");
        let mut item = entry();
        item["request_index"] = json!(0);
        item["result"] = json!("refuted");
        item["category"] = json!("violation");
        let mut document = json!({"format":"filament-outcome/1","operation":"parse","last_stage":null,"category":"violation","items":[item],"diagnostics":[],"artifacts":[],"result":null});
        assert!(schema.is_valid(&document));
        document["items"][0]["obligations"][0]["attempt_outcomes"][0]["outcome"] =
            json!("recovered");
        assert!(!schema.is_valid(&document));
        document["items"][0]["obligations"][0]["attempt_outcomes"][0]["outcome"] = json!("failed");
        document["items"][0]
            .as_object_mut()
            .expect("item")
            .remove("instance_recovery");
        assert!(!schema.is_valid(&document));
        document["items"][0]["result"] = json!("declined");
        document["items"][0]["cause"] = json!({"kind":"incomplete-input"});
        document["items"][0]["diagnostic"] =
            json!({"code":"invalid_runtime_input","cause":"missing-member","detail":{}});
        document["items"][0]
            .as_object_mut()
            .expect("item")
            .remove("global");
        assert!(schema.is_valid(&document));
    }
}
