// SPDX-License-Identifier: AGPL-3.0-or-later
//! Closed recording result subtrees; byte admission establishes no lifecycle authority.

use super::{ConformanceAttemptOutcomeOutput, OutcomeReadError};
use fsl_foundation::{WorkflowInstanceKey, WorkflowKeyCode};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::{Map, Value};
use std::collections::BTreeSet;

/// The native lifecycle owner's unchanged five summary spellings.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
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
#[derive(Clone, Debug, Eq, PartialEq, Serialize, Deserialize)]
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

pub(super) fn read_at(value: &Value, locus: &str) -> Result<(), OutcomeReadError> {
    read_recording_result_entry(value).map_err(|error| match error {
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
    "FR-990-AC-18"
)]
pub fn read_recording_result_entry(value: &Value) -> Result<(), OutcomeReadError> {
    let Some(entry) = value.as_object() else {
        return Ok(());
    };
    if !is_recording_result_entry(entry) {
        return Ok(());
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
    read_payload(entry, "", false)?;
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
            member_text(prefix, "label", &pointer)?;
            read_payload(prefix, &pointer, true)?;
        }
    }
    Ok(())
}

pub(crate) fn is_recording_result_entry(entry: &Map<String, Value>) -> bool {
    entry.contains_key("recording")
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
            | "replay"
            | "prefixes"
            | "instance_recovery"
    )
}

#[implements("FR-990-AC-16", "FR-990-AC-17", "FR-990-AC-18", "FSpec-FR-059-AC-17")]
fn read_payload(
    entry: &Map<String, Value>,
    pointer: &str,
    prefix: bool,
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
    let incomplete = entry
        .get("cause")
        .and_then(|cause| cause.get("kind"))
        .and_then(Value::as_str)
        == Some("incomplete-input")
        && entry
            .get(if prefix { "label" } else { "result" })
            .and_then(Value::as_str)
            == Some("declined");
    if incomplete {
        let diagnostic_pointer = child(pointer, "diagnostic");
        let diagnostic = object(required(entry, "diagnostic", pointer)?, &diagnostic_pointer)?;
        closed(
            diagnostic,
            &["code", "cause", "detail"],
            &diagnostic_pointer,
        )?;
        for member in ["code", "cause"] {
            member_text(diagnostic, member, &diagnostic_pointer)?;
        }
        object(
            required(diagnostic, "detail", &diagnostic_pointer)?,
            &child(&diagnostic_pointer, "detail"),
        )?;
        for member in ["global", "instance_recovery"] {
            if entry.contains_key(member) {
                return Err(invalid(&child(pointer, member)));
            }
        }
    } else if let Some(summaries) = entry.get("instance_recovery") {
        read_summaries(summaries, &child(pointer, "instance_recovery"))?;
    } else {
        return Err(failure(
            RecordingResultCause::MissingMember,
            &child(pointer, "instance_recovery"),
        ));
    }
    if !prefix && !incomplete {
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
        let prefix = ConformancePrefixOutput {
            observations: 1,
            label: "inconclusive".to_owned(),
            obligations: Vec::new(),
            instance_recovery: None,
            cause: None,
            diagnostic: None,
        };
        let terminal = TerminalRecord::declined_with(
            RequestIndex::new(0),
            BackendId::new("fsl-analyze"),
            ProofRefusalCause::IncompleteInput,
            DeclineCode::Fsl(Code::InvalidRuntimeInput),
            CatalogCode::new("invalid_runtime_input", "missing-member"),
        )
        .with_diagnostic_detail(serde_json::Map::new());
        let projected = prefix
            .clone()
            .with_incomplete_input(&terminal)
            .expect("actual native incomplete terminal");
        let wire = serde_json::to_value(projected).expect("prefix serializes");
        assert_eq!(wire["label"], "declined");
        assert_eq!(wire["cause"]["kind"], "incomplete-input");
        assert_eq!(wire["diagnostic"]["code"], "invalid_runtime_input");
        assert!(wire.get("instance_recovery").is_none());
        let tested = TerminalRecord::tested(RequestIndex::new(0), BackendId::new("fsl-analyze"));
        assert!(prefix.with_incomplete_input(&tested).is_none());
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
