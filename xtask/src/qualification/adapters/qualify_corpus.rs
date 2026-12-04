// SPDX-License-Identifier: AGPL-3.0-or-later
//! `tool/qualify-corpus` (FR-350-AC-64, FR-350-AC-65): corpus admission over a
//! mutated copy, and per-scope completion over supplied vector statuses.

use std::ffi::OsString;
use std::fs;

use fsl_command::unique_json::Deep;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use crate::error::Error;

use super::{Execution, Failure, InputFile, InputKind, Inputs, Partition, Schemas};

/// The `format` member selecting a qualify-corpus request among `input` files.
const FORMAT: &str = "qualify-corpus/1";

/// The listed qualify-corpus request, when the vector carries exactly one.
#[implements("FR-350-AC-64")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(inputs: &'a Inputs<'_>) -> Result<(&'a InputFile, &'a [u8]), Failure> {
    let mut request = None;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let Ok(document) = fsl_command::unique_json::read(bytes) else {
            continue;
        };
        if document.get("format").and_then(Value::as_str) != Some(FORMAT) {
            continue;
        }
        if request.is_some() {
            return Err(Failure::decode(
                "/input/files",
                "more than one qualify-corpus/1 request",
            ));
        }
        request = Some((*file, bytes.as_slice()));
    }
    request.ok_or_else(|| {
        Failure::decode(
            "/input/files",
            "qualify-corpus requires one qualify-corpus/1 request",
        )
    })
}

#[implements("FR-350-AC-64", "FR-350-AC-65")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
    schemas: &Schemas,
) -> Result<Execution, Failure> {
    let document = fsl_command::unique_json::read(bytes)
        .map_err(|message| Failure::decode(&file.path, message))?;
    let corpus_path = document
        .get("corpus")
        .and_then(Value::as_str)
        .ok_or_else(|| Failure::decode("/corpus", "corpus names a listed input file"))?;
    let corpus_bytes = inputs
        .files
        .iter()
        .find(|(listed, _)| listed.kind == InputKind::Input && listed.path == corpus_path)
        .map(|(_, bytes)| bytes.as_slice())
        .ok_or_else(|| Failure::decode("/corpus", "corpus is not a listed input file"))?;
    let corpus: Value = serde_json::from_slice(corpus_bytes)
        .map_err(|error| Failure::decode("/corpus", error.to_string()))?;
    let actual = match document.get("mode").and_then(Value::as_str) {
        Some("admit") => admit(&document, corpus, schemas)?,
        Some("scope-report") => scope_report(&document, &corpus)?,
        _ => {
            return Err(Failure::decode(
                "/mode",
                "mode is `admit` or `scope-report`",
            ))
        }
    };
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}

/// Remove each named member from a copy of the corpus and ask the runner's
/// own preflight whether it admits the copy.
#[implements("FR-350-AC-64")]
fn admit(document: &Value, mut corpus: Value, schemas: &Schemas) -> Result<Value, Failure> {
    let removals = document
        .get("remove")
        .and_then(Value::as_array)
        .ok_or_else(|| Failure::decode("/remove", "remove is an array of JSON pointers"))?;
    for (index, pointer) in removals.iter().enumerate() {
        let pointer = pointer.as_str().ok_or_else(|| {
            Failure::decode(format!("/remove/{index}"), "a removal is a JSON pointer")
        })?;
        remove(&mut corpus, pointer)
            .map_err(|message| Failure::decode(format!("/remove/{index}"), message))?;
    }
    let value = serde_json::to_vec(&corpus).map_err(|error| Failure::decode("", error.to_string()))?;
    let canonical = quire_canonical::read(&value, u64::try_from(value.len()).unwrap_or(u64::MAX))
        .map_err(|error| Failure::decode("", error.to_string()))?;
    let canonical = quire_canonical::to_vec(&canonical, quire_canonical::Limits::new(u64::MAX))
        .map_err(|error| Failure::decode("", error.to_string()))?;
    let directory = tempfile::tempdir().map_err(|error| Failure::io("", error.to_string()))?;
    fs::write(directory.path().join(crate::qualification::CORPUS_FILE), canonical)
        .map_err(|error| Failure::io("", error.to_string()))?;
    let operands = [
        OsString::from("--corpus"),
        directory.path().as_os_str().to_owned(),
    ];
    match crate::qualification::prepare(schemas.fspec(), &operands) {
        Ok(_) => Ok(json!({"admitted": true})),
        Err(Error::QualificationRefusal(reasons)) => Ok(json!({
            "admitted": false,
            "refusals": reasons.split("; ").map(refusal).collect::<Vec<_>>(),
        })),
        Err(error) => Err(Failure::decode("", error.to_string())),
    }
}

/// Remove the member a JSON pointer names; a pointer that names nothing is
/// the request's defect, not a silent no-op.
fn remove(document: &mut Value, pointer: &str) -> Result<(), String> {
    let (parent, last) = pointer
        .rsplit_once('/')
        .ok_or_else(|| format!("{pointer:?} is not a JSON pointer"))?;
    let last = last.replace("~1", "/").replace("~0", "~");
    let target = document
        .pointer_mut(parent)
        .ok_or_else(|| format!("{pointer:?} names no member"))?;
    match target {
        Value::Object(members) => members
            .remove(&last)
            .map(drop)
            .ok_or_else(|| format!("{pointer:?} names no member")),
        Value::Array(items) => {
            let index = last
                .parse::<usize>()
                .ok()
                .filter(|index| *index < items.len())
                .ok_or_else(|| format!("{pointer:?} names no member"))?;
            items.remove(index);
            Ok(())
        }
        _ => Err(format!("{pointer:?} names no member")),
    }
}

/// FR-311: a scope claims complete success only when every required vector in
/// it passed; any other status is a gap in that scope alone.
#[implements("FR-350-AC-65")]
fn scope_report(document: &Value, corpus: &Value) -> Result<Value, Failure> {
    let scopes = document
        .get("scopes")
        .and_then(Value::as_array)
        .filter(|scopes| !scopes.is_empty())
        .ok_or_else(|| Failure::decode("/scopes", "scopes is a nonempty array"))?;
    let corpus_vectors = corpus
        .get("vectors")
        .and_then(Value::as_array)
        .ok_or_else(|| Failure::decode("/corpus", "the corpus has no vectors array"))?;
    let mut report = Vec::new();
    for (index, scope) in scopes.iter().enumerate() {
        let at = format!("/scopes/{index}");
        let name = scope
            .get("name")
            .and_then(Value::as_str)
            .ok_or_else(|| Failure::decode(format!("{at}/name"), "a scope has a name"))?;
        let vectors = scope
            .get("vectors")
            .and_then(Value::as_array)
            .filter(|vectors| !vectors.is_empty())
            .ok_or_else(|| Failure::decode(format!("{at}/vectors"), "a scope lists vectors"))?;
        let mut gaps = Vec::new();
        for (position, vector) in vectors.iter().enumerate() {
            let at = format!("{at}/vectors/{position}");
            let id = vector
                .get("id")
                .and_then(Value::as_str)
                .ok_or_else(|| Failure::decode(format!("{at}/id"), "a vector has an id"))?;
            let status = vector
                .get("status")
                .and_then(Value::as_str)
                .filter(|status| {
                    matches!(*status, "passed" | "failed" | "unsupported" | "unexecuted")
                })
                .ok_or_else(|| {
                    Failure::decode(
                        format!("{at}/status"),
                        "status is passed, failed, unsupported or unexecuted",
                    )
                })?;
            // A vector the corpus carries must be applicable to this scope;
            // a vector the request supplies (`"source": "supplied"`) is not
            // looked up.
            if vector.get("source").and_then(Value::as_str) != Some("supplied") {
                let found = corpus_vectors
                    .iter()
                    .find(|candidate| candidate.get("id").and_then(Value::as_str) == Some(id))
                    .ok_or_else(|| {
                        Failure::decode(format!("{at}/id"), "the corpus carries no such vector")
                    })?;
                let applies = found["applicability"]["consumer_types"]
                    .as_array()
                    .is_some_and(|types| types.iter().any(|kind| kind == name));
                if !applies {
                    return Err(Failure::decode(
                        format!("{at}/id"),
                        "the vector is not applicable to the scope",
                    ));
                }
            }
            if status != "passed" {
                gaps.push(json!({"id": id, "status": status}));
            }
        }
        report.push(json!({"name": name, "complete": gaps.is_empty(), "gaps": gaps}));
    }
    Ok(json!({"scopes": report}))
}

/// One preflight reason as structured members: the refused instance, the
/// schema keyword and, for a missing required member, its name. The
/// validator's message text is not part of the value.
#[implements("FR-350-AC-64")]
fn refusal(reason: &str) -> Value {
    let (pointer, schema) = reason.split_once(": fails schema ").unwrap_or((reason, ""));
    let keyword = schema.rsplit('/').next().unwrap_or_default();
    if keyword == "required" {
        if let Some((instance, member)) = pointer.rsplit_once('/') {
            return json!({"instance": instance, "keyword": "required", "missing": member});
        }
    }
    json!({"instance": pointer, "keyword": keyword})
}
