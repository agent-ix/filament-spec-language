// SPDX-License-Identifier: AGPL-3.0-or-later
//! `tool/refinement-gate` (FR-350-AC-63): the typed FR-340 versioning and
//! FR-345 layering gates over listed source provisions.

use std::fs;
use std::path::Path;

use fsl_foundation::unique_json::Deep;
use ix_trace_rs::implements;
use serde_json::{json, Value};

use crate::refinement::layering::{self, EntryResult, RegistrySnapshot};
use crate::refinement::report::Verdict;
use crate::refinement::versioning;

use super::{Execution, Failure, InputFile, InputKind, Inputs, Partition};

/// The `format` member selecting a refinement-gate request among `input` files.
const FORMAT: &str = "refinement-gate/1";

/// The listed refinement-gate request, when the vector carries exactly one.
#[implements("FR-350-AC-63")]
#[ix_trace_rs::string_edge]
pub(super) fn request<'a>(inputs: &'a Inputs<'_>) -> Result<(&'a InputFile, &'a [u8]), Failure> {
    let mut request = None;
    for (file, bytes) in &inputs.files {
        if file.kind != InputKind::Input {
            continue;
        }
        let Ok(document) = fsl_foundation::unique_json::read(bytes) else {
            continue;
        };
        if document.get("format").and_then(Value::as_str) != Some(FORMAT) {
            continue;
        }
        if request.is_some() {
            return Err(Failure::decode(
                "/input/files",
                "more than one refinement-gate/1 request",
            ));
        }
        request = Some((*file, bytes.as_slice()));
    }
    request.ok_or_else(|| {
        Failure::decode(
            "/input/files",
            "refinement-gate requires one refinement-gate/1 request",
        )
    })
}

/// Run the selected gate over the request's entries. Each entry is the gate's
/// existing `pair.json` or `entry.json` document; every other listed file is
/// staged beside it under its corpus-relative path, so the entry reads only
/// bytes the vector lists.
#[implements("FR-350-AC-63")]
#[ix_trace_rs::string_edge]
pub(super) fn execute(
    inputs: &Inputs<'_>,
    file: &InputFile,
    bytes: &[u8],
) -> Result<Execution, Failure> {
    let document = fsl_foundation::unique_json::read(bytes)
        .map_err(|message| Failure::decode(&file.path, message))?;
    let gate = document
        .get("gate")
        .and_then(Value::as_str)
        .ok_or_else(|| Failure::decode("/gate", "gate is `versioning` or `layering`"))?;
    let entries = document
        .get("entries")
        .and_then(Value::as_array)
        .filter(|entries| !entries.is_empty())
        .ok_or_else(|| Failure::decode("/entries", "entries is a nonempty array"))?;
    let name = match gate {
        "versioning" => "pair.json",
        "layering" => "entry.json",
        _ => {
            return Err(Failure::decode(
                "/gate",
                "gate is `versioning` or `layering`",
            ))
        }
    };
    let corpus = tempfile::tempdir().map_err(|error| Failure::io(&file.path, error.to_string()))?;
    for (index, entry) in entries.iter().enumerate() {
        let directory = corpus.path().join(format!("entry-{index:03}"));
        check_paths(entry, inputs, index)?;
        for (staged, staged_bytes) in &inputs.files {
            if staged.path == file.path {
                continue;
            }
            let target = directory.join(super::safe_input_path(&staged.path, "/input/files")?);
            if let Some(parent) = target.parent() {
                fs::create_dir_all(parent)
                    .map_err(|error| Failure::io(&staged.path, error.to_string()))?;
            }
            fs::write(&target, staged_bytes)
                .map_err(|error| Failure::io(&staged.path, error.to_string()))?;
        }
        fs::create_dir_all(&directory)
            .map_err(|error| Failure::io(&file.path, error.to_string()))?;
        let text = serde_json::to_vec(entry)
            .map_err(|error| Failure::decode(format!("/entries/{index}"), error.to_string()))?;
        fs::write(directory.join(name), text)
            .map_err(|error| Failure::io(&file.path, error.to_string()))?;
    }
    let root = corpus
        .path()
        .canonicalize()
        .map_err(|error| Failure::io(&file.path, error.to_string()))?;
    let actual = if gate == "versioning" {
        project_versioning(versioning_report(&root)?, entries)
    } else {
        project_layering(layering_report(&root)?, entries, inputs)
    };
    // The gate's own exit code is the report's; the corpus-level partition is
    // always a typed result so a regression compares as a value.
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}

fn versioning_report(root: &Path) -> Result<Value, Failure> {
    let report = versioning::run(root, root);
    let text = report
        .to_json()
        .map_err(|error| Failure::decode("", error.to_string()))?;
    relabel(&text, root)
}

/// The layering gate's results for the supplied entries: every case, edge and
/// layer result, and tool failures of staged entries. Coverage failures for
/// edges, distinguishing units and layer witnesses the request does not supply
/// name no supplied entry and are omitted.
fn layering_report(root: &Path) -> Result<Value, Failure> {
    let registry =
        RegistrySnapshot::production().map_err(|error| Failure::decode("", error.to_string()))?;
    let report = layering::run(root, &registry);
    let prefix = root.display().to_string();
    let kept = report
        .results
        .into_iter()
        .filter(|result| match result {
            EntryResult::ToolFailure { entry, .. } => entry.starts_with(&prefix),
            EntryResult::Case { .. } | EntryResult::Layer { .. } | EntryResult::Edge { .. } => true,
        })
        .collect::<Vec<_>>();
    let verdict = kept
        .iter()
        .map(|result| match result {
            EntryResult::Case { result, .. }
            | EntryResult::Layer { result, .. }
            | EntryResult::Edge { result, .. } => Verdict::of(*result),
            EntryResult::ToolFailure { .. } => Verdict::ToolFailure,
        })
        .max()
        .unwrap_or(Verdict::Success);
    let text = serde_json::to_string(&json!({
        "results": kept,
        "verdict": verdict,
        "exit": verdict.exit_code(),
    }))
    .map_err(|error| Failure::decode("", error.to_string()))?;
    relabel(&text, root)
}

/// Parse a gate report, naming each staged path relative to the staging root
/// so the typed result does not depend on where the run staged its entries.
fn relabel(text: &str, root: &Path) -> Result<Value, Failure> {
    let staged = format!("{}/", root.display());
    let text = text
        .replace(&staged, "")
        .replace(&root.display().to_string(), ".");
    serde_json::from_str(&text).map_err(|error| Failure::decode("", error.to_string()))
}

fn identity(source: &Value) -> Value {
    json!({"authority": source["authority"], "identity": source["identity"]})
}

/// The request entry a staged label such as `entry-001/pair.json` names.
fn entry_of<'a>(label: &str, entries: &'a [Value]) -> Option<&'a Value> {
    let digits = label.split("entry-").nth(1)?.split('/').next()?;
    entries.get(digits.parse::<usize>().ok()?)
}

/// A selection as the corpus writes it: the function name and positional
/// tagged input values, without the gate's snapshot key or argument names.
fn selection(name: &Value) -> Value {
    let function = &name["selection"]["function"];
    let arguments: Vec<Value> = function["arguments"]
        .as_array()
        .map(|arguments| {
            arguments
                .iter()
                .map(|argument| match &argument["value"] {
                    Value::String(text) => {
                        serde_json::from_str(text).unwrap_or_else(|_| argument["value"].clone())
                    }
                    value => value.clone(),
                })
                .collect()
        })
        .unwrap_or_default();
    json!({"function": function["name"], "arguments": arguments})
}

/// FR-452: each case by its two sources' identities and selection with both
/// sides' runs and its result; a pair that cannot run is named by the
/// request's own identities. Staging paths, defect text and the gate's own
/// limit lists are not part of the value.
#[implements("FR-350-AC-63")]
fn project_versioning(report: Value, entries: &[Value]) -> Value {
    let cases: Vec<Value> = report["cases"]
        .as_array()
        .map(|cases| {
            cases
                .iter()
                .map(|case| {
                    if let Some(entry) = case["pair"].as_str().and_then(|l| entry_of(l, entries)) {
                        return json!({
                            "name": {
                                "prior": identity(&entry["prior"]),
                                "superseding": identity(&entry["superseding"]),
                            },
                            "result": case["result"],
                        });
                    }
                    if case.get("name").is_none() {
                        return json!({"result": case["result"]});
                    }
                    json!({
                        "name": {
                            "prior": case["name"]["prior"],
                            "superseding": case["name"]["superseding"],
                            "selection": selection(&case["name"]),
                        },
                        "prior": case["prior"],
                        "superseding": case["superseding"],
                        "result": case["result"],
                    })
                })
                .collect()
        })
        .unwrap_or_default();
    json!({"cases": cases, "verdict": report["verdict"], "exit": report["exit"]})
}

/// The profile identity a unit's header selects (its first quoted string
/// after `profile`), read from the listed source bytes.
fn layer_of(inputs: &Inputs<'_>, path: &Value) -> Value {
    let Some(path) = path.as_str() else {
        return Value::Null;
    };
    let text = inputs
        .files
        .iter()
        .find(|(file, _)| file.path == path)
        .map(|(_, bytes)| String::from_utf8_lossy(bytes).into_owned())
        .unwrap_or_default();
    let after = text.split("profile").nth(1).unwrap_or_default();
    after
        .split('"')
        .nth(1)
        .map_or(Value::Null, |layer| json!(layer))
}

/// FR-453: each case by its parent and child identities and layers; a case
/// that cannot be compared is the same case with result `tool failure`.
#[implements("FR-350-AC-63")]
fn project_layering(report: Value, entries: &[Value], inputs: &Inputs<'_>) -> Value {
    let results: Vec<Value> = report["results"]
        .as_array()
        .map(|results| {
            results
                .iter()
                .map(|result| {
                    if let Some(entry) = result["entry"].as_str().and_then(|l| entry_of(l, entries))
                    {
                        return json!({
                            "kind": "case",
                            "name": {
                                "parent": identity(&entry["parent"]),
                                "child": identity(&entry["child"]),
                                "parent_layer": layer_of(inputs, &entry["parent"]["path"]),
                                "child_layer": layer_of(inputs, &entry["child"]["path"]),
                            },
                            "result": result["result"],
                        });
                    }
                    result.clone()
                })
                .collect()
        })
        .unwrap_or_default();
    json!({"results": results, "verdict": report["verdict"], "exit": report["exit"]})
}

/// Every path an entry names (`prior`, `superseding`, `parent`, `child`,
/// `unit`, `packages`, `dependencies`, `cases[*].observations`) must be a
/// safe relative path of a file the vector lists; anything else is a
/// `corpus-decode` failure naming the entry member.
#[implements("FR-350-AC-63")]
fn check_paths(entry: &Value, inputs: &Inputs<'_>, index: usize) -> Result<(), Failure> {
    let mut named: Vec<(String, &Value)> = Vec::new();
    for member in ["prior", "superseding", "parent", "child", "unit"] {
        if let Some(source) = entry.get(member) {
            named.push((format!("/entries/{index}/{member}/path"), &source["path"]));
        }
    }
    for member in ["packages", "dependencies"] {
        for (position, item) in entry
            .get(member)
            .and_then(Value::as_array)
            .into_iter()
            .flatten()
            .enumerate()
        {
            let value = if member == "dependencies" {
                &item["path"]
            } else {
                item
            };
            named.push((format!("/entries/{index}/{member}/{position}"), value));
        }
    }
    for (position, case) in entry
        .get("cases")
        .and_then(Value::as_array)
        .into_iter()
        .flatten()
        .enumerate()
    {
        for (key, value) in case
            .get("observations")
            .and_then(Value::as_object)
            .into_iter()
            .flatten()
        {
            named.push((
                format!("/entries/{index}/cases/{position}/observations/{key}"),
                value,
            ));
        }
    }
    for (pointer, value) in named {
        let path = value
            .as_str()
            .ok_or_else(|| Failure::decode(pointer.clone(), "a path is a string"))?;
        super::safe_input_path(path, &pointer)?;
        if !inputs.files.iter().any(|(file, _)| file.path == path) {
            return Err(Failure::decode(
                pointer,
                format!("{path:?} is not a listed input file"),
            ));
        }
    }
    Ok(())
}
