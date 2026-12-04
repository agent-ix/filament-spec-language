// SPDX-License-Identifier: AGPL-3.0-or-later
//! `tool/refinement-gate` (FR-350-AC-63): the typed FR-340 versioning and
//! FR-345 layering gates over listed source provisions.

use std::fs;
use std::path::Path;

use fsl_command::unique_json::Deep;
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
pub(super) fn request<'a>(
    inputs: &'a Inputs<'_>,
) -> Result<(&'a InputFile, &'a [u8]), Failure> {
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
    let document = fsl_command::unique_json::read(bytes)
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
        _ => return Err(Failure::decode("/gate", "gate is `versioning` or `layering`")),
    };
    let corpus = tempfile::tempdir().map_err(|error| Failure::io(&file.path, error.to_string()))?;
    for (index, entry) in entries.iter().enumerate() {
        let directory = corpus.path().join(format!("entry-{index:03}"));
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
        fs::create_dir_all(&directory).map_err(|error| Failure::io(&file.path, error.to_string()))?;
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
        versioning_report(&root)?
    } else {
        layering_report(&root)?
    };
    // The gate's own exit code is the report's; the corpus-level partition is
    // always a typed result so a regression compares as a value.
    Ok(Execution {
        actual: Deep::new(actual),
        bytes: None,
        partition: Partition::Result,
    })
}

fn workspace_root() -> &'static Path {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .parent()
        .expect("the xtask manifest has a workspace root")
}

fn versioning_report(root: &Path) -> Result<Value, Failure> {
    let report = versioning::run(root, workspace_root());
    let text = report
        .to_json()
        .map_err(|error| Failure::decode("", error.to_string()))?;
    relabel(&text, root)
}

/// The layering gate's results for the supplied entries. Corpus-completeness
/// failures for edges, distinguishing units and layer witnesses the request
/// does not supply are not results of the supplied entries and are omitted.
fn layering_report(root: &Path) -> Result<Value, Failure> {
    let registry = RegistrySnapshot::production()
        .map_err(|error| Failure::decode("", error.to_string()))?;
    let report = layering::run(root, &registry);
    let prefix = root.display().to_string();
    let kept = report
        .results
        .into_iter()
        .filter(|result| match result {
            EntryResult::ToolFailure { entry, .. } => entry.starts_with(&prefix),
            EntryResult::Case { .. } => true,
            EntryResult::Layer { .. } | EntryResult::Edge { .. } => false,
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
    let text = text.replace(&staged, "");
    serde_json::from_str(&text).map_err(|error| Failure::decode("", error.to_string()))
}
