// SPDX-License-Identifier: AGPL-3.0-or-later
//! A real edit-and-debug walkthrough over a published lock example.

use std::fs;
use std::path::Path;
use std::process::Command;

use serde::Serialize;

use crate::example_phases::{self, Diagnostic};
use crate::external_examples;
use crate::run_record::Metric;

const SYSTEM: &str = "lock";
const CASE: &str = "analyze-served-weak-each";
const SOURCE_PATH: &str = "rules/fairness/one-served.fsl";
const ORIGINAL_RULE: &str = "fair weak each Mutex::Lock::acquire;";
const EDITED_RULE: &str = "fair strong each Mutex::Lock::acquire;";
const STRONG_ORACLE: &str = "expected/analyze-served-strong-each.json";

/// One ordinary Analyze run before and after a precise source edit.
///
/// The canonical outcomes contain the native witnesses and route reports when
/// Analyze returns them. The interval rows are diagnostic timings, not a
/// speedup comparison.
#[derive(Debug, Serialize)]
pub struct EditReplayWorkflow {
    /// Versioned artifact identity.
    pub schema: &'static str,
    /// Artifact schema version.
    pub version: u16,
    /// Interpretation boundary for this internal worked example.
    pub interpretation: &'static str,
    /// Published example identity.
    pub case: String,
    /// Verified Git checkout identity for the examples source tree.
    pub examples_revision: String,
    /// Relative Analyze request path from the example system root.
    pub request_path: String,
    /// Exact UTF-8 request bytes used in both arms.
    pub request_utf8: String,
    /// Exact edit location and source text before and after the change.
    pub edit: SourceEdit,
    /// Ordinary Analyze observation of the unedited input.
    pub original: Diagnostic,
    /// Ordinary Analyze observation after the source edit.
    pub edited: Diagnostic,
    /// Returned counterexample witnesses from the original Analyze result.
    pub original_replay: Metric<Vec<ReturnedWitness>>,
    /// Comparison against the published strong-fairness expected document.
    pub edited_oracle_comparison: Metric<SemanticOracleComparison>,
}

/// One exact source substitution, with a one-based UTF-8 byte locus.
#[derive(Debug, Serialize)]
pub struct SourceEdit {
    /// Source path relative to `examples/<system>`.
    pub path: String,
    /// One-based line containing the replaced bytes.
    pub line: usize,
    /// One-based UTF-8 byte column containing the replaced bytes.
    pub column: usize,
    /// Byte offset of the replacement in the original source.
    pub byte_offset: usize,
    /// Complete original source bytes, represented as UTF-8 text.
    pub original_source_utf8: String,
    /// Exact selected source fragment before editing.
    pub before: String,
    /// Exact selected source fragment after editing.
    pub after: String,
    /// Complete edited source bytes, represented as UTF-8 text.
    pub edited_source_utf8: String,
}

/// A counterexample returned by native Analyze after its replay settlement.
#[derive(Debug, Serialize)]
pub struct ReturnedWitness {
    /// Original request item index, if present in the result.
    pub request_index: Option<u64>,
    /// Witness value as returned in the canonical native result.
    pub witness: serde_json::Value,
}

/// Coarse semantic comparison with the published strong-fairness oracle.
#[derive(Debug, Serialize)]
pub struct SemanticOracleComparison {
    /// Published oracle case used for the comparison.
    pub oracle_case: &'static str,
    /// Comparison is limited to top-level category and first item result.
    pub comparison_scope: &'static str,
    /// The oracle's typed top-level category.
    pub oracle_category: String,
    /// The oracle's first item terminal result.
    pub oracle_item_result: String,
    /// Category produced by the edited native run.
    pub edited_category: String,
    /// First item terminal result produced by the edited native run.
    pub edited_item_result: String,
    /// Whether both compared semantic fields match the published oracle.
    pub matches: bool,
}

/// Run the lock example once as authored and once with weak fairness changed
/// to strong fairness for the selected rule.
///
/// The original example tree is never modified. A temporary shadow of the
/// lock system is used so the ordinary example resolver and Analyze command
/// can read the edited source through their normal paths.
///
/// # Errors
/// Returns a scoped input, edit, copy, resolution, or native observation error.
pub fn lock_weak_each_to_strong_each(
    examples_root: &Path,
    expected_examples_revision: &str,
) -> Result<EditReplayWorkflow, String> {
    if expected_examples_revision.len() != 40
        || !expected_examples_revision
            .bytes()
            .all(|byte| byte.is_ascii_hexdigit())
    {
        return Err("expected examples revision must be a full 40-digit SHA-1".to_owned());
    }
    let examples_root = examples_root
        .canonicalize()
        .map_err(|error| format!("resolve examples checkout: {error}"))?;
    let examples_revision = git_output(&examples_root, &["rev-parse", "--verify", "HEAD"])?;
    if examples_revision.trim() != expected_examples_revision {
        return Err(format!(
            "examples checkout {} differs from expected {expected_examples_revision}",
            examples_revision.trim()
        ));
    }
    let status = git_output(
        &examples_root,
        &["status", "--porcelain", "--untracked-files=normal"],
    )?;
    if !status.trim().is_empty() {
        return Err(
            "examples checkout has working-tree changes; refusing an unpinned input".to_owned(),
        );
    }
    let source_system = examples_root.join("examples").join(SYSTEM);
    let source_system = source_system
        .canonicalize()
        .map_err(|error| format!("resolve published lock example: {error}"))?;
    if !source_system.starts_with(&examples_root) {
        return Err("published lock example escapes the examples checkout".to_owned());
    }
    let scratch = tempfile::tempdir()
        .map_err(|error| format!("create edit/replay scratch directory: {error}"))?;
    let shadow_system = scratch.path().join("examples").join(SYSTEM);
    copy_tree(&source_system, &shadow_system)?;

    let resolved = external_examples::resolve(scratch.path(), SYSTEM, CASE)?;
    if !matches!(resolved.command, external_examples::CommandKind::Analyze) {
        return Err(format!("{SYSTEM}/{CASE} is not an Analyze example"));
    }
    let request_path = resolved
        .request
        .strip_prefix(&shadow_system)
        .map_err(|_| format!("{SYSTEM}/{CASE} request escaped its example system"))?
        .to_string_lossy()
        .replace('\\', "/");
    let request_utf8 = fs::read_to_string(&resolved.request)
        .map_err(|error| format!("read {SYSTEM}/{CASE} request: {error}"))?;

    let source_path = shadow_system.join(SOURCE_PATH);
    let original_source_utf8 = fs::read_to_string(&source_path)
        .map_err(|error| format!("read {SYSTEM}/{CASE} source: {error}"))?;
    let (edited_source_utf8, byte_offset) =
        replace_unique(&original_source_utf8, ORIGINAL_RULE, EDITED_RULE)?;
    let line = original_source_utf8[..byte_offset]
        .bytes()
        .filter(|byte| *byte == b'\n')
        .count()
        + 1;
    let line_start = original_source_utf8[..byte_offset]
        .rfind('\n')
        .map_or(0, |index| index + 1);
    let column = original_source_utf8[line_start..byte_offset].len() + 1;

    let original = example_phases::observe(scratch.path(), SYSTEM, CASE)?;
    fs::write(&source_path, edited_source_utf8.as_bytes())
        .map_err(|error| format!("write edited {SYSTEM}/{CASE} source: {error}"))?;
    let edited = example_phases::observe(scratch.path(), SYSTEM, CASE)?;

    let oracle_path = shadow_system.join(STRONG_ORACLE);
    let oracle_json: serde_json::Value = serde_json::from_slice(
        &fs::read(&oracle_path)
            .map_err(|error| format!("read published strong-fairness oracle: {error}"))?,
    )
    .map_err(|error| format!("decode published strong-fairness oracle: {error}"))?;
    let edited_oracle_comparison = compare_semantics(&oracle_json, &edited)?;

    Ok(EditReplayWorkflow {
        schema: "fsl-bench/example-edit-replay",
        version: 1,
        interpretation:
            "ordinary Analyze debug evidence; phase timings are diagnostic and make no speed claim",
        case: format!("{SYSTEM}/{CASE}"),
        examples_revision: examples_revision.trim().to_owned(),
        request_path,
        request_utf8,
        edit: SourceEdit {
            path: SOURCE_PATH.to_owned(),
            line,
            column,
            byte_offset,
            original_source_utf8,
            before: ORIGINAL_RULE.to_owned(),
            after: EDITED_RULE.to_owned(),
            edited_source_utf8,
        },
        original_replay: returned_witnesses(&original),
        original,
        edited,
        edited_oracle_comparison,
    })
}

fn returned_witnesses(diagnostic: &Diagnostic) -> Metric<Vec<ReturnedWitness>> {
    let observation = match &diagnostic.outcome {
        Metric::Observed { value } => value,
        Metric::Unavailable { reason }
        | Metric::NotMeasured { reason }
        | Metric::NotApplicable { reason } => {
            return Metric::Unavailable {
                reason: format!("native outcome was not observed: {reason}"),
            };
        }
    };
    let parsed: serde_json::Value = match serde_json::from_str(&observation.native_outcome_json) {
        Ok(value) => value,
        Err(error) => {
            return Metric::Unavailable {
                reason: format!("canonical native outcome could not be inspected: {error}"),
            };
        }
    };
    let Some(items) = parsed.get("items").and_then(serde_json::Value::as_array) else {
        return Metric::NotApplicable {
            reason: "native outcome has no item list".to_owned(),
        };
    };
    let witnesses = items
        .iter()
        .filter_map(|item| {
            let witness = item.get("counterexample")?.clone();
            Some(ReturnedWitness {
                request_index: item
                    .get("request_index")
                    .and_then(serde_json::Value::as_u64),
                witness,
            })
        })
        .collect::<Vec<_>>();
    if witnesses.is_empty() {
        Metric::NotApplicable {
            reason: "the original Analyze result returned no counterexample witness".to_owned(),
        }
    } else {
        Metric::Observed { value: witnesses }
    }
}

fn compare_semantics(
    oracle: &serde_json::Value,
    edited: &Diagnostic,
) -> Result<Metric<SemanticOracleComparison>, String> {
    let observation = match &edited.outcome {
        Metric::Observed { value } => value,
        Metric::Unavailable { reason }
        | Metric::NotMeasured { reason }
        | Metric::NotApplicable { reason } => {
            return Ok(Metric::Unavailable {
                reason: format!("edited native outcome was not observed: {reason}"),
            });
        }
    };
    let edited_json: serde_json::Value = serde_json::from_str(&observation.native_outcome_json)
        .map_err(|error| format!("decode edited canonical native result: {error}"))?;
    let Some(oracle_category) = oracle.get("category").and_then(serde_json::Value::as_str) else {
        return Ok(Metric::Unavailable {
            reason: "published strong-fairness oracle lacks a category".to_owned(),
        });
    };
    let Some(oracle_item_result) = first_item_result(oracle) else {
        return Ok(Metric::Unavailable {
            reason: "published strong-fairness oracle lacks a first item result".to_owned(),
        });
    };
    let Some(edited_category) = edited_json
        .get("category")
        .and_then(serde_json::Value::as_str)
    else {
        return Ok(Metric::Unavailable {
            reason: "edited native result lacks a category".to_owned(),
        });
    };
    let Some(edited_item_result) = first_item_result(&edited_json) else {
        return Ok(Metric::Unavailable {
            reason: "edited native result lacks a first item result".to_owned(),
        });
    };
    Ok(Metric::Observed {
        value: SemanticOracleComparison {
            oracle_case: "lock/analyze-served-strong-each",
            comparison_scope: "top-level category and first item result only",
            oracle_category: oracle_category.to_owned(),
            oracle_item_result: oracle_item_result.to_owned(),
            edited_category: edited_category.to_owned(),
            edited_item_result: edited_item_result.to_owned(),
            matches: oracle_category == edited_category && oracle_item_result == edited_item_result,
        },
    })
}

fn first_item_result(value: &serde_json::Value) -> Option<&str> {
    value
        .get("items")?
        .as_array()?
        .first()?
        .get("result")?
        .as_str()
}

fn replace_unique(source: &str, before: &str, after: &str) -> Result<(String, usize), String> {
    let mut matches = source.match_indices(before);
    let (byte_offset, _) = matches
        .next()
        .ok_or_else(|| "the selected source edit fragment was not found".to_owned())?;
    if matches.next().is_some() {
        return Err("the selected source edit fragment is not unique".to_owned());
    }
    let mut edited = String::with_capacity(source.len() - before.len() + after.len());
    edited.push_str(&source[..byte_offset]);
    edited.push_str(after);
    edited.push_str(&source[byte_offset + before.len()..]);
    Ok((edited, byte_offset))
}

fn copy_tree(source: &Path, destination: &Path) -> Result<(), String> {
    fs::create_dir_all(destination)
        .map_err(|error| format!("create shadow example directory: {error}"))?;
    for entry in fs::read_dir(source).map_err(|error| format!("read example system: {error}"))? {
        let entry = entry.map_err(|error| format!("read example system entry: {error}"))?;
        let source_path = entry.path();
        let destination_path = destination.join(entry.file_name());
        let kind = entry
            .file_type()
            .map_err(|error| format!("inspect example system entry: {error}"))?;
        if kind.is_dir() {
            copy_tree(&source_path, &destination_path)?;
        } else if kind.is_file() {
            fs::copy(&source_path, &destination_path)
                .map_err(|error| format!("copy example system file: {error}"))?;
        } else {
            return Err(format!(
                "unsupported non-file entry in example system: {}",
                source_path.display()
            ));
        }
    }
    Ok(())
}

fn git_output(root: &Path, args: &[&str]) -> Result<String, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .output()
        .map_err(|error| format!("run local examples Git query: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "local examples Git query failed with {}",
            output.status
        ));
    }
    String::from_utf8(output.stdout)
        .map_err(|error| format!("decode local examples Git identity: {error}"))
}

#[cfg(test)]
mod tests {
    /// Trace: QSL-5070 live edit/debug/replay workflow control.
    #[test]
    fn unique_edit_records_exact_byte_locus_and_rejects_ambiguous_text() {
        let source = "first line\n  fair weak each Mutex::Lock::acquire;\n";
        let (edited, byte_offset) =
            super::replace_unique(source, super::ORIGINAL_RULE, super::EDITED_RULE)
                .expect("published edit is unique");
        assert_eq!(byte_offset, "first line\n  ".len());
        assert_eq!(
            edited,
            "first line\n  fair strong each Mutex::Lock::acquire;\n"
        );
        assert!(super::replace_unique(
            "fair weak each Mutex::Lock::acquire;\nfair weak each Mutex::Lock::acquire;",
            super::ORIGINAL_RULE,
            super::EDITED_RULE,
        )
        .is_err());
    }
}
