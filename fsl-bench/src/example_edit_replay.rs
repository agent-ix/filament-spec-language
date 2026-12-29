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
const MAX_TRACKED_FILES: usize = 256;
const MAX_TRACKED_BYTES: usize = 4 * 1024 * 1024;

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
    pub original_witnesses: Metric<Vec<ReturnedWitness>>,
    /// Explicit successful replay receipts from original Analyze items.
    pub original_replay: Metric<Vec<ReplayReceipt>>,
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

/// An explicit native replay receipt. Witness presence alone is not treated as
/// proof that replay succeeded.
#[derive(Debug, Serialize)]
pub struct ReplayReceipt {
    /// Original request item index, if present in the result.
    pub request_index: Option<u64>,
    /// The complete native replay receipt with `reproduced: true`.
    pub replay: serde_json::Value,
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
    /// Exact oracle result field, including any legacy fallback path.
    pub oracle_result_field: String,
    /// Category produced by the edited native run.
    pub edited_category: String,
    /// First item terminal result produced by the edited native run.
    pub edited_item_result: String,
    /// Exact edited result field, including any legacy fallback path.
    pub edited_result_field: String,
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
    let scratch = tempfile::tempdir()
        .map_err(|error| format!("create edit/replay scratch directory: {error}"))?;
    let shadow_system = scratch.path().join("examples").join(SYSTEM);
    copy_tracked_system(&examples_root, expected_examples_revision, &shadow_system)?;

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

    let edited_oracle_comparison = compare_semantics(&shadow_system.join(STRONG_ORACLE), &edited);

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
        original_witnesses: returned_witnesses(&original),
        original_replay: replay_receipts(&original),
        original,
        edited,
        edited_oracle_comparison,
    })
}

fn observed_items(diagnostic: &Diagnostic) -> Result<Vec<serde_json::Value>, String> {
    let observation = match &diagnostic.outcome {
        Metric::Observed { value } => value,
        Metric::Unavailable { reason }
        | Metric::NotMeasured { reason }
        | Metric::NotApplicable { reason } => {
            return Err(format!("native outcome was not observed: {reason}"));
        }
    };
    let parsed: serde_json::Value = serde_json::from_str(&observation.native_outcome_json)
        .map_err(|error| format!("canonical native outcome could not be inspected: {error}"))?;
    let items = parsed
        .get("items")
        .and_then(serde_json::Value::as_array)
        .ok_or_else(|| "native outcome has no item list".to_owned())?;
    Ok(items.clone())
}

fn returned_witnesses(diagnostic: &Diagnostic) -> Metric<Vec<ReturnedWitness>> {
    let items = match observed_items(diagnostic) {
        Ok(items) => items,
        Err(reason) => {
            return Metric::Unavailable { reason };
        }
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

fn replay_receipts(diagnostic: &Diagnostic) -> Metric<Vec<ReplayReceipt>> {
    let items = match observed_items(diagnostic) {
        Ok(items) => items,
        Err(reason) => {
            return Metric::Unavailable { reason };
        }
    };
    let receipts = items
        .iter()
        .filter_map(|item| {
            let replay = item.get("replay")?;
            (replay
                .get("reproduced")
                .and_then(serde_json::Value::as_bool)
                == Some(true))
            .then(|| ReplayReceipt {
                request_index: item
                    .get("request_index")
                    .and_then(serde_json::Value::as_u64),
                replay: replay.clone(),
            })
        })
        .collect::<Vec<_>>();
    if receipts.is_empty() {
        Metric::Unavailable {
            reason: "required native replay receipt with reproduced=true was not returned"
                .to_owned(),
        }
    } else {
        Metric::Observed { value: receipts }
    }
}

fn compare_semantics(oracle_path: &Path, edited: &Diagnostic) -> Metric<SemanticOracleComparison> {
    let oracle_bytes = match fs::read(oracle_path) {
        Ok(bytes) => bytes,
        Err(error) => {
            return Metric::Unavailable {
                reason: format!("published strong-fairness oracle unavailable: {error}"),
            };
        }
    };
    let oracle: serde_json::Value = match serde_json::from_slice(&oracle_bytes) {
        Ok(value) => value,
        Err(error) => {
            return Metric::Unavailable {
                reason: format!("published strong-fairness oracle is invalid JSON: {error}"),
            };
        }
    };
    let edited_observation = match &edited.outcome {
        Metric::Observed { value } => value,
        Metric::Unavailable { reason }
        | Metric::NotMeasured { reason }
        | Metric::NotApplicable { reason } => {
            return Metric::Unavailable {
                reason: format!("edited native outcome was not observed: {reason}"),
            };
        }
    };
    let edited_json: serde_json::Value =
        match serde_json::from_str(&edited_observation.native_outcome_json) {
            Ok(value) => value,
            Err(error) => {
                return Metric::Unavailable {
                    reason: format!("edited canonical native result is invalid JSON: {error}"),
                };
            }
        };
    let Some(oracle_category) = oracle.get("category").and_then(serde_json::Value::as_str) else {
        return Metric::Unavailable {
            reason: "published strong-fairness oracle lacks a category".to_owned(),
        };
    };
    let Some((oracle_item_result, oracle_result_field)) = first_item_result(&oracle) else {
        return Metric::Unavailable {
            reason: "published strong-fairness oracle lacks a first item result".to_owned(),
        };
    };
    let Some(edited_category) = edited_json
        .get("category")
        .and_then(serde_json::Value::as_str)
    else {
        return Metric::Unavailable {
            reason: "edited native result lacks a category".to_owned(),
        };
    };
    let Some((edited_item_result, edited_result_field)) = first_item_result(&edited_json) else {
        return Metric::Unavailable {
            reason: "edited native result lacks a first item result".to_owned(),
        };
    };
    Metric::Observed {
        value: SemanticOracleComparison {
            oracle_case: "lock/analyze-served-strong-each",
            comparison_scope: "top-level category and first item record result only",
            oracle_category: oracle_category.to_owned(),
            oracle_item_result: oracle_item_result.to_owned(),
            oracle_result_field: oracle_result_field.to_owned(),
            edited_category: edited_category.to_owned(),
            edited_item_result: edited_item_result.to_owned(),
            edited_result_field: edited_result_field.to_owned(),
            matches: oracle_category == edited_category && oracle_item_result == edited_item_result,
        },
    }
}

fn first_item_result(value: &serde_json::Value) -> Option<(&str, &'static str)> {
    let item = value.get("items")?.as_array()?.first()?;
    if let Some(result) = item
        .get("record")
        .and_then(|record| record.get("result"))
        .and_then(serde_json::Value::as_str)
    {
        Some((result, "items[0].record.result"))
    } else {
        item.get("result")
            .and_then(serde_json::Value::as_str)
            .map(|result| (result, "items[0].result (legacy fallback)"))
    }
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

fn copy_tracked_system(root: &Path, revision: &str, destination: &Path) -> Result<(), String> {
    let listing = git_bytes(
        root,
        &["ls-tree", "-r", "-l", "-z", revision, "--", "examples/lock"],
    )?;
    let records = listing
        .split(|byte| *byte == 0)
        .filter(|record| !record.is_empty())
        .collect::<Vec<_>>();
    if records.is_empty() {
        return Err("pinned examples tree has no tracked lock files".to_owned());
    }
    if records.len() > MAX_TRACKED_FILES {
        return Err(format!(
            "pinned lock example has {} files; maximum is {MAX_TRACKED_FILES}",
            records.len()
        ));
    }

    let mut total_bytes = 0usize;
    for record in records {
        let record = std::str::from_utf8(record)
            .map_err(|error| format!("decode tracked example path: {error}"))?;
        let (metadata, path) = record
            .split_once('\t')
            .ok_or_else(|| "tracked example entry lacks a path separator".to_owned())?;
        let mut fields = metadata.split_whitespace();
        let mode = fields.next().unwrap_or_default();
        let object_type = fields.next().unwrap_or_default();
        let object_id = fields.next().unwrap_or_default();
        let size = fields
            .next()
            .ok_or_else(|| "tracked example entry lacks a blob size".to_owned())?
            .parse::<usize>()
            .map_err(|error| format!("invalid tracked example blob size: {error}"))?;
        if fields.next().is_some() || !matches!(mode, "100644" | "100755") || object_type != "blob"
        {
            return Err(format!(
                "pinned lock entry is not a regular tracked blob: {path}"
            ));
        }
        let relative = path
            .strip_prefix("examples/lock/")
            .ok_or_else(|| format!("tracked lock path is outside the system: {path}"))?;
        if relative.is_empty()
            || Path::new(relative)
                .components()
                .any(|part| !matches!(part, std::path::Component::Normal(_)))
        {
            return Err(format!(
                "tracked lock path is not a safe relative path: {path}"
            ));
        }
        total_bytes = total_bytes
            .checked_add(size)
            .ok_or_else(|| "tracked lock size overflow".to_owned())?;
        if total_bytes > MAX_TRACKED_BYTES {
            return Err(format!(
                "pinned lock example exceeds {MAX_TRACKED_BYTES} tracked bytes"
            ));
        }
        let bytes = git_bytes(root, &["cat-file", "blob", object_id])?;
        if bytes.len() != size {
            return Err(format!("tracked blob size differs from tree entry: {path}"));
        }
        let output_path = destination.join(relative);
        let parent = output_path
            .parent()
            .ok_or_else(|| format!("tracked lock path has no parent: {path}"))?;
        fs::create_dir_all(parent)
            .map_err(|error| format!("create shadow example directory: {error}"))?;
        fs::write(output_path, bytes)
            .map_err(|error| format!("write tracked shadow example: {error}"))?;
    }
    Ok(())
}

fn git_output(root: &Path, args: &[&str]) -> Result<String, String> {
    let bytes = git_bytes(root, args)?;
    String::from_utf8(bytes).map_err(|error| format!("decode local examples Git identity: {error}"))
}

fn git_bytes(root: &Path, args: &[&str]) -> Result<Vec<u8>, String> {
    let output = Command::new("git")
        .arg("-C")
        .arg(root)
        .args(args)
        .env("GIT_NO_REPLACE_OBJECTS", "1")
        .output()
        .map_err(|error| format!("run local examples Git query: {error}"))?;
    if !output.status.success() {
        return Err(format!(
            "local examples Git query failed with {}",
            output.status
        ));
    }
    Ok(output.stdout)
}

#[cfg(test)]
mod tests {
    use crate::external_examples::Observation;
    use crate::run_record::Metric;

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

    #[test]
    fn replay_receipt_requires_reproduced_and_keeps_witness_independently() {
        let non_reproduced = diagnostic(
            r#"{"items":[{"request_index":0,"counterexample":{"prefix":[]},"replay":{"reproduced":false}}]}"#,
        );
        assert!(matches!(
            super::returned_witnesses(&non_reproduced),
            Metric::Observed { value } if value.len() == 1
        ));
        assert!(matches!(
            super::replay_receipts(&non_reproduced),
            Metric::Unavailable { .. }
        ));
        let reproduced = diagnostic(
            r#"{"items":[{"request_index":0,"counterexample":{"prefix":[]},"replay":{"reproduced":true}}]}"#,
        );
        assert!(matches!(
            super::replay_receipts(&reproduced),
            Metric::Observed { value } if value.len() == 1
        ));
    }

    #[test]
    fn result_reads_current_record_before_legacy_item_field() {
        let current = serde_json::json!({
            "items": [{ "record": { "result": "proved" }, "result": "stale" }]
        });
        assert_eq!(
            super::first_item_result(&current),
            Some(("proved", "items[0].record.result"))
        );
        let legacy = serde_json::json!({ "items": [{ "result": "refuted" }] });
        assert_eq!(
            super::first_item_result(&legacy),
            Some(("refuted", "items[0].result (legacy fallback)"))
        );
    }

    #[test]
    fn pinned_copy_ignores_untracked_ignored_files() {
        use std::process::Command;

        let temporary = tempfile::tempdir().expect("temporary Git tree");
        let root = temporary.path();
        let tracked = root.join("examples/lock/example.toml");
        std::fs::create_dir_all(tracked.parent().expect("example parent"))
            .expect("create tracked example parent");
        std::fs::write(&tracked, "name = \"lock\"\n").expect("write tracked manifest");
        std::fs::write(root.join(".gitignore"), "examples/lock/ignored/\n")
            .expect("write ignore rule");
        let git = |args: &[&str]| {
            let output = Command::new("git")
                .arg("-C")
                .arg(root)
                .args(args)
                .env("GIT_NO_REPLACE_OBJECTS", "1")
                .output()
                .expect("local Git command");
            assert!(output.status.success(), "Git command succeeds: {args:?}");
            output
        };
        git(&["init", "-q"]);
        git(&["config", "user.name", "example test"]);
        git(&["config", "user.email", "example-test@invalid"]);
        git(&["add", ".gitignore", "examples/lock/example.toml"]);
        git(&["commit", "-qm", "pinned input"]);
        let revision =
            String::from_utf8(git(&["rev-parse", "HEAD"]).stdout).expect("revision is UTF-8");
        let ignored = root.join("examples/lock/ignored/extra.toml");
        std::fs::create_dir_all(ignored.parent().expect("ignored parent"))
            .expect("create ignored parent");
        std::fs::write(&ignored, "not in the pinned tree").expect("write ignored source");
        let destination = root.join("shadow/lock");
        super::copy_tracked_system(root, revision.trim(), &destination)
            .expect("copy pinned regular blobs");
        assert_eq!(
            std::fs::read(destination.join("example.toml")).expect("copy tracked file"),
            b"name = \"lock\"\n"
        );
        assert!(
            !destination.join("ignored/extra.toml").exists(),
            "ignored untracked source does not enter the pinned shadow"
        );
    }

    fn diagnostic(native_outcome_json: &str) -> super::Diagnostic {
        super::Diagnostic {
            case: "lock/analyze-served-weak-each".to_owned(),
            command: "analyze",
            outcome: Metric::Observed {
                value: Observation {
                    case: "lock/analyze-served-weak-each".to_owned(),
                    command: "analyze".to_owned(),
                    measurement_scope: "test fixture".to_owned(),
                    request_wall_ns: 1,
                    returned_exit: 10,
                    expected_manifest_exit: 10,
                    native_outcome_json_bytes: native_outcome_json.len(),
                    native_outcome_json: native_outcome_json.to_owned(),
                    request_error: None,
                    typed_outcome_category: Some("violation".to_owned()),
                    matches_manifest: true,
                },
            },
            phases: Metric::NotMeasured {
                reason: "unit control".to_owned(),
            },
            native_invocations: Metric::Observed { value: Vec::new() },
            route_receipts: Metric::NotMeasured {
                reason: "unit control".to_owned(),
            },
            shared_runner_counts: Metric::NotMeasured {
                reason: "unit control".to_owned(),
            },
            request_route_totals: Metric::Unavailable {
                reason: "unit control".to_owned(),
            },
            unavailable_phases: Vec::new(),
        }
    }
}
