// SPDX-License-Identifier: AGPL-3.0-or-later
//! The `tool/read-result` qualification adapter (FR-350-AC-60 to AC-62).

use std::ffi::OsString;
use std::fs;

use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

const PROTOCOL: &str = include_str!("data/read-result/protocol-refuted.json");

struct Fixture {
    _temp: TempDir,
    _fspec: TempDir,
    corpus: std::path::PathBuf,
    fspec: std::path::PathBuf,
    value: Value,
}

impl Fixture {
    fn new(documents: &[(&str, &[u8])], expected: Value) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let fspec = xtask::published_fspec::directory("proposals/");
        let corpus = temp.path().join("corpus");
        fs::create_dir_all(corpus.join("inputs")).unwrap();
        let mut files = Vec::new();
        for (path, bytes) in documents {
            fs::write(corpus.join(path), bytes).unwrap();
            files.push(json!({"kind": "input", "path": path}));
        }
        // The required-class rule wants an authored positive and refusal vector
        // per capability, so a companion of the other class always passes.
        let class = if expected["disposition"] == "refusal" {
            "refusal"
        } else {
            "positive"
        };
        let (companion_class, companion_document, companion_expected) = if class == "refusal" {
            (
                "positive",
                PROTOCOL.as_bytes().to_vec(),
                json!({"disposition": "value", "value": serde_json::from_str::<Value>(PROTOCOL).unwrap()}),
            )
        } else {
            (
                "refusal",
                with(PROTOCOL, |v| v["format"] = json!("native-run-result/1")),
                refusal("unsupported-version", Some("format")),
            )
        };
        fs::write(corpus.join("inputs/companion.json"), companion_document).unwrap();
        let vector = |id: &str, class: &str, files: Value, expected: Value| {
            json!({"id": id, "capability_id": "V1-EVID-007", "class": class,
            "subject": {"consumer_type": "tool", "operation": "read-result"},
            "applicability": {"consumer_types": ["tool"]},
            "input": {"files": files}, "expected": expected})
        };
        let value = json!({
            "contract_version": "filament.conformance-corpus/v2",
            "vectors": [
                vector("V1-EVID-007-operation", class, json!(files), expected),
                vector("V1-EVID-007-companion", companion_class, json!([{"kind": "input", "path": "inputs/companion.json"}]), companion_expected),
            ],
            "results": [],
            "coverage": {"primary": [{"capability_id": "V1-EVID-007",
                "applicability": {"consumer_types": ["tool"], "semantic_profiles": ["filament.value.complete/v1"]}}],
                "criteria_rollups": [], "consumer_rollups": []}
        });
        let fspec_path = fspec.path().to_path_buf();
        Self {
            _temp: temp,
            _fspec: fspec,
            corpus,
            fspec: fspec_path,
            value,
        }
    }

    fn run(&self) -> Value {
        fs::write(
            self.corpus.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&self.value).unwrap(),
        )
        .unwrap();
        let args = vec![
            OsString::from("--corpus"),
            self.corpus.clone().into_os_string(),
        ];
        let execution =
            fsl_qualification::qualify::execute(&fsl_qualification::qualify::QualifyInputs {
                cancel: None,
                fspec: self.fspec.clone(),
                operands: args,
                matrix: None,
                parity: None,
                parity_count: Some(8),
            })
            .expect("the fixture corpus is valid");
        serde_json::from_str(&execution.outcome.stdout).unwrap()
    }
}

fn outcome(report: &Value) -> Value {
    report["capabilities"][0]["outcome"].clone()
}

fn refusal(cause: &str, member: Option<&str>) -> Value {
    let mut details = json!({});
    if let Some(member) = member {
        details["member"] = json!(member);
    }
    json!({"disposition": "refusal", "code": if cause == "unsupported-version" {"unknown_wire"} else {"invalid_runtime_input"}, "cause": cause, "details": details})
}

fn with(document: &str, edit: impl FnOnce(&mut Value)) -> Vec<u8> {
    let mut value: Value = serde_json::from_str(document).unwrap();
    edit(&mut value);
    serde_json_canonicalizer::to_vec(&value).unwrap()
}

/// A wrong or absent identifier refuses as `unsupported-version`.
#[test]
#[trace("FR-350-AC-61")]
fn a_wrong_or_absent_identifier_refuses_as_unsupported_version() {
    let old = with(PROTOCOL, |v| v["format"] = json!("native-run-result/1"));
    let report = Fixture::new(
        &[("inputs/doc.json", &old)],
        refusal("unsupported-version", Some("format")),
    )
    .run();
    assert_eq!(outcome(&report), "passed", "{report}");
    let none = with(PROTOCOL, |v| {
        v.as_object_mut().unwrap().remove("format");
    });
    let report = Fixture::new(
        &[("inputs/doc.json", &none)],
        refusal("unsupported-version", Some("format")),
    )
    .run();
    assert_eq!(outcome(&report), "passed", "{report}");
}

/// Changing one expected member settles failed, never unsupported or passed.
#[test]
#[trace("FR-350-AC-60")]
fn one_wrong_expected_member_settles_failed() {
    let old = with(PROTOCOL, |v| v["format"] = json!("native-run-result/1"));
    let mut expected = refusal("unsupported-version", Some("format"));
    expected["cause"] = json!("invalid");
    let report = Fixture::new(&[("inputs/doc.json", &old)], expected).run();
    assert_eq!(outcome(&report), "failed", "{report}");
}

/// Two input files are a corpus-decode failure, not a reader refusal.
#[test]
#[trace("FR-350-AC-62")]
fn the_input_count_is_not_exactly_one() {
    let bytes = PROTOCOL.as_bytes();
    let report = Fixture::new(
        &[("inputs/a.json", bytes), ("inputs/b.json", bytes)],
        refusal("invalid", None),
    )
    .run();
    assert_eq!(outcome(&report), "tool-failure", "{report}");
    let row = &report["capabilities"][0]["vectors"][0];
    assert_eq!(row["actual"]["code"], "qualification_input", "{report}");
    assert_eq!(row["actual"]["cause"], "corpus-decode", "{report}");
}

/// The recipe's protocol document is admitted: realizability, decisive
/// counterexample, a witness at trace position 2 (FR-351-AC-5, FR-352-AC-14).
#[test]
#[trace("FR-350-AC-60")]
fn the_protocol_witness_document_is_admitted() {
    let document: Value = serde_json::from_str(PROTOCOL).unwrap();
    let expected = json!({"disposition": "value", "value": document});
    let report = Fixture::new(&[("inputs/doc.json", PROTOCOL.as_bytes())], expected).run();
    assert_eq!(outcome(&report), "passed", "{report}");
}

/// A witness member the recipe's mutation breaks is refused naming that member.
#[test]
#[trace("FR-350-AC-61")]
fn a_broken_witness_member_is_refused_naming_it() {
    let broken = with(PROTOCOL, |v| v["witness"]["trace_position"] = json!("02"));
    let report = Fixture::new(
        &[("inputs/doc.json", &broken)],
        json!({"disposition": "refusal", "code": "invalid_runtime_input", "cause": "read-refused",
               "details": {"member": "trace_position"}}),
    )
    .run();
    assert_eq!(outcome(&report), "passed", "{report}");
}
