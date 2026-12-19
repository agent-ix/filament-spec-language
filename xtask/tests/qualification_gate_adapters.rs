// SPDX-License-Identifier: AGPL-3.0-or-later
//! `tool/refinement-gate` and `tool/qualify-corpus` qualification adapters
//! (FR-350-AC-63, FR-350-AC-64, FR-350-AC-65).

use std::ffi::OsString;
use std::fs;
use std::path::{Path, PathBuf};

use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

const PRIOR: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction test using v(x: Integer): Boolean pure { x >= 0 }\n";
const STRICT: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction test using v(x: Integer): Boolean pure { x > 0 }\n";
/// The empty object environment: no model, no population.
const EMPTY_SNAPSHOT: &str = r#"{"format":"filament.state.snapshot/v1","identity":{"authority":"agent-ix","identity":"inputs/snapshot.json"},"observation":"current","anchor":{"kind":"handler","name":"validate"},"populations":[]}"#;
const PARENT_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\nfunction zero using v(): Integer pure { 0 }\n";
const CHILD_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.temporal.complete/v1\";\nfunction zero using v(): Integer pure { 0 }\n";
const CHILD_RENAMED: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.temporal.complete/v1\";\nfunction one using v(): Integer pure { 0 }\n";

/// One corpus under test: a single `tool` vector over listed files.
struct Corpus {
    _temp: TempDir,
    _fspec: TempDir,
    root: PathBuf,
    fspec: PathBuf,
}

impl Corpus {
    fn new(operation: &str, files: &[(&str, &str, Vec<u8>)], expected: Value) -> Self {
        let temp = tempfile::tempdir().unwrap();
        let fspec = xtask::published_fspec::directory("proposals/");
        let root = temp.path().join("corpus");
        fs::create_dir_all(root.join("inputs")).unwrap();
        let mut listed = Vec::new();
        for (kind, path, bytes) in files {
            fs::write(root.join(path), bytes).unwrap();
            listed.push(json!({"kind": kind, "path": path}));
        }
        // A primary capability needs a positive and a refusal vector, so the
        // same assertion is also carried as a refusal-class sibling.
        let positive = json!({
            "id": "V1-TOOL-011-case", "capability_id": "V1-TOOL-011", "class": "positive",
            "subject": {"consumer_type": "tool", "operation": operation},
            "applicability": {"consumer_types": ["tool"]},
            "input": {"files": listed}, "expected": expected,
        });
        let mut refusal = positive.clone();
        refusal["id"] = json!("V1-TOOL-011-case-refusal");
        refusal["class"] = json!("refusal");
        let value = json!({
            "contract_version": "filament.conformance-corpus/v2",
            "vectors": [positive, refusal],
            "results": [],
            "coverage": {
                "primary": [{"capability_id": "V1-TOOL-011",
                    "applicability": {"consumer_types": ["tool"], "semantic_profiles": ["filament.value.complete/v1"]}}],
                "criteria_rollups": [], "consumer_rollups": [],
            },
        });
        fs::write(
            root.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&value).unwrap(),
        )
        .unwrap();
        Self {
            fspec: fspec.path().to_path_buf(),
            _fspec: fspec,
            _temp: temp,
            root,
        }
    }

    /// The qualification report's one vector outcome and its detail.
    fn settle(&self) -> (String, Value) {
        self.settle_with_matrix(None)
    }

    /// Run the public qualification route with a caller-supplied lifecycle
    /// matrix when a test needs to isolate its selected operation.
    fn settle_with_matrix(
        &self,
        matrix: Option<Vec<fsl_qualification::MatrixCell>>,
    ) -> (String, Value) {
        let operands = vec![
            OsString::from("--corpus"),
            self.root.clone().into_os_string(),
        ];
        let execution =
            fsl_qualification::qualify::execute(&fsl_qualification::qualify::QualifyInputs {
                cancel: None,
                fspec: self.fspec.clone(),
                operands,
                matrix,
                parity: None,
                parity_count: Some(8),
            })
            .expect("the corpus is valid");
        let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
        let capability = &report["capabilities"][0];
        let outcome = capability["outcome"].as_str().unwrap().to_owned();
        (outcome, capability["vectors"].clone())
    }
}

fn request(value: &Value) -> Vec<u8> {
    serde_json::to_vec(value).unwrap()
}

fn function_pair(prior: &str, superseding: &str, snapshot: &str) -> Value {
    json!({
        "prior": {"path": prior, "authority": "agent-ix", "identity": "example/compat"},
        "superseding": {"path": superseding, "authority": "agent-ix", "identity": "example/compat"},
        "packages": [], "dependencies": [],
        "cases": [{
            "selection": {"function": {
                "name": "test",
                "arguments": [{"parameter": "x", "value": {"integer": "0"}}],
                "snapshot": "empty",
            }},
            "observations": {"empty": snapshot},
        }],
    })
}

fn versioning_files(
    prior: &str,
    superseding: &str,
    pair: &Value,
) -> Vec<(&'static str, &'static str, Vec<u8>)> {
    vec![
        ("source", "inputs/prior.native", prior.as_bytes().to_vec()),
        (
            "source",
            "inputs/superseding.native",
            superseding.as_bytes().to_vec(),
        ),
        (
            "input",
            "inputs/snapshot.json",
            serde_json::to_vec(&EMPTY_SNAPSHOT.parse::<Value>().unwrap()).unwrap(),
        ),
        (
            "input",
            "inputs/request.json",
            request(
                &json!({"format": "refinement-gate/1", "gate": "versioning", "entries": [pair]}),
            ),
        ),
    ]
}

/// A report of the unchanged unit and the same unit with only the superseding
/// `>=` replaced by `>`, read back from the adapter as its own complete value.
fn actual(corpus: &Corpus) -> Value {
    let (outcome, detail) = corpus.settle();
    assert_eq!(outcome, "failed", "{detail}");
    detail[0]["actual"].clone()
}

#[test]
#[trace("FR-350-AC-63")]
fn a_versioning_vector_settles_from_the_complete_gate_report() {
    let pair = function_pair(
        "inputs/prior.native",
        "inputs/prior.native",
        "inputs/snapshot.json",
    );
    let probe = Corpus::new(
        "refinement-gate",
        &versioning_files(PRIOR, PRIOR, &pair),
        json!({"disposition": "value", "value": null}),
    );
    let report = actual(&probe);
    assert_eq!(report["exit"], 0, "{report}");
    let passing = Corpus::new(
        "refinement-gate",
        &versioning_files(PRIOR, PRIOR, &pair),
        json!({"disposition": "value", "value": report}),
    );
    assert_eq!(passing.settle().0, "passed");

    // One wrong member of the expected report settles the vector failed, not
    // unsupported or passed.
    let mut wrong = report.clone();
    wrong["exit"] = json!(10);
    let mismatch = Corpus::new(
        "refinement-gate",
        &versioning_files(PRIOR, PRIOR, &pair),
        json!({"disposition": "value", "value": wrong}),
    );
    assert_eq!(mismatch.settle().0, "failed");
}

#[test]
#[trace("FR-350-AC-63")]
fn a_regression_is_a_typed_violation_with_exit_ten() {
    let pair = function_pair(
        "inputs/prior.native",
        "inputs/superseding.native",
        "inputs/snapshot.json",
    );
    let probe = Corpus::new(
        "refinement-gate",
        &versioning_files(PRIOR, STRICT, &pair),
        json!({"disposition": "value", "value": null}),
    );
    let report = actual(&probe);
    assert_eq!(report["verdict"], "violation", "{report}");
    assert_eq!(report["exit"], 10);
}

#[test]
#[trace("FR-350-AC-63")]
fn an_unknown_gate_is_a_corpus_decode_tool_failure() {
    let files = vec![(
        "input",
        "inputs/request.json",
        request(&json!({"format": "refinement-gate/1", "gate": "monitor", "entries": [{}]})),
    )];
    let corpus = Corpus::new(
        "refinement-gate",
        &files,
        json!({"disposition": "value", "value": null}),
    );
    let (outcome, detail) = corpus.settle();
    assert_eq!(outcome, "tool-failure", "{detail}");
    assert_eq!(detail[0]["actual"]["cause"], "corpus-decode");
}

fn layering_files(child: &str) -> Vec<(&'static str, &'static str, Vec<u8>)> {
    let entry = json!({
        "kind": "case",
        "parent": {"path": "inputs/parent.native", "authority": "agent-ix", "identity": "example/layer/parent"},
        "child": {"path": "inputs/child.native", "authority": "agent-ix", "identity": "example/layer/child"},
        "packages": [], "dependencies": [],
    });
    vec![
        (
            "source",
            "inputs/parent.native",
            PARENT_UNIT.as_bytes().to_vec(),
        ),
        ("source", "inputs/child.native", child.as_bytes().to_vec()),
        (
            "input",
            "inputs/request.json",
            request(
                &json!({"format": "refinement-gate/1", "gate": "layering", "entries": [entry]}),
            ),
        ),
    ]
}

#[test]
#[trace("FR-350-AC-63")]
fn layering_reports_only_the_supplied_entries_and_names_a_malformed_pair() {
    let admitted = Corpus::new(
        "refinement-gate",
        &layering_files(CHILD_UNIT),
        json!({"disposition": "value", "value": null}),
    );
    let report = actual(&admitted);
    assert_eq!(report["exit"], 0, "{report}");
    assert_eq!(report["results"].as_array().unwrap().len(), 1);
    assert_eq!(report["results"][0]["result"], "not applicable");

    let renamed = Corpus::new(
        "refinement-gate",
        &layering_files(CHILD_RENAMED),
        json!({"disposition": "value", "value": null}),
    );
    let report = actual(&renamed);
    assert_eq!(report["exit"], 30, "{report}");
    assert_eq!(report["results"][0]["kind"], "case");
    assert_eq!(report["results"][0]["result"], "tool failure");
    assert_eq!(
        report["results"][0]["name"]["child"]["identity"],
        "example/layer/child"
    );
    assert!(report["results"][0].get("entry").is_none());
}

fn published_corpus() -> Vec<u8> {
    filament_specification::published_file(
        "proposals/conformance-corpus-v1/fixtures/complete-v1.json",
    )
    .expect("the pinned package publishes the complete-v1 fixture")
    .to_vec()
}

fn qualify_files(request_value: &Value) -> Vec<(&'static str, &'static str, Vec<u8>)> {
    vec![
        ("input", "inputs/published.json", published_corpus()),
        ("input", "inputs/request.json", request(request_value)),
    ]
}

#[test]
#[trace("FR-350-AC-64")]
fn the_published_corpus_is_admitted_and_a_copy_without_a_class_is_refused() {
    let admit = |remove: Value| {
        Corpus::new(
            "qualify-corpus",
            &qualify_files(&json!({
                "format": "qualify-corpus/1", "mode": "admit",
                "corpus": "inputs/published.json", "remove": remove,
            })),
            json!({"disposition": "value", "value": null}),
        )
    };
    let admitted = actual(&admit(json!([])));
    assert_eq!(admitted, json!({"admitted": true}));
    let refused = actual(&admit(json!(["/vectors/0/class"])));
    assert_eq!(refused["admitted"], false, "{refused}");
    assert_eq!(
        refused["refusals"][0],
        json!({"instance": "/vectors/0", "keyword": "required", "missing": "class"}),
        "{refused}"
    );
    let (outcome, detail) = admit(json!(["/vectors/0/nothing"])).settle();
    assert_eq!(outcome, "tool-failure", "{detail}");
    assert_eq!(detail[0]["actual"]["cause"], "corpus-decode");
}

#[test]
#[trace("FR-350-AC-64", "FR-356-AC-10", "TC-3246")]
fn qualify_corpus_scope_report_preserves_a_hundred_thousand_deep_oracle_on_a_small_stack() {
    const DEPTH: usize = 100_000;
    let mut oracle = json!("deepest");
    for _ in 0..DEPTH {
        oracle = Value::Array(vec![oracle]);
    }
    let mut corpus = json!({
        "vectors": [{
            "id": "deep-vector",
            "applicability": {"consumer_types": ["language"]}
        }]
    });
    corpus["arbitrary_json_oracle"] = oracle;
    let corpus_bytes =
        fsl_foundation::unique_json::Deep::text_of(&corpus).expect("the deep oracle is JSON");
    drop(fsl_foundation::unique_json::Deep::new(corpus));

    let files = vec![
        ("input", "inputs/published.json", corpus_bytes),
        (
            "input",
            "inputs/request.json",
            request(&json!({
                "format": "qualify-corpus/1",
                "mode": "scope-report",
                "corpus": "inputs/published.json",
                "scopes": [{
                    "name": "language",
                    "vectors": [{"id": "deep-vector", "status": "passed"}]
                }]
            })),
        ),
    ];
    let probe = Corpus::new(
        "qualify-corpus",
        &files,
        json!({"disposition": "value", "value": null}),
    );
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let (outcome, detail) = probe.settle_with_matrix(Some(Vec::new()));
            assert_eq!(outcome, "failed", "{detail}");
            assert_eq!(detail[0]["outcome"], "failed", "{detail}");
            assert_eq!(
                detail[0]["expected"],
                json!({"disposition": "value", "value": null}),
                "the failure must be the intentional expected-value mismatch: {detail}"
            );
            assert_eq!(
                detail[0]["actual"],
                json!({
                    "scopes": [{"name": "language", "complete": true, "gaps": []}]
                })
            );
        })
        .expect("thread starts")
        .join()
        .expect("qualify-corpus handles and releases the deep oracle on a 512 KiB stack");
}

#[test]
#[trace("FR-350-AC-65")]
fn a_gap_in_one_scope_leaves_the_other_scope_complete() {
    let scope = |status: &str| {
        Corpus::new(
            "qualify-corpus",
            &qualify_files(&json!({
                "format": "qualify-corpus/1", "mode": "scope-report",
                "corpus": "inputs/published.json",
                "scopes": [
                    {"name": "language", "vectors": [
                        {"id": "V1-SRC-001-positive", "status": status},
                        {"id": "V1-SRC-001-refusal", "status": "passed"}]},
                    {"name": "monitor", "vectors": [
                        {"id": "supplied-monitor-vector", "source": "supplied", "status": "unexecuted"}]},
                ],
            })),
            json!({"disposition": "value", "value": null}),
        )
    };
    let complete = actual(&scope("passed"));
    assert_eq!(complete["scopes"][0]["complete"], true, "{complete}");
    assert_eq!(complete["scopes"][1]["complete"], false);
    assert_eq!(
        complete["scopes"][1]["gaps"],
        json!([{"id": "supplied-monitor-vector", "status": "unexecuted"}])
    );
    let gap = actual(&scope("unsupported"));
    assert_eq!(gap["scopes"][0]["complete"], false, "{gap}");
    assert_eq!(
        gap["scopes"][0]["gaps"],
        json!([{"id": "V1-SRC-001-positive", "status": "unsupported"}])
    );
    let _ = Path::new("");
}

/// Local check of an FSpec checkout whose vectors are not yet pinned: set
/// `FSPEC_CORPUS_DIR` to its `proposals/conformance-corpus-v1/fixtures`.
/// Each of this slice's capabilities must settle `passed`.
#[test]
#[ignore = "QSL-4219: needs the FSpec corpus checkout named by FSPEC_CORPUS_DIR"]
#[trace("FR-350-AC-63", "FR-350-AC-64", "FR-350-AC-65")]
fn the_checkout_vectors_for_gates_and_corpus_qualification_pass() {
    let corpus = std::env::var("FSPEC_CORPUS_DIR")
        .expect("FSPEC_CORPUS_DIR names the FSpec fixtures directory");
    let fspec = xtask::published_fspec::directory("proposals/");
    let mut operands = vec![OsString::from("--corpus"), OsString::from(corpus)];
    for id in ["V1-TOOL-011", "V1-TOOL-012", "V1-EVID-003", "V1-EVID-004"] {
        operands.push(OsString::from("--capability"));
        operands.push(OsString::from(id));
    }
    let execution =
        fsl_qualification::qualify::execute(&fsl_qualification::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.path().to_path_buf(),
            operands,
            matrix: None,
            parity: None,
            parity_count: Some(8),
        })
        .expect("the checkout corpus is valid");
    let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
    let failing: Vec<&Value> = report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|capability| capability["outcome"] != "passed")
        .collect();
    assert!(
        failing.is_empty(),
        "{}",
        serde_json::to_string(&failing).unwrap()
    );
}

/// The vector settles `tool-failure` with cause `corpus-decode`.
fn corpus_decode(operation: &str, files: &[(&str, &str, Vec<u8>)]) {
    let corpus = Corpus::new(
        operation,
        files,
        json!({"disposition": "value", "value": null}),
    );
    let (outcome, detail) = corpus.settle();
    assert_eq!(outcome, "tool-failure", "{detail}");
    assert_eq!(detail[0]["actual"]["cause"], "corpus-decode", "{detail}");
}

#[test]
#[trace("FR-350-AC-63")]
fn a_gate_request_with_a_bad_shape_or_path_is_a_corpus_decode_failure() {
    let pair = function_pair(
        "inputs/prior.native",
        "inputs/prior.native",
        "inputs/snapshot.json",
    );
    // Duplicate request.
    let mut files = versioning_files(PRIOR, PRIOR, &pair);
    let extra = files.last().unwrap().2.clone();
    files.push(("input", "inputs/request-2.json", extra));
    corpus_decode("refinement-gate", &files);
    // No request.
    let files = vec![("source", "inputs/prior.native", PRIOR.as_bytes().to_vec())];
    corpus_decode("refinement-gate", &files);
    // An entry path that is not listed, or leaves the corpus.
    for path in [
        "inputs/unlisted.native",
        "../escape.native",
        "/etc/hostname",
        "repo:Cargo.toml",
    ] {
        let mut bad = pair.clone();
        bad["prior"]["path"] = json!(path);
        corpus_decode("refinement-gate", &versioning_files(PRIOR, PRIOR, &bad));
    }
    // An observation that is not listed.
    let mut bad = pair.clone();
    bad["cases"][0]["observations"]["empty"] = json!("inputs/missing.json");
    corpus_decode("refinement-gate", &versioning_files(PRIOR, PRIOR, &bad));
}

#[test]
#[trace("FR-350-AC-63")]
fn a_layering_mismatch_and_a_corpus_mismatch_settle_failed() {
    let layered = Corpus::new(
        "refinement-gate",
        &layering_files(CHILD_UNIT),
        json!({"disposition": "value", "value": null}),
    );
    let report = actual(&layered);
    let mut wrong = report.clone();
    wrong["results"][0]["result"] = json!("holds");
    let mismatch = Corpus::new(
        "refinement-gate",
        &layering_files(CHILD_UNIT),
        json!({"disposition": "value", "value": wrong}),
    );
    assert_eq!(mismatch.settle().0, "failed");
}

#[test]
#[trace("FR-350-AC-64", "FR-350-AC-65")]
fn a_corpus_qualification_mismatch_settles_failed() {
    let admit = |value: Value| {
        Corpus::new(
            "qualify-corpus",
            &qualify_files(&json!({
                "format": "qualify-corpus/1", "mode": "admit",
                "corpus": "inputs/published.json", "remove": ["/vectors/0/class"],
            })),
            json!({"disposition": "value", "value": value}),
        )
    };
    assert_eq!(
        admit(json!({"admitted": false, "refusals": [{"instance": "/vectors/0", "keyword": "required", "missing": "class"}]}))
            .settle()
            .0,
        "passed"
    );
    assert_eq!(
        admit(json!({"admitted": false, "refusals": [{"instance": "/vectors/1", "keyword": "required", "missing": "class"}]}))
            .settle()
            .0,
        "failed"
    );
}

#[test]
#[trace("FR-350-AC-65")]
fn a_scope_report_with_a_bad_status_scope_or_vector_is_a_corpus_decode_failure() {
    let report = |scopes: Value| {
        qualify_files(&json!({
            "format": "qualify-corpus/1", "mode": "scope-report",
            "corpus": "inputs/published.json", "scopes": scopes,
        }))
    };
    let vector = |id: &str, status: &str| json!({"id": id, "status": status});
    for scopes in [
        json!([{"name": "language", "vectors": [vector("V1-SRC-001-positive", "skipped")]}]),
        json!([]),
        json!([{"name": "language", "vectors": []}]),
        json!([{"name": "language", "vectors": [vector("V1-NO-SUCH-VECTOR", "passed")]}]),
        json!([{"name": "monitor", "vectors": [vector("V1-SRC-001-positive", "passed")]}]),
    ] {
        corpus_decode("qualify-corpus", &report(scopes));
    }
}
