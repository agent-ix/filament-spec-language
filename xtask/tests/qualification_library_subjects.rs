// SPDX-License-Identifier: AGPL-3.0-or-later
//! Library-level corpus subjects (QSL-4219 slice A): `tool/prove`,
//! `tool/generate`, `tool/analyze` and `language/export` execute, every
//! subject of the pinned fixture is claimed or listed out of scope, and a
//! changed expected member settles `failed`.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::path::Path;

use ix_trace_rs::trace;
use serde_json::Value;
use tempfile::TempDir;
use xtask::qualification::{subject_scope, SubjectScope};

fn published_corpus() -> (TempDir, TempDir) {
    let fspec = xtask::published_fspec::directory("proposals/");
    let corpus = tempfile::tempdir().unwrap();
    let source = fspec
        .path()
        .join("proposals/conformance-corpus-v1/fixtures");
    copy_directory(&source, corpus.path());
    (fspec, corpus)
}

fn copy_directory(from: &Path, to: &Path) {
    for entry in fs::read_dir(from).unwrap() {
        let entry = entry.unwrap();
        let target = to.join(entry.file_name());
        if entry.file_type().unwrap().is_dir() {
            fs::create_dir_all(&target).unwrap();
            copy_directory(&entry.path(), &target);
        } else {
            fs::copy(entry.path(), target).unwrap();
        }
    }
}

fn read_corpus(corpus: &Path) -> Value {
    serde_json::from_slice(&fs::read(corpus.join("complete-v1.json")).unwrap()).unwrap()
}

fn write_corpus(corpus: &Path, value: &Value) {
    fs::write(
        corpus.join("complete-v1.json"),
        serde_json_canonicalizer::to_vec(value).unwrap(),
    )
    .unwrap();
}

/// A host with the production analyze route and no negotiation: the fixture's
/// analyze vectors carry no claim items.
struct Host;

struct Refuse;

impl fsl_analyze::analyze::document::Negotiate for Refuse {
    fn negotiate(
        &self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::Disposition,
        Option<fsl_analyze::analyze::Diagnostic>,
    ) {
        (fsl_route::routing::Disposition::InvalidRequest, None)
    }
}

impl xtask::qualify::NativeAnalysis for Host {
    fn classify_expected(
        &self,
        _subject: &xtask::qualification::Subject,
        _expected: &xtask::qualification::Expected,
    ) -> Option<bool> {
        Some(false)
    }

    fn analyze(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        caller: &fsl_command::command::CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        fsl_command::command::analyze_with_providers_and_limits(
            path,
            limits,
            caller,
            &Refuse,
            Vec::new(),
            &fsl_analyze::provider::ProviderOptions::default(),
            cancel,
        )
    }
}

fn qualify(fspec: &Path, corpus: &Path, capabilities: &[&str]) -> Value {
    let mut operands = vec![OsString::from("--corpus"), corpus.as_os_str().to_owned()];
    for capability in capabilities {
        operands.push("--capability".into());
        operands.push((*capability).into());
    }
    let execution = xtask::qualify::execute_with_analysis(
        &xtask::qualify::QualifyInputs {
            fspec: fspec.to_path_buf(),
            operands,
            matrix: None,
            parity: None,
            parity_count: Some(8),
        },
        Some(&Host),
    )
    .expect("the pinned corpus is valid");
    serde_json::from_str(&execution.outcome.stdout).unwrap()
}

fn capability_outcome<'a>(report: &'a Value, id: &str) -> &'a str {
    report["capabilities"]
        .as_array()
        .expect("capability rows")
        .iter()
        .find(|row| row["capability_id"] == id)
        .unwrap_or_else(|| panic!("{id} is reported"))["outcome"]
        .as_str()
        .unwrap()
}

const LIBRARY_CAPABILITIES: [&str; 3] = ["V1-BACK-025", "V1-TOOL-002", "V1-TOOL-010"];

/// Every subject pair the pinned fixture names is executed by an adapter or
/// listed out of scope with a reason; none is skipped unrecorded.
#[test]
#[trace("FR-350-AC-46")]
fn every_pinned_fixture_subject_is_claimed_or_out_of_scope() {
    let (_fspec, corpus) = published_corpus();
    let value = read_corpus(corpus.path());
    let pairs = value["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .map(|vector| {
            (
                vector["subject"]["consumer_type"]
                    .as_str()
                    .unwrap()
                    .to_owned(),
                vector["subject"]["operation"].as_str().unwrap().to_owned(),
            )
        })
        .collect::<BTreeSet<_>>();
    assert!(pairs.len() > 4, "the fixture names several subject pairs");
    let unclaimed = pairs
        .iter()
        .filter(|(consumer, operation)| {
            subject_scope(consumer, operation) == SubjectScope::Unclaimed
        })
        .collect::<Vec<_>>();
    assert!(unclaimed.is_empty(), "unclaimed subjects: {unclaimed:?}");
    for (consumer, operation) in [
        ("tool", "prove"),
        ("tool", "analyze"),
        ("language", "export"),
    ] {
        assert_eq!(subject_scope(consumer, operation), SubjectScope::Handled);
    }
    assert_eq!(subject_scope("tool", "generate"), SubjectScope::OutOfScope);
    assert_eq!(subject_scope("tool", "nonesuch"), SubjectScope::Unclaimed);
}

/// The export vectors pass. The analyze vectors execute the production analyze
/// route; the test host registers no `fsl-hybrid-reference` engine (the
/// driver host adds it), so their one difference from the authored value is
/// that registry row. The `tool/prove` refusal vector (V1-TOOL-002) executes
/// the real prove route and settles `failed`: its authored expectation
/// (`unsupported_operation`/`operation-not-routed`, the unrouted-verb
/// refusal) is stale against the routed `prove` operation, and the runner
/// does not simulate it. V1-BACK-005 is not executed because its vector
/// applicability is `analyzer/backend`, not its subject's consumer type;
/// V1-BACK-014 and V1-BACK-019 are not in the pinned fixture.
#[test]
#[trace("FR-350-AC-43", "FR-350-AC-44", "FR-350-AC-45")]
fn library_subject_vectors_execute() {
    let (fspec, corpus) = published_corpus();
    let report = qualify(fspec.path(), corpus.path(), &LIBRARY_CAPABILITIES);
    assert_eq!(
        capability_outcome(&report, "V1-BACK-025"),
        "passed",
        "{report}"
    );
    assert_eq!(
        capability_outcome(&report, "V1-TOOL-002"),
        "failed",
        "{report}"
    );
    let corpus_value = read_corpus(corpus.path());
    for row in report["capabilities"].as_array().unwrap() {
        for vector in row["vectors"].as_array().into_iter().flatten() {
            let id = vector["id"].as_str().unwrap();
            if !id.ends_with("positive-analyze") {
                continue;
            }
            let mut expected = corpus_value["vectors"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["id"] == id)
                .unwrap()["expected"]["value"]
                .clone();
            expected["registry"]
                .as_array_mut()
                .unwrap()
                .retain(|entry| entry["backend"] != "fsl-hybrid-reference");
            assert_eq!(vector["actual"], expected, "{id}");
        }
    }
    let tool_002 = report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == "V1-TOOL-002")
        .unwrap();
    let prove = tool_002["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["id"] == "V1-TOOL-002-refusal-prove-unrouted")
        .unwrap();
    assert_eq!(prove["outcome"], "failed", "{prove}");
}

/// Changing one expected member settles that vector `failed`, never
/// `unsupported` or `passed`.
#[test]
#[trace("FR-350-AC-47")]
fn a_mutated_expected_member_settles_failed_for_each_new_subject() {
    for (capability, vector, pointer) in [
        (
            "V1-TOOL-010",
            "V1-TOOL-010-positive-analyze",
            "/expected/value/category",
        ),
        (
            "V1-TOOL-002",
            "V1-TOOL-002-refusal-prove-unrouted",
            "/expected/code",
        ),
        ("V1-BACK-025", "V1-BACK-025-refusal", "/expected/code"),
        (
            "V1-BACK-025",
            "V1-BACK-025-positive",
            "/expected/value/kind",
        ),
    ] {
        let (fspec, corpus) = published_corpus();
        let mut value = read_corpus(corpus.path());
        let row = value["vectors"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|row| row["id"] == vector)
            .unwrap();
        *row.pointer_mut(pointer).unwrap() = Value::String("mutated".to_owned());
        write_corpus(corpus.path(), &value);
        let report = qualify(fspec.path(), corpus.path(), &[capability]);
        assert_eq!(
            capability_outcome(&report, capability),
            "failed",
            "{vector}"
        );
    }
}
