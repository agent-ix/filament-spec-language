// SPDX-License-Identifier: AGPL-3.0-or-later
//! Library-level corpus subjects (QSL-4219 slice A): `tool/prove`,
//! `tool/generate`, `tool/analyze` and `language/export` execute, every
//! subject of the pinned fixture is claimed or listed out of scope, and a
//! changed expected member settles `failed`.

use std::collections::BTreeSet;
use std::ffi::OsString;
use std::fs;
use std::path::Path;

use fsl_qualification::qualification::{subject_scope, SubjectScope};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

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

/// The public FSL analysis route. Protocol vectors inject a test-only
/// negotiation of their exact singleton candidate; this does not qualify the
/// Driver's separate CG negotiation. Other subjects retain refusal.
#[derive(Default)]
struct Host {
    analysis_calls: std::cell::Cell<usize>,
    reference_hybrid: bool,
}

struct Refuse;

impl fsl_analyze::analyze::document::Negotiate for Refuse {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        use filament_checked::model::capability::Capability;
        if let fsl_route::CandidateOutcome::Candidates(set) = candidates {
            if set.candidates().is_empty() {
                return Ok((
                    fsl_route::routing::RouteDisposition::Unsupported,
                    Some(fsl_analyze::analyze::DispositionDiagnostic {
                        code: fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: fsl_analyze::analyze::Payload::Kind(item.kind),
                    }),
                ));
            }
        }
        if matches!(
            item.kind,
            Capability::LocalProjection | Capability::Realizability
        ) {
            let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
                panic!("protocol vector selects a known native analysis backend");
            };
            let [candidate] = set.candidates() else {
                panic!("protocol vector selects exactly one native analysis candidate");
            };
            assert_eq!(
                candidate.id().as_str(),
                fsl_analyze::protocol_analysis::manifest::BACKEND_ID,
                "the singleton is the public native protocol-analysis engine"
            );
            return Ok((
                fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                None,
            ));
        }
        Ok((fsl_route::routing::RouteDisposition::InvalidRequest, None))
    }
}

impl fsl_qualification::qualify::NativeAnalysis for Host {
    fn classify_expected(
        &self,
        _subject: &fsl_qualification::qualification::Subject,
        _expected: &fsl_qualification::qualification::Expected,
    ) -> Option<bool> {
        // Driver owns policy preflight; this host only exercises public commands.
        None
    }

    fn analyze(
        &self,
        path: &Path,
        limits: fsl_command::command::RunLimits,
        caller: &fsl_command::command::CommandLimits,
        cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        self.analysis_calls.set(self.analysis_calls.get() + 1);
        let engines = if self.reference_hybrid {
            vec![fsl_analyze::analyze::Engine::hybrid_reference()
                .expect("Driver default hybrid registration")]
        } else {
            Vec::new()
        };
        fsl_command::command::analyze_with_providers_and_limits(
            path,
            limits,
            caller,
            &mut Refuse,
            engines,
            &fsl_analyze::provider::ProviderOptions::default(),
            cancel,
        )
    }

    fn run_specialized(
        &self,
        _path: &Path,
        _limits: fsl_command::command::RunLimits,
        _overrides: &fsl_command::command::RequestOverrides<'_>,
        _cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        unreachable!("no library subject selects a specialized run")
    }
}

fn qualify(fspec: &Path, corpus: &Path, capabilities: &[&str]) -> Value {
    qualify_with_host(fspec, corpus, capabilities, &Host::default())
}

#[test]
#[ignore = "QSL-4360: needs the FSpec fixtures directory named by FSPEC_CORPUS_DIR"]
#[trace(
    "FR-964-AC-5",
    "FR-964-AC-6",
    "FR-1064-AC-10",
    "FSpec-FR-322-AC-667",
    "FSpec-FR-520-AC-21",
    "FSpec-FR-336-AC-1"
)]
fn the_checkout_induction_and_empty_registry_vectors_use_public_requests() {
    let corpus = std::env::var_os("FSPEC_CORPUS_DIR").expect("explicit FSpec fixtures checkout");
    let fspec = xtask::published_fspec::directory("proposals/");
    let host = Host {
        reference_hybrid: true,
        ..Host::default()
    };
    let report = qualify_with_host(
        fspec.path(),
        Path::new(&corpus),
        &["V1-EXPR-028", "V1-TEMP-026"],
        &host,
    );
    assert_eq!(
        host.analysis_calls.get(),
        2,
        "both authored vectors execute"
    );
    for capability in ["V1-EXPR-028", "V1-TEMP-026"] {
        assert_eq!(
            capability_outcome(&report, capability),
            "passed",
            "{}",
            serde_json::to_string_pretty(&report).unwrap()
        );
    }
}

fn qualify_with_host(fspec: &Path, corpus: &Path, capabilities: &[&str], host: &Host) -> Value {
    let mut operands = vec![OsString::from("--corpus"), corpus.as_os_str().to_owned()];
    for capability in capabilities {
        operands.push("--capability".into());
        operands.push((*capability).into());
    }
    let execution = fsl_qualification::qualify::execute_with_analysis(
        &fsl_qualification::qualify::QualifyInputs {
            cancel: None,
            fspec: fspec.to_path_buf(),
            operands,
            matrix: None,
            parity: None,
            parity_count: Some(8),
        },
        Some(host),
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
        ("tool", "export-bindings"),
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
/// the real prove route and settles `tool-failure`: the wrong-wire vector
/// carries a native analyze request, which the prove adapter rejects as a
/// corpus-decode mode mismatch. The capability still settles `failed` because
/// its positive analyze vector mismatches. V1-BACK-005 was removed
/// from the pinned fixture; V1-BACK-014 and V1-BACK-019 are also absent.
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
    let mut analyze_vectors = 0;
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
            assert_eq!(vector["outcome"], "failed", "{id}");
            analyze_vectors += 1;
        }
    }
    assert_eq!(
        analyze_vectors, 2,
        "TOOL-002 and TOOL-010 analyze vectors ran"
    );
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
        .find(|vector| vector["id"] == "V1-TOOL-002-refusal-prove-wrong-wire")
        .unwrap();
    assert_eq!(prove["outcome"], "tool-failure", "{prove}");
    assert_eq!(prove["actual"]["cause"], "corpus-decode", "{prove}");
}

/// Keeps the vector `id` first, plus one vector of the opposite class for the
/// same capability: a primary capability needs both a positive and a refusal
/// vector, so a lone vector would settle `incomplete`.
fn only_vector(value: &mut Value, id: &str) {
    let rows = value["vectors"].as_array().unwrap().clone();
    let target = rows
        .iter()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("{id} is not in the corpus"))
        .clone();
    let opposite = if target["class"] == "refusal" {
        "positive"
    } else {
        "refusal"
    };
    let mut partner = rows
        .iter()
        .find(|row| row["capability_id"] == target["capability_id"] && row["class"] == opposite)
        .unwrap_or_else(|| panic!("{id}: no {opposite} vector for its capability"))
        .clone();
    // The published analyze vectors name the hybrid reference backend, which
    // this runner does not register; drop it as the checkout test does.
    if let Some(registry) = partner
        .pointer_mut("/expected/value/registry")
        .and_then(Value::as_array_mut)
    {
        registry.retain(|entry| entry["backend"] != "fsl-hybrid-reference");
    }
    value["vectors"] = json!([target, partner]);
    // Recorded results name vectors of the full corpus.
    value["results"] = json!([]);
}

fn vector_report<'a>(report: &'a Value, capability: &str, id: &str) -> &'a Value {
    report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == capability)
        .unwrap()["vectors"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|row| row["id"] == id)
        .unwrap_or_else(|| panic!("{id} is reported in {report}"))
}

fn vector_outcome(report: &Value, capability: &str, id: &str) -> String {
    // A passed vector is counted, not detailed; read the capability's counts.
    let row = report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == capability)
        .unwrap();
    let detailed = row["vectors"]
        .as_array()
        .into_iter()
        .flatten()
        .find(|row| row["id"] == id);
    match detailed {
        Some(vector) => vector["outcome"].as_str().unwrap().to_owned(),
        None => {
            let counts = row["vector_counts"].as_object().unwrap();
            let total = |member: &str| {
                counts
                    .values()
                    .map(|class| class[member].as_u64().unwrap_or(0))
                    .sum::<u64>()
            };
            let passed = counts
                .values()
                .map(|class| class["outcomes"]["passed"].as_u64().unwrap())
                .sum::<u64>();
            // Passed vectors are not listed; every executed vector (the one
            // under test and its opposite-class partner) passed.
            assert!(
                passed >= 1 && passed == total("executed"),
                "{id} passed: {row}"
            );
            "passed".to_owned()
        }
    }
}

/// For each new subject: the vector first settles `passed` against an
/// authored expectation equal to the real route's output, then changing one
/// member of that expectation settles the vector and its capability `failed`,
/// not `unsupported` or `passed`. TOOL-002's published wrong-wire vector is a
/// corpus-decode failure, so this test adds a separate native-prove request
/// that reaches the production prove route's request validation.
#[test]
#[trace("FR-350-AC-47")]
fn a_passing_vector_with_one_mutated_member_settles_failed_for_each_passing_subject_pair() {
    for (capability, id, pointer) in [
        (
            "V1-TOOL-010",
            "V1-TOOL-010-positive-analyze",
            "/expected/value/category",
        ),
        (
            "V1-TOOL-002",
            "V1-TOOL-002-refusal-prove-invalid-subject",
            "/expected/value/code",
        ),
        (
            "V1-BACK-025",
            "V1-BACK-025-positive",
            "/expected/value/kind",
        ),
        ("V1-BACK-025", "V1-BACK-025-refusal", "/expected/code"),
    ] {
        let (fspec, corpus) = published_corpus();
        let mut value = read_corpus(corpus.path());
        if capability == "V1-TOOL-002" {
            let mut prove = value["vectors"]
                .as_array()
                .unwrap()
                .iter()
                .find(|vector| vector["id"] == "V1-TOOL-002-refusal-prove-wrong-wire")
                .unwrap()
                .clone();
            prove["id"] = id.into();
            prove["expected"] = json!({
                "disposition": "refusal",
                "code": "invalid_request",
                "cause": "invalid_request"
            });
            prove["input"]["files"] = json!([
                {"kind":"source", "path":"inputs/native.native"},
                {"kind":"input", "path":"inputs/tool-prove-request.json"}
            ]);
            let request = json!({
                "format":"native-prove/1",
                "request":{
                    "models":[],
                    "documents":[],
                    "program":{"source":{
                        "authority":"agent-ix",
                        "identity":"qualification/prove-mutation",
                        "document":"ProveMutation",
                        "formal_revision":1,
                        "file":"native.native"
                    }},
                    "package":{"directory":"inputs/package"},
                    "items":[{"claim":"WithinCapacity"}]
                }
            });
            fs::write(
                corpus.path().join("inputs/tool-prove-request.json"),
                serde_json::to_vec(&request).unwrap(),
            )
            .unwrap();
            value["vectors"].as_array_mut().unwrap().push(prove);
        } else if capability == "V1-TOOL-010" {
            let mut refusal = value["vectors"]
                .as_array()
                .unwrap()
                .iter()
                .find(|vector| vector["id"] == "V1-TOOL-002-refusal-prove-wrong-wire")
                .unwrap()
                .clone();
            refusal["id"] = "V1-TOOL-010-refusal-generate-unexecuted".into();
            refusal["capability_id"] = "V1-TOOL-010".into();
            refusal["subject"]["operation"] = "generate".into();
            value["vectors"].as_array_mut().unwrap().push(refusal);
        }
        only_vector(&mut value, id);
        write_corpus(corpus.path(), &value);
        // Authored baseline: the expectation equals what the route returns.
        let first = qualify(fspec.path(), corpus.path(), &[capability]);
        if vector_outcome(&first, capability, id) != "passed" {
            let actual = vector_report(&first, capability, id)["actual"].clone();
            let row = &mut value["vectors"][0];
            // The prove route's refusal has a null cause, which a refusal
            // expectation cannot state; its actual is authored as a value.
            row["expected"] = json!({"disposition": "value", "value": actual});
            write_corpus(corpus.path(), &value);
        }
        let baseline = qualify(fspec.path(), corpus.path(), &[capability]);
        assert_eq!(
            vector_outcome(&baseline, capability, id),
            "passed",
            "{id}: {baseline}"
        );
        assert_eq!(
            capability_outcome(&baseline, capability),
            "passed",
            "{id}: {baseline}"
        );
        // A catalog code that differs from the real one keeps the corpus valid.
        let shown = value["vectors"][0].to_string();
        let effective_pointer = if value["vectors"][0].pointer(pointer).is_some() {
            pointer
        } else {
            "/expected/value/code"
        };
        *value["vectors"][0]
            .pointer_mut(effective_pointer)
            .unwrap_or_else(|| panic!("{id} has no {pointer}: {shown}")) =
            json!(if pointer == "/expected/code" {
                "ill_typed"
            } else {
                "mutated"
            });
        write_corpus(corpus.path(), &value);
        let mutated = qualify(fspec.path(), corpus.path(), &[capability]);
        assert_eq!(vector_outcome(&mutated, capability, id), "failed", "{id}");
        assert_eq!(capability_outcome(&mutated, capability), "failed", "{id}");
    }
}

/// An export request without an `export` member, and a prove vector that
/// lists neither a request nor a source, are corpus-decode failures.
#[test]
#[trace("FR-350-AC-44", "FR-350-AC-45")]
fn missing_export_member_and_missing_prove_request_are_corpus_decode_failures() {
    let (fspec, corpus) = published_corpus();
    let path = corpus.path().join("inputs/back-025-refusal.json");
    let mut request: Value = serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
    request["request"].as_object_mut().unwrap().remove("export");
    fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let mut value = read_corpus(corpus.path());
    only_vector(&mut value, "V1-BACK-025-refusal");
    write_corpus(corpus.path(), &value);
    let report = qualify(fspec.path(), corpus.path(), &["V1-BACK-025"]);
    let vector = vector_report(&report, "V1-BACK-025", "V1-BACK-025-refusal");
    assert_eq!(vector["outcome"], "tool-failure", "{vector}");
    assert_eq!(vector["actual"]["cause"], "corpus-decode", "{vector}");

    let (fspec, corpus) = published_corpus();
    let mut value = read_corpus(corpus.path());
    only_vector(&mut value, "V1-TOOL-002-refusal-prove-wrong-wire");
    value["vectors"][0]["input"]["files"] =
        json!([{"kind": "model", "path": "inputs/plan-counter.semantic-ir.json"}]);
    write_corpus(corpus.path(), &value);
    let report = qualify(fspec.path(), corpus.path(), &["V1-TOOL-002"]);
    let vector = vector_report(
        &report,
        "V1-TOOL-002",
        "V1-TOOL-002-refusal-prove-wrong-wire",
    );
    assert_eq!(vector["outcome"], "tool-failure", "{vector}");
    assert_eq!(vector["actual"]["cause"], "corpus-decode", "{vector}");
}

#[test]
#[trace("FR-350-AC-43", "FR-350-AC-66", "FR-350-AC-67", "FR-350-AC-68")]
fn protocol_and_cst_vectors_execute_against_independent_oracles() {
    let (fspec, corpus) = published_corpus();
    let report = qualify(
        fspec.path(),
        corpus.path(),
        &["V1-PROT-027", "V1-PROT-028", "V1-TOOL-003"],
    );
    for capability in ["V1-PROT-027", "V1-PROT-028", "V1-TOOL-003"] {
        assert_eq!(
            capability_outcome(&report, capability),
            "passed",
            "{capability}: {report}"
        );
    }
    for (capability, classes) in [
        ("V1-PROT-027", &["positive", "refusal", "incomplete"][..]),
        ("V1-PROT-028", &["positive", "refusal", "incomplete"][..]),
        ("V1-TOOL-003", &["positive", "refusal"][..]),
    ] {
        for class in classes {
            let id = format!("{capability}-{class}");
            let row = report["capabilities"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["capability_id"] == capability)
                .expect("capability row");
            assert_eq!(row["vector_counts"][class]["executed"], 1, "{id}: {row}");
            assert_eq!(
                row["vector_counts"][class]["outcomes"]["passed"], 1,
                "{id}: {row}"
            );
            assert_eq!(
                vector_outcome(&report, capability, &id),
                "passed",
                "{id}: {report}"
            );
        }
    }
}

#[test]
#[trace("FR-350-AC-43", "FSpec-FR-322-AC-667")]
fn induction_expression_vectors_execute_through_the_pinned_compile_route() {
    let (fspec, corpus) = published_corpus();
    let report = qualify(fspec.path(), corpus.path(), &["V1-EXPR-028"]);
    assert_eq!(
        capability_outcome(&report, "V1-EXPR-028"),
        "passed",
        "{report}"
    );
    for id in ["V1-EXPR-028-positive", "V1-EXPR-028-refusal"] {
        assert_eq!(
            vector_outcome(&report, "V1-EXPR-028", id),
            "passed",
            "{id}: {report}"
        );
    }
}

#[test]
#[trace(
    "FR-350-AC-43",
    "FR-350-AC-73",
    "FSpec-FR-336-AC-1",
    "FSpec-FR-336-AC-4"
)]
fn linked_assembly_tool_vectors_execute_through_the_public_adapter() {
    let (fspec, corpus) = published_corpus();
    let mut value = read_corpus(corpus.path());
    value["vectors"] = Value::Array(
        value["vectors"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|vector| {
                vector["id"] == "V1-PROT-003-linked-assembly-positive"
                    || vector["id"] == "V1-PROT-003-linked-assembly-refusal"
            })
            .cloned()
            .collect(),
    );
    value["results"] = Value::Array(
        value["results"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|result| {
                result["vector_id"] == "V1-PROT-003-linked-assembly-positive"
                    || result["vector_id"] == "V1-PROT-003-linked-assembly-refusal"
            })
            .cloned()
            .collect(),
    );
    write_corpus(corpus.path(), &value);
    let report = qualify(fspec.path(), corpus.path(), &["V1-PROT-003"]);
    assert_eq!(
        capability_outcome(&report, "V1-PROT-003"),
        "passed",
        "{report}"
    );
    for id in [
        "V1-PROT-003-linked-assembly-positive",
        "V1-PROT-003-linked-assembly-refusal",
    ] {
        assert_eq!(
            vector_outcome(&report, "V1-PROT-003", id),
            "passed",
            "{id}: {report}"
        );
    }
    let row = report["capabilities"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["capability_id"] == "V1-PROT-003")
        .unwrap();
    for class in ["positive", "refusal"] {
        assert_eq!(row["vector_counts"][class]["executed"], 1, "{class}");
        assert_eq!(
            row["vector_counts"][class]["outcomes"]["passed"], 1,
            "{class}"
        );
    }
}

#[test]
#[trace("FR-350-AC-66", "FR-350-AC-67", "FR-350-AC-68")]
fn protocol_and_recovery_oracle_mutations_fail_comparison() {
    for (capability, pointer, replacement) in [
        ("V1-PROT-027", "/expected/value/trace_position", json!("0")),
        (
            "V1-PROT-028",
            "/expected/value/counterexample_kind",
            json!("projection"),
        ),
        ("V1-TOOL-003", "/expected/value/recovered", json!(false)),
        (
            "V1-TOOL-003",
            "/expected/value/recovery_loci_valid",
            json!(false),
        ),
    ] {
        let (fspec, corpus) = published_corpus();
        let mut value = read_corpus(corpus.path());
        let id = format!("{capability}-refusal");
        only_vector(&mut value, &id);
        *value["vectors"][0]
            .pointer_mut(pointer)
            .expect("authored mutation member") = replacement;
        write_corpus(corpus.path(), &value);
        let report = qualify(fspec.path(), corpus.path(), &[capability]);
        assert_eq!(
            vector_outcome(&report, capability, &id),
            "failed",
            "{id}: {report}"
        );
        assert_eq!(
            capability_outcome(&report, capability),
            "failed",
            "{id}: {report}"
        );
    }
}

#[test]
#[trace("FR-350-AC-66", "FR-350-AC-67")]
fn invalid_protocol_request_subset_and_missing_closure_fail_before_host() {
    for defect in [
        "missing-request",
        "two-items",
        "wrong-kind",
        "unlisted-model",
        "duplicate-request",
    ] {
        let (fspec, corpus) = published_corpus();
        let mut value = read_corpus(corpus.path());
        let id = "V1-PROT-027-positive";
        only_vector(&mut value, id);
        let files = value["vectors"][0]["input"]["files"]
            .as_array_mut()
            .unwrap();
        let request_file = files
            .iter()
            .find(|file| file["path"].as_str().unwrap().ends_with("-analyze.json"))
            .expect("authored request")
            .clone();
        let request_path = corpus.path().join(request_file["path"].as_str().unwrap());
        let mut request: Value = serde_json::from_slice(&fs::read(&request_path).unwrap()).unwrap();
        match defect {
            "missing-request" => files.retain(|file| file != &request_file),
            "two-items" => {
                let second = request["request"]["items"][0].clone();
                request["request"]["items"]
                    .as_array_mut()
                    .unwrap()
                    .push(second);
            }
            "wrong-kind" => request["request"]["items"][0]["kind"] = json!("deadlock-freedom"),
            "unlisted-model" => files.retain(|file| file["kind"] != "model"),
            "duplicate-request" => {
                let mut duplicate = request_file.clone();
                duplicate["path"] = json!("inputs/duplicate-protocol-analyze.json");
                fs::write(
                    corpus.path().join("inputs/duplicate-protocol-analyze.json"),
                    serde_json::to_vec(&request).unwrap(),
                )
                .unwrap();
                files.push(duplicate);
            }
            _ => unreachable!(),
        }
        fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        write_corpus(corpus.path(), &value);
        let host = Host::default();
        let report = qualify_with_host(fspec.path(), corpus.path(), &["V1-PROT-027"], &host);
        let vector = vector_report(&report, "V1-PROT-027", id);
        assert_eq!(vector["outcome"], "tool-failure", "{defect}: {vector}");
        assert_eq!(
            vector["actual"]["cause"], "corpus-decode",
            "{defect}: {vector}"
        );
        assert_eq!(
            host.analysis_calls.get(),
            1,
            "{defect}: only the valid opposite-class partner invokes the host"
        );
    }
}

#[test]
#[trace("FR-350-AC-66", "FR-350-AC-67", "FR-567-AC-10")]
fn protocol_analysis_subject_requires_host_before_input_io() {
    let (fspec, corpus) = published_corpus();
    let value = read_corpus(corpus.path());
    let vector = value["vectors"]
        .as_array()
        .unwrap()
        .iter()
        .find(|vector| vector["id"] == "V1-PROT-027-positive")
        .expect("published vector");
    let source = vector["input"]["files"]
        .as_array()
        .unwrap()
        .iter()
        .find(|file| file["kind"] == "source")
        .expect("source input");
    fs::remove_file(corpus.path().join(source["path"].as_str().unwrap())).unwrap();
    let result = fsl_qualification::qualification::execute_with_fspec(
        fspec.path(),
        &[
            OsString::from("--corpus"),
            corpus.path().as_os_str().to_owned(),
            OsString::from("--capability"),
            OsString::from("V1-PROT-027"),
        ],
    );
    assert!(
        matches!(
            result,
            Err(fsl_qualification::error::Error::QualificationHostRefusal {
                cause: fsl_qualification::error::QualificationCause::MissingAnalysisHost,
                locus: fsl_qualification::error::QualificationLocus::AnalysisHost,
            })
        ),
        "missing host must refuse before the removed source is read"
    );
}
