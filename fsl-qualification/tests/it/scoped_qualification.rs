// SPDX-License-Identifier: AGPL-3.0-or-later
//! A resolved qualification scope owns every operation before input access.

mod monitor;

use std::cell::RefCell;
use std::ffi::OsString;
use std::path::PathBuf;

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_eval::execution::{
    EntrySelection, ExecutionBackend, Interpreter, InterpreterPrepared, PrepareFailure,
    PrepareLimits,
};
use fsl_qualification::qualify::{self, QualifyInputs};
use fsl_qualification::QualificationCause;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use tempfile::TempDir;

const A: &str = "V1-EXPR-001";
const B: &str = "V1-EXPR-002";
const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Keep using v(): Boolean pure { true }\n";
const BAD_SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Keep using v(): Boolean pure { 1 }\n";

struct Fixture {
    _root: TempDir,
    fspec: PathBuf,
    corpus: PathBuf,
    document: Value,
}

impl Fixture {
    fn new() -> Self {
        let root = tempfile::tempdir().unwrap();
        let fspec = root.path().join("fspec");
        let corpus = root.path().join("corpus");
        std::fs::create_dir_all(&corpus).unwrap();
        for (relative, bytes) in filament_specification::published_files("proposals/") {
            let path = fspec.join(relative);
            std::fs::create_dir_all(path.parent().unwrap()).unwrap();
            std::fs::write(path, bytes).unwrap();
        }
        let completed = json!({"disposition":"value","value":{
            "kind":"completed","value":{"type":"boolean","value":true}
        }});
        let refusal = json!({"disposition":"refusal","code":"ill_typed","cause":"type-mismatch","details":{}});
        let call = json!({"kind":"call","path":"call.json"});
        let vector = |id: &str, capability: &str, class: &str, source: &str, expected: &Value| {
            json!({
                "id":id,"capability_id":capability,"class":class,
                "subject":{"consumer_type":"runtime","operation":"run"},
                "applicability":{"consumer_types":["runtime"]},
                "input":{"files":[{"kind":"source","path":source},call]},
                "expected":expected
            })
        };
        let document = json!({
            "contract_version":"filament.conformance-corpus/v1",
            "vectors":[
                vector("a-positive",A,"positive","good.native",&completed),
                vector("a-refusal",A,"refusal","bad.native",&refusal),
                vector("b-poison",B,"positive","never-open.native",&completed),
                vector("b-refusal",B,"refusal","bad.native",&refusal)
            ],
            "results":[],
            "coverage":{
                "primary":[
                    {"capability_id":A,"applicability":{"consumer_types":["runtime"],"semantic_profiles":["filament.value.complete/v1"]}},
                    {"capability_id":B,"applicability":{"consumer_types":["runtime"],"semantic_profiles":["filament.value.complete/v1"]}}
                ],
                "criteria_rollups":[],"consumer_rollups":[]
            }
        });
        let fixture = Self {
            _root: root,
            fspec,
            corpus,
            document,
        };
        fixture.file("good.native", SOURCE.as_bytes());
        fixture.file("bad.native", BAD_SOURCE.as_bytes());
        fixture.file(
            "call.json",
            br#"{"function":"Keep","arguments":[],"value_limits":{}}"#,
        );
        fixture.write();
        fixture
    }

    fn file(&self, relative: &str, bytes: &[u8]) {
        let path = self.corpus.join(relative);
        std::fs::create_dir_all(path.parent().unwrap()).unwrap();
        std::fs::write(path, bytes).unwrap();
    }

    fn write(&self) {
        std::fs::write(
            self.corpus.join("complete-v1.json"),
            serde_json_canonicalizer::to_vec(&self.document).unwrap(),
        )
        .unwrap();
    }

    fn operands(&self, scope: &[&str]) -> Vec<OsString> {
        let mut operands = vec!["--corpus".into(), self.corpus.clone().into()];
        for capability in scope {
            operands.extend([OsString::from("--capability"), OsString::from(capability)]);
        }
        operands
    }

    fn inputs<'a>(&self, scope: &[&str]) -> QualifyInputs<'a> {
        let mut inputs = QualifyInputs::new(self.fspec.clone(), self.operands(scope));
        inputs.matrix = Some(Vec::new());
        inputs.parity_count = Some(2);
        inputs
    }

    fn replace_b(&mut self, subject: Value, files: Value, expected: Value) {
        self.document["vectors"][2]["subject"] = subject;
        self.document["vectors"][2]["input"] = json!({"files": files});
        self.document["vectors"][2]["expected"] = expected;
        self.write();
    }
}

#[derive(Default)]
struct RecordingBackend(RefCell<Vec<Vec<String>>>);

impl ExecutionBackend for RecordingBackend {
    fn backend_kind(&self) -> ExecutionBackendChoice {
        ExecutionBackendChoice::Jit
    }
    type Prepared<'p> = InterpreterPrepared<'p>;
    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[EntrySelection],
        limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        self.0.borrow_mut().push(
            entries
                .iter()
                .map(|entry| match entry {
                    EntrySelection::Named { name, .. } => name.render_double_colon(),
                    EntrySelection::Expression { .. } => "expression".into(),
                })
                .collect(),
        );
        Interpreter.prepare(package, entries, limits, cancel)
    }
}

fn run(
    fixture: &Fixture,
    scope: &[&str],
    reference_override: bool,
) -> (u8, Value, Vec<Vec<String>>) {
    let backend = RecordingBackend::default();
    let mut inputs = fixture.inputs(scope);
    if reference_override {
        inputs.parity = Some(qualify::ParityTestOverride {
            reference: &Interpreter,
            backends: vec![(ExecutionBackendChoice::Jit, &backend, None)],
        });
    }
    let result =
        qualify::execute_with_backends(&inputs, &[(ExecutionBackendChoice::Jit, &backend, None)])
            .expect("the authored corpus passes schema and scope preflight");
    let report = serde_json::from_str(&result.outcome.stdout).unwrap();
    (result.outcome.code, report, backend.0.into_inner())
}

fn part<'a>(report: &'a Value, name: &str) -> &'a Value {
    report["parts"]
        .as_array()
        .unwrap()
        .iter()
        .find(|part| part["part"] == name)
        .unwrap()
}

#[test]
#[trace("FR-563-AC-21", "FR-353-AC-3", "FR-353-AC-7")]
fn scoped_and_duplicate_selection_do_not_build_unrelated_poison() {
    let fixture = Fixture::new();
    for reference_override in [false, true] {
        for scope in [vec![A], vec![A, A]] {
            let (code, report, prepared) = run(&fixture, &scope, reference_override);
            assert_eq!(code, 0, "{report}");
            assert_eq!(report["scope"], json!([A]));
            assert!(report.get("qualification").is_none());
            assert_eq!(
                report["capabilities"][0]["vector_counts"]["positive"]["executed"],
                1
            );
            assert_eq!(
                report["capabilities"][0]["vector_counts"]["refusal"]["executed"],
                1
            );
            assert_eq!(prepared.len(), 3, "one A function and two generated units");
            assert_eq!(
                prepared
                    .iter()
                    .filter(|entries| entries.iter().any(|name| name == "Keep"))
                    .count(),
                1
            );
        }
        for scope in [vec![A, B], Vec::new()] {
            let (code, report, _) = run(&fixture, &scope, reference_override);
            assert_eq!(code, 1, "{report}");
            let failures = part(&report, "parity")["failures"].as_array().unwrap();
            assert_eq!(failures.len(), 1, "{report}");
            assert!(failures[0].as_str().unwrap().contains("unit=b-poison"));
            assert!(failures[0].as_str().unwrap().contains("UnreadableFile"));
        }
    }
}

#[test]
#[trace("FR-563-AC-21", "FR-563-AC-10")]
fn outside_duplicate_identity_refuses_before_backend_preparation() {
    let mut fixture = Fixture::new();
    fixture.document["vectors"][3]["id"] = json!("b-poison");
    fixture.write();
    let backend = RecordingBackend::default();
    let result = qualify::execute_with_backends(
        &fixture.inputs(&[A]),
        &[(ExecutionBackendChoice::Jit, &backend, None)],
    );
    assert!(
        result.is_err(),
        "an outside duplicate ID is still a corpus defect"
    );
    assert!(backend.0.borrow().is_empty());
    assert!(fsl_qualification::qualification::execute_with_fspec(
        &fixture.fspec,
        &fixture.operands(&[A])
    )
    .is_err());
}

fn assert_host_scope(fixture: &Fixture, expected: QualificationCause) {
    let (code, report, _) = run(fixture, &[A], false);
    assert_eq!(code, 0, "outside host input changes no part: {report}");
    for legacy in [false, true] {
        let backend = RecordingBackend::default();
        let error = if legacy {
            fsl_qualification::qualification::execute_with_fspec(
                &fixture.fspec,
                &fixture.operands(&[A, B]),
            )
        } else {
            qualify::execute_with_backends(
                &fixture.inputs(&[A, B]),
                &[(ExecutionBackendChoice::Jit, &backend, None)],
            )
        }
        .err()
        .expect("selected host input refuses before any part");
        assert!(
            matches!(error, fsl_qualification::Error::QualificationHostRefusal {cause, ..} if cause == expected),
            "{error}"
        );
        assert!(backend.0.borrow().is_empty());
    }
}

#[test]
#[trace("FR-563-AC-21", "FR-567-AC-10")]
fn outside_analysis_input_does_not_require_its_host() {
    let mut fixture = Fixture::new();
    fixture.replace_b(
        json!({"consumer_type":"tool","operation":"analyze"}),
        json!([{"kind":"input","path":"never-open-analysis.json"}]),
        json!({"disposition":"value","value":{"items":[]}}),
    );
    fixture.document["vectors"][2]["applicability"] = json!({"consumer_types":["tool"]});
    fixture.write();
    assert_host_scope(&fixture, QualificationCause::MissingAnalysisHost);
}

#[test]
#[trace("FR-563-AC-21", "FR-1061-AC-6")]
fn outside_i11_descriptor_does_not_require_its_caller() {
    let mut fixture = Fixture::new();
    fixture.file("manifest-selection.txt", b"refund-fixture/1\n");
    fixture.file(
        "descriptor.json",
        include_bytes!(
            "../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/descriptor.json"
        ),
    );
    fixture.replace_b(
        json!({"consumer_type":"runtime","operation":"run"}),
        json!([{"kind":"input","path":"descriptor.json"},{"kind":"bytes","path":"manifest-selection.txt"}]),
        json!({"disposition":"value","value":{}}),
    );
    assert_host_scope(&fixture, QualificationCause::MissingI11Caller);
}

struct ForbiddenCaller;

impl fsl_qualification::qualification::runtime_i11::NativeI11Caller for ForbiddenCaller {
    type PreparedInput = ();
    type InputError = String;
    type Success = ();
    type Refusal = ();
    type Fault = String;
    type Observation = Value;
    type ProjectionError = String;

    fn prepare(&self, _: &[u8], _: &Cancel) -> Result<(), String> {
        panic!("an outside I11 descriptor must not be prepared")
    }
    fn references<'a>(&self, _: &'a ()) -> &'a [String] {
        panic!("an outside I11 descriptor must not be probed")
    }
    fn invoke(
        &self,
        _: &(),
        _: &std::path::Path,
        _: &std::path::Path,
        _: &Cancel,
    ) -> Result<Result<(), ()>, String> {
        panic!("an outside I11 descriptor must not execute")
    }
    fn observation(&self, _: &Result<(), ()>) -> Result<Value, String> {
        panic!("an outside I11 result must not be projected")
    }
}

#[test]
#[trace("FR-563-AC-21", "FR-1061-AC-5")]
fn i11_assembly_and_reference_override_share_the_resolved_selection() {
    let mut fixture = Fixture::new();
    fixture.file("manifest-selection.txt", b"refund-fixture/1\n");
    fixture.file(
        "descriptor.json",
        include_bytes!(
            "../../../fsl-conformance/tests/fixtures/runtime_i11/native_descriptor/descriptor.json"
        ),
    );
    fixture.replace_b(
        json!({"consumer_type":"runtime","operation":"run"}),
        json!([{"kind":"input","path":"descriptor.json"},{"kind":"bytes","path":"manifest-selection.txt"}]),
        json!({"disposition":"value","value":{}}),
    );
    let backend = RecordingBackend::default();
    let mut inputs = fixture.inputs(&[A]);
    inputs.parity = Some(qualify::ParityTestOverride {
        reference: &Interpreter,
        backends: vec![(ExecutionBackendChoice::Jit, &backend, None)],
    });
    let execution = qualify::execute_with_i11(&inputs, None, &ForbiddenCaller).unwrap();
    assert_eq!(execution.outcome.code, 0, "{}", execution.outcome.stdout);
    assert_eq!(backend.0.borrow().len(), 3);
}

#[test]
#[trace("FR-563-AC-21", "FR-563-AC-19")]
fn selected_native_mismatch_is_restored_in_both_qualification_parity_paths() {
    let mut fixture = Fixture::new();
    fixture.file("native.json", br#"{"format":"native-run/1","request":{"program":{"source":{"file":"good.native","authority":"test","identity":"native","document":"Native","formal_revision":1}},"models":[],"call":{"function":"Keep","arguments":[]}}}"#);
    fixture.replace_b(
        json!({"consumer_type":"runtime","operation":"run"}),
        json!([{"kind":"input","path":"native.json"},{"kind":"source","path":"good.native"}]),
        // Parity runs a native request itself only where an incomplete outcome
        // is expected; this run completes, so both the corpus and parity parts
        // differ from the expected document.
        json!({"disposition":"value","value":{"format":"filament-outcome/1","category":"incomplete","operation":"execute","last_stage":"S6a","artifacts":[],"diagnostics":[],"items":[],"result":{"kind":"completed","value":{"boolean":false}}}}),
    );
    fixture.document["vectors"][2]["id"] = json!("b-native");
    fixture.write();
    for reference_override in [false, true] {
        let (code, report, _) = run(&fixture, &[A], reference_override);
        assert_eq!(code, 0, "{report}");
        let (code, report, _) = run(&fixture, &[A, B], reference_override);
        assert_eq!(code, 1, "{report}");
        assert_eq!(part(&report, "corpus")["result"], "failed", "{report}");
        let corpus = part(&report, "corpus")["failures"].as_array().unwrap();
        assert_eq!(corpus.len(), 1, "{report}");
        assert!(corpus[0].as_str().unwrap().contains("b-native"), "{report}");
        let failures = part(&report, "parity")["failures"].as_array().unwrap();
        assert_eq!(failures.len(), 1, "{report}");
        assert!(failures[0]
            .as_str()
            .unwrap()
            .contains("parity/native-outcome: vector=b-native"));
    }
}

#[test]
#[trace("FR-563-AC-21")]
fn inapplicable_and_unowned_host_subjects_are_not_probed() {
    let mut fixture = Fixture::new();
    fixture.replace_b(
        json!({"consumer_type":"tool","operation":"analyze"}),
        json!([{"kind":"input","path":"never-open.json"}]),
        json!({"disposition":"value","value":{"items":[]}}),
    );
    // B remains selected, but the vector's consumer applicability excludes it.
    let backend = RecordingBackend::default();
    let outcome = qualify::execute_with_backends(
        &fixture.inputs(&[A, B]),
        &[(ExecutionBackendChoice::Jit, &backend, None)],
    )
    .unwrap();
    assert_eq!(outcome.outcome.code, 0);
    let report: Value = serde_json::from_str(&outcome.outcome.stdout).unwrap();
    assert_eq!(
        report["capabilities"][1]["vector_counts"]["positive"]["selected"],
        0
    );
    assert_eq!(
        report["capabilities"][1]["vector_counts"]["refusal"]["executed"],
        1
    );
    fixture.document["vectors"][2]["subject"] =
        json!({"consumer_type":"tool","operation":"generate"});
    fixture.document["vectors"][2]["applicability"] = json!({"consumer_types":["tool"]});
    fixture.write();
    let outcome = qualify::execute_with_backends(
        &fixture.inputs(&[A, B]),
        &[(ExecutionBackendChoice::Jit, &backend, None)],
    )
    .unwrap();
    let report: Value = serde_json::from_str(&outcome.outcome.stdout).unwrap();
    assert_eq!(part(&report, "parity")["result"], "passed");
    assert_eq!(
        report["capabilities"][1]["vector_counts"]["positive"]["selected"],
        0
    );
}
