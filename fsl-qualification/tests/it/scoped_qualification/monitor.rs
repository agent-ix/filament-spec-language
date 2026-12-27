// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real batch requests retain the corpus oracle and are not function cases.

use std::cell::Cell;
use std::path::Path;

use fsl_analyze::analyze::document::Negotiate;
use fsl_command::command::{RequestOverrides, RunLimits};
use fsl_qualification::qualify::{Expected, NativeAnalysis, Subject};
use fsl_qualification::test_support::InterpreterBackedJit;
use fsl_qualification::{run_parity, ParityInputs, ParityLimits};

use super::*;

mod admission;
mod cancellation;
mod stream;

struct RefuseItems;
impl Negotiate for RefuseItems {
    fn negotiate(
        &mut self,
        _item: &fsl_analyze::analyze::ClaimItem,
        _candidates: &fsl_route::CandidateOutcome,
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
        Ok((fsl_route::routing::RouteDisposition::InvalidRequest, None))
    }
}

/// A hosted analysis that counts its invocations and, when given a cause,
/// cancels the handle it is run under on its first invocation.
struct Host(Cell<usize>, Option<fsl_replay::CancelCause>);
impl NativeAnalysis for Host {
    fn classify_expected(&self, _subject: &Subject, _expected: &Expected) -> Option<bool> {
        Some(false)
    }
    fn analyze(
        &self,
        _path: &Path,
        _limits: RunLimits,
        _caller: &fsl_command::command::CommandLimits,
        _cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        panic!("a batch must use the monitor run route")
    }
    fn run_specialized(
        &self,
        path: &Path,
        limits: RunLimits,
        overrides: &RequestOverrides<'_>,
        cancel: &fsl_replay::Cancel,
    ) -> Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>> {
        self.0.set(self.0.get() + 1);
        if let Some(cause) = self.1 {
            cancel.cancel(cause);
        }
        let mut negotiate = RefuseItems;
        fsl_command::command::run(&mut fsl_command::command::RunRequest {
            limits,
            overrides: *overrides,
            cancel: Some(cancel),
            ..fsl_command::command::RunRequest::new(path, &mut negotiate)
        })
    }
}

fn fixture() -> Fixture {
    let mut fixture = Fixture::new();
    let files: &[(&str, &str, &[u8])] = &[
        (
            "input",
            "run-011-refusal-monitor.json",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011-refusal-monitor.json"),
        ),
        (
            "source",
            "run-011.native",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011.native"),
        ),
        (
            "model",
            "run-011-model.json",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011-model.json"),
        ),
        (
            "input",
            "run-011-s0.json",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011-s0.json"),
        ),
        (
            "input",
            "run-011-s120-reversed.json",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011-s120-reversed.json"),
        ),
        (
            "input",
            "run-011-refusal-records.jsonl",
            include_bytes!("../../fixtures/corpus_subjects/monitor/run-011-refusal-records.jsonl"),
        ),
    ];
    for (_, path, bytes) in files {
        fixture.file(path, bytes);
    }
    let recorded: Value = serde_json::from_slice(include_bytes!(
        "../../fixtures/corpus_subjects/monitor/run-011-expected.json"
    ))
    .unwrap();
    fixture.replace_b(
        json!({"consumer_type":"runtime","operation":"run"}),
        Value::Array(
            files
                .iter()
                .map(|(kind, path, _)| json!({"kind":kind,"path":path}))
                .collect(),
        ),
        json!({"disposition":"value","value":recorded["refusal"]["value"]}),
    );
    fixture.document["vectors"][2]["id"] = json!("b-monitor");
    fixture.write();
    fixture
}

fn parity(fixture: &Fixture) -> fsl_qualification::ParityReport {
    let mut inputs = ParityInputs::new(&fixture.corpus);
    inputs.count = 0;
    run_parity(
        &[(ExecutionBackendChoice::Jit, &InterpreterBackedJit, None)],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap()
}

fn hosted(fixture: &Fixture) -> (u8, Value, usize, Vec<Vec<String>>) {
    let host = Host(Cell::new(0), None);
    let backend = RecordingBackend::default();
    let execution = qualify::execute_with_backends_and_analysis(
        &fixture.inputs(&[A, B]),
        &[(ExecutionBackendChoice::Jit, &backend, None)],
        Some(&host),
    )
    .unwrap();
    (
        execution.outcome.code,
        serde_json::from_str(&execution.outcome.stdout).unwrap(),
        host.0.get(),
        backend.0.into_inner(),
    )
}

#[test]
#[trace("FR-563-AC-21", "FR-350-AC-36")]
fn outside_monitor_batch_does_not_require_its_host() {
    assert_host_scope(&fixture(), QualificationCause::MissingAnalysisHost);
}

#[test]
#[trace("FR-563-AC-22", "FR-350-AC-32", "FR-350-AC-33", "FR-350-AC-83")]
fn scoped_monitor_batch_keeps_the_complete_oracle_without_backend_preparation() {
    let mut fixture = fixture();
    let report = parity(&fixture);
    assert_eq!(report.exit_code(), 0, "{report:#?}");
    assert_eq!(report.not_selected, 1);
    assert_eq!(report.units, 1);
    assert_eq!(report.backends[0].compared, 1);
    assert!(report.unbuildable.iter().all(|case| case.expected_refusal));
    let (code, report, calls, prepared) = hosted(&fixture);
    assert_eq!(code, 0, "{report}");
    assert_eq!(calls, 1, "the host executes the batch once");
    assert_eq!(
        prepared.len(),
        3,
        "only the function and two generated units reach the backend"
    );
    for pointer in ["/events/0/record", "/summary/records"] {
        let original = fixture.document["vectors"][2]["expected"]["value"].clone();
        let target = fixture.document["vectors"][2]["expected"]["value"]
            .pointer_mut(pointer)
            .expect("the independently recorded batch includes the mutated event or summary");
        *target = json!(9999);
        fixture.write();
        let (code, report, calls, _) = hosted(&fixture);
        assert_eq!(
            code, 1,
            "a complete monitor oracle mutation must fail: {pointer} {report}"
        );
        assert_eq!(calls, 1);
        assert_eq!(part(&report, "corpus")["result"], "failed");
        assert_eq!(part(&report, "parity")["result"], "passed");
        fixture.document["vectors"][2]["expected"]["value"] = original;
    }
}

#[test]
#[trace("FR-563-AC-22", "FR-350-AC-34")]
fn malformed_mixed_and_unlisted_monitor_inputs_remain_named_failures() {
    for defect in [
        "shape",
        "duplicate",
        "mixed",
        "mixed-native",
        "mixed-owner",
        "mixed-i11",
        "unlisted",
        "unlisted-state",
        "unlisted-ledger",
        "missing-listed-source",
        "malformed-envelope",
    ] {
        let mut fixture = fixture();
        let request_path = "run-011-refusal-monitor.json";
        let mut request: Value =
            serde_json::from_slice(&std::fs::read(fixture.corpus.join(request_path)).unwrap())
                .unwrap();
        match defect {
            "shape" => {
                request["request"]
                    .as_object_mut()
                    .unwrap()
                    .remove("program");
            }
            "malformed-envelope" => {
                request["extra"] = json!(true);
            }
            "duplicate" => {
                fixture.file(
                    "second-monitor.json",
                    &serde_json::to_vec(&request).unwrap(),
                );
                fixture.document["vectors"][2]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"input","path":"second-monitor.json"}));
            }
            "mixed" => {
                fixture.document["vectors"][2]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"call","path":"call.json"}));
            }
            "mixed-native" => {
                fixture.file(
                    "other-native.json",
                    br#"{"format":"native-run/1","request":{}}"#,
                );
                fixture.document["vectors"][2]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"input","path":"other-native.json"}));
            }
            "mixed-owner" => {
                fixture.file(
                    "other-owner.json",
                    &serde_json::to_vec(
                        &json!({"fixture":fsl_qualification::runtime_owner_input::PLAN_AUTHORITY}),
                    )
                    .unwrap(),
                );
                fixture.document["vectors"][2]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"input","path":"other-owner.json"}));
            }
            "mixed-i11" => {
                fixture.file("manifest-selection.txt", b"refund-fixture/1\n");
                fixture.document["vectors"][2]["input"]["files"]
                    .as_array_mut()
                    .unwrap()
                    .push(json!({"kind":"bytes","path":"manifest-selection.txt"}));
            }
            "missing-listed-source" => {
                std::fs::remove_file(fixture.corpus.join("run-011.native")).unwrap();
            }
            "unlisted" => {
                request["request"]["records"] = json!("unlisted.jsonl");
            }
            "unlisted-state" => {
                request["request"]["state"] = json!("unlisted-state.json");
            }
            "unlisted-ledger" => {
                request["request"]["ledger"] = json!("unlisted-ledger.json");
            }
            _ => unreachable!(),
        }
        fixture.file(request_path, &serde_json::to_vec(&request).unwrap());
        fixture.write();
        let report = parity(&fixture);
        assert_eq!(report.exit_code(), 1, "{defect}: {report:#?}");
        assert!(
            report
                .unbuildable
                .iter()
                .any(|case| case.id == "b-monitor" && !case.expected_refusal),
            "{defect}: {report:#?}"
        );
        if defect == "missing-listed-source" {
            assert!(report.unbuildable.iter().any(|case| case.id == "b-monitor" && matches!(&case.cause, fsl_qualification::UnbuildableCause::UnreadableFile(path) if path == "run-011.native")));
        }
        assert_eq!(
            report.not_selected, 0,
            "a malformed batch gains no exemption: {defect}"
        );
        let (code, report, _, _) = hosted(&fixture);
        assert_eq!(code, 1, "{defect}: {report}");
        assert_eq!(part(&report, "corpus")["result"], "failed");
    }
}

#[test]
#[trace("FR-563-AC-22")]
fn monitor_auxiliaries_before_the_envelope_do_not_become_requests() {
    let mut fixture = fixture();
    fixture.document["vectors"][2]["input"]["files"]
        .as_array_mut()
        .unwrap()
        .rotate_right(1);
    fixture.write();
    let report = parity(&fixture);
    assert_eq!(report.exit_code(), 0, "{report:#?}");
    assert_eq!(report.not_selected, 1);
    assert_eq!(report.units, 1);
    let (code, report, calls, _) = hosted(&fixture);
    assert_eq!(code, 0, "{report}");
    assert_eq!(calls, 1);
}

#[test]
#[trace("FR-563-AC-22", "FR-563-AC-11")]
fn monitor_dependency_path_refusal_retains_the_unsafe_path_cause() {
    let mut fixture = fixture();
    fixture.document["vectors"][2]["input"]["files"][1]["path"] = json!("../outside.native");
    fixture.write();
    let report = parity(&fixture);
    assert_eq!(report.exit_code(), 1);
    assert_eq!(report.not_selected, 0);
    assert!(report.unbuildable.iter().any(|case| case.id == "b-monitor" && matches!(&case.cause, fsl_qualification::UnbuildableCause::UnsafePath(path) if path == "../outside.native")));
    assert!(
        qualify::execute_with_backends(
            &fixture.inputs(&[A, B]),
            &[(ExecutionBackendChoice::Jit, &InterpreterBackedJit, None)]
        )
        .is_err(),
        "whole-corpus safe-path validation still applies before a host or report"
    );
}

#[test]
#[trace("FR-563-AC-22")]
fn standalone_monitor_selection_accepts_a_relative_corpus_directory() {
    let fixture = fixture();
    let current = std::env::current_dir().unwrap();
    let filesystem_root = current.ancestors().last().unwrap();
    let mut relative = std::path::PathBuf::new();
    for _ in current.strip_prefix(filesystem_root).unwrap().components() {
        relative.push("..");
    }
    relative.push(fixture.corpus.strip_prefix(filesystem_root).unwrap());
    assert!(relative.is_relative());
    let mut inputs = ParityInputs::new(relative);
    inputs.count = 0;
    let report = run_parity(
        &[(ExecutionBackendChoice::Jit, &InterpreterBackedJit, None)],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.exit_code(), 0, "{report:#?}");
    assert_eq!(report.not_selected, 1);
    assert_eq!(report.units, 1);
}
