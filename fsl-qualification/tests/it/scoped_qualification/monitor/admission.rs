// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mixed monitor ownership is refused before any nonfunction exemption.

use super::*;

fn assert_parity_refusal(fixture: &Fixture) {
    for reference in [false, true] {
        let mut inputs = ParityInputs::new(&fixture.corpus);
        inputs.count = 0;
        let backends: &[fsl_qualification::BackendEntry<'_>] =
            &[(ExecutionBackendChoice::Jit, &Interpreter, None)];
        let report = if reference {
            fsl_qualification::run_parity_with_reference(
                &Interpreter,
                backends,
                &inputs,
                &ParityLimits::default(),
                &Cancel::new(),
            )
        } else {
            run_parity(backends, &inputs, &ParityLimits::default(), &Cancel::new())
        }
        .unwrap();
        assert_eq!(report.exit_code(), 1, "reference={reference}: {report:#?}");
        assert_eq!(report.not_selected, 0, "a mixed monitor gains no exemption");
        assert!(
            report
                .unbuildable
                .iter()
                .any(|case| case.id == "b-monitor" && !case.expected_refusal),
            "{report:#?}"
        );
    }
}

struct Caller(Cell<usize>);
impl fsl_qualification::qualification::runtime_i11::NativeI11Caller for Caller {
    type PreparedInput = ();
    type InputError = String;
    type Success = ();
    type Refusal = ();
    type Fault = String;
    type Observation = Value;
    type ProjectionError = String;
    fn prepare(&self, _: &[u8], _: &Cancel) -> Result<(), String> {
        self.0.set(self.0.get() + 1);
        Err("foreign I11 preparation must not be reached".into())
    }
    fn references<'a>(&self, _: &'a ()) -> &'a [String] {
        panic!("no prepared descriptor")
    }
    fn invoke(&self, _: &(), _: &Path, _: &Path, _: &Cancel) -> Result<Result<(), ()>, String> {
        panic!("no invocation")
    }
    fn observation(&self, _: &Result<(), ()>) -> Result<Value, String> {
        panic!("no observation")
    }
}

fn assert_corpus_refusal(fixture: &Fixture, message: &str) {
    for reference in [false, true] {
        let host = Host(Cell::new(0));
        let caller = Caller(Cell::new(0));
        let mut inputs = fixture.inputs(&[A, B]);
        if reference {
            inputs.parity = Some(qualify::ParityTestOverride {
                reference: &Interpreter,
                backends: vec![(ExecutionBackendChoice::Jit, &Interpreter, None)],
            });
        }
        let execution = if reference {
            qualify::execute_with_i11(&inputs, Some(&host), &caller)
        } else {
            qualify::execute_with_backends_and_analysis(
                &inputs,
                &[(ExecutionBackendChoice::Jit, &Interpreter, None)],
                Some(&host),
            )
        }
        .unwrap();
        let report: Value = serde_json::from_str(&execution.outcome.stdout).unwrap();
        assert_eq!(execution.outcome.code, 1, "{report}");
        assert_eq!(part(&report, "corpus")["result"], "failed", "{report}");
        let vector = report["capabilities"]
            .as_array()
            .unwrap()
            .iter()
            .flat_map(|capability| capability["vectors"].as_array().into_iter().flatten())
            .find(|vector| vector["id"] == "b-monitor")
            .expect("the monitor failure stays named");
        assert_eq!(vector["actual"]["cause"], "corpus-decode", "{vector}");
        assert!(
            vector["actual"]["message"]
                .as_str()
                .unwrap()
                .contains(message),
            "{vector}"
        );
        assert_eq!(part(&report, "parity")["result"], "failed", "{report}");
        assert!(
            part(&report, "parity").to_string().contains("b-monitor"),
            "{report}"
        );
        assert_eq!(caller.0.get(), 0, "reject before foreign I11 preparation");
        assert_eq!(host.0.get(), 0, "reject before monitor host dispatch");
    }
}

#[test]
#[trace("FR-563-AC-22")]
fn sole_monitor_input_with_i11_bytes_manifest_is_not_exempted() {
    let mut fixture = fixture();
    let files = fixture.document["vectors"][2]["input"]["files"]
        .as_array_mut()
        .unwrap();
    for file in files.iter_mut().skip(1) {
        if file["kind"] == "input" {
            file["kind"] = json!("bytes");
        }
    }
    files.push(json!({"kind":"bytes","path":"manifest-selection.txt"}));
    fixture.file("manifest-selection.txt", b"refund-fixture/1\n");
    fixture.write();
    assert_parity_refusal(&fixture);
    assert_corpus_refusal(&fixture, "ambiguous");
}

#[test]
#[trace("FR-563-AC-22")]
fn independent_self_referencing_envelope_cannot_hide_as_auxiliary() {
    for records in ["extra.json", "run-011-refusal-monitor.json"] {
        for first in [false, true] {
            let mut fixture = fixture();
            fixture.file(
                "extra.json",
                &serde_json::to_vec(
                    &json!({"format":"native-monitor/2","accounting_policy":"filament.value.accounting/v2","request":{"records":records}}),
                )
                .unwrap(),
            );
            let files = fixture.document["vectors"][2]["input"]["files"]
                .as_array_mut()
                .unwrap();
            let extra = json!({"kind":"input","path":"extra.json"});
            if first {
                files.insert(0, extra);
            } else {
                files.push(extra);
            }
            fixture.write();
            assert_parity_refusal(&fixture);
            assert_corpus_refusal(&fixture, "more than one native request");
        }
    }
}
