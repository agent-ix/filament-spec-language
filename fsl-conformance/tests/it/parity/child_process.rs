// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real child execution through the public parity and qualification paths.

use std::cell::{Cell, RefCell};
use std::fs;
use std::io;
use std::process::{Command, Stdio};
use std::rc::Rc;

use filament_eval::{FamilyOutcome, UnsupportedEntry};
use filament_exact::{CancelCause, Outcome};
use filament_semantic_value::catalog::InternalFault;
use fsl_eval::context::EvalContext;
use fsl_eval::execution::CallLimits;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::value_wire::ValueWireContext;
use fsl_qualification::qualify::{self, QualifyInputs};
use serde_json::json;

use super::*;

#[path = "../../fixtures/child_parity/frame.rs"]
mod frame;

struct ChildBackend {
    wrong: bool,
    prepares: Cell<usize>,
    exchanges: Rc<RefCell<Vec<u64>>>,
    expected_cancel: Option<Cancel>,
}

impl ChildBackend {
    fn new(wrong: bool) -> Self {
        Self {
            wrong,
            prepares: Cell::new(0),
            exchanges: Rc::default(),
            expected_cancel: None,
        }
    }

    fn entry(&self) -> BackendEntry<'_> {
        (ExecutionBackendChoice::Aot, self, None)
    }
}

struct PreparedChild<'p> {
    package: &'p CheckedPackage,
    wrong: bool,
    exchanges: Rc<RefCell<Vec<u64>>>,
}

impl ExecutionBackend for ChildBackend {
    fn backend_kind(&self) -> ExecutionBackendChoice {
        ExecutionBackendChoice::Aot
    }

    type Prepared<'p> = PreparedChild<'p>;

    fn prepare<'p>(
        &self,
        package: &'p CheckedPackage,
        entries: &[EntrySelection],
        _limits: &PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, PrepareFailure> {
        self.prepares.set(self.prepares.get() + 1);
        if let Some(expected) = &self.expected_cancel {
            assert_eq!(
                cancel, expected,
                "the caller's invocation token reached prepare"
            );
            cancel.cancel(CancelCause::Requested);
            return Err(PrepareFailure::Cancelled(CancelCause::Requested));
        }
        let [entry] = entries else {
            return Err(PrepareFailure::Fault(InternalFault::new(
                "parity-child-fixture",
                "expected one entry",
            )));
        };
        assert_eq!(entry.kind(), fsl_eval::execution::EntryKind::Function);
        assert_eq!(entry.name().unwrap().render_double_colon(), "inc");
        Ok(PreparedChild {
            package,
            wrong: self.wrong,
            exchanges: Rc::clone(&self.exchanges),
        })
    }
}

impl PreparedEntries for PreparedChild<'_> {
    fn unsupported(&self) -> &[(EntrySelection, UnsupportedEntry)] {
        &[]
    }

    fn call(&self, request: PreparedCall<'_, '_>) -> Result<Evaluation, CallFailure> {
        let [value @ Value::Integer(integer)] = request.arguments else {
            return Err(child_fault("expected one integer"));
        };
        let input = integer
            .to_u64()
            .ok_or_else(|| child_fault("expected a small integer"))?;
        let limits = WireLimits::new(request.ctx.bounds(), request.ctx.builder());
        let types = self.package.checked().scope().types();
        let result =
            exchange(self.wrong, value, ValueWireContext::new(types, limits)).map_err(|error| {
                CallFailure::Fault(
                    InternalFault::new("parity-child-fixture", "child exchange failed")
                        .with_named(vec![("error", error.to_string())]),
                )
            })?;
        self.exchanges.borrow_mut().push(input);
        Ok(Evaluation::completed(result))
    }

    fn evaluate(
        &self,
        _clause: &QualifiedName,
        _input: &AdmittedObservations,
        _limits: &CallLimits,
        _ctx: &mut EvalContext<'_>,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(child_fault("fixture does not select a clause"))
    }

    fn evaluate_expression(
        &self,
        _expression: &filament_checked::model::expression::ExpressionRecord,
        _arguments: &[Value],
        _environment: &ObjectEnvironment,
        _limits: &CallLimits,
        _ctx: &mut EvalContext<'_>,
        _cancel: &Cancel,
    ) -> Result<Evaluation, CallFailure> {
        Err(child_fault("fixture does not select an expression"))
    }
}

fn child_fault(invariant: &'static str) -> CallFailure {
    CallFailure::Fault(InternalFault::new("parity-child-fixture", invariant))
}

fn exchange(wrong: bool, input: &Value, context: ValueWireContext<'_>) -> io::Result<Value> {
    let mut child = Command::new(env!("CARGO_BIN_EXE_fsl-parity-test-child"))
        .arg(if wrong { "wrong" } else { "correct" })
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .spawn()?;
    let result = (|| {
        let stdin = child.stdin.take().expect("piped stdin");
        frame::write(stdin, input, context.limits())?;
        let stdout = child.stdout.take().expect("piped stdout");
        frame::read(stdout, context)
    })();
    if result.is_err() {
        let _ = child.kill();
    }
    let status = child.wait()?;
    let value = result?;
    if !status.success() {
        return Err(io::Error::other(format!(
            "fixture child exited with {status}"
        )));
    }
    Ok(value)
}

struct Fixture {
    corpus: tempfile::TempDir,
    fspec: tempfile::TempDir,
}

impl Fixture {
    fn new() -> Self {
        let corpus = inc_corpus_with_count(2);
        let fspec = tempfile::tempdir().unwrap();
        for (path, bytes) in filament_specification::published_files("proposals/") {
            let path = fspec.path().join(path);
            fs::create_dir_all(path.parent().unwrap()).unwrap();
            fs::write(path, bytes).unwrap();
        }
        fs::write(
            corpus.path().join("call-seven.json"),
            br#"{"function":"inc","arguments":[{"kind":"integer","decimal":"7"}],"value_limits":{}}"#,
        )
        .unwrap();
        fs::write(
            corpus.path().join("wrong-type.native"),
            INC_SOURCE.replace("x + 1", "true"),
        )
        .unwrap();
        let path = corpus.path().join("complete-v1.json");
        let mut document: serde_json::Value =
            serde_json::from_slice(&fs::read(&path).unwrap()).unwrap();
        let vectors = document["vectors"].as_array_mut().unwrap();
        vectors[1]["input"]["files"][1]["path"] = json!("call-seven.json");
        for (vector, result) in vectors.iter_mut().zip(["5", "8"]) {
            vector["class"] = json!("positive");
            vector["expected"] = json!({"disposition":"value","value":{
                "kind":"completed","value":{"type":"integer","value":result}
            }});
        }
        vectors.push(json!({
            "id":"inc-type-refusal",
            "class":"refusal",
            "applicability":{"consumer_types":["runtime"]},
            "subject":{"consumer_type":"runtime","operation":"run"},
            "input":{"files":[
                {"kind":"source","path":"wrong-type.native"},
                {"kind":"call","path":"call.json"}
            ]},
            "expected":{"disposition":"refusal","code":"ill_typed","cause":"type-mismatch","details":{}}
        }));
        for vector in vectors {
            vector["capability_id"] = json!("V1-EXPR-001");
        }
        document["contract_version"] = json!("filament.conformance-corpus/v1");
        document["results"] = json!([]);
        document["coverage"] = json!({
            "primary":[{"capability_id":"V1-EXPR-001","applicability":{
                "consumer_types":["runtime"],"semantic_profiles":["filament.value.complete/v1"]
            }}],
            "criteria_rollups":[],
            "consumer_rollups":[]
        });
        fs::write(
            path,
            fsl_foundation::canonical_json::encode_value(&document).unwrap(),
        )
        .unwrap();
        Self { corpus, fspec }
    }

    fn inputs(&self, text: bool) -> QualifyInputs<'_> {
        let mut operands = vec!["--corpus".into(), self.corpus.path().into()];
        if text {
            operands.push("--text".into());
        }
        let mut inputs = QualifyInputs::new(self.fspec.path().into(), operands);
        inputs.parity_count = Some(0);
        inputs
    }
}

fn completed(result: Option<&Result<Evaluation, CallFailure>>) -> Option<u64> {
    match &result?.as_ref().ok()?.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(integer))) => integer.to_u64(),
        _ => None,
    }
}

#[test]
#[trace("TC-1386", "FR-563-AC-24", "FR-563-AC-25")]
fn child_parity_compares_real_children_and_retains_each_instance() {
    let fixture = Fixture::new();
    let correct = ChildBackend::new(false);
    let wrong = ChildBackend::new(true);
    let inputs = corpus_only(fixture.corpus.path());
    let run = |backends: &[BackendEntry<'_>]| {
        run_parity(backends, &inputs, &ParityLimits::default(), &Cancel::new()).unwrap()
    };
    let pass = run(&[correct.entry()]);
    assert_eq!(pass.exit_code(), 0, "{pass:#?}");
    assert_eq!(pass.backends[0].compared, 2);
    assert_eq!(*correct.exchanges.borrow(), [4, 4, 7, 7]);

    let report = run(&[wrong.entry(), correct.entry()]);
    assert_eq!(report.exit_code(), 1, "{report:#?}");
    let [failed, passed] = report.backends.as_slice() else {
        panic!("expected one report per child: {report:#?}");
    };
    assert_eq!(failed.backend, ExecutionBackendChoice::Aot);
    assert_eq!(failed.compared, 2);
    assert_eq!(passed.compared, 2);
    assert_eq!(passed.total_findings, 0);
    assert_eq!(failed.total_findings, 1, "{report:#?}");
    let [finding] = failed.findings.as_slice() else {
        panic!("expected one child difference: {report:#?}");
    };
    assert_eq!(
        finding.kind,
        FindingKind::Difference(ParityMember::CompletedValue)
    );
    assert_eq!(finding.backend, ExecutionBackendChoice::Aot);
    assert_eq!(finding.seed, inputs.seed);
    assert_eq!(finding.unit, "run-inc-0");
    assert_eq!(finding.source, INC_SOURCE.as_bytes());
    assert_eq!(finding.entry, "inc");
    assert!(
        matches!(finding.arguments.as_slice(), [Value::Integer(argument)] if argument.to_u64() == Some(4))
    );
    assert_eq!(completed(finding.reference.as_ref()), Some(5));
    assert_eq!(completed(finding.result.as_ref()), Some(6));
    assert_eq!(*wrong.exchanges.borrow(), [4, 4, 7, 7]);
    assert_eq!(*correct.exchanges.borrow(), [4, 4, 7, 7, 4, 4, 7, 7]);
}

#[test]
#[trace("TC-1386", "FR-563-AC-25", "TC-1396", "FR-567-AC-19")]
fn child_parity_rejects_invalid_descriptors_before_execution() {
    let fixtures = tempfile::tempdir().unwrap();
    let inputs = ParityInputs::new(fixtures.path());
    let child = ChildBackend::new(false);
    let mismatched: BackendEntry<'_> = (ExecutionBackendChoice::Jit, &child, None);
    let wrong_label: BackendEntry<'_> = (ExecutionBackendChoice::Aot, &InterpreterBackedJit, None);
    let run = |entry| {
        run_parity(&[entry], &inputs, &ParityLimits::default(), &Cancel::new()).unwrap_err()
    };
    let bad = run(wrong_label);
    assert_eq!(bad.exit_code(), 2);
    assert!(matches!(
        bad,
        ParityRefusal::BackendKindMismatch {
            declared: ExecutionBackendChoice::Aot,
            actual: ExecutionBackendChoice::Jit
        }
    ));
    assert!(matches!(
        run((ExecutionBackendChoice::Interpreter, &Interpreter, None)),
        ParityRefusal::InterpreterCandidate
    ));
    assert_eq!(run(mismatched).exit_code(), 2);
    assert_eq!(child.prepares.get(), 0);
    let outcome = qualify::execute_with_backends(
        &QualifyInputs::new(fixtures.path().into(), vec![]),
        &[wrong_label],
    )
    .err()
    .expect("the invalid descriptor refuses before checking the absent schema");
    assert_eq!(outcome.exit_code(), 2);
    assert!(outcome.to_string().contains("declared aot, actual jit"));
}

#[test]
#[trace("TC-1396", "FR-567-AC-18")]
fn child_parity_qualification_reports_each_kind_and_fails_on_any_instance() {
    let fixture = Fixture::new();
    let correct = ChildBackend::new(false);
    let wrong = ChildBackend::new(true);
    for (entries, expected) in [
        (vec![correct.entry()], Some("passed")),
        (vec![wrong.entry()], Some("failed")),
        (vec![correct.entry(), wrong.entry()], Some("failed")),
        (vec![wrong.entry(), correct.entry()], Some("failed")),
        (vec![], None),
    ] {
        let failed = expected == Some("failed");
        let run = |text| {
            qualify::execute_with_backends(&fixture.inputs(text), &entries)
                .unwrap()
                .outcome
        };
        let outcome = run(false);
        assert_eq!(outcome.code, u8::from(failed), "{}", outcome.stdout);
        let report: serde_json::Value = serde_json::from_str(&outcome.stdout).unwrap();
        let parts = report["parts"].as_array().unwrap();
        assert_eq!(parts.len(), 3);
        assert_eq!(parts[0]["result"], "passed");
        assert_eq!(parts[1]["result"], "passed");
        assert_eq!(parts[2]["part"], "parity");
        if let Some(expected) = expected {
            assert_eq!(parts[2]["backends"], json!({"parity/aot": expected}));
            assert_eq!(parts[2]["result"], expected);
        } else {
            assert!(parts[2].get("backends").is_none());
            assert_eq!(parts[2]["result"], "no-backend");
        }
        if failed {
            let failures = parts[2]["failures"].as_array().unwrap();
            let [finding] = failures.as_slice() else {
                panic!("expected the wrong child's only finding: {failures:?}");
            };
            assert!(finding
                .as_str()
                .unwrap()
                .contains("parity/aot: Difference(CompletedValue): unit=run-inc-0"));
        }
        let text = run(true);
        assert_eq!(text.code, outcome.code);
        if let Some(expected) = expected {
            assert!(text.stdout.contains(&format!("  parity/aot: {expected}\n")));
        } else {
            assert!(!text.stdout.contains("parity/aot"));
        }
    }
}

#[test]
#[trace("TC-1396", "FR-567-AC-19")]
fn child_parity_qualification_uses_the_callers_cancellation() {
    let fixture = Fixture::new();
    let cancel = Cancel::new();
    let child = ChildBackend {
        expected_cancel: Some(cancel.clone()),
        ..ChildBackend::new(false)
    };
    let mut inputs = fixture.inputs(false);
    inputs.cancel = Some(&cancel);
    let error = qualify::execute_with_backends(&inputs, &[child.entry()])
        .err()
        .expect("caller cancellation produces no verdict");
    assert!(matches!(
        error,
        fsl_qualification::Error::Cancelled(CancelCause::Requested)
    ));
    assert_eq!(child.prepares.get(), 1);
    assert!(child.exchanges.borrow().is_empty());
}
