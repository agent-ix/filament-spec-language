// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public native-run coverage of finite synthesis proposal settlement.

mod negotiation;

use std::path::{Path, PathBuf};
use std::time::{Duration, Instant};

use fsl_command::command::{
    self, take_finite_synthesis_work, FiniteSynthesisBackend, FiniteSynthesisFault, RunRequest,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SOURCE: &str = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type Signed = Int[-8, 9];
synthesis Either using v grammar Signed domain Signed satisfies { Either * Either = 49 };
type Digit = Int[0, 9];
synthesis Pick using v grammar Digit domain Digit satisfies { Pick = 7 };
type Level = Int[0, 4095];
synthesis Late using v grammar Level domain Level satisfies { Late * Late = 16769025 };
synthesis Missing using v grammar Level domain Level satisfies { Missing * Missing = 16769026 };
synthesis Early using v grammar Digit domain Digit satisfies { Early = 0 };
"#;

fn request(dir: &Path, declaration: &str, limits: Value) -> PathBuf {
    std::fs::write(dir.join("values.native"), SOURCE).unwrap();
    let path = dir.join("run.json");
    let request = json!({"format": "native-run/1", "request": {
        "models": [],
        "program": {"source": {"file": "values.native", "identity": "test:finite-synthesis",
            "authority": "agent-ix", "document": "finite synthesis", "formal_revision": 1}},
        "synthesis": {"declaration": declaration, "limits": limits}
    }});
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn run(path: &Path, backend: Option<FiniteSynthesisBackend>) -> (u8, Value) {
    let mut negotiation = negotiation::Fr290;
    let mut request = RunRequest::new(path, &mut negotiation);
    request.finite_synthesis = backend;
    let result = command::run(&mut request).unwrap_or_else(|error| panic!("{error:?}"));
    (
        result.exit_code,
        result.value.as_value()["synthesis"].clone(),
    )
}

#[test]
#[trace("FR-1082-AC-1")]
fn commits_the_reference_prefix_and_checks_it_natively() {
    let dir = tempfile::tempdir().unwrap();
    let path = request(dir.path(), "Either", json!({}));
    let reference = run(&path, None);
    take_finite_synthesis_work();
    let reverse = run(
        &path,
        Some(FiniteSynthesisBackend::Test(FiniteSynthesisFault::Reverse)),
    );
    assert_eq!(reverse, reference);
    assert_eq!(reverse.0, 0);
    assert_eq!(reverse.1["candidate"]["value"], "-7");
    assert_eq!(reverse.1["check"], "validated");
    assert_eq!(reverse.1["explored"]["visited"], 2);
    assert_eq!(reverse.1["explored"]["work"], 2);
    assert_eq!(take_finite_synthesis_work().rows, 18);

    let path = request(dir.path(), "Pick", json!({"max_steps": 7}));
    let stopped = run(&path, Some(FiniteSynthesisBackend::CompiledCpu));
    assert_eq!(stopped, run(&path, None));
    assert_eq!(stopped.0, 22);
    assert_eq!(stopped.1["explored"]["visited"], 7);

    let path = request(dir.path(), "Missing", json!({"max_candidates": 4096}));
    let reference = run(&path, None);
    assert_eq!(reference.0, 10);
    assert_eq!(reference.1["status"], "no-candidate");
    assert_eq!(reference.1["explored"]["visited"], 4096);
    assert_eq!(
        run(&path, Some(FiniteSynthesisBackend::CompiledCpu)),
        reference
    );
    take_finite_synthesis_work();
    assert_eq!(
        run(
            &path,
            Some(FiniteSynthesisBackend::Test(
                FiniteSynthesisFault::MissingRow
            ))
        ),
        reference
    );
    let discarded = take_finite_synthesis_work();
    assert!(discarded.preparation > Duration::ZERO);
    assert_eq!(discarded.rows, 0);
}

#[test]
#[trace("FR-1082-AC-2")]
fn rejects_a_false_positive_after_native_confirmation() {
    let dir = tempfile::tempdir().unwrap();
    for (declaration, false_value) in [("Pick", 6), ("Late", 4094)] {
        let path = request(dir.path(), declaration, json!({}));
        let (exit, result) = run(
            &path,
            Some(FiniteSynthesisBackend::Test(
                FiniteSynthesisFault::FalsePositive(false_value),
            )),
        );
        assert_eq!(exit, 30, "{declaration}: {result}");
        assert_eq!(result["candidate"]["value"], false_value.to_string());
        assert_eq!(result["check"], "rejected");
    }
}

#[test]
#[ignore = "RES-107 equal-output local CPU comparison"]
fn paired_finite_synthesis() {
    let dir = tempfile::tempdir().unwrap();
    for (declaration, domain, visited) in [
        ("Early", 10, 1),
        ("Late", 4096, 4096),
        ("Missing", 4096, 4096),
    ] {
        let path = request(dir.path(), declaration, json!({"max_candidates": domain}));
        let mut reference = Vec::new();
        let mut compiled = Vec::new();
        let mut residual = Vec::new();
        let mut prepare = Vec::new();
        let mut dispatch = Vec::new();
        let mut rows = None;
        for trial in 0..13 {
            let time = |backend| {
                take_finite_synthesis_work();
                let start = Instant::now();
                let value = run(&path, backend);
                (start.elapsed(), value, take_finite_synthesis_work())
            };
            let jit = || time(Some(FiniteSynthesisBackend::CompiledCpu));
            let native = || time(None);
            let (single, batch) = if trial % 2 == 0 {
                (native(), jit())
            } else {
                let batch = jit();
                (native(), batch)
            };
            assert_eq!(single.1, batch.1);
            assert_eq!(single.1 .1["explored"]["visited"], visited);
            assert!(
                batch.2.rows >= visited as usize,
                "{declaration} used the compiled path"
            );
            assert_eq!(*rows.get_or_insert(batch.2.rows), batch.2.rows);
            if trial >= 2 {
                reference.push(single.0);
                compiled.push(batch.0);
                residual.push(
                    batch
                        .0
                        .saturating_sub(batch.2.preparation + batch.2.batches),
                );
                prepare.push(batch.2.preparation);
                dispatch.push(batch.2.batches);
            }
        }
        let med = |samples: &[Duration]| {
            let mut ordered = samples.to_vec();
            ordered.sort_unstable();
            ordered[ordered.len() / 2].as_nanos()
        };
        eprintln!(
            "RES107 {declaration} domain={domain} visited={visited} compiled_rows={} reference_ns={} compiled_cpu_ns={} prepare_ns={} dispatch_ns={} zero_compile_and_dispatch_ns={} reference_raw={reference:?} compiled_cpu_raw={compiled:?} paired_residual_raw={residual:?}",
            rows.unwrap(), med(&reference), med(&compiled), med(&prepare), med(&dispatch), med(&residual),
        );
    }
}
