// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-563, FR-295: the JIT against the interpreter over generated units.

use filament_eval::ExecutionBackendChoice;
use filament_exact::Cancel;
use fsl_jit::Jit;
use fsl_qualification::{run_parity, ParityInputs, ParityLimits};
use ix_trace_rs::trace;

use crate::common::{int, interpreted, jitted, package_with_mode, prepare, rational, ROOMY};

#[trace("FR-563-AC-23", "FSpec-FR-478-AC-13")]
#[test]
fn malformed_text_conversion_keeps_catalog_identity_in_jit_stop() {
    use crate::common::{admitted_text, bounds, interpreted_over, jitted_over};
    use filament_eval::{FamilyOutcome, SessionLimits};
    use filament_exact::{Outcome, SemanticStop, Stop, Undefined, Value};

    let package = package_with_mode(
        "function parse using v(x: Text[0, 8; nfc]): Int[0, 99] pure { convert<Int[0, 99]>(x) }",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let prepared = prepare(&package, &["parse"]);
    let Outcome::Completed(text) = admitted_text(b"5x") else {
        panic!("the spelling is a valid Text value");
    };
    let arguments = [Value::Text(text)];
    let bounds = bounds(ROOMY);
    let expected = interpreted_over(&package, "parse", &arguments, &bounds, None).unwrap();
    let actual = jitted_over(
        &prepared,
        "parse",
        &arguments,
        &bounds,
        SessionLimits::default(),
        None,
    )
    .unwrap();
    assert_eq!(actual.location, expected.location);
    assert!(actual.location.is_some());
    for evaluation in [actual, expected] {
        assert!(matches!(
            evaluation.outcome,
            FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Undefined(
                Undefined::MalformedNumber { scalar_index: 1 },
            ))))
        ));
        assert_eq!(
            evaluation.stop.unwrap().operation,
            Some("filament.op.text.to_integer")
        );
    }
}

#[trace("FR-563-AC-23", "FR-093-AC-67")]
#[test]
fn kernel_checked_scalar_narrowings_keep_the_interpreter_refusal() {
    let package = package_with_mode(
        "function narrow_small using v(x: Integer): Int[0, 3] pure { convert<Int[0, 3]>(x) }\n\
         function fractional using v(x: Rational[0, 20; 1, 10]): Integer pure { convert<Integer>(x) }",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let prepared = prepare(&package, &["narrow_small", "fractional"]);
    let cases = [
        ("narrow_small", int(7)),
        (
            "fractional",
            filament_exact::Value::Rational(rational(1, 2)),
        ),
    ];
    for (function, argument) in &cases {
        let arguments = std::slice::from_ref(argument);
        let expected = interpreted(&package, function, arguments, ROOMY);
        let actual = jitted(&prepared, &package, function, arguments, ROOMY);
        assert_eq!(actual.result, expected.result, "{function}");
    }
}

#[trace("FR-563-AC-23")]
#[test]
fn only_completed_evaluations_keep_losses() {
    use crate::common::{bounds, interpreted_over, jitted_over, same_value};
    use filament_eval::{FamilyOutcome, FamilyResult, SessionLimits};
    use filament_exact::{Outcome, Value};
    use fsl_eval::execution::PreparedEntries;

    let package = package_with_mode(
        "function third using v(): Decimal[-1000, 1000; 0, 2; nearest-even] pure {\
             decimal(1, 0) / decimal(3, 0)\
         }\n\
         function rounded_then_narrowed using v(x: Rational[0, 20; 1, 10]): Integer pure {\
             let rounded = third() in if rounded > decimal(0, 0) then convert<Integer>(x) else 0\
         }",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let function = "rounded_then_narrowed";
    let prepared = prepare(&package, &[function]);
    assert!(prepared.unsupported().is_empty());
    for (denominator, completes) in [(1, true), (2, false)] {
        let arguments = [Value::Rational(rational(1, denominator))];
        let bounds = bounds(ROOMY);
        let expected = interpreted_over(&package, function, &arguments, &bounds, None).unwrap();
        let actual = jitted_over(
            &prepared,
            function,
            &arguments,
            &bounds,
            SessionLimits::default(),
            None,
        )
        .unwrap();
        assert_eq!(actual.location, expected.location);
        assert_eq!(actual.peak_live_occurrences, expected.peak_live_occurrences);
        assert_eq!(actual.losses, expected.losses);
        if completes {
            assert!(!actual.losses.is_empty());
            for evaluation in [actual, expected] {
                assert!(evaluation.stop.is_none());
                assert!(matches!(evaluation.outcome,
                    FamilyOutcome::Evaluated(Outcome::Completed(value)) if same_value(&value, &int(1))
                ));
            }
        } else {
            let expected_stop = expected
                .stop
                .expect("the interpreter records the stopped dispatch");
            let actual_stop = actual.stop.expect("the JIT records the stopped dispatch");
            assert_eq!(actual_stop.location, expected_stop.location);
            assert_eq!(actual_stop.frames, expected_stop.frames);
            assert_eq!(actual_stop.depth, expected_stop.depth);
            assert!(actual_stop.steps > 0 && expected_stop.steps > 0);
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(actual_cause)) =
                actual.outcome
            else {
                panic!("the JIT must preserve the typed narrowing refusal");
            };
            let FamilyOutcome::FamilyEvaluated(FamilyResult::Refused(expected_cause)) =
                expected.outcome
            else {
                panic!("the interpreter must produce a typed narrowing refusal");
            };
            assert_eq!(actual_cause.catalog_code(), expected_cause.catalog_code());
            assert_eq!(
                actual_cause.catalog_fields(),
                expected_cause.catalog_fields()
            );
            assert!(actual.losses.is_empty());
        }
    }
}

#[trace("FR-563-AC-23", "FR-109-AC-14")]
#[test]
fn kernel_checked_sum_seed_refusal_points_to_the_summand() {
    let package = package_with_mode(
        "type Pos = Int[1, 9];\n\
         type Total = Int[0, 3];\n\
         function amounts using v(): Sequence<Pos>[2, 2] pure { sequence[9, 9] }\n\
         function total using v(): Total pure { sum<Total>(n in amounts(): n) }",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let prepared = prepare(&package, &["total"]);
    let expected = interpreted(&package, "total", &[], ROOMY);
    let actual = jitted(&prepared, &package, "total", &[], ROOMY);
    assert_eq!(actual.result, expected.result);
}

/// Smoke test, deliberately untagged (TC-1386 verifies the runner itself, in
/// `fsl-conformance`): the first 200 admitted units at the default seed show no
/// finding. It stops before unit 555, so it is not the gate.
#[test]
fn parity_smoke_over_the_first_200_generated_units() {
    let report = gate(200);
    let backend = &report.backends[0];
    assert!(backend.compared > 0);
    assert_eq!(
        report.exit_code(),
        0,
        "{} findings, first: {:#?}",
        backend.total_findings,
        backend.findings.first()
    );
}

/// The generated program exercises exact integers larger than the machine
/// register width through nested calls and arithmetic.
#[trace("TC-1383", "FR-295-AC-1", "FR-561-AC-3", "FR-568-AC-4")]
#[test]
fn the_jit_passes_the_parity_gate_over_ten_thousand_generated_units() {
    let _ = fsl_jit::take_integer_arithmetic_calls_for_test();
    #[cfg(target_arch = "x86_64")]
    let _ = fsl_jit::take_call_audit_counts_for_test();
    let report = gate(10_000);
    let shim_calls = fsl_jit::take_integer_arithmetic_calls_for_test();
    #[cfg(target_arch = "x86_64")]
    let (audited_functions, audited_shim_calls) = fsl_jit::take_call_audit_counts_for_test();
    assert!(
        !shim_calls.is_empty(),
        "default-seed generated corpus must exercise a typed integer shim"
    );
    #[cfg(target_arch = "x86_64")]
    {
        assert!(
            audited_functions > 0,
            "default-seed generated corpus must compile functions through the relocation audit"
        );
        assert!(
            audited_shim_calls > 0,
            "default-seed generated corpus must exercise a compiled imported shim call"
        );
    }
    assert_eq!(
        report.exit_code(),
        0,
        "{:#?}",
        report.backends[0].findings.first()
    );
}

fn gate(count: u64) -> fsl_qualification::ParityReport {
    let corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(corpus.path().join("complete-v1.json"), "{\"vectors\":[]}")
        .expect("an empty fixture corpus");
    run_parity(
        &[(ExecutionBackendChoice::Jit, &Jit, Some(fsl_jit::coverage()))],
        &ParityInputs {
            corpus: corpus.path().to_path_buf(),
            count,
            seed: fsl_qualification::DEFAULT_PARITY_SEED,
            clauses: Vec::new(),
            functions: Vec::new(),
        },
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("the gate runs")
}

#[trace("FR-295-AC-1")]
#[test]
fn real_jit_compares_the_inc_corpus_vector() {
    // The inc fixture from fsl-conformance/tests/it/parity.rs, without generated units.
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction inc using v(x: Int[0, 9]): Int[0, 10] pure { x + 1 }\n").unwrap();
    std::fs::write(
        dir.path().join("call.json"),
        r#"{"function":"inc","arguments":[{"kind":"integer","decimal":"4"}],"value_limits":{}}"#,
    )
    .unwrap();
    std::fs::write(dir.path().join("complete-v1.json"),
        r#"{"vectors":[{"id":"run-inc-0","applicability":{"consumer_types":["runtime"]},
            "subject":{"consumer_type":"runtime","operation":"run"},
            "input":{"files":[{"kind":"source","path":"unit.native"},{"kind":"call","path":"call.json"}]},
            "expected":{"disposition":"value","value":null}}]}"#).unwrap();
    let mut inputs = ParityInputs::new(dir.path());
    inputs.count = 0;
    let report = run_parity(
        &[(
            ExecutionBackendChoice::Jit,
            &fsl_jit::Jit,
            Some(fsl_jit::coverage()),
        )],
        &inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .unwrap();
    assert_eq!(report.units, 1);
    assert!(report.unbuildable.is_empty());
    let backend = &report.backends[0];
    assert_eq!(backend.compared, 1);
    assert!(backend.unsupported.is_empty());
    assert_eq!(report.exit_code(), 0, "{:?}", backend.findings);
}
