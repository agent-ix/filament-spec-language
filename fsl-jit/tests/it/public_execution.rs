// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked JIT entry selection and parity against the interpreter.

use crate::common::{bounds, int, jitted_call, name, package_of, prepare, with_exec, ROOMY};
use filament_eval::{
    Evaluation, ExecutionBackendChoice as Choice, FamilyOutcome, UnsupportedCause,
    UntranslatableConstruct,
};
use filament_exact::{Cancel, Decimal, Integer, Outcome, Value, ValueLimits, ValueType};
use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
use fsl_eval::execution::{CallLimits, EntrySelection, PreparedCall, PreparedEntries};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_package::CheckedPackage;
use fsl_qualification::{run_parity, ParityInputs, ParityLimits};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

#[trace("FR-560-AC-3", "TC-1381")]
#[test]
fn jit_unsupported_callee_site() {
    let package = package_of(
        "function stamped using v(): Boolean pure { Timestamp(0) = Timestamp(1) }\n\
        function caller using v(): Boolean pure { stamped() }\n\
        function seven using v(): Integer pure { 7 }\n",
    );
    let graph = package.checker_record();
    let checked = graph.checked();
    let body = |text| {
        let functions = checked.functions();
        let callable = functions.callable(text).unwrap();
        functions
            .function_by_identity(callable.identity())
            .unwrap()
            .body()
    };
    let site = body("caller");
    let caller = UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::Operation(checked.node_key(site).unwrap().clone()),
        location: site.location().clone(),
    };
    let stamped = UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp)),
        location: body("stamped").location().clone(),
    };
    for order in [
        ["caller", "stamped", "seven"],
        ["stamped", "caller", "seven"],
    ] {
        let prepared = prepare(&package, &order);
        assert_eq!(prepared.unsupported().len(), 2);
        for (function, expected) in [("caller", &caller), ("stamped", &stamped)] {
            let selection = EntrySelection::function(name(function));
            let (_, entry) = prepared
                .unsupported()
                .iter()
                .find(|(s, _)| *s == selection)
                .unwrap();
            assert_eq!(entry.backend, Choice::Jit);
            assert_eq!(&entry.cause, expected, "{order:?} {function}");
            let error = jitted_call(&prepared, &package, function, &[]).unwrap_err();
            assert!(
                matches!(error,filament_eval::CallFailure::Unsupported(actual) if actual == *entry)
            );
        }
        let value = jitted_call(&prepared, &package, "seven", &[]).unwrap();
        assert!(
            matches!(value.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) if n == Integer::from(7_i64))
        );
    }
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
        r#"{"function":"inc","arguments":[{"kind":"integer","decimal":"4"}],"accounting":{}}"#,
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
        &[(Choice::Jit, &fsl_jit::Jit, Some(fsl_jit::coverage()))],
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

fn compare(
    package: &CheckedPackage,
    prepared: &fsl_jit::PreparedJit<'_>,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
) -> Evaluation {
    let entry = name(function);
    let environment = ObjectEnvironment::default();
    let bounds = bounds(limits);
    let run = || SuppliedRun::new(SuppliedLimits::default(), bounds.cancel().clone()).unwrap();
    let expected = with_exec(package, &bounds, None, |exec| {
        package.call_supplied(&entry, arguments.to_vec(), &environment, exec, &mut run())
    })
    .unwrap();
    let got = with_exec(package, &bounds, None, |exec| {
        prepared.call(
            PreparedCall {
                entry: &entry,
                arguments,
                environment: &environment,
                limits: &CallLimits {
                    session: Default::default(),
                },
                run: &mut run(),
            },
            exec,
        )
    })
    .unwrap();
    let label = format!("{function} integer_bits {}", limits.integer_bits);
    assert_eq!(expected.location, got.location, "{label}");
    assert_eq!(expected.losses, got.losses, "{label}");
    let (FamilyOutcome::Evaluated(a), FamilyOutcome::Evaluated(b)) =
        (&expected.outcome, &got.outcome)
    else {
        panic!("{label} {got:?} {expected:?}")
    };
    match (a, b) {
        (Outcome::Completed(x), Outcome::Completed(y)) => {
            assert_eq!(format!("{x:?}"), format!("{y:?}"), "{label}");
        }
        (Outcome::Undefined(x), Outcome::Undefined(y)) => assert_eq!(x, y),
        (Outcome::Refused(x), Outcome::Refused(y)) => assert_eq!(x, y),
        (Outcome::Stopped(x), Outcome::Stopped(y)) => assert_eq!(x, y, "{label}"),
        _ => panic!("{label}: {got:?} vs {expected:?}"),
    }
    got
}

#[trace("FR-295-AC-2")]
#[test]
fn public_jit_evaluation_parity() {
    let package = package_of(concat!(
        "type Digit = Int[0, 9];\n",
        include_str!("evaluation.native"),
        "\nfunction seven using v(): Digit pure { 7 }\n",
    ));
    let prepared = prepare(&package, &["seven", "twice", "third"]);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let evaluate = |function, args: &[Value], integer_bits| {
        compare(
            &package,
            &prepared,
            function,
            args,
            ValueLimits {
                integer_bits,
                ..ROOMY
            },
        )
    };
    let roomy = ROOMY.integer_bits;
    // Narrow integer widths refuse the same values in both backends; the
    // widths that hold the result complete with it.
    for integer_bits in [0, 1, 2, 3, roomy] {
        let seven = evaluate("seven", &[], integer_bits);
        if integer_bits == roomy {
            assert!(matches!(seven.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n)))
                    if n == Integer::from(7_i64)));
        }
    }
    // A width below an argument's own is refused at admission, before the
    // call, so the sweep starts at the width the arguments need.
    for integer_bits in [4, 5, 8, roomy] {
        for argument in [0, 1, 9] {
            let _ = evaluate("twice", &[int(argument)], integer_bits);
        }
    }
    let twice = evaluate("twice", &[int(0)], roomy);
    assert!(
        matches!(twice.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) if n == Integer::from(1_i64))
    );
    let third = evaluate("third", &[], roomy);
    assert!(
        matches!(third.outcome,FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(d))) if d.numerically_equal(&Decimal::new(Integer::from(33_i64),2)))
    );
    assert!(!third.losses.is_empty());
}

/// Existing floor tests assert the answer as well as the full typed comparison.
pub(crate) fn compared_call(
    package: &CheckedPackage,
    prepared: &fsl_jit::PreparedJit<'_>,
    function: &str,
    arguments: &[Value],
) -> Evaluation {
    compare(package, prepared, function, arguments, ROOMY)
}
