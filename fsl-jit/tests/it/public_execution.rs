// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked JIT entry selection and parity against the interpreter.

use crate::common::{int, jitted_call, name, package_of, prepare, UNLIMITED};
use filament_eval::{
    Evaluation, ExecutionBackendChoice as Choice, FamilyOutcome, UnsupportedCause,
    UntranslatableConstruct,
};
use filament_exact::{Cancel, Decimal, Integer, LimitKind, Meter, Outcome, Value, ValueType};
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
            let error = jitted_call(&prepared, function, &[]).unwrap_err();
            assert!(
                matches!(error,filament_eval::CallFailure::Unsupported(actual) if actual == *entry)
            );
        }
        let value = jitted_call(&prepared, "seven", &[]).unwrap();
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
    work: u64,
) -> (Evaluation, u64) {
    let cancel = Cancel::new();
    let environment = ObjectEnvironment::default();
    let entry = name(function);
    let meter = || {
        Meter::new(filament_exact::ScalarLimits {
            work_units: work,
            ..UNLIMITED
        })
        .with_cancel(cancel.clone())
    };
    let run = || SuppliedRun::new(SuppliedLimits::default(), cancel.clone()).unwrap();
    let mut reference = meter();
    let mut actual = meter();
    let expected = package
        .call_supplied(
            &entry,
            arguments.to_vec(),
            &environment,
            &mut reference,
            &mut run(),
        )
        .unwrap();
    let got = prepared
        .call_metered(PreparedCall {
            entry: &entry,
            arguments,
            environment: &environment,
            limits: &CallLimits {
                session: Default::default(),
            },
            meter: &mut actual,
            run: &mut run(),
            cancel: &cancel,
        })
        .unwrap();
    assert_eq!(expected.location, got.location, "{function} work {work}");
    assert_eq!(expected.losses, got.losses, "{function} work {work}");
    assert_eq!(
        reference.admitted_charges(),
        actual.admitted_charges(),
        "{function} work {work}"
    );
    let (FamilyOutcome::Evaluated(a), FamilyOutcome::Evaluated(b)) =
        (&expected.outcome, &got.outcome)
    else {
        panic!("{function} {got:?} {expected:?}")
    };
    match (a, b) {
        (Outcome::Completed(x), Outcome::Completed(y)) => assert!(
            matches!(
                filament_exact::planned_equality(x, y, &mut Meter::new(UNLIMITED)),
                Outcome::Completed(true)
            ),
            "{function} {x:?} vs {y:?}"
        ),
        (Outcome::Undefined(x), Outcome::Undefined(y)) => assert_eq!(x, y),
        (Outcome::Refused(x), Outcome::Refused(y)) => assert_eq!(x, y),
        (Outcome::Incomplete(x), Outcome::Incomplete(y)) => assert_eq!(x, y),
        _ => panic!("{function} work {work}: {got:?} vs {expected:?}"),
    }
    (got, reference.consumed(LimitKind::WorkUnits))
}

#[trace("FR-295-AC-2", "TC-780")]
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
    let evaluate =
        |function, args: &[Value], work| compare(&package, &prepared, function, args, work);
    let (_, seven_spend) = evaluate("seven", &[], u64::MAX);
    assert!((1..=5).contains(&seven_spend));
    for work in 0..=5 {
        let (seven, _) = evaluate("seven", &[], work);
        if work < seven_spend {
            assert!(matches!(seven.outcome,
                FamilyOutcome::Evaluated(Outcome::Incomplete(ref point))
                    if point.limit_kind == LimitKind::WorkUnits));
        } else {
            assert!(matches!(seven.outcome,
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n)))
                    if n == Integer::from(7_i64)));
        }
    }
    let (twice, spent) = evaluate("twice", &[int(0)], u64::MAX);
    assert!(
        matches!(twice.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) if n == Integer::from(1_i64))
    );
    assert!(spent > 0);
    for work in 0..spent {
        let (stop, _) = evaluate("twice", &[int(0)], work);
        assert!(
            matches!(stop.outcome,FamilyOutcome::Evaluated(Outcome::Incomplete(ref point)) if point.limit_kind == LimitKind::WorkUnits)
        );
    }
    let (exact, _) = evaluate("twice", &[int(0)], spent);
    assert!(
        matches!(exact.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(n))) if n == Integer::from(1_i64))
    );
    let (third, _) = evaluate("third", &[], u64::MAX);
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
    compare(package, prepared, function, arguments, u64::MAX).0
}
