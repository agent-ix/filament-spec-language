// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked JIT entry selection and parity against the interpreter.

use crate::common::{
    bounds, int, interpreted_over, jitted_call, jitted_over, name, package_of, prepare, same_value,
    ROOMY,
};
use filament_eval::{
    Evaluation, ExecutionBackendChoice as Choice, FamilyOutcome, UnsupportedCause,
    UntranslatableConstruct,
};
use filament_exact::{Integer, Outcome, Value, ValueLimits, ValueType};
use fsl_eval::execution::{EntrySelection, PreparedEntries};
use fsl_package::CheckedPackage;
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
        location: filament_eval::UntranslatableLocation::Expression(site.location().clone()),
    };
    let stamped = UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp)),
        location: filament_eval::UntranslatableLocation::Expression(
            body("stamped").location().clone(),
        ),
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

fn compare(
    package: &CheckedPackage,
    prepared: &fsl_jit::PreparedJit<'_>,
    function: &str,
    arguments: &[Value],
    limits: ValueLimits,
) -> Evaluation {
    let bounds = bounds(limits);
    let expected = interpreted_over(package, function, arguments, &bounds, None).unwrap();
    let got = jitted_over(
        prepared,
        function,
        arguments,
        &bounds,
        filament_eval::SessionLimits::default(),
        None,
    )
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
            assert!(same_value(x, y), "{label}: {x:?} vs {y:?}");
        }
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
        matches!(third.outcome,FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(d))) if crate::common::same_decimal(&d, &crate::common::decimal(33, 2)))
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
