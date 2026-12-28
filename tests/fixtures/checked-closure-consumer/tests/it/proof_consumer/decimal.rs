// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored Decimal operations and their reached loss records.

use super::*;
use filament_exact::{Decimal, Rational, RoundingMode, SemanticStop, Undefined};
use fsl_proof_ir::law::{Law, OperationId, ScalarObservation};
use fsl_proof_ir::term::{Cause, SiteId};

fn decimal(n: i64, scale: u32, bounds: &filament_exact::Bounds, storage: &StorageBudget) -> Value {
    Value::Decimal(Decimal::from_coefficient(n.into(), scale, bounds, storage).unwrap())
}

fn evaluate(
    goal: Goal<'_, '_>,
    values: &[Value],
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> (Eval<GoalValue, ()>, Vec<(SiteId, ScalarObservation)>) {
    let (parameters, _) = checked_function_parts(&goal.origin().original().body).unwrap();
    let mut observed = Vec::new();
    let result = goal
        .evaluate_observing(
            |_, site| {
                let binding = site
                    .read()
                    .binding()
                    .expect("an original function parameter");
                let index = parameters.iter().position(|parameter| {
                matches!(parameter, CheckedTerm::Reference { target } if target == binding.target())
            }).expect("the original binding is in the source parameter list");
                Eval::Val(values[index].checked_copy(bounds, storage).unwrap(), ())
            },
            |site, observation| {
                observed.push((site, observation));
                Ok(())
            },
        )
        .unwrap();
    (result, observed)
}

fn assert_result(result: Eval<GoalValue, ()>, expected: i64) {
    let Eval::Val(GoalValue::Defined(Value::Decimal(value)), ()) = result else {
        panic!("the checked Decimal application must complete: {result:?}");
    };
    assert_eq!(
        value.representation().coefficient(),
        &Integer::from(expected)
    );
    assert_eq!(value.representation().scale(), 2);
}

fn assert_loss(
    events: &[(SiteId, ScalarObservation)],
    site: SiteId,
    expected: (i64, i64, i64),
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) {
    let [(reported, ScalarObservation::DecimalLoss(loss))] = events else {
        panic!("one original loss at the reached application: {events:?}");
    };
    let (numerator, denominator, rounded) = expected;
    assert_eq!(*reported, site);
    assert_eq!(loss.exact_numerator(), &Integer::from(numerator));
    assert_eq!(
        loss.exact_denominator(bounds, storage).unwrap(),
        Integer::from(denominator)
    );
    assert_eq!(loss.rounded_coefficient(), &Integer::from(rounded));
    assert_eq!(loss.rounded_scale(), 2);
    assert_eq!(loss.mode(), RoundingMode::NearestEven);
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_decimal_arithmetic_retains_the_reached_loss_and_undefined_division() {
    let (bounds, storage) = execution();
    let values = [
        decimal(200, 2, &bounds, &storage),
        decimal(300, 2, &bounds, &storage),
    ];
    for (expression, operation, expected) in [
        ("-a", OperationId::DecimalNegate, -200),
        ("a + b", OperationId::DecimalAdd, 500),
        ("a - b", OperationId::DecimalSub, -100),
        ("a * b", OperationId::DecimalMul, 600),
        ("a / b", OperationId::DecimalDiv, 67),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             type D = Decimal[-9000,9000;2,2;nearest-even];\n\
             function probe using v(a: D, b: D): D pure {{ {expression} }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
            let (result, events) = evaluate(goal, &values, &bounds, &storage);
            assert_result(result, expected);
            if operation == OperationId::DecimalDiv {
                assert_loss(&events, goal.site(), (2, 3, 67), &bounds, &storage);
                let values = [
                    decimal(200, 2, &bounds, &storage),
                    decimal(0, 2, &bounds, &storage),
                ];
                let (result, events) = evaluate(goal, &values, &bounds, &storage);
                assert!(events.is_empty());
                assert!(matches!(result,
                    Eval::Undefined(site, Cause::Semantic(_, SemanticStop::Undefined(Undefined::DivisionByZero)))
                    if site == goal.site()
                ));
            } else {
                assert!(events.is_empty());
            }
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_decimal_rounding_retains_the_original_exact_input_and_mode() {
    let (bounds, storage) = execution();
    let cases = [
        (
            "Decimal[0,9000;3,3;nearest-even]",
            decimal(2005, 3, &bounds, &storage),
            (401, 200, 200),
        ),
        (
            "Rational[0,9;1,9]",
            Value::Rational(
                Rational::from_parts(&1_i64.into(), &3_i64.into(), &bounds, &storage).unwrap(),
            ),
            (1, 3, 33),
        ),
    ];
    for (input, operand, expected) in cases {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             type D = Decimal[0,9000;2,2;nearest-even];\n\
             function probe using v(a: {input}): D pure {{ convert<D>(a) }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal.program().laws().iter().any(
                |law| matches!(law, Law::Catalog(law) if law.operation() == OperationId::NumericConvertRounding)
            ));
            let (result, events) = evaluate(goal, &[operand], &bounds, &storage);
            assert_result(result, expected.2);
            assert_loss(&events, goal.site(), expected, &bounds, &storage);
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_decimal_order_compares_values_across_retained_scales() {
    let (bounds, storage) = execution();
    for (operator, operation, equal, less) in [
        ("<", OperationId::DecimalLt, false, true),
        ("<=", OperationId::DecimalLe, true, true),
        (">", OperationId::DecimalGt, false, false),
        (">=", OperationId::DecimalGe, true, false),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function probe using v(a: Decimal[0,9000;2,2;nearest-even], b: Decimal[0,9000;3,3;nearest-even]): Boolean pure {{ a {operator} b }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
            for (right_coefficient, expected) in [(200, equal), (201, less)] {
                let values = [
                    decimal(20, 2, &bounds, &storage),
                    decimal(right_coefficient, 3, &bounds, &storage),
                ];
                let (result, events) = evaluate(goal, &values, &bounds, &storage);
                assert!(events.is_empty());
                assert!(
                    matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(holds)), ()) if holds == expected)
                );
            }
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_decimal_literals_keep_their_coefficient_and_scale() {
    let (bounds, storage) = execution();
    let source = r#"
language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type D = Decimal[0, 100;0, 0;exact];
function probe using v(a: D): D pure { a + 1.0 }
"#;
    let package = compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let mut constants = goal.program().constants();
        let Some(Value::Decimal(value)) = constants.next() else {
            panic!("the checked Decimal literal is retained as Decimal");
        };
        assert!(constants.next().is_none());
        assert_eq!(value.representation().coefficient(), &Integer::from(10_i64));
        assert_eq!(value.representation().scale(), 1);
        let values = [decimal(2, 0, &bounds, &storage)];
        let (result, events) = evaluate(goal, &values, &bounds, &storage);
        assert!(events.is_empty());
        let Eval::Val(GoalValue::Defined(Value::Decimal(result)), ()) = result else {
            panic!("the literal expression returns a Decimal: {result:?}");
        };
        assert_eq!(result.representation().coefficient(), &Integer::from(3_i64));
        assert_eq!(result.representation().scale(), 0);
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_decimal_equality_distinguishes_the_fixed_scale_mutant() {
    let (bounds, storage) = execution();
    for (expression, operation, expected) in [
        (
            "(amount = 0.0) or (amount = 1.0)",
            OperationId::DecimalEq,
            [true, true],
        ),
        ("amount = 0.0", OperationId::DecimalEq, [true, false]),
        ("amount != 1.0", OperationId::DecimalNe, [true, false]),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function probe using v(amount: Decimal[0,1;0,0;exact]): Boolean pure {{ {expression} }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
            for (coefficient, expected) in [0, 1].into_iter().zip(expected) {
                let values = [decimal(coefficient, 0, &bounds, &storage)];
                let (result, events) = evaluate(goal, &values, &bounds, &storage);
                assert!(events.is_empty());
                assert!(
                    matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(holds)), ()) if holds == expected),
                    "{expression} at coefficient {coefficient}: {result:?}"
                );
            }
        });
    }
}
