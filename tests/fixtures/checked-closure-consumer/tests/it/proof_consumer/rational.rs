// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored rational applications use their original operands and result domains.

use super::*;
use filament_exact::{Rational, Refusal, SemanticStop, Undefined};
use fsl_proof_ir::law::{Law, OperationId};
use fsl_proof_ir::term::Cause;

fn rational(n: i64, d: i64, bounds: &filament_exact::Bounds, storage: &StorageBudget) -> Value {
    Value::Rational(Rational::from_parts(&n.into(), &d.into(), bounds, storage).unwrap())
}

fn evaluate<'a>(
    goal: Goal<'_, 'a>,
    values: &[Value],
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Eval<GoalValue, ()> {
    let (parameters, _) = checked_function_parts(&goal.origin().original().body).unwrap();
    goal.evaluate(|_, site| {
        let binding = site
            .read()
            .binding()
            .expect("an original function parameter");
        let index = parameters
            .iter()
            .position(|parameter| {
                matches!(parameter, CheckedTerm::Reference { target } if target == binding.target())
            })
            .expect("the original binding is in the source parameter list");
        Eval::Val(values[index].checked_copy(bounds, storage).unwrap(), ())
    })
    .unwrap()
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_rational_arithmetic_preserves_order_and_declared_result_type() {
    let (bounds, storage) = execution();
    let domain = "Rational[-20,20;1,9]";
    let operands = [
        rational(3, 4, &bounds, &storage),
        rational(1, 2, &bounds, &storage),
    ];
    for (expression, operation, (numerator, denominator)) in [
        ("-a", OperationId::RationalNegate, (-3, 4)),
        ("a + b", OperationId::RationalAdd, (5, 4)),
        ("a - b", OperationId::RationalSub, (1, 4)),
        ("a * b", OperationId::RationalMul, (3, 8)),
        ("a / b", OperationId::RationalDiv, (3, 2)),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function probe using v(a: {domain}, b: {domain}): {domain} pure {{ {expression} }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
            let Eval::Val(GoalValue::Defined(value), ()) =
                evaluate(goal, &operands, &bounds, &storage)
            else {
                panic!("{expression} must produce a rational");
            };
            let expected = rational(numerator, denominator, &bounds, &storage);
            assert!(
                matches!((value, expected), (Value::Rational(value), Value::Rational(expected)) if value == expected)
            );
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_rational_order_compares_exact_values_in_source_order() {
    let (bounds, storage) = execution();
    let operands = [
        rational(1, 3, &bounds, &storage),
        rational(1, 2, &bounds, &storage),
    ];
    for (operator, operation, expected) in [
        ("<", OperationId::RationalLt, true),
        ("<=", OperationId::RationalLe, true),
        (">", OperationId::RationalGt, false),
        (">=", OperationId::RationalGe, false),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function probe using v(a: Rational[-20,20;1,9], b: Rational[-20,20;1,9]): Boolean pure {{ a {operator} b }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
            assert!(matches!(
                evaluate(goal, &operands, &bounds, &storage),
                Eval::Val(GoalValue::Defined(Value::Boolean(holds)), ()) if holds == expected
            ));
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_integer_rational_division_retains_typed_failures_at_the_application() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function ratio using v(a: Integer, b: Integer): Rational[0,3;1,9] pure { a / b }
"#;
    let package = compile_typed_value_fixture(source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let site = goal.site();
        let target = goal.program().site(site).unwrap().read().domain();
        let ValueType::Rational(domain) = target else {
            panic!("the original ratio has the checked result domain");
        };
        let run = |left: i64, right: i64| {
            let values = [Value::Integer(left.into()), Value::Integer(right.into())];
            evaluate(goal, &values, &bounds, &storage)
        };
        let Value::Rational(expected) = rational(3, 2, &bounds, &storage) else {
            unreachable!()
        };
        assert!(matches!(
            run(6, 4),
            Eval::Val(GoalValue::Defined(Value::Rational(value)), ()) if value == expected
        ));
        assert!(matches!(
            run(1, 0),
            Eval::Undefined(at, Cause::Semantic(law, SemanticStop::Undefined(Undefined::DivisionByZero)))
                if at == site && matches!(goal.program().law(law), Some(Law::Catalog(law)) if law.operation() == OperationId::RationalDiv)
        ));
        assert!(matches!(
            run(4, 1),
            Eval::Refused(at, Cause::Semantic(_, SemanticStop::Refused(Refusal::RationalOutOfDomain { target })))
                if at == site && &*target == domain
        ));
    });
}
