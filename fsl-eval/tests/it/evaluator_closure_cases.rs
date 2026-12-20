// SPDX-License-Identifier: AGPL-3.0-or-later
//! Current checked-body entry oracles. These exercise the std interpreter;
//! they do not claim an independent no_std checked-term implementation.

use filament_eval::{Evaluation, FamilyOutcome};
use filament_exact::{
    evaluate_integer_arithmetic, Integer, IntegerArithmetic, Outcome, Value, ValueType,
};
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::{
    evaluate_closed_with_frame, evaluate_protocol_slot, CheckedPackageEvaluation,
};
use fsl_forms::{BinaryOperator, Expression};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use super::quantity_literals::package_with;
use crate::support::{kernel, route};

fn completed(evaluation: Evaluation) -> Outcome<Value> {
    let FamilyOutcome::Evaluated(outcome) = evaluation.outcome else {
        panic!("expected a kernel outcome: {:?}", evaluation.outcome);
    };
    outcome
}

fn integer(value: &Integer) -> Value {
    Value::Integer(kernel::built(
        value.checked_copy(&kernel::bounds(), &kernel::storage()),
    ))
}

/// A node's frame is the caller's actual arguments. The independent kernel
/// result detects wrong binding or arithmetic; the two FSL entries are never
/// called independent evaluators.
#[test]
fn closed_and_protocol_bodies_observe_arguments_and_kernel_results() {
    let package = package_with("function keep using v(x: Integer): Integer pure { x }")
        .expect("the real source package checks");
    let expression = package
        .checker_record()
        .check_expression(
            vec![
                ("a".to_owned(), ValueType::Integer),
                ("b".to_owned(), ValueType::Integer),
            ],
            &Expression::binary(
                BinaryOperator::Add,
                Expression::name("a".to_owned()),
                Expression::name("b".to_owned()),
            ),
            Some(&ValueType::Integer),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the real expression checks against the package");
    for (a, b, sum) in [(2_i64, 3_i64, 5_i64), (-8, 3, -5), (0, 0, 0)] {
        let a = Integer::from(a);
        let b = Integer::from(b);
        let arguments = || vec![integer(&a), integer(&b)];
        let Outcome::Completed(expected) = evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&a, &b),
            None,
            &kernel::bounds(),
            &kernel::storage(),
        ) else {
            panic!("the direct kernel addition completes");
        };
        assert_eq!(expected, Integer::from(sum));
        let is_expected = |outcome: &Outcome<Value>| matches!(outcome, Outcome::Completed(Value::Integer(n)) if *n == expected);
        let bounds = route::bounds();
        let closed = evaluate_closed_with_frame(
            &package,
            expression.term().body().root(),
            expression.term().slots(),
            arguments(),
            expression.term().formed_units(),
            &mut route::root(&bounds),
        )
        .expect("the checked closed body runs");
        let closed = completed(closed);
        assert!(is_expected(&closed), "{closed:?}");
        let protocol = evaluate_protocol_slot(
            &package,
            expression.term().body(),
            arguments().into_iter().map(Some).collect(),
            &ObjectEnvironment::default(),
            &mut route::root(&bounds),
        )
        .expect("the checked protocol body runs");
        let protocol = completed(protocol);
        assert!(is_expected(&protocol), "{protocol:?}");
        let public = package
            .evaluate(
                &expression,
                arguments(),
                &ObjectEnvironment::default(),
                &mut route::root(&bounds),
            )
            .expect("the checked expression admits its arguments");
        let public = completed(public);
        assert!(is_expected(&public), "{public:?}");
        // Negative control: a changed argument changes the observed result.
        let changed = package
            .evaluate(
                &expression,
                vec![integer(&a), Value::Integer(Integer::from(100_i64))],
                &ObjectEnvironment::default(),
                &mut route::root(&bounds),
            )
            .expect("the checked expression admits its arguments");
        let changed = completed(changed);
        assert!(!is_expected(&changed), "{changed:?}");
    }
}

#[trace("FR-049-AC-2")]
#[test]
fn checked_expression_argument_refusals_take_no_evaluation_dispatch() {
    use filament_eval::CallFailure;
    use filament_semantic_value::call::InputRefusal;

    let package = package_with("function keep using v(x: Integer): Integer pure { x }")
        .expect("the source package checks");
    let expression = package
        .checker_record()
        .check_expression(
            vec![("x".to_owned(), ValueType::Integer)],
            &Expression::binary(
                BinaryOperator::Add,
                Expression::name("x".to_owned()),
                Expression::integer(1_i64),
            ),
            Some(&ValueType::Integer),
            CheckMode::Linked,
            CheckingLimits::default(),
        )
        .expect("the arithmetic body checks");
    for (arguments, expected) in [
        (
            Vec::new(),
            InputRefusal::Arity {
                declared: 1,
                supplied: 0,
            },
        ),
        (
            vec![
                Value::Integer(Integer::from(1_i64)),
                Value::Integer(Integer::from(2_i64)),
            ],
            InputRefusal::Arity {
                declared: 1,
                supplied: 2,
            },
        ),
        (
            vec![Value::Boolean(true)],
            InputRefusal::WrongValueKind { parameter: 0 },
        ),
    ] {
        let bounds = route::bounds();
        let mut ctx = route::root(&bounds);
        let actual = package
            .evaluate(
                &expression,
                arguments,
                &ObjectEnvironment::default(),
                &mut ctx,
            )
            .expect_err("invalid arguments must be refused before the addition");
        assert_eq!(actual, CallFailure::Input(expected));
        assert_eq!(
            ctx.stop_record(None).steps,
            0,
            "admission refuses before any evaluation dispatch"
        );
    }
}
