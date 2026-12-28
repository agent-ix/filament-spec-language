// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked Boolean and Integer truth use their original equality operands.

use super::*;
use filament_exact::{CancelCause, Stop};
use fsl_proof_ir::law::{Law, OperationId};

fn with_equality_goal(
    domain: &str,
    operator: &str,
    operation: OperationId,
    check: impl FnOnce(Goal<'_, '_>),
) {
    let (bounds, storage) = execution();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function probe using v(a: {domain}, b: {domain}): Boolean pure {{ a {operator} b }}\n"
    );
    let compiled = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_emitted_function_goal(
        compiled.package(),
        &package,
        RuleKind::Value,
        &bounds,
        &storage,
        |goal, _| {
            let instruction = goal
                .program()
                .site_instructions()
                .find(|instruction| {
                    instruction.id() == goal.site()
                        && matches!(instruction.operation(), Op::Apply(_))
                })
                .expect("the original equality application supplies the truth goal");
            let Op::Apply(law) = instruction.operation() else {
                unreachable!()
            };
            let Some(Law::Catalog(law)) = goal.program().law(*law) else {
                panic!("the equality lends the original catalog law");
            };
            assert_eq!(law.operation(), operation);
            assert!(std::ptr::eq(
                law.checked(),
                instruction.checked_application().unwrap()
            ));
            assert_eq!(instruction.inputs().len(), 2);
            assert_ne!(instruction.inputs()[0], instruction.inputs()[1]);
            check(goal);
        },
    );
}

fn evaluate_pair(
    goal: Goal<'_, '_>,
    left: Eval<Value, ()>,
    right: Eval<Value, ()>,
) -> Eval<GoalValue, ()> {
    let (parameters, _) = checked_function_parts(&goal.origin().original().body).unwrap();
    let [CheckedTerm::Reference { target: first }, CheckedTerm::Reference { target: second }] =
        parameters
    else {
        panic!("the authored comparison has two original parameters");
    };
    let (mut left, mut right) = (Some(left), Some(right));
    let result = goal
        .evaluate(|_, site| {
            let binding = site
                .read()
                .binding()
                .expect("one original comparison argument");
            if binding.target() == first {
                left.take().expect("read the left operand once")
            } else {
                assert_eq!(binding.target(), second);
                assert!(left.is_none(), "the original left operand is read first");
                right.take().expect("read the right operand once")
            }
        })
        .unwrap();
    assert!(left.is_none() && right.is_none());
    result
}

#[test]
#[trace("FSpec-FR-149-AC-1", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_boolean_equality_and_inequality_keep_truth_and_reached_stops() {
    for (operator, operation, equal) in [
        ("=", OperationId::BooleanEq, true),
        ("!=", OperationId::BooleanNe, false),
    ] {
        with_equality_goal("Boolean", operator, operation, |goal| {
            for (right, expected) in [(true, equal), (false, !equal)] {
                let actual = evaluate_pair(
                    goal,
                    Eval::Val(Value::Boolean(true), ()),
                    Eval::Val(Value::Boolean(right), ()),
                );
                assert!(
                    matches!(actual, Eval::Val(GoalValue::Truth(holds), ()) if holds == expected)
                );
            }
            let stopped = evaluate_pair(
                goal,
                Eval::Val(Value::Boolean(false), ()),
                Eval::Stop(Stop::Cancelled {
                    cause: CancelCause::Requested,
                }),
            );
            assert!(matches!(
                stopped,
                Eval::Stop(Stop::Cancelled {
                    cause: CancelCause::Requested
                })
            ));
        });
    }
}

#[test]
#[trace("FSpec-FR-149-AC-1", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_integer_equality_and_inequality_keep_bounded_and_unbounded_operands() {
    for (domain, left, different) in [("Integer", -1_i64, 0_i64), ("Int[0, 9]", 9, 8)] {
        for (operator, operation, equal) in [
            ("=", OperationId::IntegerEq, true),
            ("!=", OperationId::IntegerNe, false),
        ] {
            with_equality_goal(domain, operator, operation, |goal| {
                let reads = goal
                    .program()
                    .site_instructions()
                    .filter(|instruction| matches!(instruction.operation(), Op::Read));
                for read in reads {
                    let domain = read.site().unwrap().read().domain();
                    if left < 0 {
                        assert!(matches!(domain, ValueType::Integer));
                    } else {
                        let ValueType::Int(range) = domain else {
                            panic!("the original operands retain their exact integer bounds");
                        };
                        assert_eq!(range.lower(), &Integer::from(0_i64));
                        assert_eq!(range.upper(), &Integer::from(9_i64));
                    }
                }
                for (right, expected) in [(left, equal), (different, !equal)] {
                    let actual = evaluate_pair(
                        goal,
                        Eval::Val(Value::Integer(left.into()), ()),
                        Eval::Val(Value::Integer(right.into()), ()),
                    );
                    assert!(
                        matches!(actual, Eval::Val(GoalValue::Truth(holds), ()) if holds == expected)
                    );
                }
            });
        }
    }
}
