// SPDX-License-Identifier: AGPL-3.0-or-later
//! Tagged Option access under the original domains and demand order.

use super::*;
use filament_exact::{OptionValue, Outcome, SemanticStop, Undefined};
use fsl_proof_ir::law::{Law, OperationId};
use fsl_proof_ir::term::Cause;

fn option(
    domain: &ValueType,
    payload: Option<Value>,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
) -> Value {
    let ValueType::Option(domain) = domain else {
        panic!("the original argument has an Option domain");
    };
    let payload_type = domain.payload().checked_copy(bounds, storage).unwrap();
    let Outcome::Completed(option) = OptionValue::construct(payload_type, payload, bounds, storage)
    else {
        panic!("the fixture option must fit its original domain");
    };
    option
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-3", "FSpec-FR-840-AC-6")]
fn generated_option_presence_guard_skips_the_unavailable_payload() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function guarded using v(x: Option<Boolean>): Boolean pure { if present(x) then value(x) else false }
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        for operation in [OperationId::OptionPresent, OperationId::OptionValue] {
            assert!(goal
                .program()
                .laws()
                .iter()
                .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
        }
        for (payload, expected) in [(None, false), (Some(true), true), (Some(false), false)] {
            let result = goal
                .evaluate(|_, site| {
                    Eval::Val(
                        option(
                            site.read().domain(),
                            payload.map(Value::Boolean),
                            &bounds,
                            &storage,
                        ),
                        (),
                    )
                })
                .unwrap();
            assert!(
                matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(value)), ()) if value == expected)
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_option_string_retains_the_original_intermediate_domain() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function guarded using v(x: Option<String>, y: String): Boolean pure {
    if present(x) then value(x) != y else false
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let payload = goal.program().site_instructions().find(|instruction| {
            matches!(instruction.operation(), Op::Apply(id)
                if matches!(goal.program().law(*id), Some(Law::Catalog(law)) if law.operation() == OperationId::OptionValue))
        }).unwrap();
        assert_eq!(payload.site().unwrap().read().domain(), &ValueType::String);
        for (input, expected) in [(None, false), (Some("same"), false), (Some("other"), true)] {
            let result = goal
                .evaluate(|_, site| {
                    let string = |value| Value::string(value, &bounds, &storage).unwrap();
                    let value = match site.read().binding().unwrap().position() {
                        0 => option(site.read().domain(), input.map(string), &bounds, &storage),
                        1 => string("same"),
                        _ => panic!("the original function declares two parameters"),
                    };
                    Eval::Val(value, ())
                })
                .unwrap();
            assert!(
                matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(actual)), ()) if actual == expected)
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_option_value_keeps_the_bounded_domain_and_locates_none() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function extract using v(x: Option<Int[0, 9]>): Int[0, 9] pure { value(x) }
"#;
    let package = compile_typed_value_fixture(source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let output = goal.program().site(goal.site()).unwrap();
        let ValueType::Int(range) = output.read().domain() else {
            panic!("the checked read retains the original payload domain");
        };
        assert_eq!(range.lower(), &Integer::from(0_i64));
        assert_eq!(range.upper(), &Integer::from(9_i64));
        let run = |payload: Option<i64>| {
            goal.evaluate(|_, site| {
                let payload = payload.map(|value| Value::Integer(value.into()));
                Eval::Val(option(site.read().domain(), payload, &bounds, &storage), ())
            })
            .unwrap()
        };
        for point in [0, 9] {
            assert!(
                matches!(run(Some(point)), Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == Integer::from(point))
            );
        }
        assert!(matches!(run(None),
            Eval::Undefined(site, Cause::Semantic(law, SemanticStop::Undefined(Undefined::NoneValue)))
                if site == goal.site() && matches!(goal.program().law(law), Some(Law::Catalog(law)) if law.operation() == OperationId::OptionValue)
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-2", "FSpec-FR-840-AC-6")]
fn generated_nested_option_distinguishes_none_from_some_none() {
    let (bounds, storage) = execution();
    for (body, result) in [("present(x)", "Boolean"), ("value(x)", "Option<Int[0, 9]>")] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function probe using v(x: Option<Option<Int[0, 9]>>): {result} pure {{ {body} }}\n"
        );
        let package =
            compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
        with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
            let run = |contents: Option<Option<i64>>| {
                goal.evaluate(|_, site| {
                    let source = site.read().domain();
                    let ValueType::Option(outer) = source else {
                        panic!("the original argument has a nested Option domain");
                    };
                    let inner = contents.map(|payload| {
                        let payload = payload.map(|number| Value::Integer(number.into()));
                        option(outer.payload(), payload, &bounds, &storage)
                    });
                    Eval::Val(option(source, inner, &bounds, &storage), ())
                })
                .unwrap()
            };
            if result == "Boolean" {
                assert!(matches!(
                    run(None),
                    Eval::Val(GoalValue::Defined(Value::Boolean(false)), ())
                ));
                assert!(matches!(
                    run(Some(None)),
                    Eval::Val(GoalValue::Defined(Value::Boolean(true)), ())
                ));
            } else {
                assert!(
                    matches!(run(None), Eval::Undefined(site, Cause::Semantic(_, SemanticStop::Undefined(Undefined::NoneValue))) if site == goal.site())
                );
                assert!(
                    matches!(run(Some(None)), Eval::Val(GoalValue::Defined(Value::Option(inner)), ()) if inner.payload().is_none())
                );
                assert!(
                    matches!(run(Some(Some(9))), Eval::Val(GoalValue::Defined(Value::Option(inner)), ())
                    if matches!(inner.payload(), Some(Value::Integer(value)) if *value == Integer::from(9_i64)))
                );
            }
        });
    }
}
