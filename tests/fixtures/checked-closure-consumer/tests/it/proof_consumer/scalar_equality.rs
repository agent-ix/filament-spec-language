// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked scalar truth uses the original equality operands.

use super::*;
use filament_eval::FamilyOutcome;
use filament_exact::{CancelCause, Outcome, Stop, StopRecord, Timestamp, Uuid};
use fsl_proof_ir::law::{Law, OperationId};

fn with_equality_goal(
    domain: &str,
    operator: &str,
    operation: OperationId,
    check: impl FnOnce(
        Goal<'_, '_>,
        &CheckedClosureCompilation,
        &filament_exact::Bounds,
        &StorageBudget,
    ),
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
            check(goal, &compiled, &bounds, &storage);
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
        with_equality_goal("Boolean", operator, operation, |goal, _, _, _| {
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
            let expected = StopRecord::from_kernel(
                Stop::Cancelled {
                    cause: CancelCause::Requested,
                },
                "storage.builder_bytes",
            )
            .unwrap();
            let stopped = evaluate_pair(
                goal,
                Eval::Val(Value::Boolean(false), ()),
                Eval::Stop(expected.clone()),
            );
            assert!(matches!(stopped, Eval::Stop(actual) if actual == expected));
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
            with_equality_goal(domain, operator, operation, |goal, _, _, _| {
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

fn check_native_equality(
    domain: &str,
    equal: OperationId,
    unequal: OperationId,
    left: &str,
    different: &str,
    value: impl Fn(&str, &filament_exact::Bounds, &StorageBudget) -> Value,
) {
    for (operator, operation, equal_result) in [("=", equal, true), ("!=", unequal, false)] {
        with_equality_goal(
            domain,
            operator,
            operation,
            |goal, compiled, bounds, storage| {
                let handle = compiled.handle();
                let key = compiled
                    .context()
                    .wire_graph()
                    .key(&goal.origin().original().node_id, bounds, storage)
                    .expect("the original function also names the native callable");
                let selection = handle
                    .lookup_callable(handle.package_name(), &key, bounds, storage)
                    .expect("select that exact native callable");
                let environment = fsl_replay::ApplicationEnvironment::new(Default::default());

                for (right, expected) in [(left, equal_result), (different, !equal_result)] {
                    let mut registry = handle.registry();
                    let mut context = fsl_eval::context::EvalContext::route_root_with_owner(
                        bounds,
                        storage.clone(),
                    );
                    let native = registry
                        .begin_call_default(
                            &selection,
                            vec![value(left, bounds, storage), value(right, bounds, storage)],
                            &environment,
                            context.exec_mut(),
                        )
                        .expect("admit two original typed operands")
                        .run()
                        .expect("run native equality");
                    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(native))) =
                        native.outcome
                    else {
                        panic!(
                            "expected native Boolean for {domain} {operator}, got {:?}",
                            native.outcome
                        );
                    };
                    let Eval::Val(GoalValue::Truth(checked), ()) = evaluate_pair(
                        goal,
                        Eval::Val(value(left, bounds, storage), ()),
                        Eval::Val(value(right, bounds, storage), ()),
                    ) else {
                        panic!("expected checked truth for {domain} {operator}");
                    };
                    assert_eq!(checked, native);
                    assert_eq!(native, expected);
                }
            },
        );
    }
}

#[test]
#[trace("FSpec-FR-149-AC-1", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_string_equality_matches_native_without_unicode_normalization() {
    check_native_equality(
        "String",
        OperationId::StringEq,
        OperationId::StringNe,
        "é",
        "e\u{301}",
        |value, bounds, storage| Value::string(value, bounds, storage).unwrap(),
    );
}

#[test]
#[trace("FSpec-FR-149-AC-14", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_uuid_equality_matches_native_canonical_payloads() {
    check_native_equality(
        "UUID",
        OperationId::UuidEq,
        OperationId::UuidNe,
        "00112233-4455-6677-8899-aabbccddeeff",
        "00112233-4455-6677-8899-aabbccddeefe",
        |value, _, _| Value::Uuid(Uuid::from_canonical_text(value).unwrap()),
    );
}

#[test]
#[trace("FSpec-FR-149-AC-14", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_timestamp_equality_matches_native_nanoseconds() {
    check_native_equality(
        "Timestamp",
        OperationId::TimestampEq,
        OperationId::TimestampNe,
        "0",
        "1",
        |value, bounds, storage| {
            Value::Timestamp(Timestamp::from_canonical_text(value, bounds, storage).unwrap())
        },
    );
}

#[test]
#[trace("FSpec-FR-149-AC-1", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_bytes_equality_matches_native_octets() {
    check_native_equality(
        "Bytes",
        OperationId::BytesEq,
        OperationId::BytesNe,
        "ab",
        "ac",
        |value, bounds, storage| Value::bytes(value.as_bytes(), bounds, storage).unwrap(),
    );
}

#[test]
#[trace("FSpec-FR-322-AC-103", "FSpec-FR-840-AC-6")]
fn checked_bytes_concat_and_length_count_original_octets() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function probe using v(input: Bytes): Boolean pure { length(concat(input, input)) = 6 }
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_emitted_function_goal(
        compiled.package(),
        &package,
        RuleKind::Value,
        &bounds,
        &storage,
        |goal, _| {
            for operation in [OperationId::BytesLength, OperationId::BytesConcat] {
                assert!(goal.program().site_instructions().any(|instruction| {
                    matches!(instruction.operation(), Op::Apply(id)
                        if matches!(goal.program().law(*id), Some(Law::Catalog(law))
                            if law.operation() == operation))
                }));
            }
            for (octets, expected) in [([0, 0x80, 0xff].as_slice(), true), (&[0, 0xff], false)] {
                let result = goal
                    .evaluate(|_, _| {
                        Eval::Val(Value::bytes(octets, &bounds, &storage).unwrap(), ())
                    })
                    .unwrap();
                assert!(
                    matches!(result, Eval::Val(GoalValue::Truth(actual), ()) if actual == expected)
                );
            }
        },
    );
}

#[test]
#[trace("FSpec-FR-149-AC-1", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_json_object_equality_matches_native_nested_values() {
    check_native_equality(
        "JsonObject",
        OperationId::JsonObjectEq,
        OperationId::JsonObjectNe,
        r#"{"a":[{"n":1}],"z":true}"#,
        r#"{"a":[{"n":2}],"z":true}"#,
        |value, bounds, storage| {
            Value::JsonObject(
                filament_exact::JsonObject::from_json_text(value, bounds, storage).unwrap(),
            )
        },
    );
}
