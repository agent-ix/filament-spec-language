// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked collection applications use the same primitive owner as native evaluation.

use super::*;
use fsl_proof_ir::term::Cause;

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_drop_first_keeps_the_native_survivor_order_and_bound() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function tail using v(items: Sequence<Boolean>[0, 3]): Sequence<Boolean>[0, 2] pure {
    dropFirst(items)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        for (items, expected) in [
            (&[][..], &[][..]),
            (&[true, false, true][..], &[false, true][..]),
        ] {
            let result = goal
                .evaluate(|_, site| {
                    let ValueType::Collection(domain) = site.read().domain() else {
                        panic!("the original argument must be a sequence");
                    };
                    let filament_exact::Outcome::Completed(argument) = form_collection(
                        domain,
                        items.iter().copied().map(Value::Boolean).collect(),
                        &bounds,
                        &storage,
                    ) else {
                        panic!("argument must admit at its original bound");
                    };
                    Eval::Val(argument, ())
                })
                .unwrap();
            let Eval::Val(GoalValue::Defined(Value::Collection(value)), ()) = result else {
                panic!("tail must complete with a sequence");
            };
            assert_eq!(value.elements().len(), expected.len());
            assert!(value.elements().iter().zip(expected).all(
                |(item, expected)| matches!(item, Value::Boolean(actual) if actual == expected)
            ));
            assert_eq!(value.collection_type().bound().unwrap().maximum(), 2);
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_remove_one_preserves_the_first_match_and_unavailable_position() {
    use fsl_proof_ir::term::Cause;

    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function removeFalse using v(items: Sequence<Boolean>[0, 3]): Sequence<Boolean>[0, 3] pure {
    removeOne(items, false)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let evaluate = |values: Vec<Value>| {
            let mut values = Some(values);
            goal.evaluate(|_, site| {
                let ValueType::Collection(domain) = site.read().domain() else {
                    panic!("the original argument must be a sequence");
                };
                let filament_exact::Outcome::Completed(argument) =
                    form_collection(domain, values.take().unwrap(), &bounds, &storage)
                else {
                    panic!("the original sequence admits unavailable observations");
                };
                Eval::Val(argument, ())
            })
            .unwrap()
        };
        let after_match = evaluate(vec![
            Value::Boolean(false),
            Value::UnavailableSequenceOccurrence,
            Value::Boolean(false),
        ]);
        let Eval::Val(GoalValue::Defined(Value::Collection(survivors)), ()) = after_match else {
            panic!("the first match must stop the search");
        };
        assert!(matches!(
            survivors.elements(),
            [Value::UnavailableSequenceOccurrence, Value::Boolean(false)]
        ));
        let before_match = evaluate(vec![
            Value::Boolean(true),
            Value::UnavailableSequenceOccurrence,
            Value::Boolean(false),
        ]);
        assert!(matches!(
            before_match,
            Eval::Incomplete(site, Cause::UnavailableOccurrence(_, 1))
                if site == goal.site()
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_sum_uses_the_exact_native_accumulator() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type Total = Integer;
function total using v(items: Sequence<Integer>[0, 3]): Integer pure {
    sum<Total>(element in items: element)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        for (items, expected) in [(&[][..], 0_i64), (&[7_i64, -3, 7][..], 11)] {
            let evaluated = goal
                .evaluate(|_, site| {
                    let ValueType::Collection(domain) = site.read().domain() else {
                        panic!("the original input is a sequence");
                    };
                    let filament_exact::Outcome::Completed(argument) = form_collection(
                        domain,
                        items
                            .iter()
                            .map(|value| Value::Integer(Integer::from(*value)))
                            .collect(),
                        &bounds,
                        &storage,
                    ) else {
                        panic!("the input sequence is admitted");
                    };
                    Eval::Val(argument, ())
                })
                .unwrap();
            assert!(
                matches!(evaluated, Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == Integer::from(expected))
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_map_returns_each_reached_element_in_order() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function invert using v(items: Sequence<Boolean>[0, 3]): Sequence<Boolean>[0, 3] pure {
    map(element in items: not element)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let actual = goal
            .evaluate(|_, site| {
                let ValueType::Collection(domain) = site.read().domain() else {
                    panic!("the original input is a sequence");
                };
                let filament_exact::Outcome::Completed(value) = form_collection(
                    domain,
                    vec![
                        Value::Boolean(true),
                        Value::Boolean(false),
                        Value::Boolean(true),
                    ],
                    &bounds,
                    &storage,
                ) else {
                    panic!("the fixture sequence is admitted");
                };
                Eval::Val(value, ())
            })
            .unwrap();
        let Eval::Val(GoalValue::Defined(Value::Collection(result)), ()) = actual else {
            panic!("map must produce a completed checked collection");
        };
        assert!(matches!(
            result.elements(),
            [
                Value::Boolean(false),
                Value::Boolean(true),
                Value::Boolean(false)
            ]
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_quantifier_repeats_the_body_and_short_circuits_before_a_stop() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
profile divLaw = "filament.value.integer-division.truncating/v1";
function allPositive using v(items: Sequence<Integer>[0, 4]): Boolean pure {
    forall(element in items: if element < 0 then false else 8 div element > 0)
}
"#;
    let emitted = emit_typed_value_fixture(
        source,
        CheckMode::Kernel,
        Some(DefinitionRole::IntegerDivisionTruncating),
        &bounds,
        &storage,
    );
    let CheckedPackageDispatchResult::AdmittedV2(package) = read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) else {
        panic!("the original kernel quantifier fixture admits");
    };
    with_emitted_generated_goal(&emitted, &package, &bounds, &storage, |goal, _| {
        let program = goal.program();
        let iteration = program
            .blocks()
            .iter()
            .flat_map(|block| block.body())
            .find(|instruction| matches!(instruction.operation(), Op::Iterate(_, _)))
            .expect("the original forall has one checked iteration");
        let Op::Iterate(bound, law) = iteration.operation() else {
            unreachable!()
        };
        assert_eq!(program.bound(bound.ordinal()).unwrap().0, *bound);
        assert!(
            matches!(program.law(*law), Some(fsl_proof_ir::law::Law::Catalog(law))
            if law.collection_visit() == Some(fsl_proof_ir::law::CollectionVisit::Forall))
        );
        let [(body, captures)] = iteration.children() else {
            panic!("one explicitly bound query body");
        };
        let params = program.blocks()[body.ordinal() as usize].params();
        assert_eq!(params.len(), captures.len() + 1);
        assert!(params.last().unwrap().0.site().is_none());

        let read = program
            .site_instructions()
            .find(|instruction| matches!(instruction.operation(), Op::Read))
            .unwrap();
        let ValueType::Collection(domain) = read.site().unwrap().read().domain() else {
            panic!("the parameter has its declared collection type");
        };
        for (items, expected) in [
            (&[][..], Some(true)),
            (&[2_i64, 1][..], Some(true)),
            (&[2, -1, 0][..], Some(false)),
            (&[2, 0, -1][..], None),
        ] {
            let filament_exact::Outcome::Completed(argument) = form_collection(
                domain,
                items
                    .iter()
                    .map(|value| Value::Integer(Integer::from(*value)))
                    .collect(),
                &bounds,
                &storage,
            ) else {
                panic!("fixture collection must admit")
            };
            let result = goal
                .evaluate(|_, _| Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ()))
                .unwrap();
            match expected {
                Some(expected) => assert!(
                    matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(actual)), ()) if actual == expected)
                ),
                None => assert!(
                    matches!(result, Eval::Undefined(reached, _) if reached != iteration.site())
                ),
            }
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_sequence_literal_preserves_the_original_operand_order() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function threeItems using v(item: Boolean): Sequence<Boolean>[3, 3] pure {
    sequence[item, false, item]
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let program = goal.program();
        let constructor = program
            .site_instructions()
            .find(|instruction| {
                matches!(
                    instruction.operation(),
                    Op::Apply(id) if matches!(
                        program.law(*id),
                        Some(fsl_proof_ir::law::Law::Catalog(law))
                            if law.operation() == fsl_proof_ir::law::OperationId::CollectionSequence
                    )
                )
            })
            .expect("the original sequence application");
        let [first, _, third] = constructor.inputs() else {
            panic!("the original sequence has three ordered operands");
        };
        assert_eq!(first, third);
        let ValueType::Collection(target) = constructor.site().unwrap().read().domain() else {
            panic!("the sequence retains its checked result type");
        };
        let native =
            fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
        let Eval::Val(GoalValue::Defined(result), ()) = goal
            .evaluate(|_, _| Eval::Val(Value::Boolean(true), ()))
            .unwrap()
        else {
            panic!("the original sequence must complete");
        };
        let expected = fsl_eval::value::collections::literal(
            target,
            vec![
                Value::Boolean(true),
                Value::Boolean(false),
                Value::Boolean(true),
            ],
            &native,
        )
        .unwrap();
        for value in [result, expected] {
            let Value::Collection(value) = value else {
                panic!("expected a Sequence");
            };
            assert!(matches!(
                value.elements(),
                [
                    Value::Boolean(true),
                    Value::Boolean(false),
                    Value::Boolean(true)
                ]
            ));
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_size_matches_native_members_in_each_collection_kind() {
    let (bounds, storage) = execution();
    let native = fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
    for (kind, cardinality) in [
        ("Sequence", 2_usize),
        ("Set", 1),
        ("Bag", 2),
        ("OrderedSet", 1),
    ] {
        let source = format!(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function cardinality using v(items: {kind}<Boolean>[0, 3]): Integer pure {{ size(items) }}"
        );
        let compiled = compile_fixture(&source, None, &bounds, &storage);
        let package = read_fixture(&compiled, None);
        with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
            let read = goal
                .program()
                .site_instructions()
                .find(|instruction| matches!(instruction.operation(), Op::Read))
                .expect("original checked collection input");
            let ValueType::Collection(domain) = read.site().unwrap().read().domain() else {
                panic!("the checked input must retain its collection domain");
            };
            assert!(goal.program().bounds().sizes().is_empty());
            let (bound, size) = goal
                .program()
                .bound(0)
                .expect("the original collection bound");
            assert_eq!(bound.ordinal(), 0);
            assert_eq!(size, Size::Finite(domain.bound().unwrap()));
            let formed = filament_exact::form_collection(
                domain,
                vec![Value::Boolean(true), Value::Boolean(true)],
                &bounds,
                &storage,
            );
            let filament_exact::Outcome::Completed(Value::Collection(collection)) = formed else {
                panic!("the fixture's duplicate input forms an admitted {kind}");
            };
            let Value::Integer(expected) =
                fsl_eval::value::collections::size(&collection, &native).unwrap()
            else {
                panic!("native cardinality is an integer");
            };
            assert_eq!(expected, filament_exact::Integer::from(cardinality));
            let argument = Value::Collection(collection);
            let result = goal
                .evaluate(|_, _| Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ()))
                .unwrap();
            assert!(
                matches!(result, Eval::Val(GoalValue::Defined(Value::Integer(value)), ()) if value == expected)
            );
        });
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_contains_matches_native_with_repeated_members() {
    let (bounds, storage) = execution();
    let native = fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function hasTrue using v(items: Bag<Boolean>[0, 3]): Boolean pure { contains(items, true) }
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let input = goal
            .program()
            .site_instructions()
            .find(|instruction| matches!(instruction.operation(), Op::Read))
            .expect("original checked bag input");
        let ValueType::Collection(domain) = input.site().unwrap().read().domain() else {
            panic!("the checked input must retain its bag domain");
        };
        for present in [false, true] {
            let formed = filament_exact::form_collection(
                domain,
                vec![
                    Value::Boolean(false),
                    Value::Boolean(false),
                    Value::Boolean(present),
                ],
                &bounds,
                &storage,
            );
            let filament_exact::Outcome::Completed(Value::Collection(collection)) = formed else {
                panic!("the fixture's duplicate input forms an admitted bag");
            };
            let native =
                fsl_eval::value::collections::contains(&Value::Boolean(true), &collection, &native)
                    .unwrap();
            assert!(
                matches!(native, fsl_eval::value::collections::OrderedMemberScan::Complete(index) if index.is_some() == present)
            );
            let argument = Value::Collection(collection);
            let evaluated = goal
                .evaluate(|_, _| Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ()))
                .unwrap();
            assert!(
                matches!(evaluated, Eval::Val(GoalValue::Defined(Value::Boolean(result)), ()) if result == present)
            );
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_contains_stops_before_a_later_match() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function hasTrue using v(items: Sequence<Boolean>[0, 3]): Boolean pure { contains(items, true) }
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let evaluate = |values: Vec<Value>| {
            let mut values = Some(values);
            goal.evaluate(|_, site| {
                let ValueType::Collection(domain) = site.read().domain() else {
                    panic!("the original argument must be a sequence");
                };
                let filament_exact::Outcome::Completed(argument) =
                    form_collection(domain, values.take().unwrap(), &bounds, &storage)
                else {
                    panic!("the original sequence admits unavailable observations");
                };
                Eval::Val(argument, ())
            })
            .unwrap()
        };
        assert!(matches!(
            evaluate(vec![
                Value::Boolean(true),
                Value::UnavailableSequenceOccurrence
            ]),
            Eval::Val(GoalValue::Defined(Value::Boolean(true)), ())
        ));
        assert!(matches!(
            evaluate(vec![
                Value::Boolean(false),
                Value::UnavailableSequenceOccurrence,
                Value::Boolean(true),
            ]),
            Eval::Incomplete(site, Cause::UnavailableOccurrence(_, 1)) if site == goal.site()
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_conversion_preserves_native_order_and_duplicate_removal() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function collectUnique using v(items: Sequence<Boolean>[0, 3]): OrderedSet<Boolean>[0, 3] pure {
    convert<OrderedSet<Boolean>[0, 3]>(items)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let input = goal
            .program()
            .site_instructions()
            .find(|instruction| matches!(instruction.operation(), Op::Read))
            .expect("original checked sequence input");
        let ValueType::Collection(domain) = input.site().unwrap().read().domain() else {
            panic!("the checked input must retain its sequence domain");
        };
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        let ValueType::Collection(target) = target else {
            panic!("the checked result must retain its ordered set domain");
        };
        let formed = filament_exact::form_collection(
            domain,
            vec![
                Value::Boolean(true),
                Value::Boolean(false),
                Value::Boolean(true),
            ],
            &bounds,
            &storage,
        );
        let filament_exact::Outcome::Completed(Value::Collection(collection)) = formed else {
            panic!("the fixture's repeated input must form an admitted sequence");
        };
        let context =
            fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
        let (native, _) =
            fsl_eval::value::collections::convert(target, &collection, false, &context).unwrap();
        let Value::Collection(native) = native else {
            panic!("native conversion must retain a collection");
        };
        let argument = Value::Collection(collection);
        let Eval::Val(GoalValue::Defined(Value::Collection(result)), ()) = goal
            .evaluate(|_, _| Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ()))
            .unwrap()
        else {
            panic!("the checked conversion must complete with its collection value");
        };
        assert!(matches!(
            result.elements(),
            [Value::Boolean(true), Value::Boolean(false)]
        ));
        assert_eq!(native.collection_type(), result.collection_type());
        assert!(matches!(
            native.elements(),
            [Value::Boolean(true), Value::Boolean(false)]
        ));
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_collection_flatten_matches_the_native_nested_domain() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function joinItems using v(items: Sequence<Sequence<Boolean>[0, 3]>[0, 3]): Sequence<Boolean>[0, 9] pure {
    flatten(items)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
        let input = goal
            .program()
            .site_instructions()
            .find(|instruction| matches!(instruction.operation(), Op::Read))
            .expect("original checked sequence input");
        let ValueType::Collection(outer) = input.site().unwrap().read().domain() else {
            panic!("the checked input must retain its outer sequence domain");
        };
        let ValueType::Collection(inner) = outer.element() else {
            panic!("the checked input must retain its inner sequence domain");
        };
        let form = |domain: &filament_exact::CollectionType, items| {
            let filament_exact::Outcome::Completed(value) =
                filament_exact::form_collection(domain, items, &bounds, &storage)
            else {
                panic!("every fixture collection must admit at its checked type");
            };
            value
        };
        let argument = form(
            outer,
            vec![
                form(inner, vec![Value::Boolean(true), Value::Boolean(false)]),
                form(inner, Vec::new()),
                form(inner, vec![Value::Boolean(true)]),
            ],
        );
        let Value::Collection(input) = &argument else {
            panic!("the formed argument must be a collection");
        };
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        let context =
            fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
        let native = fsl_eval::value::collections::flatten(target, input, &context).unwrap();
        let Value::Collection(native) = native else {
            panic!("native flatten must retain a collection");
        };
        let Eval::Val(GoalValue::Defined(Value::Collection(result)), ()) = goal
            .evaluate(|_, _| Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ()))
            .unwrap()
        else {
            panic!("the checked flatten must complete with its collection value");
        };
        let values = |collection: &filament_exact::CollectionValue| {
            collection
                .elements()
                .iter()
                .map(|item| match item {
                    Value::Boolean(value) => *value,
                    other => {
                        panic!("the checked inner domain must retain Boolean values: {other:?}")
                    }
                })
                .collect::<Vec<_>>()
        };
        assert_eq!(values(&result), [true, false, true]);
        assert_eq!(values(&result), values(&native));
        assert_eq!(result.collection_type(), native.collection_type());
    });
}
