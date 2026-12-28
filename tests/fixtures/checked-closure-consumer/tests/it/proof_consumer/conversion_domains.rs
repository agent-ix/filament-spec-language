// SPDX-License-Identifier: AGPL-3.0-or-later
//! Authored numeric domains reach the same checked proof Program.

use super::chained_conversion::{ConversionDomains, ConversionMember};
use super::*;
use filament_eval::FamilyOutcome;
use filament_exact::{
    IeeeExactLoss, IeeeFlag, IeeeValue, Outcome, Rational, Refusal, RoundingMode, SemanticStop,
    Stop, Undefined,
};
use filament_semantic_value::loss::ValueLoss;
use fsl_proof_ir::law::{Law, OperationId, ScalarObservation};
use fsl_proof_ir::term::{Cause, LawId, SiteId};

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn authored_rational_narrowing_keeps_its_original_domain_and_refusal() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function narrow using v(input: Rational[-20,20;1,20]): Rational[0,10;1,10] pure {
    convert<Rational[0,10;1,10]>(input)
}
"#;
    let package = compile_typed_value_fixture(source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        let ValueType::Rational(domain) = target else {
            panic!("the original goal must retain its authored rational bounds");
        };
        for (numerator, denominator, completed) in [
            (-6_i64, -4_i64, true),
            (11, 1, false),
            (1, 11, false),
            (-1, 1, false),
        ] {
            let value = || {
                Rational::from_parts(&numerator.into(), &denominator.into(), &bounds, &storage)
                    .unwrap()
            };
            let result = goal
                .evaluate(|_, _| Eval::Val(Value::Rational(value()), ()))
                .unwrap();
            if completed {
                assert!(
                    matches!(result, Eval::Val(GoalValue::Defined(Value::Rational(result)), ()) if result == value())
                );
            } else {
                assert!(matches!(result,
                    Eval::Refused(site, Cause::Semantic(_, SemanticStop::Refused(Refusal::RationalOutOfDomain { target })))
                    if site == goal.site() && &*target == domain
                ));
            }
        }
    });
}

fn check_native_conversion(
    signature_and_body: &str,
    operation: OperationId,
    arguments: Vec<(Value, ExpectedConversion)>,
) {
    let (bounds, storage) = execution();
    let source = format!(
        r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function convert_value using v{signature_and_body}
"#
    );
    let compiled = compile_fixture(&source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    let handle = compiled.handle();
    let environment = fsl_replay::ApplicationEnvironment::new(Default::default());
    with_native_conversion_goal(
        compiled.package(),
        &package,
        operation,
        &bounds,
        &storage,
        |goal, binder| {
            let conversion = goal
                .program()
                .site_instructions()
                .find_map(|instruction| {
                    let Op::Apply(law) = instruction.operation() else {
                        return None;
                    };
                    let Some(Law::Catalog(catalog)) = goal.program().law(*law) else {
                        return None;
                    };
                    (catalog.operation() == operation).then_some((instruction, *law))
                })
                .expect("the Program retains the authored conversion");
            let (instruction, law) = conversion;
            assert!(instruction.checked_application().is_some());
            assert_eq!(instruction.inputs().len(), 1);

            let key = compiled
                .context()
                .wire_graph()
                .key(&goal.origin().original().node_id, &bounds, &storage)
                .expect("the same authored function has an executable identity");
            let selection = handle
                .lookup_callable(handle.package_name(), &key, &bounds, &storage)
                .expect("select the original native callable");
            for (argument, expected) in arguments {
                let mut registry = handle.registry();
                let mut context =
                    fsl_eval::context::EvalContext::route_root_with_owner(&bounds, storage.clone());
                let native = registry
                    .begin_call_default(
                        &selection,
                        vec![argument.checked_copy(&bounds, &storage).unwrap()],
                        &environment,
                        context.exec_mut(),
                    )
                    .expect("admit the argument to the original callable")
                    .run()
                    .expect("run native evaluation");
                let native_events = native
                    .losses
                    .into_iter()
                    .map(|entry| match entry.loss {
                        ValueLoss::IeeeFlags(flags) => ScalarObservation::IeeeFlags(flags),
                        ValueLoss::IeeeExact(loss) => ScalarObservation::IeeeExactLoss(loss),
                        other => panic!("unexpected conversion observation: {other:?}"),
                    })
                    .collect::<Vec<_>>();
                let mut checked_events = Vec::new();
                let checked = goal
                    .evaluate_observing(
                        |_, site| {
                            assert_eq!(site.read().binding().unwrap().target(), binder);
                            Eval::Val(argument.checked_copy(&bounds, &storage).unwrap(), ())
                        },
                        |site, observation| {
                            assert_eq!(site, instruction.id());
                            checked_events.push(observation);
                            Ok(())
                        },
                    )
                    .expect("evaluate the original checked conversion");
                assert_eq!(checked_events, native_events);
                expected.check(
                    native.outcome,
                    checked,
                    &native_events,
                    (instruction.id(), law),
                );
            }
        },
    );
}

fn with_native_conversion_goal(
    emitted: &fsl_replay::EmittedUnit,
    package: &CheckedPackageV2,
    operation: OperationId,
    bounds: &filament_exact::Bounds,
    storage: &StorageBudget,
    check: impl FnOnce(Goal<'_, '_>, &filament_contract_model::CheckedNodeId),
) {
    if operation != OperationId::RationalNarrow {
        return with_emitted_generated_goal(emitted, package, bounds, storage, check);
    }
    use fsl_package::{EvaluationWitnessSupplier, SourceWitnessSupplier};

    let function = package
        .resolved_graph()
        .nodes
        .iter()
        .find(|node| {
            matches!(
                package.node_kind(&node.node_id),
                Some(CheckedNodeKind::Function(_))
            )
        })
        .unwrap();
    let declaration = function
        .occurrences
        .iter()
        .find(|row| row.role == CheckedOccurrenceRole::Declaration)
        .unwrap();
    let original = Occurrence::from_checked(package, &function.node_id, declaration).unwrap();
    let invocation = Invocation::<(), ()>::InputsOnly;
    let census = original_reads(
        MemberOrigin::Function(original),
        RuleKind::Function,
        original,
        &invocation,
        bounds,
        storage,
    )
    .unwrap();
    let binding = census.bindings().next().unwrap();
    let condition = census.condition();
    let CheckedTerm::Application { arguments, .. } =
        package.term(condition.type_subject()).unwrap()
    else {
        panic!("expected the original let application");
    };
    let [CheckedTerm::Binding {
        binder: Some(local),
        value,
        ..
    }, _] = arguments.as_slice()
    else {
        panic!("expected the original annotated initializer");
    };
    let intermediate = match value.as_ref() {
        CheckedTerm::Reference { target } => target,
        CheckedTerm::Literal { type_id, .. } => type_id,
        _ => panic!("expected a checked Rational literal initializer"),
    };
    let identities = SourceWitnessSupplier::new(emitted.shared_emission())
        .supply(package, bounds, storage)
        .unwrap()
        .identities
        .unwrap();
    let project = |subject| {
        package
            .project_exact_type_bounded(subject, &identities, bounds, storage)
            .unwrap()
    };
    let loan = project(intermediate);
    let annotated = project(local);
    assert!(matches!(loan.value_type(), ValueType::Rational(_)));
    assert!(loan
        .value_type()
        .try_eq_bounded(annotated.value_type(), bounds, storage)
        .unwrap());
    let input = project(binding.target());
    let output = project(condition.type_subject());
    let job = ConversionMember {
        original,
        declarations: ConversionDomains {
            package,
            intermediate,
            loan: loan.value_type(),
            identities: &identities,
        },
        bounds: Bounds::admit(Box::new([]), Box::new([]), 0, None).unwrap(),
        reads: [
            binding.project(input.value_type()).unwrap(),
            ReadSite::project(
                original,
                condition.phase(),
                0,
                condition.path(),
                output.value_type(),
            ),
        ],
        invocation,
    };
    let prepared = prepare_member(&job, bounds, storage).unwrap();
    check(prepared.program().goals().next().unwrap(), binding.target());
}

#[derive(Debug)]
enum ExpectedConversion {
    Float(IeeeValue, Option<IeeeFlag>),
    Rational(i64, i64, Option<IeeeExactLoss>),
    NonFinite,
    RationalOutOfDomain,
}

impl ExpectedConversion {
    fn check(
        self,
        native: FamilyOutcome<Value>,
        checked: Eval<GoalValue, ()>,
        native_events: &[ScalarObservation],
        reached: (SiteId, LawId),
    ) {
        match (self, native, checked) {
            (
                ExpectedConversion::Float(expected, flags),
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Float(native))),
                Eval::Val(GoalValue::Defined(Value::Float(checked)), ()),
            ) => {
                assert_eq!(checked, native);
                assert_eq!(native, expected);
                if let Some(expected) = flags {
                    let [ScalarObservation::IeeeFlags(flags)] = native_events else {
                        panic!("the native conversion must report its IEEE flags");
                    };
                    assert_eq!(flags.iter().collect::<Vec<_>>(), [expected]);
                } else {
                    assert!(native_events.is_empty());
                }
            }
            (
                ExpectedConversion::Rational(numerator, denominator, loss),
                FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(native))),
                Eval::Val(GoalValue::Defined(Value::Rational(checked)), ()),
            ) => {
                assert_eq!(checked, native);
                assert_eq!(native.numerator(), &Integer::from(numerator));
                assert_eq!(native.denominator(), &Integer::from(denominator));
                assert_eq!(
                    native_events,
                    loss.map(ScalarObservation::IeeeExactLoss).as_slice()
                );
            }
            (
                ExpectedConversion::NonFinite,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(native))),
                Eval::Undefined(site, Cause::Semantic(reached_law, checked)),
            ) => {
                assert_eq!((site, reached_law), reached);
                assert_eq!(checked, native);
                assert_eq!(native, SemanticStop::Undefined(Undefined::IeeeNotFinite));
                assert!(native_events.is_empty());
            }
            (
                ExpectedConversion::RationalOutOfDomain,
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(native))),
                Eval::Refused(site, Cause::Semantic(reached_law, checked)),
            ) => {
                assert_eq!((site, reached_law), reached);
                assert_eq!(checked, native);
                assert!(matches!(
                    native,
                    SemanticStop::Refused(Refusal::IeeeRationalOutOfDomain { .. })
                ));
                assert!(native_events.is_empty());
            }
            (expected, native, checked) => {
                panic!("expected {expected:?}, native {native:?}, checked {checked:?}")
            }
        }
    }
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_ieee_width_and_exact_operand_conversions_match_native() {
    use ExpectedConversion::Float;
    use IeeeValue as F;

    check_native_conversion(
        "(input: Float64[nearest-even]): Float32[nearest-even] pure {
            convert<Float32[nearest-even]>(input)
        }",
        OperationId::IeeeToFloat32,
        vec![
            (
                Value::Float(F::binary64(0x3ff0_0000_1000_0000)),
                Float(F::binary32(0x3f80_0000), Some(IeeeFlag::Inexact)),
            ),
            (
                Value::Float(F::binary64(0x8000_0000_0000_0000)),
                Float(F::binary32(0x8000_0000), None),
            ),
        ],
    );
    check_native_conversion(
        "(input: Float32[nearest-even]): Float64[nearest-even] pure {
            convert<Float64[nearest-even]>(input)
        }",
        OperationId::IeeeToFloat64,
        vec![
            (
                Value::Float(F::binary32(0x8000_0000)),
                Float(F::binary64(0x8000_0000_0000_0000), None),
            ),
            (
                Value::Float(F::binary32(0x7f80_0001)),
                Float(F::binary64(0x7ff8_0000_0000_0001), Some(IeeeFlag::Invalid)),
            ),
        ],
    );
    check_native_conversion(
        "(input: Integer): Float32[toward-zero] pure { convert<Float32[toward-zero]>(input) }",
        OperationId::IeeeFromExact,
        vec![(
            Value::Integer(Integer::from(16_777_217_i64)),
            Float(F::binary32(0x4b80_0000), Some(IeeeFlag::Inexact)),
        )],
    );
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_ieee_to_rational_matches_native_losses_and_reached_faults() {
    use ExpectedConversion::{NonFinite, Rational, RationalOutOfDomain};

    check_native_conversion(
        "(input: Float64[nearest-even]): Rational[-100,100;1,16] pure {
            convert<Rational[-100,100;1,16]>(input)
        }",
        OperationId::IeeeToRational,
        [
            (0x3ff8_0000_0000_0000, Rational(3, 2, None)),
            (
                0x8000_0000_0000_0000,
                Rational(0, 1, Some(IeeeExactLoss::NegativeZeroSign)),
            ),
            (0x7ff0_0000_0000_0000, NonFinite),
            (0x4060_0000_0000_0000, RationalOutOfDomain),
        ]
        .into_iter()
        .map(|(bits, expected)| (Value::Float(IeeeValue::binary64(bits)), expected))
        .collect(),
    );
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn original_rational_narrowing_matches_native_for_a_proved_source_value() {
    check_native_conversion(
        "(unused: Boolean): Rational[0,10;1,10] pure {
            let x: Rational[-20,20;1,20] = rational(-6,-4) in convert<Rational[0,10;1,10]>(x)
        }",
        OperationId::RationalNarrow,
        vec![(
            Value::Boolean(false),
            ExpectedConversion::Rational(3, 2, None),
        )],
    );
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn authored_float_rounding_preserves_exact_to_ieee_flags() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function rounded using v(input: Integer): Float32[toward-zero] pure {
    convert<Float32[toward-zero]>(input)
}
"#;
    let compiled = compile_fixture(source, None, &bounds, &storage);
    let package = read_fixture(&compiled, None);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        let target = goal.program().site(goal.site()).unwrap().read().domain();
        assert!(
            matches!(target, ValueType::Float(ty) if ty.rounding() == RoundingMode::TowardZero)
        );
        let mut events = Vec::new();
        let result = goal
            .evaluate_observing(
                |_, _| Eval::Val(Value::Integer(Integer::from(16_777_217_i64)), ()),
                |site, observation| {
                    events.push((site, observation));
                    Ok(())
                },
            )
            .unwrap();
        assert!(
            matches!(result, Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value == IeeeValue::binary32(0x4b80_0000))
        );
        let [(site, ScalarObservation::IeeeFlags(flags))] = events.as_slice() else {
            panic!("the inexact conversion must report the reached original flag");
        };
        assert_eq!(*site, goal.site());
        assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
    });
}
