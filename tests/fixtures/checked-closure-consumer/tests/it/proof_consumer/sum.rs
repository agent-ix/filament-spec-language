// SPDX-License-Identifier: AGPL-3.0-or-later

use super::*;
use filament_exact::{
    Decimal, IeeeFlag, IeeeValue, Refusal, RoundingMode, SemanticStop, Undefined,
};
use fsl_proof_ir::law::{Law, OperationId, ScalarObservation};
use fsl_proof_ir::term::Cause;

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6", "FSpec-FR-145-AC-14")]
fn generated_decimal_sum_locates_addition_loss_and_seed_failure() {
    let (bounds, storage) = execution();
    let source = r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type S = Decimal[0, 9000; 2, 3; nearest-even];
type N = Decimal[0, 9000; 2, 2; nearest-even];
function total using v(items: Sequence<S>[0, 3]): N pure { sum<N>(x in items: x) }
"#;
    let emitted = emit_typed_value_fixture(source, CheckMode::Kernel, None, &bounds, &storage);
    let CheckedPackageDispatchResult::AdmittedV2(package) = read_checked_package(
        emitted.package().bytes(),
        CheckedPackageReadLimits::bounded(),
        emitted.evidence(),
    ) else {
        panic!("strict read of the authored bounded Decimal Sum")
    };
    with_emitted_generated_goal(&emitted, &package, &bounds, &storage, |goal, _| {
        let program = goal.program();
        let sum = program.blocks()[program.entry().ordinal() as usize]
            .body()
            .iter()
            .find(|instruction| {
                let Op::Iterate(_, law) = instruction.operation() else {
                    return false;
                };
                matches!(program.law(*law), Some(Law::Catalog(law)) if law.operation() == OperationId::CollectionSumDecimal)
            })
            .expect("the checked sum uses Iterate");
        let [(body, _)] = sum.children() else {
            panic!("the checked sum has one body");
        };
        let body_site = program.blocks()[body.ordinal() as usize].exit().site();
        assert_ne!(sum.site(), body_site);

        let run = |inputs: &[Option<(i64, u32)>]| {
            let mut observed = Vec::new();
            let result = goal
                .evaluate_observing(
                    |_, site| {
                        let ValueType::Collection(source) = site.read().domain() else {
                            panic!("the argument has its original source collection type");
                        };
                        let values = inputs
                            .iter()
                            .map(|input| {
                                let Some((coefficient, scale)) = input else {
                                    return Value::UnavailableSequenceOccurrence;
                                };
                                Value::Decimal(
                                    Decimal::from_coefficient(
                                        Integer::from(*coefficient),
                                        *scale,
                                        &bounds,
                                        &storage,
                                    )
                                    .unwrap(),
                                )
                            })
                            .collect();
                        let filament_exact::Outcome::Completed(value) =
                            form_collection(source, values, &bounds, &storage)
                        else {
                            panic!("the source admits all summands at their original precision");
                        };
                        Eval::Val(value, ())
                    },
                    |site, loss| {
                        observed.push((site, loss));
                        Ok(())
                    },
                )
                .unwrap();
            (result, observed)
        };

        // 2.00 seeds the total without a loss. Adding 0.006 rounds 2.006 to 2.01.
        let (result, observed) = run(&[Some((200, 2)), Some((6, 3))]);
        let Eval::Val(GoalValue::Defined(Value::Decimal(total)), ()) = result else {
            panic!("the declared mode rounds the reached addition: {result:?}");
        };
        assert_eq!(
            total.representation().coefficient(),
            &Integer::from(201_i64)
        );
        assert_eq!(total.representation().scale(), 2);
        let [(site, ScalarObservation::DecimalLoss(loss))] = observed.as_slice() else {
            panic!("only the reached addition records one loss");
        };
        assert_eq!(*site, sum.site());
        assert_eq!(loss.exact_numerator(), &Integer::from(1003_i64));
        assert_eq!(
            loss.exact_denominator(&bounds, &storage).unwrap(),
            Integer::from(500_i64)
        );
        assert_eq!(loss.mode(), RoundingMode::NearestEven);

        // Seeding with 0.006 instead would require rounding, which a seed never does.
        let exact = Some((200, 2));
        for inputs in [[Some((6, 3)), exact], [Some((6, 3)), None]] {
            let (result, observed) = run(&inputs);
            assert!(matches!(result,
                Eval::Undefined(site, Cause::Semantic(_, SemanticStop::Undefined(Undefined::SumOutOfDomain)))
                    if site == body_site
            ));
            assert!(observed.is_empty());
        }
        for (position, inputs) in [(0, [None, exact]), (1, [exact, None])] {
            let (result, observed) = run(&inputs);
            assert!(matches!(result,
                Eval::Incomplete(site, Cause::UnavailableOccurrence(_, index))
                    if site == sum.site() && index == position
            ));
            assert!(observed.is_empty());
        }
    });
}

#[test]
#[trace("FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6", "FSpec-FR-145-AC-8")]
fn generated_ieee_sums_use_the_selected_profile_and_authored_rounding() {
    let (bounds, storage) = execution();
    for (family, operation, [positive_zero, negative_zero, one, small]) in [
        (
            "Float32",
            OperationId::CollectionSumFloat32,
            [
                IeeeValue::binary32(0),
                IeeeValue::binary32(0x8000_0000),
                IeeeValue::binary32(0x3f80_0000),
                IeeeValue::binary32(0x3300_0000),
            ],
        ),
        (
            "Float64",
            OperationId::CollectionSumFloat64,
            [
                IeeeValue::binary64(0),
                IeeeValue::binary64(0x8000_0000_0000_0000),
                IeeeValue::binary64(0x3ff0_0000_0000_0000),
                IeeeValue::binary64(0x3c30_0000_0000_0000),
            ],
        ),
    ] {
        for (annotation, strict) in [("[nearest-even]", false), ("", true)] {
            let source = format!(
                r#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
type N = {family}{annotation};
function total using v(items: Sequence<N>[0, 2]): N pure {{ sum<N>(x in items: x) }}
"#
            );
            let compiled = compile_fixture(&source, None, &bounds, &storage);
            let package = read_fixture(&compiled, None);
            with_witnessed_generated_goal(&compiled, &package, &bounds, &storage, |goal, _| {
                let program = goal.program();
                let sum = program.blocks()[program.entry().ordinal() as usize].body().iter()
                    .find(|instruction| {
                        let Op::Iterate(_, law) = instruction.operation() else { return false };
                        matches!(program.law(*law), Some(Law::Catalog(law)) if law.operation() == operation)
                    }).expect("the original checked width selects its sum law");
                let run = |inputs: &[IeeeValue]| {
                    let mut observed = Vec::new();
                    let result = goal
                        .evaluate_observing(
                            |_, site| {
                                let ValueType::Collection(source) = site.read().domain() else {
                                    panic!("the original argument is a sequence");
                                };
                                let filament_exact::Outcome::Completed(value) = form_collection(
                                    source,
                                    inputs.iter().copied().map(Value::Float).collect(),
                                    &bounds,
                                    &storage,
                                ) else {
                                    panic!("the typed source admits the IEEE inputs");
                                };
                                Eval::Val(value, ())
                            },
                            |site, observation| {
                                observed.push((site, observation));
                                Ok(())
                            },
                        )
                        .unwrap();
                    (result, observed)
                };

                for (inputs, expected) in [
                    (&[][..], positive_zero),
                    (&[negative_zero][..], negative_zero),
                ] {
                    let (result, observed) = run(inputs);
                    assert!(
                        matches!(result, Eval::Val(GoalValue::Defined(Value::Float(actual)), ()) if actual == expected)
                    );
                    assert!(observed.is_empty());
                }

                let (result, observed) = run(&[one, small]);
                if strict {
                    let Eval::Refused(
                        site,
                        Cause::Semantic(
                            _,
                            SemanticStop::Refused(Refusal::IeeeNotExact { target, would_be }),
                        ),
                    ) = result
                    else {
                        panic!("the original exact mode must refuse: {result:?}");
                    };
                    assert_eq!(site, sum.site());
                    assert_eq!(target, one.width());
                    assert_eq!(would_be.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
                    assert!(observed.is_empty());
                } else {
                    assert!(
                        matches!(result, Eval::Val(GoalValue::Defined(Value::Float(actual)), ()) if actual == one)
                    );
                    let [(site, ScalarObservation::IeeeFlags(flags))] = observed.as_slice() else {
                        panic!("one reached inexact addition: {observed:?}");
                    };
                    assert_eq!(*site, sum.site());
                    assert_eq!(flags.iter().collect::<Vec<_>>(), [IeeeFlag::Inexact]);
                }
            });
        }
    }
}
