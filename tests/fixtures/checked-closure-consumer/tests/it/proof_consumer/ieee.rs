// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original checked IEEE definitions, operands, modes and observations.

use super::*;
use filament_exact::{IeeeFlag, IeeeValue};
use fsl_proof_ir::law::{Law, OperationId, ScalarObservation};

fn with_ieee_goal(
    parameters: &str,
    result: &str,
    expression: &str,
    operation: OperationId,
    check: impl FnOnce(Goal<'_, '_>),
) {
    let (bounds, storage) = execution();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function probe using v({parameters}): {result} pure {{ {expression} }}\n"
    );
    // Checking selects the IEEE law from the declared float types.
    let package = compile_typed_value_fixture(&source, CheckMode::Kernel, None, &bounds, &storage);
    with_generated_scalar_goal(&package, &bounds, &storage, |goal, _| {
        assert!(goal
            .program()
            .laws()
            .iter()
            .any(|law| matches!(law, Law::Catalog(law) if law.operation() == operation)));
        check(goal);
    });
}

fn evaluate(goal: Goal<'_, '_>, operands: &[IeeeValue]) -> (Eval<GoalValue, ()>, Vec<IeeeFlag>) {
    let (parameters, _) = checked_function_parts(&goal.origin().original().body).unwrap();
    let mut observed = Vec::new();
    let result = goal
        .evaluate_observing(
            |_, site| {
                let binding = site
                    .read()
                    .binding()
                    .expect("one original function parameter");
                let index = parameters.iter().position(|parameter| {
                matches!(parameter, CheckedTerm::Reference { target } if target == binding.target())
            }).expect("the original binding is in the source parameter list");
                Eval::Val(Value::Float(operands[index]), ())
            },
            |site, observation| {
                assert_eq!(site, goal.site());
                let ScalarObservation::IeeeFlags(flags) = observation else {
                    panic!("the reached IEEE operation only emits flags");
                };
                observed.extend(flags.iter());
                Ok(())
            },
        )
        .unwrap();
    (result, observed)
}

fn assert_float(
    goal: Goal<'_, '_>,
    operands: &[IeeeValue],
    expected: IeeeValue,
    flags: &[IeeeFlag],
) {
    let (result, observed) = evaluate(goal, operands);
    assert!(
        matches!(result, Eval::Val(GoalValue::Defined(Value::Float(value)), ()) if value == expected)
    );
    assert_eq!(observed, flags);
}

#[test]
#[trace("FR-397-AC-4", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_ieee_arithmetic_preserves_width_order_rounding_and_reached_flags() {
    for (expression, single, double, expected) in [
        (
            "a + b",
            OperationId::IeeeFloat32Add,
            OperationId::IeeeFloat64Add,
            Some(5.0),
        ),
        (
            "a - b",
            OperationId::IeeeFloat32Sub,
            OperationId::IeeeFloat64Sub,
            Some(-1.0),
        ),
        (
            "a * b",
            OperationId::IeeeFloat32Mul,
            OperationId::IeeeFloat64Mul,
            Some(6.0),
        ),
        (
            "a / b",
            OperationId::IeeeFloat32Div,
            OperationId::IeeeFloat64Div,
            None,
        ),
    ] {
        for (float, operation, value) in [
            (
                "Float32[nearest-even]",
                single,
                (|value: f64| IeeeValue::binary32((value as f32).to_bits()))
                    as fn(f64) -> IeeeValue,
            ),
            (
                "Float64[nearest-even]",
                double,
                (|value: f64| IeeeValue::binary64(value.to_bits())) as fn(f64) -> IeeeValue,
            ),
        ] {
            with_ieee_goal(
                &format!("a: {float}, b: {float}"),
                float,
                expression,
                operation,
                |goal| {
                    if let Some(expected) = expected {
                        assert_float(goal, &[value(2.0), value(3.0)], value(expected), &[]);
                    } else {
                        assert_float(
                            goal,
                            &[value(2.0), value(0.0)],
                            value(f64::INFINITY),
                            &[IeeeFlag::DivideByZero],
                        );
                    }
                },
            );
        }
    }

    for (mode, bits) in [
        ("nearest-even", 0x3f80_0000),
        ("toward-positive", 0x3f80_0001),
    ] {
        let float = format!("Float32[{mode}]");
        with_ieee_goal(
            &format!("a: {float}, b: {float}"),
            &float,
            "a + b",
            OperationId::IeeeFloat32Add,
            |goal| {
                // 1 + 2^-24 is halfway between adjacent binary32 values.
                assert_float(
                    goal,
                    &[
                        IeeeValue::binary32(0x3f80_0000),
                        IeeeValue::binary32(0x3380_0000),
                    ],
                    IeeeValue::binary32(bits),
                    &[IeeeFlag::Inexact],
                );
            },
        );
    }
}

#[test]
#[trace("FR-397-AC-15", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_ieee_fma_sqrt_and_negate_use_the_original_width() {
    use IeeeValue as F;

    for (float, fma, sqrt, negate, operands, (residual, four, two, nan, flipped)) in [
        (
            "Float32[nearest-even]",
            OperationId::IeeeFloat32Fma,
            OperationId::IeeeFloat32Sqrt,
            OperationId::IeeeFloat32Negate,
            [
                F::binary32(0x3f80_0001),
                F::binary32(0x3f7f_fffe),
                F::binary32(0xbf80_0000),
            ],
            (
                F::binary32(0xa880_0000),
                F::binary32(0x4080_0000),
                F::binary32(0x4000_0000),
                F::binary32(0x7f80_0001),
                F::binary32(0xff80_0001),
            ),
        ),
        (
            "Float64[nearest-even]",
            OperationId::IeeeFloat64Fma,
            OperationId::IeeeFloat64Sqrt,
            OperationId::IeeeFloat64Negate,
            [
                F::binary64(0x3ff0_0000_0000_0001),
                F::binary64(0x3fef_ffff_ffff_fffe),
                F::binary64(0xbff0_0000_0000_0000),
            ],
            (
                F::binary64(0xb970_0000_0000_0000),
                F::binary64(0x4010_0000_0000_0000),
                F::binary64(0x4000_0000_0000_0000),
                F::binary64(0x7ff0_0000_0000_0001),
                F::binary64(0xfff0_0000_0000_0001),
            ),
        ),
    ] {
        with_ieee_goal(
            &format!("a: {float}, b: {float}, c: {float}"),
            float,
            "filament::value::ieee::fma(a,b,c)",
            fma,
            |goal| assert_float(goal, &operands, residual, &[]),
        );
        with_ieee_goal(
            &format!("a: {float}"),
            float,
            "filament::value::ieee::sqrt(a)",
            sqrt,
            |goal| assert_float(goal, &[four], two, &[]),
        );
        with_ieee_goal(&format!("a: {float}"), float, "-a", negate, |goal| {
            assert_float(goal, &[nan], flipped, &[])
        });
    }
}

#[test]
#[trace("FR-397-AC-7", "FSpec-FR-840-AC-1", "FSpec-FR-840-AC-6")]
fn generated_ieee_comparisons_distinguish_signed_zero_and_nan_identity() {
    let positive = IeeeValue::binary32(0x0000_0000);
    let negative = IeeeValue::binary32(0x8000_0000);
    let nan = IeeeValue::binary32(0x7fc0_0001);
    for (name, operation, expected) in [
        (
            "numericEqual",
            OperationId::IeeeNumericEqual,
            [true, true, false],
        ),
        (
            "totalOrder",
            OperationId::IeeeTotalOrder,
            [true, false, true],
        ),
        (
            "bitIdentical",
            OperationId::IeeeBitIdentical,
            [false, false, true],
        ),
    ] {
        with_ieee_goal(
            "a: Float32[nearest-even], b: Float32[nearest-even]",
            "Boolean",
            &format!("filament::value::ieee::{name}(a,b)"),
            operation,
            |goal| {
                for (operands, expected) in [[negative, positive], [positive, negative], [nan, nan]]
                    .into_iter()
                    .zip(expected)
                {
                    let (result, observed) = evaluate(goal, &operands);
                    assert!(observed.is_empty());
                    assert!(
                        matches!(result, Eval::Val(GoalValue::Defined(Value::Boolean(value)), ()) if value == expected)
                    );
                }
            },
        );
    }
}
