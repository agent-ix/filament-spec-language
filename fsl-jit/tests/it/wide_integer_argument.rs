// SPDX-License-Identifier: AGPL-3.0-or-later
//! Valid unbounded Integer arguments wider than a machine word.

use crate::common::{int, interpreted, jitted, package_of, prepare, wide, ROOMY};
use filament_exact::{Integer, Value, ValueLimits};
use ix_trace_rs::trace;

/// An unbounded Integer argument remains valid beyond machine width.
#[trace("FR-295-AC-1", "FR-560-AC-2")]
#[test]
fn a_wide_unbounded_integer_argument_matches_the_interpreter() {
    let package = package_of("function echoValue using v(x: Integer): Integer pure { x }\n");
    let prepared = prepare(&package, &["echoValue"]);
    let expected = "9223372036854775808";
    let arguments = vec![Value::Integer(wide(expected))];

    let reference = interpreted(&package, "echoValue", &arguments, ROOMY);
    let actual = jitted(&prepared, &package, "echoValue", &arguments, ROOMY);

    assert_eq!(actual.result, reference.result);
    assert!(actual.result.contains(expected), "{}", actual.result);
}

/// The actual fixed shim sees exact operands even when a machine word would fit.
#[trace("FR-561-AC-1", "FR-562-AC-5")]
#[test]
fn unbounded_addition_calls_the_exact_kernel_with_full_operands() {
    let package =
        package_of("function add using v(a: Integer, b: Integer): Integer pure { a + b }\n");
    let prepared = prepare(&package, &["add"]);
    for (left, right, expected) in [
        ("1", "2", "3"),
        (
            "1267650600228229401496703205376",
            "1",
            "1267650600228229401496703205377",
        ),
        (
            "-1267650600228229401496703205376",
            "-1",
            "-1267650600228229401496703205377",
        ),
    ] {
        let (left_text, right_text) = (left, right);
        let left = wide(left_text);
        let right = wide(right_text);
        let arguments = [Value::Integer(left), Value::Integer(right)];
        fsl_jit::take_integer_arithmetic_calls_for_test();
        let reference = interpreted(&package, "add", &arguments, ROOMY);
        let actual = jitted(&prepared, &package, "add", &arguments, ROOMY);
        assert_eq!(actual.result, reference.result);
        assert!(actual.result.contains(expected), "{}", actual.result);
        assert_eq!(
            fsl_jit::take_integer_arithmetic_calls_for_test(),
            vec![(
                filament_checked::node::Arithmetic::Add,
                left_text.to_owned(),
                right_text.to_owned()
            )]
        );
    }
}

/// Bounded integer addition runs on native registers and still returns the interpreter's outcome.
#[trace("FR-562-AC-1")]
#[test]
fn bounded_integer_addition_uses_native_registers_and_matches_the_outcome() {
    let package =
        package_of("function add using v(a: Int[0, 4], b: Int[0, 5]): Integer pure { a + b }\n");
    let prepared = prepare(&package, &["add"]);
    let arguments = [
        Value::Integer(Integer::from(4_i64)),
        Value::Integer(Integer::from(5_i64)),
    ];

    let reference = interpreted(&package, "add", &arguments, ROOMY);
    fsl_jit::take_integer_arithmetic_calls_for_test();
    let actual = jitted(&prepared, &package, "add", &arguments, ROOMY);

    assert_eq!(actual.result, reference.result);
    assert!(fsl_jit::take_integer_arithmetic_calls_for_test().is_empty());
}

/// A conditional with an exact literal boxes its bounded register arm before merging.
#[trace("FR-560-AC-2")]
#[test]
fn mixed_integer_conditional_materializes_register_result() {
    let package = package_of(
        "function choose using v(x: Int[-9, 9]): Int[-30, 30] pure { if x <= 0 then 2 else x }\n",
    );
    let prepared = prepare(&package, &["choose"]);

    for argument in [-9_i64, 9_i64] {
        let arguments = [Value::Integer(Integer::from(argument))];
        let reference = interpreted(&package, "choose", &arguments, ROOMY);
        let actual = jitted(&prepared, &package, "choose", &arguments, ROOMY);

        assert_eq!(actual.result, reference.result);
    }
}

/// Euclidean modulo uses its full interval image before an enclosing multiply is selected.
#[trace("FR-562-AC-8")]
#[test]
fn modulo_fast_path_keeps_the_full_interval_for_multiplication() {
    let package = package_of(
        "profile law = \"filament.value.integer-division.euclidean/v1\";\n\
         function rm using v(a: Int[0, 10], b: Int[0, 4000000000000000000]): Integer pure { (a mod 5) * b }\n",
    );
    let prepared = prepare(&package, &["rm"]);
    let arguments = [
        Value::Integer(Integer::from(9_i64)),
        Value::Integer(Integer::from(4_000_000_000_000_000_000_i64)),
    ];

    let reference = interpreted(&package, "rm", &arguments, ROOMY);
    fsl_jit::take_integer_arithmetic_calls_for_test();
    let _ = fsl_plan::executor::take_integer_division_dispatches_for_test();
    let actual = jitted(&prepared, &package, "rm", &arguments, ROOMY);

    assert_eq!(actual.result, reference.result);
    assert!(actual.result.contains("16000000000000000000"));
    assert_eq!(
        fsl_plan::executor::take_integer_division_dispatches_for_test(),
        (1, Vec::new()),
        "the modulo uses native lowering, not the exact modulo helper"
    );
    assert_eq!(
        fsl_jit::take_integer_arithmetic_calls_for_test()
            .iter()
            .map(|(operator, _, _)| *operator)
            .collect::<Vec<_>>(),
        vec![filament_checked::node::Arithmetic::Multiply]
    );
}

#[trace("FR-295-AC-1", "FR-560-AC-2")]
#[test]
fn wide_integer_producers_consumers_and_calls_match_the_interpreter() {
    let package = package_of(
        "\
 profile law = \"filament.value.integer-division.euclidean/v1\";\n\
 record Wide { x: Integer; }\n\
 function echo using v(a: Integer): Integer pure { a }\n\
 function negate using v(a: Integer): Integer pure { -a }\n\
 function multiply using v(a: Integer): Integer pure { a * 2 }\n\
 function quotient using v(a: Integer): Integer pure { a div 1 }\n\
 function remainder using v(a: Integer): Integer pure { a mod 5 }\n\
 function field using v(a: Integer): Integer pure { let r = Wide{x: a} in r.x }\n\
 function compare using v(a: Integer): Boolean pure { a > 9223372036854775807 }\n\
 function equal using v(a: Integer): Boolean pure { a = echo(a) }\n\
 function chooseValue using v(a: Integer): Integer pure { if a > 0 then echo(a) else -a }\n\
 function literal using v(): Integer pure { 1267650600228229401496703205376 }\n\
 function sizeValue using v(a: Integer): Integer pure { let s: Sequence<Integer>[2, 2] = sequence[a, echo(a)] in size(s) }\n\
 function project using v(a: Integer): Integer pure { let s: Sequence<Integer>[2, 2] = sequence[a, echo(a)] in s[1] }\n",
    );
    let names = [
        "echo",
        "negate",
        "multiply",
        "quotient",
        "remainder",
        "field",
        "compare",
        "equal",
        "chooseValue",
        "literal",
        "sizeValue",
        "project",
    ];
    let prepared = prepare(&package, &names);
    assert!(crate::common::unsupported_names(&prepared).is_empty());
    for name in names {
        for value in [
            "1267650600228229401496703205376",
            "-1267650600228229401496703205376",
        ] {
            let arguments = if name == "literal" {
                vec![]
            } else {
                vec![Value::Integer(wide(value))]
            };
            for integer_bits in [8, 100, 101, 102, 128, ROOMY.integer_bits] {
                let limits = ValueLimits {
                    integer_bits,
                    ..ROOMY
                };
                let reference = interpreted(&package, name, &arguments, limits);
                let actual = jitted(&prepared, &package, name, &arguments, limits);
                if integer_bits == ROOMY.integer_bits {
                    assert!(
                        reference.result.contains("Completed"),
                        "{name}: {}",
                        reference.result
                    );
                }
                assert_eq!(
                    actual.result, reference.result,
                    "{name} {value} integer_bits={integer_bits}"
                );
                assert!(!actual.cancelled, "{name} {value}");
            }
        }
    }
}

/// FR-562-AC-7's `s7` vector stays on the bounded native addition path.
#[trace("FR-562-AC-7")]
#[test]
fn s7_bounded_addition_matches_the_interpreter_at_each_range_end() {
    let package =
        package_of("function s7 using v(a: Int[0, 4], b: Int[0, 5]): Int[0, 9] pure { a + b }\n");
    let prepared = prepare(&package, &["s7"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());

    for a in [0, 4] {
        for b in [0, 5] {
            let arguments = [int(a), int(b)];
            let expected = interpreted(&package, "s7", &arguments, ROOMY);
            fsl_jit::take_integer_arithmetic_calls_for_test();
            let actual = jitted(&prepared, &package, "s7", &arguments, ROOMY);
            assert_eq!(actual.result, expected.result, "{a} + {b}");
            assert!(
                fsl_jit::take_integer_arithmetic_calls_for_test().is_empty(),
                "s7 must not call the integer kernel"
            );
        }
    }
}

/// FR-562-AC-8: all three remainder laws retain their result interval in the
/// native fast path and agree with the interpreter for every bounded pair.
#[trace("FR-562-AC-8")]
#[test]
fn remainder_and_modulo_fast_paths_cover_every_integer_pair() {
    for (law, function, divisor_range, is_modulo) in [
        ("truncating", "rn", [2, 5], false),
        ("floor", "rf", [-5, -2], false),
        ("euclidean", "rj", [2, 5], true),
    ] {
        let operation = if is_modulo { "mod" } else { "rem" };
        let result_range = if is_modulo { "Int[0, 4]" } else { "Int[-4, 4]" };
        let source = format!(
            "profile law = \"filament.value.integer-division.{law}/v1\";\n\
             function {function} using v(a: Int[-10, 10], b: Int[{}, {}]): {result_range} pure {{ a {operation} b }}\n",
            divisor_range[0], divisor_range[1]
        );
        let package = package_of(&source);
        let prepared = prepare(&package, &[function]);
        let unsupported = crate::common::unsupported_names(&prepared);
        assert!(unsupported.is_empty(), "{law}: {unsupported:?}");

        for a in -10..=10 {
            for b in divisor_range[0]..=divisor_range[1] {
                let arguments = [int(a), int(b)];
                let expected = interpreted(&package, function, &arguments, ROOMY);
                let _ = fsl_plan::executor::take_integer_division_dispatches_for_test();
                let actual = jitted(&prepared, &package, function, &arguments, ROOMY);
                assert_eq!(actual.result, expected.result, "{function}({a}, {b})");
                assert!(
                    fsl_plan::executor::take_integer_division_dispatches_for_test()
                        == (1, Vec::new()),
                    "{function}({a}, {b}) must use one native division check and no exact division helper"
                );
            }
        }
    }
}

/// An unbounded divisor type cannot use a machine remainder; guarded
/// nonzero calls remain on the exact helper path.
#[trace("FR-562-AC-8")]
#[test]
fn remainder_with_a_zero_in_the_divisor_interval_falls_back_to_exact() {
    let package = package_of(
        "profile law = \"filament.value.integer-division.truncating/v1\";\n\
         function remainder_fn using v(a: Int[-10, 10], b: Integer): Integer pure { if b = 0 then 0 else a rem b }\n",
    );
    let prepared = prepare(&package, &["remainder_fn"]);
    assert!(crate::common::unsupported_names(&prepared).is_empty());

    for (a, b) in [(1, 0), (-7, 2), (7, -2)] {
        let arguments = [int(a), int(b)];
        let expected = interpreted(&package, "remainder_fn", &arguments, ROOMY);
        let _ = fsl_plan::executor::take_integer_division_dispatches_for_test();
        let actual = jitted(&prepared, &package, "remainder_fn", &arguments, ROOMY);
        assert_eq!(actual.result, expected.result, "rem({a}, {b})");
        assert_eq!(
            fsl_plan::executor::take_integer_division_dispatches_for_test(),
            if b == 0 {
                (0, Vec::new())
            } else {
                (
                    0,
                    vec![filament_checked::node::IntegerDivisionOperator::Rem],
                )
            },
            "the unbounded divisor must retain the exact helper"
        );
    }
}
