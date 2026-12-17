// SPDX-License-Identifier: AGPL-3.0-or-later
//! A function whose body proves a narrower integer range than its declared
//! result type still prepares and runs like the interpreter (QSL-4195).

use ix_trace_rs::trace;

use crate::common::{int, interpreted, jitted, package_of, prepare, unsupported_names, UNLIMITED};

#[trace("FR-560-AC-2")]
#[test]
fn body_range_inside_declared_result_range_prepares() {
    let package = package_of(
        "function constant using v(n: Int[0, 9]): Int[0, 9] pure { 3 }\n\
         function through using v(n: Int[0, 9]): Int[0, 9] pure { constant(n) }\n",
    );
    let prepared = prepare(&package, &["constant", "through"]);
    assert!(unsupported_names(&prepared).is_empty());
    let arguments = [int(4)];
    for name in ["constant", "through"] {
        let expected = interpreted(&package, name, &arguments, UNLIMITED);
        let actual = jitted(&prepared, name, &arguments, UNLIMITED);
        assert_eq!(actual.result, expected.result);
        assert_eq!(actual.charges, expected.charges);
    }
}

const CALLEE: &str = "function add using v(a: Int[0, 100], b: Int[0, 100]): Integer pure { a + b }\n\
                      function twice using v(a: Int[0, 9]): Integer pure { add(a, a) + add(a, 1) }\n";

#[trace("FR-560-AC-2")]
#[test]
fn integer_callee_result_feeds_caller_arithmetic_like_the_interpreter() {
    let package = package_of(CALLEE);
    let prepared = prepare(&package, &["add", "twice"]);
    assert!(unsupported_names(&prepared).is_empty());
    for a in [0, 3, 9] {
        let arguments = [int(a)];
        let expected = interpreted(&package, "twice", &arguments, UNLIMITED);
        let actual = jitted(&prepared, "twice", &arguments, UNLIMITED);
        assert_eq!(actual.result, expected.result, "twice({a})");
        assert_eq!(actual.charges, expected.charges, "twice({a}) charges");
    }
}

#[trace("FR-560-AC-2")]
#[test]
fn contained_body_range_callee_result_feeds_caller_arithmetic() {
    let package = package_of(
        "function s using v(a: Int[0, 9]): Int[0, 100] pure { a + a }\n\
         function t using v(a: Int[0, 9]): Integer pure { s(a) + 1 }\n",
    );
    let prepared = prepare(&package, &["s", "t"]);
    assert!(unsupported_names(&prepared).is_empty());
    for a in [0, 3, 9] {
        let arguments = [int(a)];
        let expected = interpreted(&package, "t", &arguments, UNLIMITED);
        let actual = jitted(&prepared, "t", &arguments, UNLIMITED);
        assert_eq!(actual.result, expected.result, "t({a})");
        assert_eq!(actual.charges, expected.charges, "t({a}) charges");
    }
}

#[trace("FR-560-AC-2", "FR-1056-AC-1")]
#[test]
fn recursive_results_of_each_supported_kind_match_the_interpreter() {
    let package = package_of(
        "record Pair { x: Integer; }\n\
         function integer_result using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else integer_result(n - 1) }\n\
         function bounded_result using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { if n = 0 then n else bounded_result(n - 1) }\n\
         function bounded_non_tail using v(n: Int[0, 10], z: Int[0, 0]): Int[0, 10] pure decreases(n) { if n = 0 then n else bounded_non_tail(n - 1, z) + z }\n\
         function bounded_caller using v(n: Int[0, 10]): Integer pure { bounded_result(n) + 1 }\n\
         function boolean_even using v(n: Int[0, 10]): Boolean pure decreases(n) { if n = 0 then true else boolean_odd(n - 1) }\n\
         function boolean_odd using v(n: Int[0, 10]): Boolean pure decreases(n) { if n = 0 then false else boolean_even(n - 1) }\n\
         function decimal_result using v(n: Int[0, 10]): Decimal[-100, 100; 0, 2; nearest-even] pure decreases(n) { if n = 0 then decimal(1, 0) else decimal_result(n - 1) }\n\
         function record_result using v(n: Int[0, 10]): Pair pure decreases(n) { if n = 0 then Pair{x: 1} else record_result(n - 1) }\n\
         function sequence_result using v(n: Int[0, 10]): Sequence<Integer>[1, 1] pure decreases(n) { if n = 0 then sequence[1] else sequence_result(n - 1) }\n",
    );
    let selected = [
        "integer_result",
        "bounded_result",
        "bounded_non_tail",
        "bounded_caller",
        "boolean_even",
        "boolean_odd",
        "decimal_result",
        "record_result",
        "sequence_result",
    ];
    for function in selected {
        eprintln!("preparing {function}");
        let prepared = prepare(&package, &[function]);
        assert!(
            unsupported_names(&prepared).is_empty(),
            "{function} is supported"
        );
        for depth in [0, 3, 9] {
            let arguments = if function == "bounded_non_tail" {
                vec![int(depth), int(0)]
            } else {
                vec![int(depth)]
            };
            let expected = interpreted(&package, function, &arguments, UNLIMITED);
            let actual = jitted(&prepared, function, &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result, "{function}({depth})");
            assert_eq!(
                actual.charges, expected.charges,
                "{function}({depth}) charges"
            );
        }
    }
}
