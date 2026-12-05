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

