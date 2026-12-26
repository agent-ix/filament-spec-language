// SPDX-License-Identifier: AGPL-3.0-or-later
//! A function whose body proves a narrower integer range than its declared
//! result type still prepares and runs like the interpreter (QSL-4195).

use ix_trace_rs::trace;

use crate::common::{int, interpreted, jitted, package_of, prepare, unsupported_names, ROOMY};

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
        let expected = interpreted(&package, name, &arguments, ROOMY);
        let actual = jitted(&prepared, &package, name, &arguments, ROOMY);
        assert_eq!(actual.result, expected.result);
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
        let expected = interpreted(&package, "twice", &arguments, ROOMY);
        let actual = jitted(&prepared, &package, "twice", &arguments, ROOMY);
        assert_eq!(actual.result, expected.result, "twice({a})");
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
        let expected = interpreted(&package, "t", &arguments, ROOMY);
        let actual = jitted(&prepared, &package, "t", &arguments, ROOMY);
        assert_eq!(actual.result, expected.result, "t({a})");
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn recursive_results_of_each_supported_kind_match_the_interpreter() {
    let package = package_of(
        "record Pair { x: Integer; }\n\
         record BoundedPair { x: Int[0, 10]; }\n\
         function integer_result using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else integer_result(n - 1) }\n\
         function bounded_result using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { if n = 0 then n else bounded_result(n - 1) }\n\
         function bounded_caller using v(n: Int[0, 10]): Integer pure { bounded_result(n) + 1 }\n\
         function boolean_even using v(n: Int[0, 10]): Boolean pure decreases(n) { if n = 0 then true else boolean_odd(n - 1) }\n\
         function boolean_odd using v(n: Int[0, 10]): Boolean pure decreases(n) { if n = 0 then false else boolean_even(n - 1) }\n\
         function decimal_result using v(n: Int[0, 10]): Decimal[-100, 100; 0, 2; nearest-even] pure decreases(n) { if n = 0 then decimal(1, 0) else decimal_result(n - 1) }\n\
         function record_result using v(n: Int[0, 10]): Pair pure decreases(n) { if n = 0 then Pair{x: 1} else record_result(n - 1) }\n\
         function bounded_record_result using v(n: Int[0, 10]): BoundedPair pure decreases(n) { if n = 0 then BoundedPair{x: 3} else bounded_record_result(n - 1) }\n\
         function bounded_projection_caller using v(n: Int[0, 10]): Boolean pure { bounded_record_result(n).x = 3 }\n\
         function bounded_conversion_projection_caller using v(n: Int[0, 10]): Boolean pure { convert<Int[0, 20]>(bounded_record_result(n).x) = 3 }\n\
         function sequence_result using v(n: Int[0, 10]): Sequence<Integer>[1, 1] pure decreases(n) { if n = 0 then sequence[1] else sequence_result(n - 1) }\n",
    );
    let selected = [
        "integer_result",
        "bounded_result",
        "bounded_caller",
        "boolean_even",
        "boolean_odd",
        "decimal_result",
        "record_result",
        "bounded_projection_caller",
        "bounded_conversion_projection_caller",
        "sequence_result",
    ];
    for function in selected {
        let prepared = prepare(&package, &[function]);
        assert!(
            unsupported_names(&prepared).is_empty(),
            "{function} is supported"
        );
        for depth in [0, 3, 9] {
            let arguments = [int(depth)];
            let expected = interpreted(&package, function, &arguments, ROOMY);
            let actual = jitted(&prepared, &package, function, &arguments, ROOMY);
            assert_eq!(actual.result, expected.result, "{function}({depth})");
        }
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn right_operand_suspension_preserves_the_completed_left_call_value() {
    let package = package_of(
        "function leaf using v(n: Int[0, 10]): Integer pure { n }\n\
         function right_recursive using v(n: Int[0, 10], flip: Int[0, 1]): Integer pure decreases(n) { if n = 0 then 0 else if flip = 0 then leaf(n) + right_recursive(n - 1, flip) + 1 else leaf(n) + right_recursive(n - 1, flip) + 2 }",
    );
    let prepared = prepare(&package, &["right_recursive"]);
    assert!(unsupported_names(&prepared).is_empty());
    for depth in [0, 3, 9] {
        for flip in [0, 1] {
            let arguments = [int(depth), int(flip)];
            let expected = interpreted(&package, "right_recursive", &arguments, ROOMY);
            let actual = jitted(&prepared, &package, "right_recursive", &arguments, ROOMY);
            assert_eq!(
                actual.result, expected.result,
                "right_recursive({depth}, {flip})"
            );
        }
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn bounded_non_tail_recursive_result_matches_the_interpreter() {
    let package = package_of(
        "function bounded_non_tail using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { if n = 0 then n else bounded_non_tail(n - 1) + 0 }",
    );
    let prepared = prepare(&package, &["bounded_non_tail"]);
    assert!(unsupported_names(&prepared).is_empty());
    for depth in [0, 3, 9] {
        let arguments = [int(depth)];
        let expected = interpreted(&package, "bounded_non_tail", &arguments, ROOMY);
        let actual = jitted(&prepared, &package, "bounded_non_tail", &arguments, ROOMY);
        assert_eq!(actual.result, expected.result, "bounded_non_tail({depth})");
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn both_conditional_arms_can_suspend_recursive_calls() {
    let package = package_of(
        "function two_arm using v(n: Int[0, 10], flip: Int[0, 1]): Integer pure decreases(n) { if n = 0 then 0 else if flip = 0 then two_arm(n - 1, flip) + 1 else two_arm(n - 1, flip) + 2 }",
    );
    let prepared = prepare(&package, &["two_arm"]);
    assert!(unsupported_names(&prepared).is_empty());
    for depth in [0, 3, 9] {
        for flip in [0, 1] {
            let arguments = [int(depth), int(flip)];
            let expected = interpreted(&package, "two_arm", &arguments, ROOMY);
            let actual = jitted(&prepared, &package, "two_arm", &arguments, ROOMY);
            assert_eq!(actual.result, expected.result, "two_arm({depth}, {flip})");
        }
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn suspending_conditional_result_feeds_an_enclosing_expression() {
    let package = package_of(
        "function nested_conditional using v(n: Int[0, 10], flip: Int[0, 1]): Integer pure decreases(n) { (if n = 0 then 0 else if flip = 0 then nested_conditional(n - 1, flip) + 1 else nested_conditional(n - 1, flip) + 2) + 5 }",
    );
    let prepared = prepare(&package, &["nested_conditional"]);
    assert!(unsupported_names(&prepared).is_empty());
    for depth in [0, 3, 9] {
        for flip in [0, 1] {
            let arguments = [int(depth), int(flip)];
            let expected = interpreted(&package, "nested_conditional", &arguments, ROOMY);
            let actual = jitted(&prepared, &package, "nested_conditional", &arguments, ROOMY);
            assert_eq!(
                actual.result, expected.result,
                "nested_conditional({depth}, {flip})"
            );
        }
    }
}

#[trace("FR-1056-AC-1")]
#[test]
fn a_resumed_bounded_result_reaches_its_caller_as_a_number() {
    let package = package_of(
        "function coerced using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { (if n = 0 then n else coerced(n - 1)) + 0 }\n\
         function two_mod using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { (if n = 0 then 3 else two_mod(n - 1) + two_mod(n - 1)) mod 7 }\n",
    );
    for function in ["coerced", "two_mod"] {
        let prepared = prepare(&package, &[function]);
        assert!(
            unsupported_names(&prepared).is_empty(),
            "{function} is supported"
        );
        for depth in [0, 1, 2, 3, 9] {
            let arguments = [int(depth)];
            let expected = interpreted(&package, function, &arguments, ROOMY);
            let actual = jitted(&prepared, &package, function, &arguments, ROOMY);
            // The peak is left out: a suspended sibling call still counts as live.
            assert_eq!(
                actual.result.verdict(),
                expected.result.verdict(),
                "{function}({depth})"
            );
        }
    }
}

/// Every selected function returns the interpreter's value, at its occurrence
/// peak, for each `n` in `depths`.
fn matches_the_interpreter(declarations: &str, functions: &[&str], depths: &[i64]) {
    let package = package_of(declarations);
    let mut wrong = Vec::new();
    for function in functions {
        let prepared = prepare(&package, &[function]);
        assert!(
            unsupported_names(&prepared).is_empty(),
            "{function} is supported"
        );
        for depth in depths {
            let arguments = [int(*depth)];
            let expected = interpreted(&package, function, &arguments, ROOMY);
            let actual = jitted(&prepared, &package, function, &arguments, ROOMY);
            assert!(
                expected.result.verdict().starts_with("Completed"),
                "{function}({depth}) has a value to compare: {:?}",
                expected.result
            );
            if actual.result != expected.result {
                wrong.push(format!(
                    "{function}({depth}): jit {:?}, interpreter {:?}",
                    actual.result, expected.result
                ));
            }
        }
    }
    assert!(wrong.is_empty(), "{}", wrong.join("\n"));
}

#[trace("FR-1056-AC-1")]
#[test]
fn tail_calls_between_result_representations_return_the_callers_one() {
    matches_the_interpreter(
        "function wide using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else narrow(n - 1) }\n\
         function narrow using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { if n = 0 then 2 else wide(n - 1) mod 7 }\n\
         function product using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 2 else product(n - 1) * factor(n - 1) }\n\
         function factor using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { if n = 0 then 3 else product(n - 1) mod 7 }\n",
        &["wide", "narrow", "product", "factor"],
        &[0, 1, 2, 3, 4],
    );
}

#[trace("FR-1056-AC-2")]
#[test]
fn a_fold_step_calling_another_recursive_group_visits_every_element() {
    matches_the_interpreter(
        "type Total = Integer;\n\
         function vals using v(n: Int[0, 4]): Sequence<Int[0, 4]>[2, 2] pure { sequence[n, 1] }\n\
         function other using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else other(n - 1) + 1 }\n\
         function tail using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else tail(n - 1) }\n\
         function summed using v(n: Int[0, 4]): Integer pure { fold<Total>(acc, x in vals(n): acc + other(x), identity: 0) + 1 }\n\
         function tailed using v(n: Int[0, 4]): Integer pure { fold<Total>(acc, x in vals(n): acc + tail(x) + tail(x), identity: 0) + 1 }\n\
         function outer using v(n: Int[0, 4]): Integer pure decreases(n) { if n = 0 then 0 else fold<Total>(acc, x in vals(n): acc + other(x), identity: 0) + outer(n - 1) }\n",
        &["summed", "tailed", "outer"],
        &[0, 1, 2, 3, 4],
    );
}

#[trace("FR-1056-AC-1")]
#[test]
fn a_fold_nested_in_a_fold_resumes_its_recursive_calls() {
    matches_the_interpreter(
        "type Total = Integer;\n\
         function vals using v(n: Int[0, 4]): Sequence<Int[0, 4]>[2, 2] pure { sequence[n, 1] }\n\
         function nest using v(n: Int[0, 3]): Integer pure decreases(n) { if n = 0 then 1 else fold<Total>(a, x in vals(n): a + fold<Total>(b, y in vals(x): b + y + nest(n - 1), identity: 0), identity: 0) }\n\
         function trailing using v(n: Int[0, 3]): Integer pure decreases(n) { if n = 0 then 1 else fold<Total>(a, x in vals(n): fold<Total>(b, y in vals(x): b + trailing(n - 1), identity: a) + trailing(n - 1) + n, identity: 0) }\n\
         function siblings using v(n: Int[0, 3]): Integer pure decreases(n) { if n = 0 then 1 else fold<Total>(a, x in vals(n): a + fold<Total>(b, y in vals(x): b + siblings(n - 1), identity: 0) + fold<Total>(c, z in vals(n): c + z + siblings(n - 1), identity: 0), identity: 0) }\n",
        &["nest", "trailing", "siblings"],
        &[0, 1, 2, 3],
    );
}

#[trace("FR-1056-AC-3")]
#[test]
fn a_returned_call_leaves_the_occurrence_count() {
    matches_the_interpreter(
        "type Total = Int[0, 20];\n\
         function vals using v(n: Int[0, 4]): Sequence<Int[0, 4]>[1, 1] pure { sequence[n] }\n\
         function two_mod using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { (if n = 0 then 3 else two_mod(n - 1) + two_mod(n - 1)) mod 7 }\n\
         function pair_int using v(n: Int[0, 10]): Int[0, 10] pure decreases(n) { ((if n = 0 then 3 else pair_int(n - 1)) + (if n = 0 then 4 else pair_int(n - 1))) mod 5 }\n\
         function step_cond using v(n: Int[0, 4]): Integer pure decreases(n) { (if n = 0 then 2 else fold<Total>(acc, x in vals(n): if step_cond(n - 1) > 4 then 1 else x, identity: 0)) + 3 }\n",
        &["two_mod", "pair_int", "step_cond"],
        &[0, 1, 2, 3, 4],
    );
}

#[trace("FR-1056-AC-1")]
#[test]
fn a_negated_recursive_call_feeds_the_enclosing_expression() {
    matches_the_interpreter(
        "function negated using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 1 else -negated(n - 1) + 5 }\n\
         function flipped using v(n: Int[0, 10]): Integer pure decreases(n) { if n = 0 then 3 else -flipped(n - 1) }\n",
        &["negated", "flipped"],
        &[0, 1, 2, 3],
    );
}
