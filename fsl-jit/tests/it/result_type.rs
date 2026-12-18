// SPDX-License-Identifier: AGPL-3.0-or-later
//! A function whose body proves a narrower integer range than its declared
//! result type still prepares and runs like the interpreter (QSL-4195).

use filament_checked::node::NodeKind;
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, package_of, package_of_mode, prepare, unsupported_names, UNLIMITED,
};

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

#[trace("FR-295-AC-2", "TC-780")]
#[test]
fn narrower_integer_body_uses_declared_result_type_without_changing_charges() {
    let package = package_of(
        "function narrow using v(a: Int[0, 9]): Int[0, 100] pure { a + a }\n\
         function caller using v(a: Int[0, 9]): Int[0, 100] pure { narrow(a) }\n",
    );
    let prepared = prepare(&package, &["narrow", "caller"]);
    assert!(unsupported_names(&prepared).is_empty());

    for argument in [0, 9] {
        let arguments = [int(argument)];
        for function in ["narrow", "caller"] {
            let expected = interpreted(&package, function, &arguments, UNLIMITED);
            let actual = jitted(&prepared, function, &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result, "{function}({argument})");
            assert_eq!(
                actual.charges, expected.charges,
                "{function}({argument}) charges"
            );
        }
    }
}

#[trace("FR-562-AC-6")]
#[test]
fn a_wider_body_refuses_linked_but_checks_its_result_at_runtime_under_kernel() {
    let text = "language \"ix:native\" edition \"1-draft\";\n\
                profile v = \"filament.value.complete/v1\";\n\
                function too_wide using v(a: Int[0, 100]): Int[0, 9] pure { a }\n\
                function broad using v(a: Int[0, 100]): Int[0, 100] pure { a }\n\
                function too_wide_call using v(a: Int[0, 100]): Int[0, 9] pure { broad(a) }\n";
    let parser_context = fsl_cst::ParserContext::new();
    let parsed = fsl_cst::parse(
        &parser_context,
        fsl_foundation::SourceIdentity::new("a", "u"),
        "unit.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default()
            .with_tokens(1 << 24)
            .with_nodes(1 << 24)
            .with_source_bytes(1 << 26)
            .with_work_units(1 << 40),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = fsl_semantics::check::PackageDeclarations::assemble(
        parsed.source().reference().clone(),
        "fixture".to_owned(),
        unit,
        Vec::new(),
        Vec::new(),
    )
    .expect("the unit assembles");
    let checked = declarations.check(
        filament_semantic_value::checking::CheckMode::Linked,
        filament_semantic_value::checking::CheckingLimits::default()
            .with_nodes(1 << 30)
            .with_input_bytes(1 << 30)
            .with_work_budget(1 << 40),
        &fsl_eval::value::S6aRewardEvaluator,
    );
    let refusals = checked.expect_err("Linked cannot prove the wider body fits its result");
    assert_eq!(refusals.len(), 2);
    assert!(
        refusals.iter().all(|refusal| matches!(
            refusal.cause.as_ref(),
            fsl_semantics::check::CheckCause::Unproved(
                fsl_semantics::check::Obligation::Range { .. }
            )
        )),
        "Linked must refuse the result with an unproved range obligation: {refusals:?}"
    );

    let package = package_of_mode(
        "function too_wide using v(a: Int[0, 100]): Int[0, 9] pure { a }\n\
         function broad using v(a: Int[0, 100]): Int[0, 100] pure { a }\n\
         function too_wide_call using v(a: Int[0, 100]): Int[0, 9] pure { broad(a) }\n",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let graph = package.checker_record().checked();
    let functions = graph.functions();
    let callable = functions
        .callable("too_wide_call")
        .expect("the call entry is checked");
    let body = functions
        .function_by_identity(callable.identity())
        .expect("the call body is retained")
        .body();
    assert!(
        matches!(body.kind(), NodeKind::Coerce(..)),
        "the checked wider result reaches the JIT through its Coerce node"
    );
    let prepared = prepare(&package, &["too_wide", "too_wide_call"]);
    assert!(unsupported_names(&prepared).is_empty());
    for argument in [5, 10] {
        let arguments = [int(argument)];
        for function in ["too_wide", "too_wide_call"] {
            let expected = interpreted(&package, function, &arguments, UNLIMITED);
            let actual = jitted(&prepared, function, &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result, "{function}({argument})");
            assert_eq!(
                actual.charges, expected.charges,
                "{function}({argument}) charges"
            );
        }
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

#[trace("FR-1056-AC-1")]
#[test]
fn right_operand_suspension_preserves_completed_left_call_charges() {
    let package = package_of(
        "function leaf using v(n: Int[0, 10]): Integer pure { n }\n\
         function right_recursive using v(n: Int[0, 10], flip: Int[0, 1]): Integer pure decreases(n) { if n = 0 then 0 else if flip = 0 then leaf(n) + right_recursive(n - 1, flip) + 1 else leaf(n) + right_recursive(n - 1, flip) + 2 }",
    );
    let prepared = prepare(&package, &["right_recursive"]);
    assert!(unsupported_names(&prepared).is_empty());
    for depth in [0, 3, 9] {
        for flip in [0, 1] {
            let arguments = [int(depth), int(flip)];
            let expected = interpreted(&package, "right_recursive", &arguments, UNLIMITED);
            let actual = jitted(&prepared, "right_recursive", &arguments, UNLIMITED);
            assert_eq!(
                actual.result, expected.result,
                "right_recursive({depth}, {flip})"
            );
            assert_eq!(
                actual.charges, expected.charges,
                "right_recursive({depth}, {flip}) charges"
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
        let expected = interpreted(&package, "bounded_non_tail", &arguments, UNLIMITED);
        let actual = jitted(&prepared, "bounded_non_tail", &arguments, UNLIMITED);
        assert_eq!(actual.result, expected.result, "bounded_non_tail({depth})");
        assert_eq!(
            actual.charges, expected.charges,
            "bounded_non_tail({depth}) charges"
        );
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
            let expected = interpreted(&package, "two_arm", &arguments, UNLIMITED);
            let actual = jitted(&prepared, "two_arm", &arguments, UNLIMITED);
            assert_eq!(actual.result, expected.result, "two_arm({depth}, {flip})");
            assert_eq!(
                actual.charges, expected.charges,
                "two_arm({depth}, {flip}) charges"
            );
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
            let expected = interpreted(&package, "nested_conditional", &arguments, UNLIMITED);
            let actual = jitted(&prepared, "nested_conditional", &arguments, UNLIMITED);
            assert_eq!(
                actual.result, expected.result,
                "nested_conditional({depth}, {flip})"
            );
            assert_eq!(
                actual.charges, expected.charges,
                "nested_conditional({depth}, {flip}) charges"
            );
        }
    }
}
