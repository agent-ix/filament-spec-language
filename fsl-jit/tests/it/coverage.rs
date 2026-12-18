// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: the coverage the JIT publishes and the disposition of every entry
//! outside it.

use filament_eval::{
    CallFailure, EnvironmentRefusal, Evaluation, ExecutionBackendChoice, FamilyOutcome,
    UnsupportedCause, UntranslatableConstruct,
};
use filament_exact::{Decimal, Integer, Outcome, Rational, Value, ValueType};
use fsl_eval::execution::PreparedEntries;
use fsl_eval::execution::{CoverageOperation, CoverageOperator, CoverageValueType};
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_call, package_of, prepare, unsupported_names,
};
use crate::public_execution::compared_call;

fn assert_classifier_unsupported(package: &fsl_package::CheckedPackage, name: &str) {
    let outside = fsl_eval::execution::coverage::first_outside(package, name, fsl_jit::coverage())
        .expect("the shared coverage classifier completes")
        .expect("the fixture uses a form outside JIT coverage");
    let prepared = prepare(package, &[name]);
    assert_eq!(prepared.unsupported().len(), 1);
    let (selection, unsupported) = &prepared.unsupported()[0];
    assert_eq!(
        selection.name().map(|name| name.render_double_colon()),
        Some(name.to_owned())
    );
    assert!(matches!(
        &outside.construct,
        UntranslatableConstruct::ExpressionForm(form)
            if !fsl_jit::coverage().expression_forms.contains(form)
    ));
    assert_eq!(
        unsupported.cause,
        UnsupportedCause::Untranslatable {
            construct: outside.construct,
            location: outside.location,
        }
    );
    assert!(matches!(
        jitted_call(&prepared, name, &[]),
        Err(CallFailure::Unsupported(_))
    ));
}

#[trace("TC-1380", "FR-560-AC-1")]
#[test]
fn the_published_coverage_lists_the_value_floor() {
    let coverage = fsl_jit::coverage();
    for form in [
        "literal",
        "name",
        "operator",
        "let",
        "if",
        "call",
        "record",
        "collection",
        "population",
    ] {
        assert!(coverage.expression_forms.contains(form), "{form}");
    }
    for value_type in [
        CoverageValueType::Boolean,
        CoverageValueType::Integer,
        CoverageValueType::Rational,
        CoverageValueType::Decimal,
        CoverageValueType::Text,
        CoverageValueType::Record,
        CoverageValueType::Tuple,
        CoverageValueType::Collection,
        CoverageValueType::Reference,
    ] {
        assert!(coverage.value_types.contains(&value_type), "{value_type:?}");
    }
    assert!(!coverage.value_types.contains(&CoverageValueType::Timestamp));
    assert!(!coverage.expression_forms.contains("case"));
    for (operator, value_type, result_type) in [
        (
            CoverageOperator::Add,
            CoverageValueType::Integer,
            CoverageValueType::Integer,
        ),
        (
            CoverageOperator::Multiply,
            CoverageValueType::Rational,
            CoverageValueType::Rational,
        ),
        (
            CoverageOperator::Divide,
            CoverageValueType::Decimal,
            CoverageValueType::Decimal,
        ),
        (
            CoverageOperator::Equal,
            CoverageValueType::Text,
            CoverageValueType::Boolean,
        ),
        (
            CoverageOperator::Equal,
            CoverageValueType::Record,
            CoverageValueType::Boolean,
        ),
        (
            CoverageOperator::Equal,
            CoverageValueType::Collection,
            CoverageValueType::Boolean,
        ),
    ] {
        assert!(coverage.operations.contains(&CoverageOperation {
            operator,
            operand_types: vec![value_type.clone(), value_type],
            result_type,
        }));
    }
    for (operator, operands, result_type) in [
        (
            CoverageOperator::Other("record-field-read".to_owned()),
            vec![CoverageValueType::Record],
            CoverageValueType::Integer,
        ),
        (
            CoverageOperator::Other("contains".to_owned()),
            vec![CoverageValueType::Collection, CoverageValueType::Integer],
            CoverageValueType::Boolean,
        ),
    ] {
        assert!(coverage.operations.contains(&CoverageOperation {
            operator,
            operand_types: operands,
            result_type,
        }));
    }
}

/// A checked form outside the translator is listed by the shared coverage
/// classifier; preparing it does not prevent other selected entries from
/// compiling.
#[trace("TC-1381", "FR-560-AC-4")]
#[test]
fn an_unlisted_case_form_is_reported_without_running_generated_code() {
    // Generate covered entries, run each one, then replace only that entry's
    // body with an unlisted form and verify its exact per-entry refusal.
    for value in 0..8_i64 {
        let next = value + 1;
        let supported_body = format!("if true then {value} else {next}");
        let supported_source = format!(
            "union Shape {{ Empty, Number(Integer), }}\n\
             function area using v(): Integer pure {{ {supported_body} }}\n\
             function seven using v(): Integer pure {{ 7 }}\n"
        );
        let supported = package_of(&supported_source);
        let supported_prepared = prepare(&supported, &["area", "seven"]);
        assert!(supported_prepared.unsupported().is_empty());
        assert!(matches!(
            jitted_call(&supported_prepared, "area", &[]),
            Ok(Evaluation {
                outcome: FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(actual))),
                ..
            }) if actual == Integer::from(value)
        ));

        let outside_body =
            format!("case Shape::Number({value}) {{ Shape::Number(n): n; Shape::Empty: {next}; }}");
        let outside_source = supported_source.replace(&supported_body, &outside_body);
        let package = package_of(&outside_source);
        let prepared = prepare(&package, &["area", "seven"]);
        assert_eq!(unsupported_names(&prepared), vec!["area".to_owned()]);
        assert_classifier_unsupported(&package, "area");
        assert!(matches!(
            jitted_call(&prepared, "area", &[]),
            Err(CallFailure::Unsupported(_))
        ));
        assert!(jitted_call(&prepared, "seven", &[]).is_ok());
    }
}

/// These quantified forms are outside this backend's published coverage. The
/// selected entry is named and refused; its unrelated supported peer runs.
#[trace("TC-1381")]
#[test]
fn unlisted_forms_are_reported_on_their_selected_entries() {
    for (name, parameters, result, body) in [
        (
            "for_all_entry",
            "c: Sequence<Integer>[0, 2]",
            "Boolean",
            "forall(x in c: x > 0)",
        ),
        (
            "some",
            "c: Sequence<Integer>[0, 2]",
            "Boolean",
            "exists(x in c: x > 0)",
        ),
        ("presence_entry", "", "Boolean", "present(Some(3))"),
    ] {
        let package = package_of(&format!(
            "function {name} using v({parameters}): {result} pure {{ {body} }}\n\
             function seven using v(): Integer pure {{ 7 }}\n"
        ));
        let prepared = prepare(&package, &[name, "seven"]);
        assert_eq!(unsupported_names(&prepared), vec![name.to_owned()]);
        assert_eq!(
            prepared.unsupported()[0].0.kind(),
            fsl_eval::execution::EntryKind::Function
        );
        assert_classifier_unsupported(&package, name);
        assert!(matches!(
            jitted_call(&prepared, name, &[]),
            Err(CallFailure::Unsupported(_))
        ));
        assert!(jitted_call(&prepared, "seven", &[]).is_ok());
    }
}

#[trace("TC-1380", "FR-295-AC-1", "FR-560-AC-2")]
#[test]
fn covered_floor_values_and_the_rational_example_use_exact_value_handles() {
    let package = package_of(
        "record Pair { x: Int[0, 9]; }\n\
         function half using v(a: Rational[-9, 9; 1, 9], h: Rational[1, 1; 2, 2]): Rational[-9, 9; 1, 18] pure { a * h }\n\
         function integerEqualsRational using v(a: Int[0, 9], b: Rational[0, 9; 1, 1]): Boolean pure { convert<Rational[0, 9; 1, 1]>(a) = b }\n\
         function rationalToInteger using v(a: Rational[0, 9; 1, 1]): Int[0, 9] pure { convert<Int[0, 9]>(a) }\n\
         function text using v(x: Text[0, 8; nfc]): Text[0, 8; nfc] pure { x }\n\
         function before using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a < b }\n\
         function textSize using v(x: Text[0, 8; nfc]): Integer pure { size(x) }\n\
         function textToInteger using v(x: Text[0, 8; nfc]): Int[0, 99] pure { convert<Int[0, 99]>(x) }\n\
         function decimalAdd using v(a: Decimal[-100, 100; 0, 2; nearest-even], b: Decimal[-100, 100; 0, 2; nearest-even]): Decimal[-100, 100; 0, 2; nearest-even] pure { a + b }\n\
         function pair using v(): Pair pure { Pair{x: 1} }\n\
         function pairField using v(p: Pair): Int[0, 9] pure { p.x }\n\
         function makeSeq using v(): Sequence<Int[0, 1]>[1, 2] pure { sequence[0, 1] }\n\
         function hasOne using v(): Boolean pure { contains(makeSeq(), 1) }\n\
         function firstValue using v(s: Sequence<Int[0, 1]>[1, 2]): Int[0, 1] pure { s[0] }\n\
         function dropFirstOne using v(s: Sequence<Int[0, 1]>[1, 2]): Sequence<Int[0, 1]>[0, 1] pure { dropFirst(s) }\n\
         function removeOneValue using v(s: Sequence<Int[0, 1]>[1, 2]): Sequence<Int[0, 1]>[0, 2] pure { removeOne(s, 1) }\n",
    );
    let prepared = prepare(
        &package,
        &[
            "half",
            "integerEqualsRational",
            "rationalToInteger",
            "text",
            "before",
            "textSize",
            "textToInteger",
            "decimalAdd",
            "pair",
            "pairField",
            "makeSeq",
            "hasOne",
            "firstValue",
            "dropFirstOne",
            "removeOneValue",
        ],
    );
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let half = compared_call(
        &package,
        &prepared,
        "half",
        &[
            Value::Rational(Rational::new(3_i64.into(), 1_i64.into()).expect("rational")),
            Value::Rational(Rational::new(1_i64.into(), 2_i64.into()).expect("rational")),
        ],
    );
    assert!(matches!(
        half.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(value)))
            if value == Rational::new(3_i64.into(), 2_i64.into()).expect("rational")
    ));
    let integer_equals_rational = compared_call(
        &package,
        &prepared,
        "integerEqualsRational",
        &[
            Value::Integer(Integer::from(2_i64)),
            Value::Rational(Rational::new(2_i64.into(), 1_i64.into()).expect("rational")),
        ],
    );
    assert!(
        matches!(
            integer_equals_rational.outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
        ),
        "{integer_equals_rational:?}"
    );
    let rational_to_integer = compared_call(
        &package,
        &prepared,
        "rationalToInteger",
        &[Value::Rational(
            Rational::new(3_i64.into(), 1_i64.into()).expect("rational"),
        )],
    );
    assert!(
        matches!(rational_to_integer.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) if value == Integer::from(3_i64))
    );

    let text = filament_exact::admit_text(
        &filament_exact::TextPayload::from_utf8(b"value").expect("text payload"),
        &filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc).expect("text type"),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let Outcome::Completed(text) = text else {
        panic!("the text argument is admitted");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "text", &[Value::Text(text)]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Text(_)))
    ));
    let text_a = filament_exact::admit_text(
        &filament_exact::TextPayload::from_utf8(b"a").expect("text payload"),
        &filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc).expect("text type"),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let text_b = filament_exact::admit_text(
        &filament_exact::TextPayload::from_utf8(b"b").expect("text payload"),
        &filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc).expect("text type"),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let (Outcome::Completed(text_a), Outcome::Completed(text_b)) = (text_a, text_b) else {
        panic!("text ordering arguments are admitted");
    };
    assert!(matches!(
        compared_call(
            &package,
            &prepared,
            "before",
            &[Value::Text(text_a.clone()), Value::Text(text_b)],
        )
        .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "textSize", &[Value::Text(text_a.clone())])

            .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(size)))
            if size == Integer::from(1_i64)
    ));
    let digits = filament_exact::admit_text(
        &filament_exact::TextPayload::from_utf8(b"42").expect("text payload"),
        &filament_exact::TextType::new(0, 8, filament_exact::TextProfile::Nfc).expect("text type"),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let Outcome::Completed(digits) = digits else {
        panic!("the numeric text argument is admitted");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "textToInteger", &[Value::Text(digits)])

            .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(42_i64)
    ));
    let sum = compared_call(
        &package,
        &prepared,
        "decimalAdd",
        &[
            Value::Decimal(Decimal::new(Integer::from(3_i64), 0)),
            Value::Decimal(Decimal::new(Integer::from(2_i64), 0)),
        ],
    );
    assert!(matches!(
        sum.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(value)))
            if value.numerically_equal(&Decimal::new(Integer::from(5_i64), 0))
    ));
    let pair = compared_call(&package, &prepared, "pair", &[]);
    let FamilyOutcome::Evaluated(Outcome::Completed(pair_value @ Value::Composite(_))) =
        pair.outcome
    else {
        panic!("pair construction returns a record");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "pairField", &[pair_value]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(1_i64)
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "makeSeq", &[]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(_)))
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "hasOne", &[]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    let make_seq = compared_call(&package, &prepared, "makeSeq", &[]);
    let FamilyOutcome::Evaluated(Outcome::Completed(sequence @ Value::Collection(_))) =
        make_seq.outcome
    else {
        panic!("sequence construction returns a collection");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "firstValue", std::slice::from_ref(&sequence)).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(0_i64)
    ));
    let dropped = compared_call(
        &package,
        &prepared,
        "dropFirstOne",
        std::slice::from_ref(&sequence),
    );
    assert!(matches!(
        dropped.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(ref value)))
            if value.elements().len() == 1
    ));
    let removed = compared_call(&package, &prepared, "removeOneValue", &[sequence]);
    assert!(matches!(
        removed.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(ref value)))
            if value.elements().len() == 1
    ));
}

#[trace("TC-1380", "FR-295-AC-1", "FR-560-AC-1")]
#[test]
fn jit_executes_map_filter_count_sum_and_fold() {
    let package = package_of(
        "type Count = Int[0, 2];\n\
         type Total = Integer;\n\
         type Half = Rational[0, 1; 1, 2];\n\
         function mapped using v(s: Sequence<Int[0, 3]>[1, 2]): Sequence<Int[0, 3]>[1, 2] pure { map(x in s: x) }\n\
         function filtered using v(s: Sequence<Int[0, 3]>[1, 2]): Sequence<Int[0, 3]>[0, 2] pure { filter(x in s: x > 0) }\n\
         function counted using v(s: Sequence<Int[0, 3]>[1, 2]): Count pure { count<Count>(x in s: x > 0) }\n\
         function summed using v(s: Sequence<Int[0, 3]>[1, 2]): Total pure { sum<Total>(x in s: x) }\n\
         function quotient using v(): Half pure { 1 / 2 }\n\
         function folded using v(s: Sequence<Int[0, 3]>[1, 2]): Total pure { fold<Total>(acc, x in s: acc + x, identity: 0) }\n",
    );
    let prepared = prepare(
        &package,
        &[
            "mapped", "filtered", "counted", "summed", "quotient", "folded",
        ],
    );
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let sequence_type = filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Sequence,
        ValueType::Int(
            filament_exact::IntegerInterval::new(0_i64.into(), 3_i64.into())
                .expect("the interval is non-empty"),
        ),
        Some(
            filament_exact::CardinalityBound::new(1, 2)
                .expect("the cardinality bound is non-empty"),
        ),
    );
    let sequence = filament_exact::form(
        &sequence_type,
        [1_i64, 2]
            .map(|value| Value::Integer(Integer::from(value)))
            .to_vec(),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let Outcome::Completed(input @ Value::Collection(_)) = sequence else {
        panic!("the input sequence is admitted");
    };
    for function in ["mapped", "filtered"] {
        assert!(matches!(
            compared_call(&package, &prepared, function, std::slice::from_ref(&input)).outcome,
            FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(_)))
        ));
    }
    assert!(matches!(
        compared_call(&package, &prepared, "counted", std::slice::from_ref(&input)).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(2_i64)
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "summed", std::slice::from_ref(&input)).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(3_i64)
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "quotient", &[]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(value)))
            if value.numerator() == &Integer::one() && value.denominator() == &Integer::from(2_i64)
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "folded", &[input]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(3_i64)
    ));
}

/// Fold absorption reads a bounded integer step from its native register.
#[trace("FR-560-AC-2")]
#[test]
fn bounded_fold_step_uses_register_operand() {
    let package = package_of(
        "type BoundedTotal = Int[0, 6];\n\
         function folded using v(s: Sequence<Int[0, 3]>[1, 2]): BoundedTotal pure { fold<BoundedTotal>(acc, x in s: acc + 0, identity: 0) }\n",
    );
    let prepared = prepare(&package, &["folded"]);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    let sequence_type = filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Sequence,
        ValueType::Int(
            filament_exact::IntegerInterval::new(0_i64.into(), 3_i64.into())
                .expect("the interval is non-empty"),
        ),
        Some(
            filament_exact::CardinalityBound::new(1, 2)
                .expect("the cardinality bound is non-empty"),
        ),
    );
    let input = filament_exact::form(
        &sequence_type,
        [1_i64, 2]
            .map(|value| Value::Integer(Integer::from(value)))
            .to_vec(),
        &mut filament_exact::Meter::new(crate::common::UNLIMITED),
    );
    let Outcome::Completed(input @ Value::Collection(_)) = input else {
        panic!("the input sequence is admitted");
    };
    let arguments = [input];

    let reference = interpreted(&package, "folded", &arguments, crate::common::UNLIMITED);
    let actual = jitted(&prepared, "folded", &arguments, crate::common::UNLIMITED);

    assert_eq!(actual.result, reference.result);
    assert_eq!(actual.charges, reference.charges);
}

const SOURCE: &str = "\
 function ok using v(a: Int[0, 9]): Integer pure { a + 1 }\n\
 function stamped using v(t: Timestamp): Boolean pure { true }\n\
 function text using v(t: Text[0, 4; nfd]): Boolean pure { true }\n\
 function wide using v(a: Int[0, 9223372036854775807], b: Int[0, 9223372036854775807]): Integer pure { a + b }\n";

#[trace("TC-1381")]
#[test]
fn a_parameter_of_an_unlisted_type_is_listed_with_that_type_and_the_rest_are_prepared() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["ok", "stamped", "ok"]);
    assert_eq!(unsupported_names(&prepared), vec!["stamped".to_owned()]);
    let (_, entry) = &prepared.unsupported()[0];
    assert_eq!(entry.backend, ExecutionBackendChoice::Jit);
    let UnsupportedCause::Untranslatable { construct, .. } = &entry.cause else {
        panic!("expected Untranslatable, got {:?}", entry.cause);
    };
    assert_eq!(
        *construct,
        UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp))
    );
    let called = jitted_call(&prepared, "stamped", &[]);
    assert!(matches!(called, Err(CallFailure::Unsupported(_))));
    assert!(jitted_call(&prepared, "ok", &[int(4)]).is_ok());
}

#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn an_operation_whose_result_does_not_fit_64_bits_uses_exact_values() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["wide"]);
    assert!(unsupported_names(&prepared).is_empty());
    let result =
        jitted_call(&prepared, "wide", &[int(i64::MAX), int(i64::MAX)]).expect("wide call");
    assert!(
        matches!(result.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) if value == Integer::from(i128::from(i64::MAX) * 2))
    );
}

/// TC-1381 FR-560-AC-6: host executable-memory refusal is attached to every
/// selected entry and returned through the normal unsupported call result.
#[trace("TC-1381", "FR-560-AC-6")]
#[test]
fn executable_memory_refusal_lists_and_rejects_every_selected_entry() {
    let package = package_of(
        "function one using v(): Integer pure { 1 }\n\
         function two using v(): Integer pure { 2 }\n\
         function three using v(): Integer pure { one() + two() }\n",
    );
    let entries = crate::common::select(&["one", "two", "three"]);
    let jit = fsl_jit::Jit;
    let denied = jit
        .prepare_with_executable_memory_provider_for_test(
            &package,
            &entries,
            &fsl_eval::execution::PrepareLimits::default(),
            &filament_exact::Cancel::new(),
            || false,
        )
        .expect("a denied executable-memory request is a prepared refusal");

    assert_eq!(denied.unsupported().len(), 3);
    for (selection, unsupported) in denied.unsupported() {
        assert_eq!(unsupported.backend, ExecutionBackendChoice::Jit);
        assert_eq!(
            unsupported.cause,
            UnsupportedCause::EnvironmentRefused(EnvironmentRefusal::ExecutableMemoryRefused)
        );
        let catalog = unsupported.catalog_code();
        assert_eq!(catalog.code(), "unimplemented_capability");
        assert_eq!(catalog.cause(), "environment-refused");
        let name = selection
            .name()
            .expect("test entries are named")
            .render_double_colon();
        let failure = crate::common::jitted_call(&denied, &name, &[])
            .expect_err("a denied executable-memory entry is unsupported");
        assert_eq!(failure.category().exit_code(), 21);
        let CallFailure::Unsupported(actual) = failure else {
            panic!("denied JIT call returns the typed unsupported failure");
        };
        assert_eq!(actual, *unsupported);
    }

    let allowed = jit
        .prepare_with_executable_memory_provider_for_test(
            &package,
            &entries,
            &fsl_eval::execution::PrepareLimits::default(),
            &filament_exact::Cancel::new(),
            || true,
        )
        .expect("an allowed executable-memory request translates the same entries");
    assert!(allowed.unsupported().is_empty());
    for name in ["one", "two", "three"] {
        assert!(crate::common::jitted_call(&allowed, name, &[]).is_ok());
    }
}
