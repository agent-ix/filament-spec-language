// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-560: the coverage the JIT publishes and the disposition of every entry
//! outside it.

use filament_eval::{
    CallFailure, EnvironmentRefusal, ExecutionBackendChoice, FamilyOutcome, UnsupportedCause,
    UntranslatableConstruct, UntranslatableLocation,
};
use filament_exact::{Cancel, Integer, Outcome, Value, ValueType};
use fsl_eval::execution::coverage::{first_outside, CoverageLocation};
use fsl_eval::execution::PreparedEntries;
use fsl_eval::execution::{CoverageOperation, CoverageOperator, CoverageValueType, Interpreter};
use fsl_jit::Jit;
use fsl_qualification::{
    run_parity_with_reference, ParityFunctionCase, ParityInputs, ParityLimits, SourceFile,
};
use ix_trace_rs::trace;

use crate::common::{
    int, interpreted, jitted, jitted_call, package_of, prepare, unsupported_names,
};
use crate::public_execution::compared_call;
use std::sync::Arc;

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
        "forall",
        "exists",
        "reaches",
        "union",
        "case",
        "seq",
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
        CoverageValueType::Union,
    ] {
        assert!(coverage.value_types.contains(&value_type), "{value_type:?}");
    }
    assert!(!coverage.value_types.contains(&CoverageValueType::Timestamp));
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
    for (operator, operands) in [
        ("query-forall", vec![CoverageValueType::Collection]),
        ("query-exists", vec![CoverageValueType::Collection]),
        (
            "reaches",
            vec![CoverageValueType::Reference, CoverageValueType::Reference],
        ),
    ] {
        assert!(coverage.operations.contains(&CoverageOperation {
            operator: CoverageOperator::Other(operator.to_owned()),
            operand_types: operands,
            result_type: CoverageValueType::Boolean,
        }));
    }
}

#[trace("TC-1381", "FR-560-AC-8", "FR-563-AC-1")]
#[test]
fn union_parameters_case_arms_and_seq_translate_with_interpreter_parity() {
    let source =
        "union Choice { Number(Int[0, 9]), Flag(Boolean) }\n\
         union Mixed { Safe(Integer), Timed(Timestamp) }\n\
         function add using v(a: Integer, b: Integer): Integer pure { a + b }\n\
         function echoChoice using v(item: Choice): Choice pure { item }\n\
         function makeNumber using v(item: Int[0, 9]): Choice pure { Choice::Number(item) }\n\
         function makeFlag using v(item: Boolean): Choice pure { Choice::Flag(item) }\n\
         function inspect using v(item: Choice): Integer pure { case item { Choice::Number(n): n; Choice::Flag(flag): if flag then 9 else 0; } }\n\
         function makeSequence using v(): Sequence<Integer>[3, 3] pure { sequence[1, 2, 3] }\n\
         function mixedIdentity using v(item: Mixed): Mixed pure { item }\n\
         function mixedCase using v(item: Mixed): Integer pure { case item { Mixed::Safe(n): n; Mixed::Timed(t): 0; } }\n";
    let package = package_of(source);
    let prepared = prepare(
        &package,
        &[
            "add",
            "echoChoice",
            "makeNumber",
            "makeFlag",
            "inspect",
            "makeSequence",
            "mixedIdentity",
            "mixedCase",
        ],
    );
    assert_eq!(
        unsupported_names(&prepared),
        vec!["mixedIdentity".to_owned(), "mixedCase".to_owned()]
    );
    let (_, unsupported) = &prepared.unsupported()[0];
    let UnsupportedCause::Untranslatable {
        construct,
        location: unsupported_location,
    } = &unsupported.cause
    else {
        panic!(
            "expected a type coverage refusal, got {:?}",
            unsupported.cause
        );
    };
    assert_eq!(
        *construct,
        UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp))
    );
    let mixed_identity = package
        .checked()
        .functions()
        .callable("mixedIdentity")
        .expect("mixedIdentity is checked")
        .identity()
        .clone();
    assert!(matches!(
        unsupported_location,
        UntranslatableLocation::FunctionParameter { function, slot: 0 }
            if function == &mixed_identity
    ));
    let location_bounds = crate::common::bounds(crate::common::ROOMY);
    let location_storage = crate::common::fixture_storage();
    let outside = first_outside(
        &package,
        "mixedIdentity",
        fsl_jit::coverage(),
        &location_bounds,
        &location_storage,
    )
    .expect("coverage walk succeeds")
    .expect("the union parameter is outside coverage");
    assert!(matches!(
        outside.location,
        CoverageLocation::FunctionParameter { function, slot: 0 }
            if function == mixed_identity
    ));
    let mixed_case = prepared
        .unsupported()
        .iter()
        .find(|(selection, _)| {
            selection
                .name()
                .is_some_and(|name| name.render_double_colon() == "mixedCase")
        })
        .expect("the union parameter remains first with case");
    let UnsupportedCause::Untranslatable {
        construct,
        location: unsupported_location,
    } = &mixed_case.1.cause
    else {
        panic!("expected the unlisted union member type");
    };
    assert_eq!(
        *construct,
        UntranslatableConstruct::ValueType(Box::new(ValueType::Timestamp))
    );
    let mixed_case_identity = package
        .checked()
        .functions()
        .callable("mixedCase")
        .expect("mixedCase is checked")
        .identity()
        .clone();
    assert!(matches!(
        unsupported_location,
        UntranslatableLocation::FunctionParameter { function, slot: 0 }
            if function == &mixed_case_identity
    ));
    let outside = first_outside(
        &package,
        "mixedCase",
        fsl_jit::coverage(),
        &location_bounds,
        &location_storage,
    )
    .expect("coverage walk succeeds")
    .expect("the case parameter is outside coverage");
    assert!(matches!(
        outside.location,
        CoverageLocation::FunctionParameter { function, slot: 0 }
            if function == mixed_case_identity
    ));

    let number = compared_call(&package, &prepared, "makeNumber", &[int(7)]);
    let FamilyOutcome::Evaluated(Outcome::Completed(number)) = number.outcome else {
        panic!("the number union member is constructed");
    };

    let parity_corpus = tempfile::tempdir().expect("a parity corpus directory");
    std::fs::write(
        parity_corpus.path().join("complete-v1.json"),
        br#"{"vectors":[]}"#,
    )
    .expect("the empty parity corpus writes");
    let parity_number = compared_call(&package, &prepared, "makeNumber", &[int(7)]);
    let FamilyOutcome::Evaluated(Outcome::Completed(parity_number)) = parity_number.outcome else {
        panic!("the parity number union member is constructed");
    };
    let parity_number: Arc<[Value]> = vec![parity_number].into();
    let parity_source = source.as_bytes().to_vec();
    let source_files = vec![SourceFile {
        path: "union.native".to_owned(),
        bytes: parity_source.clone(),
    }];
    let parity_package = Arc::new(package_of(source));
    let mut parity_inputs = ParityInputs::new(parity_corpus.path());
    parity_inputs.count = 1;
    parity_inputs.functions.extend([
        ParityFunctionCase {
            id: "union-parameter-without-case".to_owned(),
            source: parity_source.clone(),
            source_files: source_files.clone(),
            package: Arc::clone(&parity_package),
            function: "echoChoice".to_owned(),
            arguments: vec![Arc::clone(&parity_number)],
        },
        ParityFunctionCase {
            id: "union-parameter-with-case".to_owned(),
            source: parity_source.clone(),
            source_files: source_files.clone(),
            package: Arc::clone(&parity_package),
            function: "inspect".to_owned(),
            arguments: vec![Arc::clone(&parity_number)],
        },
        ParityFunctionCase {
            id: "seq-without-arguments".to_owned(),
            source: parity_source,
            source_files,
            package: parity_package,
            function: "makeSequence".to_owned(),
            arguments: vec![Vec::<Value>::new().into()],
        },
    ]);
    let jit = Jit;
    let backends = [(
        ExecutionBackendChoice::Jit,
        &jit as &dyn fsl_eval::execution::SuppliedBackend,
        Some(fsl_jit::coverage()),
    )];
    let parity_report = run_parity_with_reference(
        &Interpreter,
        &backends,
        &parity_inputs,
        &ParityLimits::default(),
        &Cancel::new(),
    )
    .expect("union and seq function parity cases run");
    assert_eq!(
        parity_report.exit_code(),
        0,
        "{:#?}",
        parity_report.backends[0].findings
    );
    assert!(parity_report.backends[0].compared > 3);
    assert!(parity_report.backends[0].unsupported.is_empty());
    assert!(parity_report.backends[0].findings.is_empty());

    assert!(matches!(
        compared_call(
            &package,
            &prepared,
            "echoChoice",
            std::slice::from_ref(&number)
        )
        .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Union(_)))
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "inspect", &[number]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(7_i64)
    ));

    let flag = compared_call(&package, &prepared, "makeFlag", &[Value::Boolean(true)]);
    let FamilyOutcome::Evaluated(Outcome::Completed(flag)) = flag.outcome else {
        panic!("the flag union member is constructed");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "inspect", &[flag]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(9_i64)
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "add", &[int(2), int(3)]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value)))
            if value == Integer::from(5_i64)
    ));
    let sequence = compared_call(&package, &prepared, "makeSequence", &[]);
    let FamilyOutcome::Evaluated(Outcome::Completed(Value::Collection(sequence))) =
        sequence.outcome
    else {
        panic!("seq produces a collection");
    };
    assert!(matches!(
        sequence.elements(),
        [Value::Integer(one), Value::Integer(two), Value::Integer(three)]
            if one == &Integer::from(1_i64)
                && two == &Integer::from(2_i64)
                && three == &Integer::from(3_i64)
    ));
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
            Value::Rational(crate::common::rational(3, 1)),
            Value::Rational(crate::common::rational(1, 2)),
        ],
    );
    assert!(matches!(
        half.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Rational(value)))
            if value == crate::common::rational(3, 2)
    ));
    let integer_equals_rational = compared_call(
        &package,
        &prepared,
        "integerEqualsRational",
        &[
            Value::Integer(Integer::from(2_i64)),
            Value::Rational(crate::common::rational(2, 1)),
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
        &[Value::Rational(crate::common::rational(3, 1))],
    );
    assert!(
        matches!(rational_to_integer.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(value))) if value == Integer::from(3_i64))
    );

    let text = crate::common::admitted_text(b"value");
    let Outcome::Completed(text) = text else {
        panic!("the text argument is admitted");
    };
    assert!(matches!(
        compared_call(&package, &prepared, "text", &[Value::Text(text)]).outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Text(_)))
    ));
    let text_a = crate::common::admitted_text(b"a");
    let text_b = crate::common::admitted_text(b"b");
    let (Outcome::Completed(text_a), Outcome::Completed(text_b)) = (text_a, text_b) else {
        panic!("text ordering arguments are admitted");
    };
    assert!(matches!(
        compared_call(
            &package,
            &prepared,
            "before",
            &[
                Value::Text(crate::common::copy_text(&text_a)),
                Value::Text(text_b)
            ],
        )
        .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    assert!(matches!(
        compared_call(&package, &prepared, "textSize", &[Value::Text(crate::common::copy_text(&text_a))])

            .outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(size)))
            if size == Integer::from(1_i64)
    ));
    let digits = crate::common::admitted_text(b"42");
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
            Value::Decimal(crate::common::decimal(3, 0)),
            Value::Decimal(crate::common::decimal(2, 0)),
        ],
    );
    assert!(matches!(
        sum.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Decimal(value)))
            if crate::common::same_decimal(&value, &crate::common::decimal(5, 0))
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
        ValueType::Int(crate::common::interval(0, 3)),
        Some(
            filament_exact::CardinalityBound::new(1, 2)
                .expect("the cardinality bound is non-empty"),
        ),
    );
    let sequence = crate::common::admitted_form(
        &sequence_type,
        Vec::from([1_i64, 2].map(|value| Value::Integer(Integer::from(value)))),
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

#[trace("TC-1381", "FR-560-AC-1", "FR-560-AC-5")]
#[test]
fn forall_and_exists_match_the_interpreter_on_empty_and_early_deciding_sequences() {
    let package = crate::common::package_with_mode(
        "function every using v(s: Sequence<Int[0, 3]>[0, 4]): Boolean pure { forall(x in s: x < 3) }\n\
         function some using v(s: Sequence<Int[0, 3]>[0, 4]): Boolean pure { exists(x in s: x = 2) }\n\
         function orderedSome using v(s: Sequence<Int[0, 3]>[0, 4]): Boolean pure { exists(x in s: x = 2 or convert<Rational[-3, 3; 1, 1]>(1) / convert<Rational[-3, 3; 1, 1]>(x - 1) > convert<Rational[-3, 3; 1, 1]>(0)) }\n",
        filament_semantic_value::checking::CheckMode::Kernel,
    );
    let prepared = prepare(&package, &["every", "some", "orderedSome"]);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );

    let sequence_type = filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Sequence,
        ValueType::Int(crate::common::interval(0, 3)),
        Some(
            filament_exact::CardinalityBound::new(0, 4).expect("the sequence bound includes empty"),
        ),
    );
    let mut generated = vec![vec![]];
    for first in 0..=3 {
        generated.push(vec![first]);
        for second in 0..=3 {
            generated.push(vec![first, second]);
            for third in 0..=3 {
                generated.push(vec![first, second, third]);
            }
        }
    }
    for values in generated {
        let Outcome::Completed(input @ Value::Collection(_)) = crate::common::admitted_form(
            &sequence_type,
            values
                .iter()
                .map(|value| Value::Integer(Integer::from(i64::from(*value))))
                .collect(),
        ) else {
            panic!("the sequence input is admitted");
        };
        for function in ["every", "some", "orderedSome"] {
            let arguments = std::slice::from_ref(&input);
            let expected = interpreted(&package, function, arguments, crate::common::ROOMY);
            let actual = crate::common::jitted(
                &prepared,
                &package,
                function,
                arguments,
                crate::common::ROOMY,
            );
            assert_eq!(actual.result, expected.result, "{function} over {values:?}");
        }
    }

    let ordered = |values: Vec<i64>| {
        let Outcome::Completed(input @ Value::Collection(_)) = crate::common::admitted_form(
            &sequence_type,
            values
                .into_iter()
                .map(|value| Value::Integer(Integer::from(value)))
                .collect(),
        ) else {
            panic!("the ordered sequence input is admitted");
        };
        compared_call(&package, &prepared, "orderedSome", &[input])
    };
    let early_true = ordered(vec![2, 1]);
    let later_refusal = ordered(vec![1, 2]);
    assert!(matches!(
        early_true.outcome,
        FamilyOutcome::Evaluated(Outcome::Completed(Value::Boolean(true)))
    ));
    assert!(matches!(
        later_refusal.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(_))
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
        ValueType::Int(crate::common::interval(0, 3)),
        Some(
            filament_exact::CardinalityBound::new(1, 2)
                .expect("the cardinality bound is non-empty"),
        ),
    );
    let input = crate::common::admitted_form(
        &sequence_type,
        Vec::from([1_i64, 2].map(|value| Value::Integer(Integer::from(value)))),
    );
    let Outcome::Completed(input @ Value::Collection(_)) = input else {
        panic!("the input sequence is admitted");
    };
    let arguments = [input];

    let reference = interpreted(&package, "folded", &arguments, crate::common::ROOMY);
    let actual = jitted(
        &prepared,
        &package,
        "folded",
        &arguments,
        crate::common::ROOMY,
    );

    assert_eq!(actual.result, reference.result);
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
    let called = jitted_call(&prepared, &package, "stamped", &[]);
    assert!(matches!(called, Err(CallFailure::Unsupported(_))));
    assert!(jitted_call(&prepared, &package, "ok", &[int(4)]).is_ok());
}

#[trace("FR-560-AC-2", "FR-295-AC-1")]
#[test]
fn an_operation_whose_result_does_not_fit_64_bits_uses_exact_values() {
    let package = package_of(SOURCE);
    let prepared = prepare(&package, &["wide"]);
    assert!(unsupported_names(&prepared).is_empty());
    let result = jitted_call(&prepared, &package, "wide", &[int(i64::MAX), int(i64::MAX)])
        .expect("wide call");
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
        let failure = crate::common::jitted_call(&denied, &package, &name, &[])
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
        assert!(crate::common::jitted_call(&allowed, &package, name, &[]).is_ok());
    }
}

/// A sequence of `length` small integers admitted as `Sequence<Int[0, 3]>[1, 8]`.
fn small_sequence(length: usize) -> Value {
    let sequence_type = filament_exact::CollectionType::new(
        filament_exact::CollectionKind::Sequence,
        ValueType::Int(crate::common::interval(0, 3)),
        Some(
            filament_exact::CardinalityBound::new(1, 8)
                .expect("the cardinality bound is non-empty"),
        ),
    );
    let elements = (0..length)
        .map(|index| Value::Integer(Integer::from((index % 4) as i64)))
        .collect();
    let Outcome::Completed(value @ Value::Collection(_)) =
        crate::common::admitted_form(&sequence_type, elements)
    else {
        panic!("the input sequence is admitted");
    };
    value
}

/// A stop injected inside a compiled iteration is a cancellation, never a
/// verdict, and every iteration offers its own stop point: a longer input
/// can be stopped later than a shorter one, and past the last stop point the
/// call completes with the interpreter's value. A handle tripped before the
/// call stops it before any dispatch.
#[trace("FR-1056-AC-3", "FR-560-AC-2", "FR-560-AC-1")]
#[test]
fn a_stop_inside_a_compiled_iteration_is_a_cancellation_never_a_verdict() {
    use crate::common::{bounds, jitted_over, jitted_stopping, ROOMY};
    use filament_eval::{SessionLimits, StopAtStep};
    use filament_exact::{Cancel, CancelCause};
    use std::num::NonZeroU64;

    let package = package_of(
        "type Total = Integer;\n\
         type Count = Int[0, 8];\n\
         function folded using v(s: Sequence<Int[0, 3]>[1, 8]): Total pure { fold<Total>(acc, x in s: acc + x, identity: 0) }\n\
         function summed using v(s: Sequence<Int[0, 3]>[1, 8]): Total pure { sum<Total>(x in s: x) }\n\
         function counted using v(s: Sequence<Int[0, 3]>[1, 8]): Count pure { count<Count>(x in s: x > 0) }\n",
    );
    let names = ["folded", "summed", "counted"];
    let prepared = prepare(&package, &names);
    assert!(
        prepared.unsupported().is_empty(),
        "{:?}",
        prepared.unsupported()
    );
    for function in names {
        let mut last_stop = Vec::new();
        for length in [1, 8] {
            let arguments = [small_sequence(length)];
            let want = interpreted(&package, function, &arguments, ROOMY);
            assert!(
                want.result.contains("Completed"),
                "{function}: {}",
                want.result
            );
            let mut stopped = 0_u64;
            let mut completed = false;
            for step in 1..=400_u64 {
                let at = Some(StopAtStep {
                    step: NonZeroU64::new(step).expect("a step"),
                    cause: CancelCause::Requested,
                });
                let got = jitted_stopping(
                    &prepared,
                    &package,
                    function,
                    &arguments,
                    ROOMY,
                    SessionLimits::default(),
                    at,
                );
                if got.cancelled {
                    assert!(
                        got.stop.is_some(),
                        "{function} {length} step {step}: a stop carries its record"
                    );
                    assert!(got.result != want.result, "{function} {length} step {step}");
                    stopped = step;
                } else {
                    assert_eq!(got.result, want.result, "{function} {length} step {step}");
                    completed = true;
                    break;
                }
            }
            assert!(completed, "{function} {length} never completed");
            assert!(stopped > 0, "{function} {length} was never stopped");
            last_stop.push(stopped);
        }
        assert!(
            last_stop[1] > last_stop[0],
            "{function}: a longer sequence is stoppable later ({last_stop:?})"
        );

        let tripped = Cancel::new();
        tripped.cancel(CancelCause::Requested);
        let result = jitted_over(
            &prepared,
            function,
            &[small_sequence(8)],
            &bounds_with(&tripped),
            SessionLimits::default(),
            None,
        );
        assert!(
            matches!(result, Err(CallFailure::Cancelled(CancelCause::Requested))),
            "{function}: {result:?}"
        );
    }

    fn bounds_with(cancel: &Cancel) -> filament_exact::Bounds {
        filament_exact::Bounds::new(*bounds(ROOMY).limits(), cancel.clone())
    }
}
