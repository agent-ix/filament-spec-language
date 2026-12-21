// SPDX-License-Identifier: AGPL-3.0-or-later

use super::check;
use filament_eval::FamilyOutcome;
use filament_exact::{Outcome, Value, ValueType};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_replay::spine::DependencyInput;
use fsl_replay_base::test_support::prelude::{fixture_integer_value, FixtureContext};
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;
use std::hash::{DefaultHasher, Hash, Hasher};

pub(super) fn call(
    checked: &fsl_replay::spine::CheckedUnit,
    function: &str,
    arguments: Vec<Value>,
) -> Value {
    let evaluation = fsl_eval::simulation::test_route::with_ctx(|ctx| {
        checked.package().call(
            &QualifiedName::unqualified(function, ctx.bounds(), ctx.builder()).unwrap(),
            arguments,
            &ObjectEnvironment::default(),
            ctx,
        )
    })
    .expect("public call admits");
    match evaluation.outcome {
        FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
        other => panic!("expected a completed value: {other:?}"),
    }
}

fn evaluated(body: &str, function: &str) -> Value {
    let checked = check(body, &DependencyInput::default()).expect("well-typed source");
    call(&checked, function, vec![])
}

#[test]
#[trace("TC-1231", "FR-091-AC-56", "FR-091-AC-78")]
#[trace("FSpec-TC-280", "FSpec-FR-322-AC-103")]
fn byte_concatenation_preserves_zero_octets_and_input_order() {
    let value = evaluated(
        "function octets using v(): Boolean pure { concat(Bytes(\"0001\"), Bytes(\"ff00\")) = Bytes(\"0001ff00\") and length(concat(Bytes(\"0001\"), Bytes(\"ff00\"))) = 4 and concat(Bytes(\"0001\"), Bytes(\"ff00\")) != concat(Bytes(\"ff00\"), Bytes(\"0001\")) }",
        "octets",
    );
    assert!(matches!(value, Value::Boolean(true)));
}

#[test]
#[trace("TC-1231", "TC-992", "FR-091-AC-56")]
#[trace("FSpec-TC-280", "FSpec-FR-149-AC-23")]
fn native_json_and_raw_strings_preserve_distinct_payload_meanings() {
    let value = evaluated(
        r#"function meanings using v(): Boolean pure { JsonObject("[null,false,7]") != JsonObject("[false,null,7]") and JsonObject("null") != JsonObject("\"null\"") and "é" != "é" }"#,
        "meanings",
    );
    assert!(matches!(value, Value::Boolean(true)));
}

#[test]
#[trace("TC-1231")]
fn duration_addition_compares_after_explicit_unit_conversion() {
    let value = evaluated("dimension Time; unit s : Time = rational(1,1); unit ms : Time = rational(1,1000) * s; function seconds using v(d: Quantity<s>): Quantity<s> pure { d + rational(1,4) s } function total using v(): Boolean pure { seconds(convert<Quantity<s>>(1750 ms)) = 2 s and seconds(convert<Quantity<s>>(1750 ms)) != 1750 s }", "total");
    assert!(matches!(value, Value::Boolean(true)));
}

#[test]
#[trace("FR-056-AC-23", "TC-992")]
fn raw_strings_keep_canonical_equivalents_distinct_and_never_become_uuid_values() {
    let value = evaluated("function raw using v(): Boolean pure { \"é\" != \"é\" and \"00112233-4455-6677-8899-aabbccddeeff\" = \"00112233-4455-6677-8899-aabbccddeeff\" }","raw");
    assert!(matches!(value, Value::Boolean(true)));
    let error = check(
        "function mismatch using v(text: String, token: UUID): Boolean pure { text = token }",
        &DependencyInput::default(),
    )
    .unwrap_err();
    assert_eq!(error.code(), fsl_foundation::Code::IllTyped, "{error:?}");
}

const COUNTER: &str = "function unpack using v(n: Int[0,100001]): Integer pure decreases(n) { if n = 0 then 7 else unpack(n - 1) + 1 }";

#[test]
#[trace("FR-262-AC-1", "TC-734")]
fn recursive_evaluation_completes_with_the_expected_value() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let checked = check(COUNTER, &DependencyInput::default()).expect("decreasing recursion checks");
        let objects = ObjectEnvironment::default();
        let evaluation = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let function = QualifiedName::unqualified("unpack", ctx.bounds(), ctx.builder()).unwrap();
            checked.package().call(&function, vec![Value::Integer(fixture_integer_value(100_000))], &objects, ctx)
        }).expect("public invocation admits");
        assert!(matches!(evaluation.outcome, FamilyOutcome::Evaluated(Outcome::Completed(Value::Integer(ref n))) if *n == fixture_integer_value(100_007)), "{evaluation:?}");
    }).unwrap().join().unwrap();
}

#[test]
fn nested_value_type_copy_compare_hash_debug_and_drop_use_bounded_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let fixture = FixtureContext::new();
            let mut value_type = ValueType::Integer;
            for _ in 0..100_000 {
                value_type = ValueType::option(value_type, fixture.bounds(), fixture.storage())
                    .expect("one more option type fits the fixture limits");
            }
            let mut depth = 0;
            let mut cursor = &value_type;
            while let ValueType::Option(inner) = cursor {
                depth += 1;
                cursor = inner;
            }
            assert!(matches!(cursor, ValueType::Integer));
            assert_eq!(depth, 100_000);
            let copied = value_type
                .checked_copy(fixture.bounds(), fixture.storage())
                .expect("the bounded copy preserves the option type");
            assert_eq!(value_type, copied);
            let mut left = DefaultHasher::new();
            let mut right = DefaultHasher::new();
            value_type.hash(&mut left);
            copied.hash(&mut right);
            assert_eq!(left.finish(), right.finish());
            let debug = format!("{value_type:?}");
            assert!(debug.starts_with("Option("));
            assert!(debug.contains("Integer"));
            assert_eq!(debug.matches("Option(").count(), 100_000);
            drop(copied);
            drop(value_type);
        })
        .unwrap()
        .join()
        .unwrap();
}

#[test]
fn recursively_built_record_values_compare_clone_and_drop_at_real_depth() {
    std::thread::Builder::new().stack_size(512 * 1024).spawn(|| {
        let source = "record Link { head: Int[0,9]; tail: Option<Link>; } function chain using v(n: Int[0,100000]): Option<Link> pure decreases(n) { if n = 0 then none else Some(Link { head: 7, tail: chain(n - 1) }) }";
        let checked = check(source,&DependencyInput::default()).expect("guarded recursive record type checks");
        let depth = 100_000_u64;
        let evaluation = fsl_eval::simulation::test_route::with_ctx(|ctx| {
            let function = QualifiedName::unqualified("chain", ctx.bounds(), ctx.builder()).unwrap();
            checked.package().call(&function, vec![Value::Integer(fixture_integer_value(i128::from(depth)))], &ObjectEnvironment::default(), ctx)
        }).expect("call admits");
        let FamilyOutcome::Evaluated(Outcome::Completed(value)) = evaluation.outcome else {panic!("recursive construction must complete: {evaluation:?}")};
        let mut cursor = &value;
        let mut length = 0;
        loop {
            let Value::Option(option) = cursor else {panic!("chain is an option")};
            let Some(payload) = option.payload() else {break};
            let Value::Composite(link) = payload else {panic!("present chain is a record")};
            assert!(matches!(&link.slots()[0],filament_exact::FieldValue::Present(Value::Integer(head)) if *head == fixture_integer_value(7)));
            let filament_exact::FieldValue::Present(tail) = &link.slots()[1] else {panic!("required optional-valued tail has a value")};
            cursor = tail;
            length += 1;
        }
        assert_eq!(length,100_000);
        let fixture = FixtureContext::new();
        let cloned = value
            .checked_copy(fixture.bounds(), fixture.storage())
            .expect("the fixture bound copies the recursively built value");
        let equal = fsl_eval::simulation::test_route::with_ctx(|ctx| filament_exact::planned_equality(&value,&cloned,ctx.bounds(),ctx.builder()));
        assert!(matches!(equal,Outcome::Completed(true)));
        drop(cloned);
        drop(value);
    }).unwrap().join().unwrap();
}

#[test]
#[trace("FR-650-AC-10", "TC-1231")]
fn duration_wire_payloads_keep_exact_magnitudes_and_require_the_declared_unit() {
    use filament_exact::Cancel;
    use filament_semantic_value::supplied_stop::SuppliedLimits;
    use fsl_replay::spine::{self, Call, CallOutcome, CallValue, SpineLimits, WireArgument};
    use fsl_semantics::model::intake::ModelPackageInput;
    use serde_json::json;
    let source = format!("{}dimension Time; unit s : Time = rational(1,1); unit ms : Time = rational(1,1000) * s; function offset using v(d: Quantity<s>): Quantity<s> pure {{ d + rational(1,4) s }}",super::HEADER);
    let invoke = |numerator: i64, denominator: i64, unit: &str| {
        let mut call = Call::new(
            "offset".into(),
            vec![],
            fsl_replay_base::limits::default_value_limits(),
            SuppliedLimits::default(),
        );
        call.wire_arguments.push(WireArgument {parameter:"d".into(),selected_object:None,value:json!({
            "kind":"quantity","unit":unit,"magnitude":{"kind":"rational","numerator":numerator.to_string(),"denominator":denominator.to_string()}
        })});
        spine::run(spine::RunRequest::new(
            fsl_replay::CompileUnit {
                source: fsl_foundation::SourceIdentity::new(
                    "boundary-tests",
                    "original:duration-payload",
                ),
                package_name: "duration-payload".into(),
                path: "duration.native",
                bytes: source.as_bytes(),
            },
            &ModelPackageInput::default(),
            &DependencyInput::default(),
            SpineLimits::default(),
            &call,
            &ObjectEnvironment::default(),
            &Cancel::new(),
        ))
        .map(|execution| execution.outcome)
    };
    for (n, d, expected_n, expected_d) in [
        (-1_i64, 4_i64, 0_i64, 1_i64),
        (0, 1, 1, 4),
        (7, 4, 2, 1),
        (99_999_999, 4, 25_000_000, 1),
    ] {
        let outcome = invoke(n, d, "s").expect("canonical Time payload admits");
        let CallOutcome::Completed(CallValue::Written(value)) = outcome else {
            panic!("quantity call must complete: {outcome:?}")
        };
        assert_eq!(
            value,
            json!({"kind":"quantity","unit":"s","magnitude":{"kind":"rational","numerator":expected_n.to_string(),"denominator":expected_d.to_string()}})
        );
    }
    let error = invoke(1, 4, "ms").unwrap_err();
    assert_eq!(
        error.code(),
        fsl_foundation::Code::InvalidRuntimeInput,
        "{error:?}"
    );
    let spine::RunRefusal::Argument {
        position,
        ref defect,
    } = *error
    else {
        panic!("unit mismatch is a typed argument defect: {error:?}")
    };
    assert_eq!(position, 0);
    assert_eq!(defect.cause.to_string(), "wrong-value-kind");
    assert_eq!(error.details().unwrap().get("path"), Some(&json!("/unit")));
}
