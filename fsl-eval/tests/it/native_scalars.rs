// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-056 native scalar kinds evaluated from source text: record values
//! `String` against `UUID` and `Text` (TC-992, FR-056-AC-34) and
//! the `Bytes`, `JsonObject` and `Duration` natives (TC-1231).
//!
//! Each equality vector is run as an `=` / `!=` pair and the result of `!=`
//! must be the negation of `=`, so a constant-true or constant-false
//! evaluator cannot satisfy it.

use filament_eval::CallFailure;
use filament_eval::FamilyOutcome;
use filament_exact::{
    FieldValue, Integer, JsonObject, LimitKind, Needed, Outcome, Stop, TextPayload, TextProfile,
    TextType, Uuid, Value, ValueLimits,
};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::checking::{CheckMode, CheckingLimits};
use fsl_eval::value::CheckedPackageEvaluation;
use fsl_foundation::QualifiedName;
use fsl_package::CheckedPackage;
use fsl_semantics::check::SemanticCheckRefusal;
use fsl_semantics::model::intake::SelectedModels;
use fsl_semantics::model::object_environment::ObjectEnvironment;
use ix_trace_rs::trace;

use crate::support::kernel::{self, bounds, built, outcome_text, storage};
use crate::support::route;

mod collections;
mod operations;
mod text;

fn try_package(functions: &str) -> Result<CheckedPackage, Vec<SemanticCheckRefusal>> {
    let text = format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n{functions}"
    );
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        fsl_foundation::SourceIdentity::new("test", "native-scalars"),
        "native-scalars.native",
        text.as_bytes(),
        fsl_cst::SyntaxLimits::default(),
    )
    .expect("S1 reads the unit");
    assert!(parsed.is_admissible(), "{:?}", parsed.diagnostics());
    let unit = fsl_forms::build_unit(&parsed).expect("S2 builds the unit");
    let declarations = kernel::assemble(
        parsed.source().reference().clone(),
        crate::TEST_PACKAGE_NAME.to_owned(),
        unit,
        SelectedModels::default(),
        Vec::new(),
    )
    .expect("assembly");
    declarations
        .check(
            CheckMode::Linked,
            CheckingLimits::default(),
            &fsl_eval::value::S6aRewardEvaluator,
        )
        .map(CheckedPackage::link)
}

fn refusals_of(functions: &str) -> Vec<SemanticCheckRefusal> {
    match try_package(functions) {
        Err(refusals) => refusals,
        Ok(_) => panic!("the unit must be refused: {functions}"),
    }
}

fn package(functions: &str) -> CheckedPackage {
    try_package(functions).unwrap_or_else(|refusals| panic!("the unit checks: {refusals:?}"))
}

fn run(
    package: &dyn CheckedPackageEvaluation,
    name: &str,
    arguments: Vec<Value>,
) -> Result<Outcome<Value>, CallFailure> {
    package
        .call(
            &QualifiedName::unqualified(name, &bounds(), &storage()).expect("an identifier"),
            arguments,
            &ObjectEnvironment::default(),
            &mut route::root(&route::bounds()),
        )
        .map(|evaluation| match evaluation.outcome {
            FamilyOutcome::Evaluated(outcome) => outcome,
            other => panic!("a kernel outcome, not {other:?}"),
        })
}

fn truth(package: &CheckedPackage, name: &str, arguments: Vec<Value>) -> bool {
    match run(package, name, arguments).expect("the call runs") {
        Outcome::Completed(Value::Boolean(truth)) => truth,
        other => panic!("{name}: a completed Boolean, not {other:?}"),
    }
}

/// `=` gives `expected`, `!=` its negation.
fn assert_pair(
    package: &CheckedPackage,
    (eq, ne): (&str, &str),
    a: Value,
    b: Value,
    expected: bool,
) {
    assert_eq!(
        truth(package, eq, vec![copy(&a), copy(&b)]),
        expected,
        "{eq}"
    );
    assert_eq!(truth(package, ne, vec![a, b]), !expected, "{ne}");
}

fn string(text: &str) -> Value {
    built(Value::string(text, &bounds(), &storage()))
}

/// A copy of `value` under the roomy fixture limits.
fn copy(value: &Value) -> Value {
    built(value.checked_copy(&bounds(), &storage()))
}

/// Copies of `values` under the roomy fixture limits.
fn copies(values: &[Value]) -> Vec<Value> {
    values.iter().map(copy).collect()
}

fn uuid(text: &str) -> Value {
    Value::Uuid(Uuid::from_canonical_text(text).expect("canonical UUID"))
}

const UUID_A: &str = "00112233-4455-6677-8899-aabbccddeeff";
const UUID_B: &str = "00112233-4455-6677-8899-aabbccddeefe";

const STRING_UUID: &str = "\
    function eqs using v(a: String, b: String): Boolean pure { a = b }\n\
    function nes using v(a: String, b: String): Boolean pure { a != b }\n\
    function equ using v(a: UUID, b: UUID): Boolean pure { a = b }\n\
    function neu using v(a: UUID, b: UUID): Boolean pure { a != b }\n\
    function eqx using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { a = b }\n";

fn nfc_text(payload: &str) -> Value {
    let nfc = TextType::new(0, 8, TextProfile::Nfc).expect("a Text type");
    let payload = built(TextPayload::construct(payload, None, &bounds(), &storage()));
    let Outcome::Completed(text) =
        filament_exact::admit_text(&payload, &nfc, &bounds(), &storage())
    else {
        panic!("the payload is admitted");
    };
    Value::Text(text)
}

#[trace("TC-992", "FR-056-AC-34")]
#[test]
fn string_equality_is_the_exact_scalar_sequence_and_text_normalizes() {
    let package = package(STRING_UUID);
    assert_pair(&package, ("eqs", "nes"), string("abc"), string("abc"), true);
    // NFC e-acute against `e` + combining acute: unequal as native String...
    let composed = "\u{e9}";
    let decomposed = "e\u{301}";
    assert_pair(
        &package,
        ("eqs", "nes"),
        string(composed),
        string(decomposed),
        false,
    );
    // ...and equal under `Text[0, 8; nfc]`.
    assert!(truth(
        &package,
        "eqx",
        vec![nfc_text(composed), nfc_text(decomposed)]
    ));
    assert!(!truth(
        &package,
        "eqx",
        vec![nfc_text(composed), nfc_text("e")]
    ));
    // Native strings remain case sensitive.
    assert_pair(&package, ("eqs", "nes"), string("A"), string("a"), false);
}

#[trace("TC-992", "FR-056-AC-34")]
#[test]
fn uuid_equality_is_the_canonical_128_bits() {
    let package = package(STRING_UUID);
    assert_pair(&package, ("equ", "neu"), uuid(UUID_A), uuid(UUID_A), true);
    assert_pair(&package, ("equ", "neu"), uuid(UUID_A), uuid(UUID_B), false);
}

#[trace("TC-992", "FR-056-AC-34")]
#[test]
fn string_against_uuid_is_ill_typed_statically_and_wrong_kind_at_runtime() {
    // Static: the cross-type equality has no Boolean result.
    let refusals =
        refusals_of("function mixed using v(s: String, u: UUID): Boolean pure { s = u }\n");
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(refusals[0].cause.code(), fsl_foundation::Code::IllTyped);
    assert_eq!(refusals[0].cause.cause(), Some("type-mismatch"));
    // Runtime: each wrong native kind is refused as `wrong-value-kind` at its
    // parameter; neither is coerced to the other.
    let package = package(STRING_UUID);
    let wrong_uuid = run(&package, "equ", vec![string(UUID_A), uuid(UUID_A)]);
    assert!(
        matches!(
            wrong_uuid,
            Err(CallFailure::Input(InputRefusal::WrongValueKind {
                parameter: 0
            }))
        ),
        "{wrong_uuid:?}"
    );
    let wrong_string = run(&package, "eqs", vec![string("x"), uuid(UUID_A)]);
    assert!(
        matches!(
            wrong_string,
            Err(CallFailure::Input(InputRefusal::WrongValueKind {
                parameter: 1
            }))
        ),
        "{wrong_string:?}"
    );
}

// ---- Record values --------------------------------------------------------

const RECORDS: &str = "\
    record Street { name: Integer; }\n\
    record Address { street: Option<Street>; }\n\
    record Account { address: Address; }\n\
    function built using v(n: Int[0, 9]): Account pure { Account { address: Address { street: Some(Street { name: n }) } } }\n\
    function bare using v(): Account pure { Account { address: Address { street: none } } }\n\
    function named using v(a: Account): Boolean pure { present(a.address.street) and value(a.address.street).name = 7 }\n\
    function seven using v(): Boolean pure { named(built(7)) }\n\
    function eight using v(): Boolean pure { named(built(8)) }\n\
    function none_named using v(): Boolean pure { named(bare()) }\n\
    function equal_built using v(): Boolean pure { built(7) = built(7) }\n\
    function unequal_built using v(): Boolean pure { built(7) != built(8) }\n\
    function absent_differs using v(): Boolean pure { built(7) != bare() }\n";

#[test]
fn a_record_value_field_and_its_nested_optional_record_read_and_compare() {
    let package = package(RECORDS);
    assert!(truth(&package, "seven", vec![]));
    assert!(
        !truth(&package, "eight", vec![]),
        "the nested name decides the read"
    );
    assert!(
        !truth(&package, "none_named", vec![]),
        "an absent nested record is not present"
    );
    assert!(truth(&package, "equal_built", vec![]));
    assert!(truth(&package, "unequal_built", vec![]));
    assert!(truth(&package, "absent_differs", vec![]));
    // The result is a record value with its declared slots, not a reference.
    let Outcome::Completed(Value::Composite(account)) =
        run(&package, "bare", vec![]).expect("the call runs")
    else {
        panic!("an Account record value");
    };
    assert_eq!(account.slots().len(), 1);
    assert!(matches!(
        &account.slots()[0],
        FieldValue::Present(Value::Composite(_))
    ));
}

// ---- TC-1231: Duration, Bytes and JsonObject -------------------------------

const TIME: &str = "dimension Time; unit s : Time = rational(1, 1); \
                    unit ms : Time = rational(1, 1000) * s;\n";

#[trace("TC-1231", "FR-091-AC-56")]
#[test]
fn durations_are_quantities_of_seconds_and_compare_after_explicit_conversion() {
    let package = package(&format!(
        "{TIME}\
         function same_half using v(): Boolean pure {{ rational(3, 2) s = rational(3, 2) s }}\n\
         function differs using v(): Boolean pure {{ rational(3, 2) s = rational(2, 1) s }}\n\
         function via_ms using v(): Boolean pure {{ rational(3, 2) s = convert<Quantity<s>>(1500 ms) }}\n\
         function via_other_ms using v(): Boolean pure {{ rational(3, 2) s = convert<Quantity<s>>(1501 ms) }}\n\
         function before using v(a: Quantity<s>, b: Quantity<s>): Boolean pure {{ a < b }}\n\
         function summed using v(a: Quantity<s>, b: Quantity<s>): Quantity<s> pure {{ a + b }}\n\
         function sums using v(): Boolean pure {{ summed(rational(1, 2) s, rational(1, 1) s) = rational(3, 2) s }}\n"
    ));
    assert!(truth(&package, "same_half", vec![]));
    assert!(!truth(&package, "differs", vec![]));
    assert!(truth(&package, "via_ms", vec![]));
    assert!(!truth(&package, "via_other_ms", vec![]));
    assert!(truth(&package, "sums", vec![]), "FR-094 quantity addition");
    // D4: comparing a Quantity<s> with a Quantity<ms> without conversion is
    // refused statically.
    let refusals = refusals_of(&format!(
        "{TIME}function mixed using v(d: Quantity<s>, m: Quantity<ms>): Boolean pure {{ d = m }}\n"
    ));
    assert_eq!(refusals.len(), 1, "{refusals:?}");
    assert_eq!(
        (refusals[0].cause.code(), refusals[0].cause.cause()),
        (fsl_foundation::Code::IllTyped, Some("type-mismatch"))
    );
}

/// E1 to E13 and the L literals over `Bytes`.
#[trace("TC-1231", "FR-091-AC-56", "FR-093-AC-78")]
#[test]
fn bytes_equality_length_concat_and_literals() {
    let package = package(
        "function eqb using v(a: Bytes, b: Bytes): Boolean pure { a = b }\n\
         function neb using v(a: Bytes, b: Bytes): Boolean pure { a != b }\n\
         function lenb using v(a: Bytes): Integer pure { length(a) }\n\
         function catb using v(a: Bytes, b: Bytes): Bytes pure { concat(a, b) }\n\
         function lit using v(): Boolean pure { eqb(Bytes(\"00ff\"), Bytes(\"00ff\")) }\n",
    );
    let bytes = |octets: &[u8]| built(Value::bytes(octets, &bounds(), &storage()));
    assert_pair(&package, ("eqb", "neb"), bytes(&[]), bytes(&[]), true);
    assert_pair(
        &package,
        ("eqb", "neb"),
        bytes(&[0, 255]),
        bytes(&[0, 255]),
        true,
    );
    assert_pair(
        &package,
        ("eqb", "neb"),
        bytes(&[0, 255]),
        bytes(&[0, 254]),
        false,
    );
    assert_pair(&package, ("eqb", "neb"), bytes(&[]), bytes(&[0]), false);
    assert_pair(
        &package,
        ("eqb", "neb"),
        bytes(&[0, 255]),
        bytes(&[0, 255, 0]),
        false,
    );
    for (octets, expected) in [(&[][..], 0), (&[222, 173, 190, 239][..], 4)] {
        let outcome = run(&package, "lenb", vec![bytes(octets)]).unwrap();
        assert!(
            matches!(&outcome, Outcome::Completed(Value::Integer(value)) if *value == Integer::from(i64::from(expected))),
            "{outcome:?}"
        );
    }
    let joined = run(&package, "catb", vec![bytes(&[0, 255]), bytes(&[16])]).unwrap();
    assert!(
        matches!(joined, Outcome::Completed(Value::Bytes(ref octets)) if octets.as_slice() == [0, 255, 16]),
        "{joined:?}"
    );
    for (left, right) in [(&[][..], &[0, 255][..]), (&[0, 255][..], &[][..])] {
        let outcome = run(&package, "catb", vec![bytes(left), bytes(right)]).unwrap();
        assert!(
            matches!(&outcome, Outcome::Completed(Value::Bytes(value)) if value.as_slice() == [0, 255]),
            "{outcome:?}"
        );
    }
    let narrow = route::bounds_of(ValueLimits {
        text_input_bytes: 2,
        ..route::LIMITS
    });
    let denied = package
        .call(
            &QualifiedName::unqualified("catb", &bounds(), &storage()).unwrap(),
            vec![bytes(&[0, 255]), bytes(&[16])],
            &ObjectEnvironment::default(),
            &mut route::root(&narrow),
        )
        .expect("both input byte sequences are admitted");
    assert!(matches!(
        denied.outcome,
        FamilyOutcome::Evaluated(Outcome::Stopped(Stop::ValueLimit {
            limit: LimitKind::TextInputBytes,
            bound: 2,
            needed: Needed::Exact(3),
        }))
    ));
    assert!(truth(&package, "lit", vec![]));
}

/// E14 to E21 and the L literals over `JsonObject`.
#[trace("TC-1231", "FR-091-AC-56")]
#[test]
fn json_object_equality_and_literals() {
    let package = package(
        "function eqj using v(x: JsonObject, y: JsonObject): Boolean pure { x = y }\n\
         function nej using v(x: JsonObject, y: JsonObject): Boolean pure { x != y }\n\
         function lit using v(): Boolean pure { JsonObject(\"{\\\"a\\\":1}\") = JsonObject(\"{\\\"a\\\":1}\") }\n",
    );
    assert!(truth(&package, "lit", vec![]));
    let json =
        |text| Value::JsonObject(JsonObject::from_json_text(text, &bounds(), &storage()).unwrap());
    for (left, right, expected) in [
        (
            r#"{"a":1,"b":[true,null]}"#,
            r#"{"a":1,"b":[true,null]}"#,
            true,
        ),
        (
            r#"{"a":1,"b":[true,null]}"#,
            r#"{"a":1,"b":[null,true]}"#,
            false,
        ),
        (
            r#"{"a":1,"b":[true,null]}"#,
            r#"{"a":2,"b":[true,null]}"#,
            false,
        ),
        (r#"{"a":1,"b":[true,null]}"#, r#"{"a":1}"#, false),
        ("{}", "{}", true),
        ("[]", "{}", false),
        ("null", "0", false),
    ] {
        assert_pair(&package, ("eqj", "nej"), json(left), json(right), expected);
    }
}

pub(crate) use crate::support::family_text;

/// A call's outcome with its value rendered by [`outcome_text`], or its refusal.
fn debug_of(result: &Result<Outcome<Value>, CallFailure>) -> String {
    match result {
        Ok(outcome) => outcome_text(outcome),
        Err(refusal) => format!("{refusal:?}"),
    }
}

/// `entry` over `arguments` on the source route and on the package route over
/// the strictly admitted emitted bytes, as the debug form of each result.
fn both_routes(functions: &str, entry: &str, arguments: &[Value]) -> (String, String) {
    with_routes(functions, |source, bare| {
        (
            debug_of(&run(source, entry, copies(arguments))),
            debug_of(&run(bare, entry, copies(arguments))),
        )
    })
}

fn with_routes<T>(
    functions: &str,
    check: impl FnOnce(&CheckedPackage, &fsl_package::BarePackage<'_>) -> T,
) -> T {
    use fsl_semantics::library::LibraryName;
    let package = package(functions);
    let emission = fsl_package::emit(
        &package,
        &fsl_package::EmitRequest::new(fsl_package::EmitLimits::fixture()),
    )
    .expect("the checked package emits its native literals");
    let no_models =
        fsl_model_intake::package_input(std::iter::empty::<&[u8]>(), &bounds(), &storage())
            .expect("no model imports");
    let read = fsl_package::read_evaluation_emission(
        &package,
        &emission,
        LibraryName::new(crate::TEST_PACKAGE_NAME).expect("library name"),
        &no_models,
        fsl_package::V2ReadLimits::fixture(),
        fsl_package::EmitLimits::fixture(),
        fsl_package::SourceWitnessSupplier::new(&emission),
    )
    .expect("strict checked-package/v2 admission accepts the native literals");
    let admitted = read.admitted();
    let (witness_bounds, witness_storage) = fsl_package_base::V2ReadLimits::fixture()
        .execution_resources(&filament_exact::Cancel::new());
    let identities =
        fsl_package::identity_rows(&emission, admitted, &witness_bounds, &witness_storage).expect("identity rows");
    let equality = fsl_package::equality_witness(&emission, admitted, &witness_bounds, &witness_storage)
        .expect("equality witness");
    let bare = fsl_package::BarePackage::new(admitted)
        .with_supply(
            fsl_package::BareSupply {
                identities: &identities,
                equality: Some(&equality),
            },
            &witness_bounds,
            &witness_storage,
        )
        .expect("the fixture budget admits the supply");
    check(&package, &bare)
}

#[trace("FR-093-AC-6", "FR-093-AC-50")]
#[test]
fn checked_text_equality_preserves_the_operand_profile() {
    with_routes(
        r#"function e3 using v(x: Text[0, 8; nfc]): Boolean pure { x = Text("é") }"#,
        |source, bare| {
            let argument = nfc_text("e\u{301}");
            assert!(truth(source, "e3", vec![copy(&argument)]));
            bare.project_function("e3", &bounds(), &storage())
                .expect("the checked Text equality projects")
                .expect("the emitted function exists");
            assert!(matches!(
                run(bare, "e3", vec![argument]),
                Ok(Outcome::Completed(Value::Boolean(true)))
            ));
        },
    );
}

const BYTES_ROUTES: &str = "\
    record Blob { data: Bytes; }\n\
    function eqb using v(a: Bytes, b: Bytes): Boolean pure { a = b }\n\
    function lenb using v(a: Bytes): Integer pure { length(a) }\n\
    function catb using v(a: Bytes, b: Bytes): Bytes pure { concat(a, b) }\n\
    function via_record using v(): Boolean pure { Blob { data: Bytes(\"00ff\") }.data = Bytes(\"00ff\") }\n\
    function via_call using v(): Boolean pure { eqb(Bytes(\"00ff\"), Bytes(\"00ff\")) }\n\
    function via_let using v(): Boolean pure { let b = Bytes(\"00ff\") in b = Bytes(\"00ff\") }\n\
    function lit_len using v(): Integer pure { length(Bytes(\"deadbeef\")) }\n\
    function lit_cat using v(): Bytes pure { concat(Bytes(\"00ff\"), Bytes(\"10\")) }\n\
    function e12 using v(a: Bytes, b: Bytes): Boolean pure { length(concat(a, b)) = length(a) + length(b) }\n\
    function e13 using v(a: Bytes, b: Bytes, c: Bytes): Boolean pure { concat(concat(a, b), c) = concat(a, concat(b, c)) }\n";

const JSON_ROUTES: &str = "\
    record Doc { data: JsonObject; }\n\
    function eqj using v(x: JsonObject, y: JsonObject): Boolean pure { x = y }\n\
    function via_record using v(): Boolean pure { Doc { data: JsonObject(\"{\\\"a\\\":1,\\\"b\\\":[true,null]}\") }.data = JsonObject(\"{\\\"a\\\":1,\\\"b\\\":[true,null]}\") }\n\
    function via_call using v(): Boolean pure { eqj(JsonObject(\"[]\"), JsonObject(\"[]\")) }\n\
    function via_let using v(): Boolean pure { let x = JsonObject(\"null\") in x = JsonObject(\"null\") }\n\
    function differs using v(): Boolean pure { JsonObject(\"3\") != JsonObject(\"{}\") }\n\
    function nej using v(x: JsonObject, y: JsonObject): Boolean pure { x != y }\n\
    function echo using v(x: JsonObject): JsonObject pure { x }\n";

/// FR-091-AC-56, FR-093-AC-78, TC-1231 E12, E13, L11: Bytes composition holds,
/// and `length` of a literal is its octet count.
#[trace("TC-1231", "FR-091-AC-56", "FR-093-AC-78")]
#[test]
fn bytes_composition_and_literal_length() {
    let package = package(BYTES_ROUTES);
    let bytes = |octets: &[u8]| built(Value::bytes(octets, &bounds(), &storage()));
    assert!(truth(
        &package,
        "e12",
        vec![bytes(&[0]), bytes(&[255, 238])]
    ));
    let outcome = run(&package, "lit_len", vec![]).unwrap();
    assert!(
        matches!(&outcome, Outcome::Completed(Value::Integer(value)) if *value == Integer::from(4_i64)),
        "{outcome:?}"
    );
    assert!(truth(
        &package,
        "e13",
        vec![bytes(&[1]), bytes(&[2]), bytes(&[3])]
    ));
    let left = run(&package, "catb", vec![bytes(&[1, 2]), bytes(&[3])]).unwrap();
    assert!(
        matches!(&left, Outcome::Completed(Value::Bytes(value)) if value.as_slice() == [1, 2, 3]),
        "{left:?}"
    );
}

/// FR-091-AC-56, TC-1231 E22: Bytes and JsonObject literals compare equal over
/// record fields, call results and `let` bindings.
#[trace("TC-1231", "FR-091-AC-56")]
#[test]
fn native_literals_compare_over_record_call_and_let_routes() {
    let bytes = package(BYTES_ROUTES);
    let json = package(JSON_ROUTES);
    for name in ["via_record", "via_call", "via_let"] {
        assert!(truth(&bytes, name, vec![]), "Bytes {name}");
        assert!(truth(&json, name, vec![]), "JsonObject {name}");
    }
    assert!(truth(&json, "differs", vec![]));
}

/// FR-091-AC-56, TC-1231 P6 and E14 to E21: every canonical JSON root is a
/// `JsonObject`, equal only to the same value and kind.
#[trace("TC-1231", "FR-091-AC-56")]
#[test]
fn json_object_admits_every_canonical_root_and_compares_by_value() {
    let package = package(JSON_ROUTES);
    let json =
        |text| Value::JsonObject(JsonObject::from_json_text(text, &bounds(), &storage()).unwrap());
    let roots = [
        "{}",
        "[]",
        "3",
        r#""x""#,
        "null",
        "true",
        r#"{"z":2,"é":1}"#,
    ];
    for (index, left) in roots.iter().enumerate() {
        for (other, right) in roots.iter().enumerate() {
            assert_pair(
                &package,
                ("eqj", "nej"),
                json(left),
                json(right),
                index == other,
            );
        }
        let echoed = run(&package, "echo", vec![json(left)]).unwrap();
        assert!(
            matches!(&echoed, Outcome::Completed(Value::JsonObject(value)) if value.canonical_text() == *left),
            "{left}: {echoed:?}"
        );
    }
}

/// FR-091-AC-56, FR-091-AC-78, FR-093-AC-78, FR-940-AC-70, TC-1231 step 6: the
/// source route and the strict checked-package/v2 route give the same result
/// for every Bytes and JsonObject literal, comparison, length and concat.
#[trace("TC-1231", "FR-091-AC-56", "FR-093-AC-78", "FR-940-AC-70")]
#[test]
fn source_and_strict_package_routes_agree_on_native_literals_and_operations() {
    let bytes = |octets: &[u8]| built(Value::bytes(octets, &bounds(), &storage()));
    let cases: Vec<(&str, &str, Vec<Value>)> = vec![
        (BYTES_ROUTES, "via_record", vec![]),
        (BYTES_ROUTES, "via_call", vec![]),
        (BYTES_ROUTES, "via_let", vec![]),
        (BYTES_ROUTES, "lit_len", vec![]),
        (BYTES_ROUTES, "lit_cat", vec![]),
        (
            BYTES_ROUTES,
            "eqb",
            vec![bytes(&[0, 255]), bytes(&[0, 255])],
        ),
        (BYTES_ROUTES, "eqb", vec![bytes(&[]), bytes(&[0])]),
        (BYTES_ROUTES, "lenb", vec![bytes(&[222, 173])]),
        (BYTES_ROUTES, "catb", vec![bytes(&[]), bytes(&[0, 255])]),
        (BYTES_ROUTES, "catb", vec![bytes(&[0, 255]), bytes(&[])]),
        (BYTES_ROUTES, "e12", vec![bytes(&[0]), bytes(&[255, 238])]),
        (JSON_ROUTES, "via_record", vec![]),
        (JSON_ROUTES, "via_call", vec![]),
        (JSON_ROUTES, "via_let", vec![]),
        (JSON_ROUTES, "differs", vec![]),
    ];
    for (functions, entry, arguments) in cases {
        let (source, packaged) = both_routes(functions, entry, &arguments);
        assert!(source.contains("Completed"), "{entry}: {source}");
        assert_eq!(source, packaged, "{entry}");
    }
}

/// FR-091-AC-79, TC-1231 D1 to D3, D8: a `Duration` parameter takes the type
/// and values of a `Quantity<s>` parameter and compares, converts, adds and
/// orders as one.
#[trace("TC-1231", "FR-091-AC-79")]
#[test]
fn a_duration_parameter_is_the_seconds_quantity_in_equality_conversion_and_arithmetic() {
    use filament_exact::{Quantity, Rational, ValueType};
    let package = package(&format!(
        "{TIME}\
         function dur using v(d: Duration): Boolean pure {{ d = rational(3, 2) s }}\n\
         function qty using v(d: Quantity<s>): Boolean pure {{ d = rational(3, 2) s }}\n\
         function via_ms using v(d: Duration, m: Quantity<ms>): Boolean pure {{ d = convert<Quantity<s>>(m) }}\n\
         function plus using v(d: Duration, e: Duration): Boolean pure {{ d + e = rational(2, 1) s }}\n\
         function before using v(d: Duration, e: Duration): Boolean pure {{ d < e }}\n"
    ));
    let parameter = |name: &str, index: usize| {
        let callable = package
            .checked()
            .functions()
            .callable(name)
            .expect("a callable");
        let ValueType::Quantity(unit) = &callable.parameters()[index].1 else {
            panic!("{name} takes a quantity");
        };
        unit.clone()
    };
    assert_eq!(
        parameter("dur", 0),
        parameter("qty", 0),
        "D1: Duration is the type of a Quantity<s> parameter"
    );
    let rational = |numerator: i64, denominator: i64| -> Rational {
        built(kernel::rational(
            Integer::from(numerator),
            Integer::from(denominator),
        ))
    };
    let seconds = |name: &str, index: usize, value: Rational| {
        Value::Quantity(Quantity::new(value, parameter(name, index)))
    };
    // D2.
    for ((numerator, denominator), expected) in [((3, 2), true), ((2, 1), false)] {
        assert_eq!(
            truth(
                &package,
                "dur",
                vec![seconds("dur", 0, rational(numerator, denominator))]
            ),
            expected
        );
        assert_eq!(
            truth(
                &package,
                "qty",
                vec![seconds("qty", 0, rational(numerator, denominator))]
            ),
            expected
        );
    }
    // D3.
    for (milliseconds, expected) in [(1500, true), (1501, false)] {
        assert_eq!(
            truth(
                &package,
                "via_ms",
                vec![
                    seconds("via_ms", 0, rational(3, 2)),
                    seconds("via_ms", 1, rational(milliseconds, 1)),
                ]
            ),
            expected
        );
    }
    // D8.
    let pair = |left, right| {
        vec![
            seconds("plus", 0, rational(left, 2)),
            seconds("plus", 1, rational(right, 2)),
        ]
    };
    assert!(truth(&package, "plus", pair(1, 3)));
    assert!(!truth(&package, "plus", pair(1, 2)));
    assert!(truth(&package, "before", pair(1, 3)));
    assert!(!truth(&package, "before", pair(3, 1)));
}
