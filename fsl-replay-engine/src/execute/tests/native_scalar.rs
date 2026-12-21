// SPDX-License-Identifier: AGPL-3.0-or-later
//! TC-1028 E1 to E14 and W1 to W5 through the real spine: a unit-language source is
//! composed (parse, check, emit), then `replay` recompiles it and binds native
//! `UUID`, `Timestamp` and `String` arguments. Neither compose nor `replay` reads the
//! unit's own package back through IR; IR's admission of the new forms is
//! asserted only by the admission-corpus rows in `fsl-package`.
//!
//! Every assertion compares typed fields (the evaluated value, the category,
//! the refusal's code, cause, parameter position and kernel class), never
//! message text.

use super::*;
use fsl_replay_base::test_support::prelude::*;

const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function equ using v(a: UUID, b: UUID): Boolean pure { a = b }\n\
    function neu using v(a: UUID, b: UUID): Boolean pure { a != b }\n\
    function eqt using v(a: Timestamp, b: Timestamp): Boolean pure { a = b }\n\
    function net using v(a: Timestamp, b: Timestamp): Boolean pure { a != b }\n\
    function eqs using v(a: String, b: String): Boolean pure { a = b }\n\
    function nes using v(a: String, b: String): Boolean pure { a != b }\n\
    function s using v(x: String): Boolean pure { x = \"abc\" }\n\
    function ns using v(x: String): Boolean pure { x != \"abc\" }\n\
    function txt using v(t: Text[0, 8; nfc]): Boolean pure { false }\n\
    function title using v(t: Text[1, 8; nfc]): Boolean pure { false }\n\
    function raw using v(t: Text[1, 8; unicode-scalars]): Boolean pure { false }\n";

const UUID_F: &str = "00112233-4455-6677-8899-aabbccddeeff";
const UUID_E: &str = "00112233-4455-6677-8899-aabbccddeefe";
const UUID_UPPER: &str = "00112233-4455-6677-8899-AABBCCDDEEFF";
const MIN: &str = "-170141183460469231731687303715884105728";
const MAX: &str = "170141183460469231731687303715884105727";

fn uuid(text: &str) -> WitnessValue {
    WitnessValue::Uuid(text.to_owned())
}

fn timestamp(text: &str) -> WitnessValue {
    WitnessValue::Timestamp(text.to_owned())
}

/// A request replaying `function(a, b)` over the unit through the real spine.
fn call(function: &str, a: WitnessValue, b: WitnessValue) -> ReplayRequestWire {
    let compiled = spine(
        UNIT,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let assignments = [a, b]
        .into_iter()
        .enumerate()
        .map(|(index, value)| CanonicalAssignment {
            parameter: parameter(&compiled, function, index),
            value,
        })
        .collect();
    request(
        UNIT.as_bytes(),
        &compiled,
        name(&[function]),
        ReplaySource::Input(assignments),
    )
}

/// The Boolean `function(a, b)` evaluates to through `replay`.
fn evaluates(function: &str, a: WitnessValue, b: WitnessValue) -> Option<EvaluatedValue> {
    let ReplayResult::Input(result) =
        replay(call(function, a, b), ReplayLimits::default()).expect("the replay runs")
    else {
        panic!("an Input-sourced request settles on the Input arm");
    };
    let expected = match result.value() {
        Some(EvaluatedValue::Boolean(true)) => Category::Success,
        Some(EvaluatedValue::Boolean(false)) => Category::Violation,
        other => panic!("expected a Boolean, got {other:?}"),
    };
    assert_eq!(result.category(), expected);
    result.value()
}

/// TC-1028 E6, E7, E14 (UUID): a canonical UUID pair binds through `replay`
/// and `=` and `!=` compare the payloads.
#[trace("TC-1028")]
#[test]
fn tc_1028_uuid_equality_runs_through_replay() {
    for (a, b, equal) in [(UUID_F, UUID_F, true), (UUID_F, UUID_E, false)] {
        assert_eq!(
            evaluates("equ", uuid(a), uuid(b)),
            Some(EvaluatedValue::Boolean(equal)),
            "{a} = {b}"
        );
        assert_eq!(
            evaluates("neu", uuid(a), uuid(b)),
            Some(EvaluatedValue::Boolean(!equal)),
            "{a} != {b}"
        );
    }
}

/// TC-1028 E9 to E13, E14 (Timestamp): a canonical Timestamp pair, the
/// signed 128-bit extremes included, binds through `replay` and compares by
/// nanosecond count.
#[trace("TC-1028")]
#[test]
fn tc_1028_timestamp_equality_runs_through_replay() {
    for (a, b, equal) in [
        ("0", "0", true),
        ("0", "1", false),
        ("-1", "0", false),
        (MIN, MIN, true),
        (MAX, MIN, false),
    ] {
        assert_eq!(
            evaluates("eqt", timestamp(a), timestamp(b)),
            Some(EvaluatedValue::Boolean(equal)),
            "{a} = {b}"
        );
        assert_eq!(
            evaluates("net", timestamp(a), timestamp(b)),
            Some(EvaluatedValue::Boolean(!equal)),
            "{a} != {b}"
        );
    }
}

/// TC-1028 E8, FR-056-AC-35 at the wire: the uppercase second operand is
/// refused `invalid_runtime_input`/`invalid-value` at position 1, over the
/// kernel's noncanonical class, and no comparison runs.
#[trace("FR-056-AC-35", "TC-1028")]
#[test]
fn tc_1028_noncanonical_uuid_is_refused_through_replay() {
    let refusal = replay(
        call("equ", uuid(UUID_F), uuid(UUID_UPPER)),
        ReplayLimits::default(),
    )
    .expect_err("the second operand is refused");
    assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
    assert_eq!(refusal.cause(), Some("invalid-value"));
    let ReplayRefusal::NativePayload { parameter, refusal } = refusal else {
        panic!("expected a native payload refusal, got {refusal:?}");
    };
    assert_eq!(parameter, 1);
    assert_eq!(
        refusal.cause,
        filament_exact::ConstructionCause::UuidNoncanonical
    );
}

/// TC-1028 Timestamp admission: a noncanonical spelling and a canonical
/// count outside the signed 128-bit domain are refused at the input, each
/// over its own kernel class.
#[trace("TC-1028")]
#[test]
fn tc_1028_noncanonical_and_out_of_domain_timestamps_are_refused_through_replay() {
    use filament_exact::ConstructionCause::{TimestampNoncanonical, TimestampOutOfDomain};
    for (text, class) in [
        ("+1", TimestampNoncanonical),
        ("00", TimestampNoncanonical),
        (
            "170141183460469231731687303715884105728",
            TimestampOutOfDomain,
        ),
    ] {
        let refusal = replay(
            call("eqt", timestamp("0"), timestamp(text)),
            ReplayLimits::default(),
        )
        .expect_err("the second operand is refused");
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput, "{text}");
        assert_eq!(refusal.cause(), Some("invalid-value"), "{text}");
        let ReplayRefusal::NativePayload { parameter, refusal } = refusal else {
            panic!("expected a native payload refusal, got {refusal:?}");
        };
        assert_eq!((parameter, refusal.cause), (1, class), "{text}");
    }
}

fn string(text: &str) -> WitnessValue {
    WitnessValue::String(text.to_owned())
}

/// A request replaying `function` over `values` as a `Witness` entry per
/// position, the entries in ascending parameter node id as FR-070 requires,
/// each the value's escaped JCS text.
fn witness_call(function: &str, values: &[WitnessValue]) -> ReplayRequestWire {
    let compiled = spine(
        UNIT,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let mut entries: Vec<String> = values
        .iter()
        .enumerate()
        .map(|(index, value)| {
            format!(
                "{}={}",
                fsl_replay_base::test_support::pn(&parameter(&compiled, function, index)),
                super::bounded_witness_text(&value)
            )
        })
        .collect();
    entries.sort();
    request(
        UNIT.as_bytes(),
        &compiled,
        name(&[function]),
        ReplaySource::Witness(
            Witness::parse(format!(
                "<<<assertion|{function}|c|{}>>>",
                entries.join(";")
            ))
            .expect("the transcript parses"),
        ),
    )
}

/// TC-1028 step 6 (FR-098-AC-13): E1 to E5 and their `!=` counterparts replay
/// through the real spine from String wire objects. The replay completes with
/// the row's Boolean; the proved verdict is `violation`, so a `true` row
/// settles `inconclusive` with cause `Verdicts` and a `false` row
/// `reproduced-without-witness`.
#[trace("TC-1028", "FR-098-AC-13")]
#[test]
fn tc_1028_string_equality_runs_through_replay() {
    for (id, a, b, equal) in [
        ("E1", "", "", true),
        ("E2", "abc", "abc", true),
        ("E3", "\u{e9}", "e\u{301}", false),
        ("E4", "A", "a", false),
        ("E5", UUID_F, UUID_F, true),
    ] {
        for (function, expected) in [("eqs", equal), ("nes", !equal)] {
            let ReplayResult::Input(result) = replay(
                call(function, string(a), string(b)),
                ReplayLimits::default(),
            )
            .unwrap_or_else(|refusal| panic!("{id} {function}: {refusal:?}")) else {
                panic!("an Input-sourced request settles on the Input arm");
            };
            assert_eq!(
                result.value(),
                Some(EvaluatedValue::Boolean(expected)),
                "{id} {function}"
            );
            if expected {
                assert_eq!(result.category(), Category::Success, "{id} {function}");
                assert_eq!(result.settlement(), InputSettlement::Inconclusive);
                assert!(
                    matches!(
                        result.disagreement(),
                        Some(fsl_replay_base::result::DisagreementCause::Verdicts { .. })
                    ),
                    "{id} {function}: {:?}",
                    result.disagreement()
                );
            } else {
                assert_eq!(result.category(), Category::Violation, "{id} {function}");
                assert_eq!(
                    result.settlement(),
                    InputSettlement::ReproducedWithoutWitness,
                    "{id} {function}"
                );
                assert!(result.disagreement().is_none(), "{id} {function}");
            }
        }
    }
}

/// TC-1028 step 7 (FR-098-AC-13): a value of another native kind is refused
/// `WrongValueKind` at its position before the call, from an `Input`
/// assignment and from a `Witness` entry; no String is read as a UUID,
/// Timestamp or Text and none of those as a String.
#[trace("TC-1028", "FR-098-AC-13")]
#[test]
fn tc_1028_a_wrong_native_kind_is_refused_before_the_call() {
    for (id, function, values, position) in [
        ("W1", "equ", vec![string(UUID_F), uuid(UUID_F)], 0),
        ("W2", "eqs", vec![string("abc"), uuid(UUID_F)], 1),
        ("W3", "eqs", vec![timestamp("0"), string("abc")], 0),
        (
            "W4",
            "eqs",
            vec![WitnessValue::Text("abc".to_owned()), string("abc")],
            0,
        ),
        ("W5", "txt", vec![string("abc")], 0),
    ] {
        let context = FixtureContext::new();
        let assignments = |compiled: &ComposedUnit| {
            values
                .iter()
                .map(|value| {
                    value
                        .checked_copy(context.bounds(), context.storage())
                        .expect("the fixture witness value copies within bounds")
                })
                .enumerate()
                .map(|(index, value)| CanonicalAssignment {
                    parameter: parameter(compiled, function, index),
                    value,
                })
                .collect::<Vec<_>>()
        };
        let compiled = spine(
            UNIT,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
        );
        let from_input = request(
            UNIT.as_bytes(),
            &compiled,
            name(&[function]),
            ReplaySource::Input(assignments(&compiled)),
        );
        for (arm, wire) in [
            ("Input", from_input),
            ("Witness", witness_call(function, &values)),
        ] {
            let refusal =
                replay(wire, ReplayLimits::default()).expect_err(&format!("{id} {arm}: refused"));
            assert_eq!(refusal.code(), Code::InvalidRuntimeInput, "{id} {arm}");
            assert_eq!(
                refusal.input_refusal(),
                Some(&InputRefusal::WrongValueKind {
                    parameter: position
                }),
                "{id} {arm}"
            );
        }
    }
}

/// `n` pairs of U+0065 U+0301: `2n` supplied scalars, `n` once NFC composes
/// them.
fn pairs(n: usize) -> String {
    "e\u{301}".repeat(n)
}

/// A request replaying `function` over one `Text` argument from the `Input`
/// arm and from the `Witness` arm.
fn text_calls(function: &str, text: &str) -> [(&'static str, ReplayRequestWire); 2] {
    let value = WitnessValue::Text(text.to_owned());
    let context = FixtureContext::new();
    let compiled = spine(
        UNIT,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let from_input = request(
        UNIT.as_bytes(),
        &compiled,
        name(&[function]),
        ReplaySource::Input(vec![CanonicalAssignment {
            parameter: parameter(&compiled, function, 0),
            value: value
                .checked_copy(context.bounds(), context.storage())
                .expect("the fixture witness value copies within bounds"),
        }]),
    );
    [
        ("Input", from_input),
        ("Witness", witness_call(function, &[value])),
    ]
}

/// TC-1044 step 3 (FR-056-AC-39): a `Text[1, 8; nfc]` parameter admits eight
/// pairs of U+0065 U+0301 (eight retained scalars, sixteen supplied) from an
/// `Input` assignment and from a `Witness` entry, and the call runs.
#[trace("TC-1044", "FR-056-AC-39")]
#[test]
fn tc_1044_eight_retained_scalars_are_admitted_on_input_and_witness() {
    for (arm, wire) in text_calls("title", &pairs(8)) {
        let result = replay(wire, ReplayLimits::default())
            .unwrap_or_else(|refusal| panic!("{arm}: {refusal:?}"));
        let evaluated = match result {
            ReplayResult::Input(result) => result.value(),
            ReplayResult::Witness(result) => result.value(),
            ReplayResult::ObservedTemporal(_) => panic!("scalar replay returned a temporal arm"),
            ReplayResult::ModelGraph(_) => panic!("scalar replay returned a state-graph arm"),
            ReplayResult::ProtocolAnalysis(_) => panic!("a protocol analysis arm"),
            ReplayResult::Hybrid(_) => panic!("a hybrid arm"),
        };
        assert_eq!(evaluated, Some(EvaluatedValue::Boolean(false)), "{arm}");
    }
}

/// TC-1044 step 3 (FR-056-AC-39): nine pairs (nine retained scalars) and the
/// empty text are outside `[1, 8]` and refuse `WrongValueKind` at the
/// parameter's position before the call, from `Input` and from `Witness`.
#[trace("TC-1044", "FR-056-AC-39")]
#[test]
fn tc_1044_a_text_outside_its_length_bounds_is_refused_before_the_call() {
    for (id, text) in [("nine pairs", pairs(9)), ("empty", String::new())] {
        for (arm, wire) in text_calls("title", &text) {
            let refusal =
                replay(wire, ReplayLimits::default()).expect_err(&format!("{id} {arm}: refused"));
            assert_eq!(refusal.code(), Code::InvalidRuntimeInput, "{id} {arm}");
            assert_eq!(
                refusal.input_refusal(),
                Some(&InputRefusal::WrongValueKind { parameter: 0 }),
                "{id} {arm}"
            );
        }
    }
}

/// TC-1044 step 3 (FR-056-AC-39): the length is measured in the slot's
/// profile. Eight pairs are sixteen scalars under `unicode-scalars` and
/// refuse; four pairs are eight and admit.
#[trace("TC-1044", "FR-056-AC-39")]
#[test]
fn tc_1044_the_length_is_measured_in_the_slots_profile() {
    for (arm, wire) in text_calls("raw", &pairs(8)) {
        let refusal = replay(wire, ReplayLimits::default()).expect_err(arm);
        assert_eq!(
            refusal.input_refusal(),
            Some(&InputRefusal::WrongValueKind { parameter: 0 }),
            "{arm}"
        );
    }
    for (arm, wire) in text_calls("raw", &pairs(4)) {
        replay(wire, ReplayLimits::default())
            .unwrap_or_else(|refusal| panic!("{arm}: {refusal:?}"));
    }
}

/// TC-1052 step 6 (FR-056-AC-40): `x = "abc"` and its `!=` counterpart replay
/// through the real spine from an `Input` String assignment. A `true` row
/// settles `inconclusive` with cause `Verdicts`, a `false` row
/// `reproduced-without-witness`.
#[trace("TC-1052", "FR-056-AC-40")]
#[test]
fn tc_1052_a_string_literal_comparison_runs_through_replay() {
    for (text, equal) in [("abc", true), ("ABC", false), ("", false)] {
        for (function, expected) in [("s", equal), ("ns", !equal)] {
            let compiled = spine(
                UNIT,
                &fsl_semantics::model::intake::ModelPackageInput::new(),
            );
            let request = request(
                UNIT.as_bytes(),
                &compiled,
                name(&[function]),
                ReplaySource::Input(vec![CanonicalAssignment {
                    parameter: parameter(&compiled, function, 0),
                    value: string(text),
                }]),
            );
            let ReplayResult::Input(result) = replay(request, ReplayLimits::default())
                .unwrap_or_else(|refusal| panic!("{text:?} {function}: {refusal:?}"))
            else {
                panic!("an Input-sourced request settles on the Input arm");
            };
            assert_eq!(
                result.value(),
                Some(EvaluatedValue::Boolean(expected)),
                "{text:?} {function}"
            );
            if expected {
                assert_eq!(result.category(), Category::Success, "{text:?} {function}");
                assert_eq!(result.settlement(), InputSettlement::Inconclusive);
                assert!(
                    matches!(
                        result.disagreement(),
                        Some(fsl_replay_base::result::DisagreementCause::Verdicts { .. })
                    ),
                    "{text:?} {function}: {:?}",
                    result.disagreement()
                );
            } else {
                assert_eq!(
                    result.category(),
                    Category::Violation,
                    "{text:?} {function}"
                );
                assert_eq!(
                    result.settlement(),
                    InputSettlement::ReproducedWithoutWitness,
                    "{text:?} {function}"
                );
                assert!(result.disagreement().is_none(), "{text:?} {function}");
            }
        }
    }
}
