// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-098-AC-8 to AC-10 (TC-906): composite and leaf-family arguments
//! replay from an `Input` assignment and from a witness value text, and
//! refuse by kind, by domain and at the request's limits.

use crate::settle::replay_result_function_json;
use filament_exact::{Integer, ValueType};
use filament_semantic_value::call::InputRefusal;
use filament_semantic_value::supplied_stop::{
    AttemptedCount, SuppliedEvent, SuppliedLimitKind, SuppliedPhase, SuppliedStop,
};
use ix_trace_rs::trace;

use super::*;
use fsl_replay_base::witness::{QuantityMagnitude, WitnessBinding, WitnessField, WitnessSlot};

/// A compiled unit under test.
struct Fixture {
    source: String,
    compiled: ComposedUnit,
    /// Documents beyond the source: the model package.
    provision: Vec<Vec<u8>>,
}

fn fixture(body: &str) -> Fixture {
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{body}");
    let compiled = spine(
        &source,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    Fixture {
        source,
        compiled,
        provision: Vec::new(),
    }
}

/// A fixture compiled under the raised S1 and S3 limits a very large source
/// needs, as the proving run would have run it.
fn fixture_with_raised_limits(body: &str) -> Fixture {
    let source = format!("language \"ix:native\" edition \"1-draft\";\n{PROFILE}{body}");
    let raised = SpineLimits {
        source: fsl_cst::SyntaxLimits {
            source_bytes: 1 << 28,
            tokens: 1 << 28,
            nodes: 1 << 28,
            work_units: 1 << 20,
            ..fsl_cst::SyntaxLimits::default()
        },
        checking: SpineLimits::default()
            .checking
            .with_nodes(1 << 40)
            .with_input_bytes(1 << 40)
            .with_work_budget(1 << 40),
        package: fsl_replay_spine::spine::PackageEmissionLimits::default().with_output_bytes(1 << 40),
        ..SpineLimits::default()
    };
    let compiled = compose(
        SourceIdentity::new(AUTHORITY, IDENTITY),
        IDENTITY,
        source.as_bytes(),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &fsl_replay_spine::spine::DependencyInput::default(),
        raised,
    )
    .expect("the unit compiles under the raised limits");
    Fixture {
        source,
        compiled,
        provision: Vec::new(),
    }
}

/// A fixture over the `acme/orders` model package (`M::Widget`,
/// `M::Rock`), which the request's byte provision carries.
fn model_fixture(body: &str) -> Fixture {
    let document = std::fs::read(concat!(
        env!("CARGO_MANIFEST_DIR"),
        "/../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    let source = format!(
        "language \"ix:native\" edition \"1-draft\";\n{MODEL_PROFILE}\
         model M = \"acme/orders\";\n{body}"
    );
    let packages = fsl_model_intake::package_input([document.as_slice()]).unwrap();
    let compiled = spine(&source, &packages);
    Fixture {
        source,
        compiled,
        provision: vec![document],
    }
}

impl Fixture {
    fn parameter(&self, function: &str) -> NodeKey {
        parameter(&self.compiled, function, 0)
    }

    /// The declared type of `function`'s one parameter.
    fn declared(&self, function: &str) -> ValueType {
        let graph = self.compiled.package.checker_record();
        let callable = graph
            .checked()
            .functions()
            .callable(function)
            .expect("declared");
        callable.parameters()[0].1.clone()
    }

    fn record_id(&self, name: &str) -> NodeKey {
        let types = self.compiled.package.checked().scope().types();
        let record = types
            .composites()
            .find(|declaration| declaration.name() == name)
            .expect("a declared record");
        record.key().clone()
    }

    fn enum_id(&self, name: &str) -> NodeKey {
        let graph = self.compiled.package.checker_record().semantic_graph();
        let node = graph
            .nodes()
            .find(|node| {
                matches!(
                    node.nominal_payload(),
                    Some(fsl_semantics::value::nominal_payload::NominalPayload::Enum(
                        _
                    ))
                ) && node
                    .declaration()
                    .and_then(<[_]>::last)
                    .is_some_and(|last| last.as_str() == name)
            })
            .expect("a declared enum");
        node.key().clone()
    }

    fn request(&self, function: &str, source: ReplaySource) -> ReplayRequestWire {
        let mut wire = request(
            self.source.as_bytes(),
            &self.compiled,
            name(&[function]),
            source,
        );
        wire.documents.extend(self.provision.iter().cloned());
        wire
    }

    fn input(&self, function: &str, value: WitnessValue) -> ReplayRequestWire {
        self.request(function, typed_input(self.parameter(function), value))
    }

    fn witness(&self, function: &str, value: &WitnessValue) -> ReplayRequestWire {
        let parameter = self.parameter(function);
        let text = value.to_value_text().unwrap();
        let transcript = format!(
            "<<<assertion|{function}|c|{}={text}>>>",
            fsl_replay_base::test_support::pn(&parameter)
        );
        self.request(
            function,
            ReplaySource::Witness(Witness::parse(transcript).unwrap()),
        )
    }

    /// `value` replayed on both arms.
    fn both(
        &self,
        function: &str,
        value: WitnessValue,
    ) -> [Result<ReplayResult, ReplayRefusal>; 2] {
        [
            replay(self.witness(function, &value), ReplayLimits::default()),
            replay(self.input(function, value), ReplayLimits::default()),
        ]
    }
}

fn int(value: i64) -> WitnessValue {
    WitnessValue::ExactInteger(Integer::from(value))
}

fn field(name: &str, slot: WitnessSlot) -> WitnessField {
    WitnessField {
        name: name.to_owned(),
        slot,
    }
}

fn present(name: &str, value: WitnessValue) -> WitnessField {
    field(name, WitnessSlot::Present(value))
}

/// An agreeing replay: the call's verdict is the refuted one.
fn assert_reproduced(result: Result<ReplayResult, ReplayRefusal>) -> ReplayResult {
    let result = result.expect("the replay runs");
    match &result {
        ReplayResult::Witness(arm) => assert_eq!(
            arm.settlement(),
            WitnessSettlement::ReproducedWithEvaluatedWitness
        ),
        ReplayResult::Input(arm) => {
            assert_eq!(arm.settlement(), InputSettlement::ReproducedWithoutWitness);
        }
        ReplayResult::ObservedTemporal(_) => panic!("composite replay returned a temporal arm"),
        ReplayResult::ModelGraph(_) => panic!("composite replay returned a state-graph arm"),
        ReplayResult::ProtocolAnalysis(_) => panic!("a protocol analysis arm"),
        ReplayResult::Hybrid(_) => panic!("a hybrid arm"),
    }
    assert_eq!(result.category(), Category::Violation);
    result
}

fn assert_wrong_kind(result: Result<ReplayResult, ReplayRefusal>, what: &str) {
    assert_eq!(
        result.as_ref().err().and_then(ReplayRefusal::input_refusal),
        Some(&InputRefusal::WrongValueKind { parameter: 0 }),
        "{what}: expected WrongValueKind at position 0, got {result:?}"
    );
}

const NESTED: &str = "record Inner { a: Int[0, 9]; b: Boolean?; }\n\
     record Outer { i: Inner; o: Option<Int[0, 9]>; s: Sequence<Int[0, 9]>[0, 3]; }\n\
     function p using v(x: Outer): Boolean pure { x.i.a < 5 }\n";

/// The AC-8 counterexample: `a` is 7, so `p` is false.
fn outer(fixture: &Fixture, a: WitnessValue, s: Vec<WitnessValue>) -> WitnessValue {
    WitnessValue::Record {
        declaration: fixture.record_id("Outer"),
        fields: vec![
            present(
                "i",
                WitnessValue::Record {
                    declaration: fixture.record_id("Inner"),
                    fields: vec![present("a", a), present("b", WitnessValue::Boolean(true))],
                },
            ),
            present("o", WitnessValue::Option(Some(Box::new(int(5))))),
            present("s", WitnessValue::Sequence(s)),
        ],
    }
}

/// FR-098-AC-8 (TC-906): a predicate over nested composite values replays
/// its counterexample from an `Input` assignment and from a `Witness` entry,
/// and each settles as AC-2 states, with the replayed call evaluating the
/// nested values (a smaller `a` makes the predicate hold, so the replay
/// disagrees instead).
#[trace("TC-906", "FR-098-AC-8")]
#[test]
fn tc_906_a_nested_composite_counterexample_replays_on_both_arms() {
    let fixture = fixture(NESTED);
    for result in fixture.both("p", outer(&fixture, int(7), vec![int(1), int(2)])) {
        let result = assert_reproduced(result);
        assert!(result.charges().work_units > 0);
    }
    for result in fixture.both("p", outer(&fixture, int(3), vec![int(1), int(2)])) {
        let result = result.expect("the replay runs");
        assert_eq!(result.category(), Category::Success);
        assert!(matches!(
            result.disagreement(),
            Some(fsl_replay_base::result::DisagreementCause::Verdicts { .. })
        ));
    }
}

/// FR-098-AC-8 (TC-906): each malformed argument refuses `WrongValueKind`
/// naming position 0, before the call, on both arms.
#[trace("TC-906", "FR-098-AC-8")]
#[test]
fn tc_906_a_value_the_declared_type_does_not_admit_refuses_by_kind() {
    let fixture = fixture(NESTED);
    let (inner, outer_id) = (fixture.record_id("Inner"), fixture.record_id("Outer"));
    let good = |a: WitnessValue| vec![present("a", a), present("b", WitnessValue::Boolean(true))];
    let with_inner = |inner_value: WitnessValue| WitnessValue::Record {
        declaration: outer_id.clone(),
        fields: vec![
            present("i", inner_value),
            present("o", WitnessValue::Option(None)),
            present("s", WitnessValue::Sequence(vec![])),
        ],
    };
    let inner_record = |fields: Vec<WitnessField>| WitnessValue::Record {
        declaration: inner.clone(),
        fields,
    };
    let cases: Vec<(&str, WitnessValue)> = vec![
        (
            "a sequence given for the option",
            WitnessValue::Record {
                declaration: outer_id.clone(),
                fields: vec![
                    present("i", inner_record(good(int(7)))),
                    present("o", WitnessValue::Sequence(vec![])),
                    present("s", WitnessValue::Sequence(vec![])),
                ],
            },
        ),
        (
            "an Inner named for Outer's declaration",
            with_inner(WitnessValue::Record {
                declaration: outer_id.clone(),
                fields: good(int(7)),
            }),
        ),
        (
            "a record missing a",
            with_inner(inner_record(vec![present(
                "b",
                WitnessValue::Boolean(true),
            )])),
        ),
        (
            "a record with an undeclared field",
            with_inner(inner_record(vec![
                present("a", int(7)),
                present("b", WitnessValue::Boolean(true)),
                present("c", int(1)),
            ])),
        ),
        (
            "an absent required field",
            with_inner(inner_record(vec![
                field("a", WitnessSlot::Absent),
                present("b", WitnessValue::Boolean(true)),
            ])),
        ),
        (
            "a null slot for a required field",
            with_inner(inner_record(vec![
                field("a", WitnessSlot::Null),
                present("b", WitnessValue::Boolean(true)),
            ])),
        ),
        (
            "a leaf outside its range",
            with_inner(inner_record(good(int(12)))),
        ),
        (
            "four elements for a three-element sequence",
            outer(&fixture, int(7), vec![int(1), int(2), int(3), int(4)]),
        ),
        (
            "an element outside the element range",
            outer(&fixture, int(7), vec![int(10)]),
        ),
    ];
    for (what, value) in cases {
        for result in fixture.both("p", value.clone()) {
            assert_wrong_kind(result, what);
        }
    }
}

/// FR-098-AC-8 (TC-906): a `set` holding `1.0` and `1.00`, which have
/// distinct value texts and are numerically equal, refuses `WrongValueKind`.
#[trace("TC-906", "FR-098-AC-8")]
#[test]
fn tc_906_a_set_holding_numerically_equal_decimals_refuses() {
    let fixture = fixture(
        "function g using v(v: Set<Decimal[0, 100; 0, 2; exact]>[0, 3]): Boolean pure { false }\n",
    );
    let decimal = |coefficient: i64, scale: i64| WitnessValue::Decimal {
        coefficient: Integer::from(coefficient),
        scale: Integer::from(scale),
    };
    let texts = |set: WitnessValue| set.to_value_text().unwrap();
    let duplicated = WitnessValue::Set(vec![decimal(10, 1), decimal(100, 2)]);
    assert_ne!(
        texts(WitnessValue::Set(vec![decimal(10, 1)])),
        texts(WitnessValue::Set(vec![decimal(100, 2)])),
        "distinct value texts"
    );
    for result in fixture.both("g", duplicated) {
        assert_wrong_kind(result, "equal decimals in a set");
    }
    // Distinct numeric values replay.
    let distinct = WitnessValue::Set(vec![decimal(10, 1), decimal(25, 1)]);
    for result in fixture.both("g", distinct) {
        let result = result.expect("the replay runs");
        assert_eq!(result.category(), Category::Violation);
    }
}

/// The smallest `value_occurrences` limit under which `value`'s replay makes
/// its call, and the result it settles at one below.
fn occurrence_boundary(fixture: &Fixture, value: &WitnessValue) -> (u64, ReplayResult) {
    let mut below = None;
    for limit in 0..200_u64 {
        let mut wire = fixture.input("p", value.clone());
        wire.accounting_limits.value_occurrences = limit;
        let result = replay(wire, ReplayLimits::default()).expect("the replay runs");
        let pre_call = result
            .pre_call_limit()
            .and_then(SuppliedStop::limit)
            .is_some_and(|limit| limit.limit_kind == SuppliedLimitKind::ValueOccurrences);
        if !pre_call {
            return (limit, below.expect("the limit starts too small"));
        }
        below = Some(result);
    }
    panic!("no limit under 200 admits the value");
}

/// FR-098-AC-9 (TC-906): a request whose `value_occurrences` is one below
/// the argument's occurrence count makes no call and settles `inconclusive`
/// with cause `NoValue`, carrying the conversion-phase pre-call limit that
/// names the counter, its configured value and the count reached (and no
/// kernel charge point); raised to fit, the
/// replay runs and its charges equal those of an unlimited request.
#[trace("TC-906", "FR-098-AC-9")]
#[test]
fn tc_906_the_occurrence_limit_stops_the_replay_before_the_call() {
    let fixture = fixture(NESTED);
    let value = outer(&fixture, int(7), vec![int(1), int(2)]);
    let (fits, below) = occurrence_boundary(&fixture, &value);
    assert!(fits > 1);
    let stop = below.pre_call_limit().expect("the pre-call limit record");
    let limit = stop.limit().expect("a limit");
    assert_eq!(stop.context.phase, SuppliedPhase::Conversion);
    assert_eq!(limit.limit_kind, SuppliedLimitKind::ValueOccurrences);
    assert_eq!(limit.limit, fits - 1);
    assert_eq!(limit.next_charge, fits, "the count reached");
    assert!(
        below.limit().is_none(),
        "no kernel Incomplete, no FunctionCall"
    );
    assert_eq!(below.category(), Category::Incomplete);
    assert!(matches!(
        below.disagreement(),
        Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
    ));
    assert_eq!(below.charges().work_units, 0, "no call, no charge");

    let mut raised = fixture.input("p", value.clone());
    raised.accounting_limits.value_occurrences = fits;
    let raised = assert_reproduced(replay(raised, ReplayLimits::default()));
    let unlimited = assert_reproduced(replay(fixture.input("p", value), ReplayLimits::default()));
    assert_eq!(raised.charges(), unlimited.charges());
}

/// FR-098-AC-9 (TC-906): a request whose `work_units` is below the
/// argument's node count settles the same way, naming `work_units`.
#[trace("TC-906", "FR-098-AC-9")]
#[test]
fn tc_906_the_node_limit_stops_the_replay_before_the_call() {
    let fixture = fixture(NESTED);
    let value = outer(&fixture, int(7), vec![int(1), int(2)]);
    // Outer, i, a, b, o and its payload, s and its two elements.
    let nodes = 9_u64;
    let mut wire = fixture.input("p", value.clone());
    wire.accounting_limits.work_units = nodes - 1;
    let result = replay(wire, ReplayLimits::default()).expect("the replay runs");
    let stop = result.pre_call_limit().expect("the pre-call limit record");
    let limit = stop.limit().expect("a limit");
    assert_eq!(stop.context.phase, SuppliedPhase::Conversion);
    assert_eq!(stop.context.event, Some(SuppliedEvent::ConvertedNode));
    assert_eq!(limit.limit_kind, SuppliedLimitKind::WorkUnits);
    assert_eq!(limit.limit, nodes - 1);
    assert_eq!(limit.counter, AttemptedCount::Count(nodes));
    assert!(
        result.limit().is_none(),
        "no kernel Incomplete, no FunctionCall"
    );
    assert_eq!(result.category(), Category::Incomplete);
    assert!(matches!(
        result.disagreement(),
        Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
    ));
    assert_eq!(result.charges().work_units, 0);

    let mut raised = fixture.input("p", value.clone());
    raised.accounting_limits.work_units = 10_000;
    let raised = assert_reproduced(replay(raised, ReplayLimits::default()));
    let unlimited = assert_reproduced(replay(fixture.input("p", value), ReplayLimits::default()));
    assert_eq!(raised.charges(), unlimited.charges());
}

/// FR-255-AC-10 (TC-921): a `stage_limits` entry `accounting.work_units` is the
/// call's `work_units` whatever the request's accounting limits give it,
/// and every other counter keeps the request's value; for FR-098-AC-9's
/// counterexample the entry one below the node count settles `NoValue`
/// naming `work_units`, and raised to fit the replay runs.
#[trace("TC-921", "FR-255-AC-10")]
#[test]
fn tc_921_a_stage_limits_counter_entry_sets_the_budget() {
    let fixture = fixture(NESTED);
    let value = outer(&fixture, int(7), vec![int(1), int(2)]);
    let nodes = 9_u64;
    let mut wire = fixture.input("p", value.clone());
    wire.accounting_limits.work_units = 10_000;
    wire.stage_limits
        .insert("accounting.work_units".to_owned(), nodes - 1);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire.clone(), ReplayLimits::default()).expect("decodes");
    assert_eq!(request.accounting_limits().work_units, nodes - 1);
    assert_eq!(
        request.accounting_limits().value_occurrences,
        wire.accounting_limits.value_occurrences
    );
    let result = replay(wire, ReplayLimits::default()).expect("the replay runs");
    let limit = result
        .pre_call_limit()
        .and_then(SuppliedStop::limit)
        .expect("the pre-call limit");
    assert_eq!(limit.limit_kind, SuppliedLimitKind::WorkUnits);
    assert_eq!(limit.limit, nodes - 1);
    assert!(matches!(
        result.disagreement(),
        Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
    ));

    let mut raised = fixture.input("p", value.clone());
    raised.accounting_limits.work_units = 0;
    raised
        .stage_limits
        .insert("accounting.work_units".to_owned(), 10_000);
    let raised = assert_reproduced(replay(raised, ReplayLimits::default()));
    let unlimited = assert_reproduced(replay(fixture.input("p", value), ReplayLimits::default()));
    assert_eq!(raised.charges(), unlimited.charges());
}

/// TC-921: after the one input node is admitted, the same
/// accounting entry denies the function's next evaluation charge as an
/// incomplete no-value result with the literal work-unit limit.
#[trace("TC-921")]
#[test]
fn tc_921_an_accounting_stage_limit_stops_execution_without_a_value() {
    let fixture = fixture(
        "function p using v(x: Int[0, 9]): Boolean pure { \
         x < 5 and x >= 0 and x != 8 }",
    );
    let mut wire = fixture.input("p", int(3));
    wire.accounting_limits.work_units = 10_000;
    wire.stage_limits
        .insert("accounting.work_units".to_owned(), 1);
    let request = fsl_replay_certificate_check::request::decoder::decode(wire.clone(), ReplayLimits::default()).expect("decodes");
    assert_eq!(request.accounting_limits().work_units, 1);
    let result = replay(wire, ReplayLimits::default()).expect("the request is admitted");

    assert!(
        result.pre_call_limit().is_none(),
        "the integer argument is admitted"
    );
    assert_eq!(result.category(), Category::Incomplete);
    assert!(matches!(
        result.disagreement(),
        Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
    ));
    let limit = result
        .limit()
        .expect("evaluation records its denied charge");
    assert_eq!(limit.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(limit.limit, 1);
    assert_eq!(limit.consumed, 1);
    assert_eq!(limit.next_charge, Integer::from(1_i64));
    assert_eq!(
        limit.charge_point,
        filament_exact::ChargePoint::OrderingOperands
    );

    let wire: serde_json::Value = serde_json::from_str(
        &replay_result_function_json(&result, None).expect("the incomplete result serializes"),
    )
    .expect("the result is JSON");
    assert_eq!(wire["arm"], "input");
    assert_eq!(wire["category"], "incomplete");
    assert_eq!(wire["value"], serde_json::Value::Null);
    assert_eq!(
        wire["limit"],
        serde_json::json!({
            "kind": "work_units",
            "bound": "1",
            "counter": "2",
            "field": "work_units",
            "setting": "accounting.work_units",
            "consumed": "1",
            "next_charge": "1",
            "charge_point": "ordering.operands"
        })
    );
}

const LEAVES: &str = "enum Color { BLUE, GREEN, RED }\n\
     enum Shade { DARK, LIGHT }\n\
     function ec using v(c: Color): Boolean pure { false }\n\
     function es using v(c: Shade): Boolean pure { false }\n\
     function tx using v(t: Text[0, 8; nfc]): Boolean pure { false }\n\
     function ra using v(r: Rational[0, 9; 1, 9]): Boolean pure { false }\n\
     function dc using v(d: Decimal[0, 1000; 0, 2; exact]): Boolean pure { false }\n\
     function f64 using v(f: Float64): Boolean pure { false }\n\
     function f32 using v(f: Float32): Boolean pure { false }\n";

/// FR-098-AC-10 (TC-906): one predicate per leaf family replays its
/// counterexample from a witness value text and settles as AC-2 states, and
/// the refused forms refuse `WrongValueKind` at position 0.
#[trace("TC-906", "FR-098-AC-10")]
#[test]
fn tc_906_leaf_families_replay_and_refuse_by_kind_and_domain() {
    let fixture = fixture(LEAVES);
    let color = |declaration: NodeKey, member: &str| WitnessValue::Enum {
        declaration,
        member: member.to_owned(),
    };
    let text = |value: &str| WitnessValue::Text(value.to_owned());
    let rational = |numerator: i64, denominator: i64| WitnessValue::Rational {
        numerator: Integer::from(numerator),
        denominator: Integer::from(denominator),
    };
    let decimal = |coefficient: i64, scale: i64| WitnessValue::Decimal {
        coefficient: Integer::from(coefficient),
        scale: Integer::from(scale),
    };

    let witness = |function: &str, value: WitnessValue| {
        replay(fixture.witness(function, &value), ReplayLimits::default())
    };
    let color_id = fixture.enum_id("Color");
    let shade_id = fixture.enum_id("Shade");
    assert_reproduced(witness("ec", color(color_id.clone(), "RED")));
    assert_reproduced(witness("tx", text("a;b>c")));
    assert_reproduced(witness("ra", rational(3, 2)));
    assert_reproduced(witness("dc", decimal(1050, 2)));
    assert_reproduced(witness("f64", WitnessValue::Float64(0x4009_21fb_5444_2d18)));
    assert_reproduced(witness("f32", WitnessValue::Float32(0x7fc0_0001)));

    assert_wrong_kind(
        witness("ec", color(shade_id, "DARK")),
        "another enum's declaration",
    );
    assert_wrong_kind(witness("ec", color(color_id, "PURPLE")), "a non-member");
    assert_wrong_kind(witness("tx", text("nine scalar")), "a nine-scalar text");
    assert_wrong_kind(
        witness("ra", rational(1, 10)),
        "a rational outside its domain",
    );
    assert_wrong_kind(witness("dc", decimal(1, 3)), "a decimal with scale 3");
    assert_wrong_kind(
        witness("dc", decimal(2000, 0)),
        "a decimal outside its range",
    );
    assert_wrong_kind(
        witness("f64", WitnessValue::Float32(0)),
        "a float32 for a Float64",
    );
    assert_wrong_kind(witness("ec", text("RED")), "a text for an enum");
    assert_wrong_kind(witness("ra", decimal(15, 1)), "a decimal for a Rational");
}

/// The converter's one argument as a value of `declared`, over a compiled
/// package whose own declarations are not consulted: a quantity's unit and a
/// reference's object type are identities, compared by their bytes.
fn convert_one(
    declared: &ValueType,
    value: &WitnessValue,
    limits: &ScalarLimits,
) -> Result<filament_exact::Value, argument::Stopped> {
    let fixture = fixture("function t using v(b: Boolean): Boolean pure { b }\n");
    let converted = argument::convert_arguments(
        &fixture.compiled.package,
        std::slice::from_ref(declared),
        std::slice::from_ref(value),
        limits,
        &mut default_run(),
        &argument::ReferenceModel::unselected(),
    );
    converted.map(|mut converted| converted.values.remove(0))
}

/// FR-098-AC-10 (TC-906): a quantity converts in its declared unit, and one
/// in another unit refuses `WrongValueKind`. A source cannot yet declare a
/// quantity-typed parameter (the assembler resolves no unit name as a type),
/// so this reaches the conversion directly.
#[trace("TC-906", "FR-098-AC-10")]
#[test]
fn tc_906_a_quantity_converts_in_its_declared_unit_only() {
    let declared_unit = filament_exact::UnitId::declared(fsl_replay_base::test_support::fixture_node(7));
    let declared = ValueType::Quantity(declared_unit.clone());
    let quantity = |unit: filament_exact::UnitId| WitnessValue::Quantity {
        magnitude: QuantityMagnitude::Decimal {
            coefficient: Integer::from(15_i64),
            scale: Integer::from(1_i64),
        },
        unit,
    };
    let converted =
        convert_one(&declared, &quantity(declared_unit.clone()), &UNLIMITED).expect("converts");
    let filament_exact::Value::Quantity(converted) = converted else {
        panic!("a quantity");
    };
    assert_eq!(
        converted.magnitude(),
        &filament_exact::Rational::new(Integer::from(3_i64), Integer::from(2_i64)).unwrap(),
        "1.5 converts exactly"
    );
    assert_eq!(converted.unit(), &declared_unit);
    let refused = convert_one(
        &declared,
        &quantity(filament_exact::UnitId::declared(fsl_replay_base::test_support::fixture_node(8))),
        &UNLIMITED,
    );
    assert_eq!(
        refused.as_ref().err().and_then(refused_parameter),
        Some(0),
        "a quantity in another unit: {refused:?}"
    );
}

/// FR-098: a decimal quantity whose scale would expand past the request's
/// `scale_expansion` limit stops at that limit instead of expanding a power
/// of ten, and settles `Incomplete`.
#[trace("TC-906", "FR-098-AC-9")]
#[test]
fn tc_906_a_decimal_magnitude_scale_stops_at_the_request_limit() {
    let fixture = fixture("function t using v(b: Boolean): Boolean pure { b }\n");
    let declared_unit = filament_exact::UnitId::declared(fsl_replay_base::test_support::fixture_node(7));
    let value = WitnessValue::Quantity {
        magnitude: QuantityMagnitude::Decimal {
            coefficient: Integer::from(1_i64),
            scale: Integer::from(1_000_000_000_i64),
        },
        unit: declared_unit.clone(),
    };
    let limits = ScalarLimits {
        scale_expansion: 64,
        ..UNLIMITED
    };
    let stopped = argument::convert_arguments(
        &fixture.compiled.package,
        &[ValueType::Quantity(declared_unit)],
        &[value],
        &limits,
        &mut default_run(),
        &argument::ReferenceModel::unselected(),
    );
    let Err(argument::Stopped::Supplied(
        filament_semantic_value::supplied_stop::SuppliedFailure::Stop(stop),
    )) = stopped
    else {
        panic!("the scale stops at the limit: {stopped:?}");
    };
    let limit = stop.limit().expect("a pre-call limit");
    assert_eq!(
        limit.limit_kind,
        filament_semantic_value::supplied_stop::SuppliedLimitKind::ScaleExpansion
    );
    assert_eq!(limit.limit, 64);
    assert_eq!(limit.next_charge, 1_000_000_000);
}

/// Run `body` on a thread with a 512 KiB stack.
fn on_small_stack(body: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(body)
        .unwrap()
        .join()
        .unwrap();
}

/// `record List { head: Int[0, 9]; tail: List?; }` nested `depth` deep.
fn list(declaration: NodeKey, depth: usize) -> WitnessValue {
    let mut value = WitnessValue::Record {
        declaration: declaration.clone(),
        fields: vec![present("head", int(1)), field("tail", WitnessSlot::Absent)],
    };
    for _ in 1..depth {
        value = WitnessValue::Record {
            declaration: declaration.clone(),
            fields: vec![present("head", int(1)), present("tail", value)],
        };
    }
    value
}

/// The term count of the deep source and the length of its list value.
const DEEP_TERMS: usize = 100_000;

/// The replay inputs of a function whose body is a 100,000-term sum over a
/// recursive list parameter, compiled under raised limits. The compiler
/// graph is not retained during replay.
struct DeepSum {
    source_bytes: Vec<u8>,
    package_bytes: Vec<u8>,
    target: fsl_replay_base::target::RequestTargetWire,
    parameter: NodeKey,
    record: NodeKey,
}

impl DeepSum {
    fn compile() -> Self {
        let sum = vec!["l.head"; DEEP_TERMS].join(" + ");
        let fixture = fixture_with_raised_limits(&format!(
            "record List {{ head: Int[0, 9]; tail: List?; }}\n\
             function small using v(l: List): Boolean pure {{ {sum} < 5 }}\n"
        ));
        let target = fsl_replay_base::target::RequestTargetWire::function(
            name(&["small"]),
            declaration_key(&fixture.compiled, &name(&["small"])),
        );
        let parameter = fixture.parameter("small");
        let record = fixture.record_id("List");
        Self {
            package_bytes: fixture.compiled.emitted.bytes().to_vec(),
            source_bytes: fixture.source.into_bytes(),
            target,
            parameter,
            record,
        }
    }

    fn request(&self, source: ReplaySource) -> ReplayRequestWire {
        let invocation = self
            .target
            .members
            .function
            .as_ref()
            .map(|_| fsl_replay_base::test_support::test_invocation_ref());
        let observation = self.target.members.function.as_ref().map(|_| {
            filament_semantic_value::value_path::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "composite-observation".to_owned(),
            }
        });
        let source_invocation = self
            .target
            .members
            .function
            .as_ref()
            .filter(|_| matches!(&source, ReplaySource::Input(_) | ReplaySource::Witness(_)))
            .map(|_| fsl_replay_base::test_support::test_invocation_ref());
        let documents = source_invocation
            .as_ref()
            .zip(observation.as_ref())
            .map(|(invocation, observation)| {
                fsl_replay_base::test_support::function_source_documents(invocation, observation)
            })
            .unwrap_or_default();
        ReplayRequestWire {
            package: fsl_replay_base::request::package::ReplayPackage::read(&self.package_bytes, 1 << 30)
                .expect("actual emitted replay package"),
            replay_target: self.target.clone(),
            source,
            invocation,
            observation,
            source_invocation,
            certificate: None,
            profile_selections: vec![],
            dependencies: vec![],
            obligation_identity: fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(2), None, 0),
            backend: "kani-backend-1".to_owned(),
            state_environment: StateEnvironment::new(vec![]),
            accounting_limits: UNLIMITED,
            stage_limits: BTreeMap::new(),
            supplied_limits: None,
            object_environment: None,
            declared_domains: vec![],
            byte_provision: vec![(
                AUTHORITY.to_owned(),
                IDENTITY.to_owned(),
                self.source_bytes.clone(),
            )],
            documents,
        }
    }

    /// A request carrying the 100,000-long list as a witness entry.
    fn witness(&self) -> ReplayRequestWire {
        let value = list(self.record.clone(), DEEP_TERMS);
        let text = value.to_value_text().unwrap();
        let transcript = format!(
            "<<<assertion|small|c|{}={text}>>>",
            fsl_replay_base::test_support::pn(&self.parameter)
        );
        self.request(ReplaySource::Witness(Witness::parse(transcript).unwrap()))
    }
}

/// High-water resident set size, printed at a named stage when `QSL_2894_RSS`
/// is set.
fn rss(terms: usize, stage: &str) {
    if std::env::var_os("QSL_2894_RSS").is_none() {
        return;
    }
    let hwm = fsl_bench::rss::peak_rss_kib().map_or_else(|| "?".to_owned(), |kib| kib.to_string());
    eprintln!("RSS scenario=deep_sum terms={terms} stage={stage} vm_hwm_kb={hwm}");
}

/// The `replay.input_bytes` bound the deep requests fit under.
fn deep_replay_limits() -> ReplayLimits {
    // The emitted package carries a validity record per operation, so it
    // runs to hundreds of megabytes.
    ReplayLimits::default().with_input_bytes(1 << 30)
}

/// TC-736, the default stage limits: with no `stage_limits` entry the
/// recompile of the 100,000-term source is refused by the first limit it
/// reaches.
#[trace("TC-736")]
#[test]
fn tc_736_a_100000_term_source_is_refused_at_the_default_stage_limits() {
    let _heavy = fsl_replay_base::heavy_test::heavy_test();
    on_small_stack(|| {
        let refused = replay(DeepSum::compile().witness(), deep_replay_limits());
        let Err(ReplayRefusal::Recompile { refusal, .. }) = &refused else {
            panic!("the default stage limits must refuse the recompile");
        };
        assert_eq!(refusal.stage(), fsl_replay_spine::spine::SpineStage::Source);
        assert_eq!(refusal.code(), fsl_foundation::Code::StageLimitExceeded);
        let limit = refusal.limit().expect("the refusal carries its limit");
        assert_eq!(limit.setting().name(), "s1.tokens");
        assert_eq!(limit.configured_bound(), 100_000);
        assert_eq!(limit.actual(), 100_001);
    });
}

/// TC-736, the raised-settings replay: on a thread with a 512 KiB stack, a
/// request whose source holds a function with a 100,000-term sum over a
/// recursive list parameter, whose assignment (and witness entry) carries a
/// 100,000-long recursive list, whose `stage_limits` carries raised `s1.*`,
/// `s3.*`, `i2.*` and `emit.output_bytes` settings, and whose
/// `replay.input_bytes` is raised to fit, replays to the proving run's
/// verdict.
#[trace("TC-736", "FR-263-AC-1")]
#[test]
fn tc_736_a_100000_term_source_and_list_replay_to_the_proving_verdict() {
    let _heavy = fsl_replay_base::heavy_test::heavy_test();
    on_small_stack(|| {
        let sum = DeepSum::compile();
        rss(DEEP_TERMS, "compiled");
        let raised = deep_replay_limits();
        let limits: BTreeMap<String, u64> = BTreeMap::from(
            [
                "s1.input_bytes",
                "s1.tokens",
                "s1.nodes",
                "s1.work_units",
                "s3.nodes",
                "s3.input_bytes",
                "s3.work_units",
                "emit.output_bytes",
                "i2.input_bytes",
                "i2.nodes",
                "i2.edges",
                "i2.occurrences",
                "i2.work_units",
            ]
            .map(|name| {
                let bound = if name == "s1.input_bytes" {
                    1_u64 << 27
                } else {
                    1_u64 << 40
                };
                (name.to_owned(), bound)
            }),
        );
        // The raised settings replay, from the witness and from the input.
        let mut wire = sum.witness();
        wire.stage_limits = limits.clone();
        rss(DEEP_TERMS, "request-built");
        assert_reproduced(replay(wire, raised));
        rss(DEEP_TERMS, "witness-replayed");
        let mut input = sum.request(typed_input(
            sum.parameter.clone(),
            list(sum.record.clone(), DEEP_TERMS),
        ));
        input.stage_limits = limits;
        assert_reproduced(replay(input, raised));
        rss(DEEP_TERMS, "input-replayed");
    });
}

/// TC-736, the value half: a 100,000-long recursive list
/// under the default `replay.input_bytes` refuses `BoundExceeded`, and
/// replays once it is raised.
#[trace("TC-736")]
#[test]
fn tc_736_a_100000_long_list_replays_under_the_raised_input_bound() {
    on_small_stack(|| {
        let fixture = fixture(
            "record List { head: Int[0, 9]; tail: List?; }\n\
             function big using v(l: List): Boolean pure { l.head > 5 }\n",
        );
        let raised = ReplayLimits::default().with_input_bytes(1 << 28);
        let value = list(fixture.record_id("List"), 100_000);
        let witness = fixture.witness("big", &value);
        assert!(matches!(
            replay(witness.clone(), ReplayLimits::default()),
            Err(ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(exceeded)))
                if exceeded.bound == fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES
        ));
        assert_reproduced(replay(witness, raised));
        let input = fixture.input("big", value);
        assert!(matches!(
            replay(input.clone(), ReplayLimits::default()),
            Err(ReplayRefusal::Request(ReplayRequestRefusal::BoundExceeded(
                _
            )))
        ));
        assert_reproduced(replay(input, raised));
    });
}

/// FR-098-AC-10 (TC-906): a reference replays over the replay's object
/// environment, which holds no object. A predicate that tests the reference
/// for equality with itself replays; one that dereferences it completes no
/// value and settles `inconclusive` with cause `NoValue`; a reference whose
/// `object_type` is another type's, or whose identity is no authored
/// identity, refuses `WrongValueKind`.
#[trace("TC-906", "FR-098-AC-10")]
#[test]
fn tc_906_a_reference_replays_by_identity_and_a_dereference_completes_no_value() {
    let fixture = model_fixture(
        "function rw using v(w: Reference<M::Widget>): Boolean pure { not (w = w) }\n\
         function rr using v(w: Reference<M::Rock>): Boolean pure { false }\n\
         function rd using v(w: Reference<M::Widget>): Boolean pure { deref(w).code > 0 }\n",
    );
    let type_of = |function: &str| {
        let declared = fixture.declared(function);
        let ValueType::Reference(object_type) = &declared else {
            panic!("{function} takes a reference");
        };
        object_type.clone()
    };
    // The universe of the declared `Reference<M::Widget>`; a reference is
    // foreign when its universe is not that one (FR-098).
    let universe = fsl_semantics::model::observation::population_universe_for(
        fixture.compiled.package.checked().model_selections(),
        &fsl_model_intake::package_input([std::fs::read(concat!(
            env!("CARGO_MANIFEST_DIR"),
            "/../tests/fixtures/spine-model.semantic-ir.json"
        ))
        .unwrap()
        .as_slice()])
        .unwrap(),
        SpineLimits::default().model,
        match fixture.declared("rw") {
            ValueType::Reference(ref object_type) => object_type.clone(),
            other => panic!("rw takes a reference, not {other:?}"),
        },
    )
    .expect("the declared object type has a universe");
    let reference =
        |object_type: filament_exact::EffectiveId, identity: &[u8]| WitnessValue::Reference {
            universe: universe.clone(),
            object_type,
            identity: identity.to_vec(),
        };
    for result in fixture.both("rw", reference(type_of("rw").clone(), b"w-1")) {
        assert_reproduced(result);
    }
    for result in fixture.both("rd", reference(type_of("rw").clone(), b"w-1")) {
        let result = result.expect("the replay runs");
        assert_eq!(result.category(), Category::Inconclusive);
        assert!(matches!(
            result.disagreement(),
            Some(fsl_replay_base::result::DisagreementCause::NoValue { .. })
        ));
    }
    assert_wrong_kind(
        replay(
            fixture.witness("rw", &reference(type_of("rr").clone(), b"w-1")),
            ReplayLimits::default(),
        ),
        "a reference to another object type",
    );
    assert_wrong_kind(
        replay(
            fixture.witness("rw", &reference(type_of("rw").clone(), &[0xff, 0xfe])),
            ReplayLimits::default(),
        ),
        "an identity that is not UTF-8",
    );
    assert_wrong_kind(
        replay(
            fixture.witness("rw", &reference(type_of("rw").clone(), b"")),
            ReplayLimits::default(),
        ),
        "an empty identity",
    );
}

const UUID_TEXT: &str = "00112233-4455-6677-8899-aabbccddeeff";
const TIMESTAMP_MAX: &str = "170141183460469231731687303715884105727";
const TIMESTAMP_MIN: &str = "-170141183460469231731687303715884105728";

fn uuid(text: &str) -> WitnessValue {
    WitnessValue::Uuid(text.to_owned())
}

fn timestamp(text: &str) -> WitnessValue {
    WitnessValue::Timestamp(text.to_owned())
}

/// `value` as read from a witness transcript entry bound to a parameter of
/// `declared`: the binding type `witness_type` gives, the entry written as
/// value text, decoded, and then converted. The checked-package wire has no
/// `uuid` or `timestamp` scalar form yet, so a unit function over them does
/// not reach replay through the spine; this is the same path an argument
/// takes below it.
fn convert_via_witness(
    declared: &ValueType,
    value: &WitnessValue,
) -> Result<filament_exact::Value, argument::Stopped> {
    let parameter = fsl_replay_base::test_support::fixture_node(1);
    let binding = WitnessBinding {
        parameter: parameter.clone(),
        value_type: witness_type(0, declared).expect("a UUID or Timestamp has a witness form"),
    };
    let transcript = format!(
        "<<<assertion|h|c|{}={}>>>",
        fsl_replay_base::test_support::pn(&parameter),
        value.to_value_text().unwrap()
    );
    let decoded = Witness::parse(transcript)
        .unwrap()
        .decode(&[binding])
        .expect("the entry decodes");
    convert_one(declared, &decoded[0], &UNLIMITED)
}

/// The typed refusal a native payload carries: its parameter, its catalog
/// code and cause, and the kernel class beneath.
fn payload_refusal(
    stopped: argument::Stopped,
) -> (
    usize,
    Code,
    Option<String>,
    filament_exact::ConstructionCause,
) {
    match stopped {
        argument::Stopped::Refusal(refusal) => match *refusal {
            ReplayRefusal::NativePayload {
                parameter,
                refusal: ref kernel,
            } => (
                parameter,
                refusal.code(),
                refusal.cause().map(str::to_owned),
                kernel.cause,
            ),
            other => panic!("expected a native payload refusal, got {other:?}"),
        },
        other @ argument::Stopped::Supplied(_) => {
            panic!("expected a native payload refusal, got {other:?}")
        }
    }
}

/// Both arms an argument takes: converted directly, and decoded from a
/// witness transcript first.
fn both_arms(
    declared: &ValueType,
    value: &WitnessValue,
) -> [Result<filament_exact::Value, argument::Stopped>; 2] {
    [
        convert_one(declared, value, &UNLIMITED),
        convert_via_witness(declared, value),
    ]
}

/// FR-056: a canonical UUID or Timestamp binds to its parameter on both
/// arms, as the kernel's native value of exactly that payload; the Nil and
/// Max UUIDs and both Timestamp endpoints included.
#[trace("TC-1028")]
#[test]
fn tc_1028_canonical_uuid_and_timestamp_arguments_convert() {
    for text in [
        UUID_TEXT,
        "00000000-0000-0000-0000-000000000000",
        "ffffffff-ffff-ffff-ffff-ffffffffffff",
    ] {
        for converted in both_arms(&ValueType::Uuid, &uuid(text)) {
            let Ok(filament_exact::Value::Uuid(bound)) = converted else {
                panic!("{text}: expected a native UUID, got {converted:?}");
            };
            assert_eq!(
                bound,
                filament_exact::Uuid::from_canonical_text(text).unwrap()
            );
        }
    }
    for (text, nanoseconds) in [
        ("0", 0_i128),
        ("1", 1),
        ("-1", -1),
        (TIMESTAMP_MAX, i128::MAX),
        (TIMESTAMP_MIN, i128::MIN),
    ] {
        for converted in both_arms(&ValueType::Timestamp, &timestamp(text)) {
            let Ok(filament_exact::Value::Timestamp(bound)) = converted else {
                panic!("{text}: expected a native Timestamp, got {converted:?}");
            };
            assert_eq!(bound.nanoseconds(), nanoseconds);
        }
    }
}

/// FR-056-AC-35, TC-1028 E8 at the wire: an uppercase UUID at a unit input
/// is refused `invalid_runtime_input`/`invalid-value` over the kernel's
/// noncanonical UUID class, naming the parameter, so no comparison runs.
/// Every other noncanonical spelling refuses the same way.
#[trace("FR-056-AC-35", "TC-1028")]
#[test]
fn tc_1028_noncanonical_uuid_is_refused_at_the_input() {
    for text in [
        "00112233-4455-6677-8899-AABBCCDDEEFF",
        "00112233-4455-6677-8899-aabbccddeeFf",
        "00112233445566778899aabbccddeeff",
        "{00112233-4455-6677-8899-aabbccddeeff}",
        "urn:uuid:00112233-4455-6677-8899-aabbccddeeff",
        "0011223-34455-6677-8899-aabbccddeeff",
        "00112233-4455-6677-8899-aabbccddeefg",
        "00112233-4455-6677-8899-aabbccddeef",
        " 00112233-4455-6677-8899-aabbccddeeff",
        "",
    ] {
        for converted in both_arms(&ValueType::Uuid, &uuid(text)) {
            let Err(stopped) = converted else {
                panic!("{text:?}: expected a refusal");
            };
            assert_eq!(
                payload_refusal(stopped),
                (
                    0,
                    Code::InvalidRuntimeInput,
                    Some("invalid-value".to_owned()),
                    filament_exact::ConstructionCause::UuidNoncanonical
                ),
                "{text:?}"
            );
        }
    }
}

/// TC-1028: a noncanonical Timestamp is refused `invalid-value` over the
/// kernel's noncanonical class, and a canonical one outside the signed
/// 128-bit domain over the out-of-domain class.
#[trace("TC-1028")]
#[test]
fn tc_1028_noncanonical_timestamp_is_refused_at_the_input() {
    use filament_exact::ConstructionCause::{TimestampNoncanonical, TimestampOutOfDomain};
    let cases = [
        ("-0", TimestampNoncanonical),
        ("+1", TimestampNoncanonical),
        ("01", TimestampNoncanonical),
        ("-01", TimestampNoncanonical),
        ("", TimestampNoncanonical),
        (" 1", TimestampNoncanonical),
        ("1.0", TimestampNoncanonical),
        ("1e0", TimestampNoncanonical),
        ("1970-01-01T00:00:00Z", TimestampNoncanonical),
        (
            "170141183460469231731687303715884105728",
            TimestampOutOfDomain,
        ),
        (
            "-170141183460469231731687303715884105729",
            TimestampOutOfDomain,
        ),
    ];
    for (text, cause) in cases {
        for converted in both_arms(&ValueType::Timestamp, &timestamp(text)) {
            let Err(stopped) = converted else {
                panic!("{text:?}: expected a refusal");
            };
            assert_eq!(
                payload_refusal(stopped),
                (
                    0,
                    Code::InvalidRuntimeInput,
                    Some("invalid-value".to_owned()),
                    cause
                ),
                "{text:?}"
            );
        }
    }
}

/// FR-056: a value of another kind at a UUID or Timestamp parameter, or a
/// UUID where a Timestamp is declared, is `wrong-value-kind` naming the
/// parameter; and a UUID or Timestamp where another type is declared is too.
#[trace("TC-1028")]
#[test]
fn tc_1028_another_kind_at_a_native_parameter_is_wrong_value_kind() {
    for (declared, value) in [
        (ValueType::Uuid, WitnessValue::Text(UUID_TEXT.to_owned())),
        (ValueType::Uuid, timestamp("0")),
        (ValueType::Uuid, int(0)),
        (ValueType::Timestamp, uuid(UUID_TEXT)),
        (ValueType::Timestamp, int(0)),
        (ValueType::Integer, timestamp("0")),
        (ValueType::Boolean, uuid(UUID_TEXT)),
    ] {
        let Err(stopped) = convert_one(&declared, &value, &UNLIMITED) else {
            panic!("{declared:?}: expected a refusal");
        };
        assert_eq!(refused_parameter(&stopped), Some(0), "{declared:?}");
    }
}

/// FR-396-AC-5 (TC-1090): the record and tuple keys `compile_admitted`
/// returns are the declarations replay converts a witness against. A witness
/// built from them replays on both arms.
#[trace("TC-1090", "FR-396-AC-5")]
#[test]
fn admitted_composite_keys_are_the_keys_replay_converts_against() {
    let fixture = fixture(
        "tuple Pair(Boolean, Boolean);\n\
         record Holder { flag: Boolean; pair: Pair; }\n\
         function p using v(x: Holder): Boolean pure { x.flag }\n",
    );
    let admitted = crate::compile_admitted(fsl_replay_spine::spine::compile::CompileRequest::new(
        fsl_replay_spine::spine::compile::CompileUnit {
            source: SourceIdentity::new(AUTHORITY, IDENTITY),
            package_name: "fixture".to_owned(),
            path: IDENTITY,
            bytes: fixture.source.as_bytes(),
        },
        &Default::default(),
        &fsl_replay_spine::spine::DependencyInput::default(),
        fsl_replay_base::limits::spine_limits::StageLimits::default(),
        ReplayLimits::default(),
    ))
    .expect("the unit compiles");
    let find = |name: &str| {
        admitted
            .context()
            .composites()
            .find(|composite| {
                composite.qualified_name().last().map(Identifier::as_str) == Some(name)
            })
            .cloned()
            .expect("an admitted composite")
    };
    let (pair, holder) = (find("Pair"), find("Holder"));
    let id = |key: filament_exact::NodeKey| key.clone();
    assert_eq!(id(holder.key().clone()), fixture.record_id("Holder"));
    let value = |pair: NodeKey, holder: NodeKey| WitnessValue::Record {
        declaration: holder,
        fields: vec![
            present("flag", WitnessValue::Boolean(false)),
            present(
                "pair",
                WitnessValue::Tuple {
                    declaration: pair,
                    components: vec![WitnessValue::Boolean(true), WitnessValue::Boolean(false)],
                },
            ),
        ],
    };
    for result in fixture.both("p", value(id(pair.key().clone()), id(holder.key().clone()))) {
        assert_reproduced(result);
    }
}

/// FR-396-AC-6 (TC-1090): a union witness that names the admitted union's
/// `composite_type` node id and a member by its admitted identifier replays on
/// both arms.
#[trace("TC-1090", "FR-396-AC-9")]
#[test]
fn admitted_union_node_is_what_replay_converts_a_union_witness_against() {
    let fixture = fixture(
        "union Shape { Empty, Circle(Integer) }\n\
         function p using v(x: Shape): Boolean pure \
         { case x { Empty: false; Circle(r): r > 3; } }\n",
    );
    let admitted = crate::compile_admitted(fsl_replay_spine::spine::compile::CompileRequest::new(
        fsl_replay_spine::spine::compile::CompileUnit {
            source: SourceIdentity::new(AUTHORITY, IDENTITY),
            package_name: "fixture".to_owned(),
            path: IDENTITY,
            bytes: fixture.source.as_bytes(),
        },
        &Default::default(),
        &fsl_replay_spine::spine::DependencyInput::default(),
        fsl_replay_base::limits::spine_limits::StageLimits::default(),
        ReplayLimits::default(),
    ))
    .expect("the unit compiles");
    let shape = admitted
        .context()
        .composites()
        .find(|composite| {
            composite.qualified_name().last().map(Identifier::as_str) == Some("Shape")
        })
        .cloned()
        .expect("the admitted union");
    let member = shape.union_members().expect("members")[1]
        .identifier()
        .to_owned();
    let id = |key: filament_exact::NodeKey| key.clone();
    let value = |declaration: NodeKey| WitnessValue::Union {
        declaration,
        member: member.clone(),
        components: vec![int(2)],
    };
    for result in fixture.both("p", value(id(shape.node().clone()))) {
        assert_reproduced(result);
    }
}

/// FR-398-AC-5 (TC-1092): the unit id `compile_admitted` returns for a
/// declared unit is the unit replay converts a quantity argument against. A
/// witness quantity in the admitted id of `m` replays on both arms at a
/// `Quantity<m>` parameter; one in the admitted id of `km` refuses.
#[trace("TC-1092", "FR-398-AC-5")]
#[test]
fn admitted_unit_ids_are_the_units_replay_converts_against() {
    let fixture = fixture(
        "dimension Length;\n\
         unit m : Length = rational(1, 1);\n\
         unit km : Length = rational(1000, 1) * m;\n\
         function p using v(x: Quantity<m>): Boolean pure { false }\n",
    );
    let admitted = crate::compile_admitted(fsl_replay_spine::spine::compile::CompileRequest::new(
        fsl_replay_spine::spine::compile::CompileUnit {
            source: SourceIdentity::new(AUTHORITY, IDENTITY),
            package_name: "fixture".to_owned(),
            path: IDENTITY,
            bytes: fixture.source.as_bytes(),
        },
        &Default::default(),
        &fsl_replay_spine::spine::DependencyInput::default(),
        fsl_replay_base::limits::spine_limits::StageLimits::default(),
        ReplayLimits::default(),
    ))
    .expect("the unit compiles");
    let unit_id = |name: &str| {
        admitted
            .context()
            .units()
            .find(|unit| unit.qualified_name().last().map(Identifier::as_str) == Some(name))
            .expect("an admitted unit")
            .id()
            .clone()
    };
    let quantity = |unit: filament_exact::UnitId| WitnessValue::Quantity {
        magnitude: QuantityMagnitude::Decimal {
            coefficient: Integer::from(15_i64),
            scale: Integer::from(1_i64),
        },
        unit,
    };
    for result in fixture.both("p", quantity(unit_id("m"))) {
        assert_reproduced(result);
    }
    for result in fixture.both("p", quantity(unit_id("km"))) {
        assert!(
            result.is_err(),
            "a quantity in another unit refuses: {result:?}"
        );
    }
}

/// FR-098-AC-35 (TC-906): a replayed value holding a quantity beyond a unit
/// bound on a model record's field refuses before the call, on both arms.
#[trace("TC-906", "FR-098-AC-35")]
#[test]
fn tc_906_a_replayed_value_beyond_a_unit_bound_refuses_before_the_call() {
    let model = fsl_replay_spine::spine::bounded_record_fixture(
        "function span using v(r: M::Span): Boolean pure { false }",
    );
    let compiled = spine(&model.source, &model.packages);
    let fixture = Fixture {
        source: model.source,
        compiled,
        provision: vec![model.document],
    };
    let declared = fixture.declared("span");
    let ValueType::Composite(span) = &declared else {
        panic!("`span` takes a record");
    };
    let types = fixture.compiled.package.checked().scope().types();
    let shape = types
        .composite(span.clone())
        .expect("a declared record")
        .shape();
    let filament_semantic_value::declaration::CompositeShape::Record(fields) = shape else {
        panic!("`Span` is a record");
    };
    let ValueType::Quantity(ms) = fields[0].value_type() else {
        panic!("`Span.d` is a quantity");
    };
    let holding = |magnitude: i64| WitnessValue::Record {
        declaration: span.clone(),
        fields: vec![present(
            "d",
            WitnessValue::Quantity {
                magnitude: QuantityMagnitude::Rational {
                    numerator: Integer::from(magnitude),
                    denominator: Integer::from(1_i64),
                },
                unit: ms.clone(),
            },
        )],
    };
    for result in fixture.both("span", holding(3)) {
        assert_reproduced(result);
    }
    for result in fixture.both("span", holding(4)) {
        let refusal = result.expect_err("4 ms exceeds the bound");
        assert_eq!(refusal.code(), Code::InvalidRuntimeInput);
        assert_eq!(refusal.cause(), Some("invalid-value"));
        let ReplayRefusal::UnitBound { position, defect } = refusal else {
            panic!("a unit-bound refusal: {refusal:?}");
        };
        assert_eq!(position, 0);
        assert_eq!(defect.path, "/record/fields/d");
        let bound = defect.unit_bound.expect("the violated bound is named");
        let named = format!("{bound:?}");
        for expected in ["ix://acme/orders/Delay/max", "max", "\"3\""] {
            assert!(named.contains(expected), "{expected}: {named}");
        }
    }
}
