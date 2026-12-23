// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-321 (TC-830): a witness union value converts to the kernel union value
//! its slot's union declares, round-trips through the witness value text, and
//! is bounded by the request's `value_occurrences` at any depth.
//!
//! The conversion's adversarial and deep cases are reached over the sealed
//! fixture unions (`fsl_semantics::check::union_fixture`) through
//! `convert_arguments_in`; `a_union_input_evaluates_a_checked_case_through_replay`
//! runs a union from source, through the spine and `replay`.

use std::cmp::Ordering;

use filament_exact::{compare_keys, Value, ValueLimits, ValueType};
use filament_semantic_value::supplied_stop::{
    AttemptedCount, SuppliedFailure, SuppliedLimitKind, SuppliedPhase,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_semantics::check::union_fixture as fixture;
use ix_trace_rs::trace;

use super::{
    default_run, name, parameter, refused_parameter, replay, request, spine, typed_input,
    EvaluatedValue, ReplayLimits, ReplayResult, WitnessValue,
};
use crate::execute::argument::{convert_arguments_in, ReferenceModel, Stopped};

/// An integer inside a value text, which reads back as an exact integer.
fn int(number: i64) -> WitnessValue {
    WitnessValue::ExactInteger(fixture_integer_value(i128::from(number)))
}

fn union(name: &str, member: &str, components: Vec<WitnessValue>) -> WitnessValue {
    WitnessValue::Union {
        declaration: fixture::settled(name).clone(),
        member: member.to_owned(),
        components,
    }
}

/// A `Tree` of `depth` levels, matching `fixture::tree(depth)`.
fn tree(depth: usize) -> WitnessValue {
    let mut tree = union("Tree", "Leaf", vec![int(1)]);
    for _ in 1..depth {
        tree = union(
            "Tree",
            "Branch",
            vec![int(1), WitnessValue::Option(Some(Box::new(tree)))],
        );
    }
    tree
}

fn convert(
    declared: &ValueType,
    value: &WitnessValue,
    limits: &ValueLimits,
) -> Result<Value, Stopped> {
    let types = fixture::types(fsl_replay_base::test_support::fixture_effective(9));
    let context = FixtureContext::new().with_limits(*limits);
    let mut run = filament_semantic_value::supplied_stop::SuppliedRun::new(
        filament_semantic_value::supplied_stop::SuppliedLimits::default(),
        context.bounds().clone(),
        context.storage().clone(),
    )
    .expect("a bounded supplied run");
    convert_arguments_in(
        &types,
        Vec::new(),
        std::slice::from_ref(declared),
        std::slice::from_ref(value),
        &mut run,
        &ReferenceModel::unselected(),
    )
    .map(|mut converted| converted.values.remove(0))
}

fn equal(left: &Value, right: &Value) -> bool {
    let context = FixtureContext::new();
    matches!(
        compare_keys(left, right, context.bounds(), context.storage()),
        Ok(Some(Ordering::Equal))
    )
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

/// FR-321-AC-3: `Shape::Empty`, `Shape::Circle(4)` and a depth-3 `Tree` each
/// convert from their witness union spelling to an equal kernel value, and
/// through the witness value text and back to the same witness and value.
#[trace("FR-321-AC-3", "TC-830")]
#[test]
fn union_values_round_trip_through_their_witness_spelling() {
    let cases = [
        (
            "Shape",
            union("Shape", "Empty", vec![]),
            fixture::value("Shape", "Empty", vec![]),
        ),
        (
            "Shape",
            union("Shape", "Circle", vec![int(4)]),
            fixture::value("Shape", "Circle", vec![Value::Integer(4_i64.into())]),
        ),
        ("Tree", tree(3), fixture::tree(3)),
    ];
    for (name, witness, expected) in cases {
        let declared = fixture::union_type(name);
        let kernel = convert(
            &declared,
            &witness,
            &fsl_replay_base::limits::default_value_limits(),
        )
        .expect("a member of its union");
        assert!(equal(&kernel, &expected), "{witness:?}");
        let text = super::bounded_witness_text(&witness);
        let again = super::parse_test_witness_value(&text).expect("the text reads back");
        assert_eq!(again, witness);
        let kernel_again = convert(
            &declared,
            &again,
            &fsl_replay_base::limits::default_value_limits(),
        )
        .expect("converts again");
        assert!(equal(&kernel_again, &expected));
    }
}

/// FR-321: a witness union that is not a well-formed value of the slot's
/// union refuses `WrongValueKind` naming the parameter.
#[trace("FR-321-AC-1", "TC-829", "FSpec-TC-400", "FSpec-FR-143-AC-15")]
#[test]
fn a_witness_union_that_is_not_a_member_of_its_slots_union_is_refused() {
    let shape = fixture::union_type("Shape");
    let refused = [
        (
            "another union's declaration",
            union("Other", "Only", vec![int(1)]),
        ),
        (
            "a member the union does not declare",
            union("Shape", "Square", vec![int(2)]),
        ),
        ("a short payload", union("Shape", "Rect", vec![int(2)])),
        (
            "a payload of the wrong kind",
            union("Shape", "Circle", vec![WitnessValue::Boolean(true)]),
        ),
    ];
    for (case, witness) in refused {
        let result = convert(
            &shape,
            &witness,
            &fsl_replay_base::limits::default_value_limits(),
        );
        assert_eq!(
            result.as_ref().err().and_then(refused_parameter),
            Some(0),
            "{case}: {result:?}"
        );
    }
}

/// FR-321-AC-4: a `Tree` 10,000 levels deep converts, on a small stack, to
/// the kernel value that equals itself; admission of the supplied value is
/// bounded by occurrences: a `value_occurrences` limit one below
/// its 29,999 occurrences stops the conversion naming that limit.
#[trace("FR-321-AC-4", "TC-830")]
#[test]
fn a_ten_thousand_level_witness_tree_converts_and_is_bounded_by_occurrences() {
    on_small_stack(|| {
        let declared = fixture::union_type("Tree");
        let witness = tree(10_000);
        let kernel = convert(
            &declared,
            &witness,
            &fsl_replay_base::limits::default_value_limits(),
        )
        .expect("any depth converts");
        assert!(equal(&kernel, &fixture::tree(10_000)));
        let context = FixtureContext::new();
        let copied = kernel
            .checked_copy(context.bounds(), context.storage())
            .expect("the fixture value copies within bounds");
        assert!(equal(&kernel, &copied));

        let limits = |value_occurrences| ValueLimits {
            value_occurrences,
            ..fsl_replay_base::limits::default_value_limits()
        };
        assert!(convert(&declared, &witness, &limits(29_999)).is_ok());
        let Err(Stopped::Supplied(SuppliedFailure::Stop(stop))) =
            convert(&declared, &witness, &limits(29_998))
        else {
            panic!("a supplied-value stop");
        };
        assert_eq!(stop.context.phase, SuppliedPhase::Conversion);
        assert_eq!(stop.context.parameter, Some(0));
        let limit = stop.limit().expect("a limit stop");
        assert_eq!(limit.limit_kind, SuppliedLimitKind::ValueOccurrences);
        assert_eq!(limit.limit, 29_998);
        assert_eq!(limit.counter, AttemptedCount::Count(29_999));
    });
}

const SHAPE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    union Shape { Empty, Circle(Integer), Rect(Integer, Integer) }\n\
    function big using v(s: Shape): Boolean pure \
    { case s { Empty: false; Circle(r): r > 3; Rect(w, h): w * h > 5; } }\n";

/// A union value supplied to a function compiled from source: the witness
/// names the union by the node id the emitted package gives it, the sealed
/// declaration converts it, and the checked `case` evaluates it.
#[trace("FR-321-AC-3", "FR-320-AC-1", "TC-830")]
#[test]
fn a_union_input_evaluates_a_checked_case_through_replay() {
    let compiled = spine(
        SHAPE_UNIT,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
    );
    let graph = compiled.package.checker_record();
    let types = graph.scope().types();
    let shape = types
        .composites()
        .find(|declaration| declaration.name() == "Shape")
        .expect("Shape is declared")
        .key();
    let node = types.union_key(shape).expect("check sealed the union");
    let declaration = node.clone();
    let supplied = |member: &str, components: Vec<WitnessValue>| WitnessValue::Union {
        declaration: declaration.clone(),
        member: member.to_owned(),
        components,
    };
    for (value, expected) in [
        (supplied("Empty", vec![]), false),
        (supplied("Circle", vec![int(4)]), true),
        (supplied("Circle", vec![int(2)]), false),
        (supplied("Rect", vec![int(2), int(3)]), true),
        (supplied("Rect", vec![int(1), int(2)]), false),
    ] {
        let description = format!("{value:?}");
        let request = request(
            SHAPE_UNIT.as_bytes(),
            &compiled,
            name(&["big"]),
            typed_input(parameter(&compiled, "big", 0), value),
        );
        let ReplayResult::Input(result) =
            replay(request, ReplayLimits::default()).expect("the replay runs")
        else {
            panic!("an Input-sourced request settles on the Input arm");
        };
        assert_eq!(
            result.value(),
            Some(EvaluatedValue::Boolean(expected)),
            "{description}"
        );
    }
}
