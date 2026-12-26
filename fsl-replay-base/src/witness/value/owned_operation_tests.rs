// SPDX-License-Identifier: AGPL-3.0-or-later
//! Qualify retained witness operations, including their redacted formatting.

use filament_exact::PathSegment;
use ix_trace_rs::trace;

use super::*;
use crate::test_support::{fixture_bounds, fixture_storage};

mod expected {
    #[derive(Debug)]
    #[allow(
        dead_code,
        reason = "the derived formatter is the independent redacted-form oracle"
    )]
    pub(super) struct WitnessValue {
        pub(super) kind: &'static str,
        pub(super) nodes: u64,
    }
}

fn declaration() -> NodeKey {
    crate::test_support::fixture_key(
        "test/witness",
        vec![PathSegment::Text("sensitive-node".into())],
        0,
    )
}

fn leaves() -> Vec<WitnessValue> {
    vec![
        WitnessValue::Boolean(true),
        WitnessValue::Integer(-17),
        WitnessValue::ExactInteger(255_i64.into()),
        WitnessValue::Enum {
            declaration: declaration(),
            member: "sensitive-case".into(),
        },
        WitnessValue::Text("sensitive-text".into()),
        WitnessValue::String("sensitive-string".into()),
        WitnessValue::Uuid("00000000-0000-0000-0000-000000000000".into()),
        WitnessValue::Timestamp("-1".into()),
        WitnessValue::Rational {
            numerator: 2_i64.into(),
            denominator: 3_i64.into(),
        },
        WitnessValue::Decimal {
            coefficient: 125_i64.into(),
            scale: 2_i64.into(),
        },
        WitnessValue::Float32(0x3fc0_0000),
        WitnessValue::Float64(0x3ff8_0000_0000_0000),
        WitnessValue::Quantity {
            magnitude: QuantityMagnitude::Rational {
                numerator: 2_i64.into(),
                denominator: 3_i64.into(),
            },
            unit: UnitId::Compound(
                filament_exact::StorageBox::admitted(
                    Vec::new(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .expect("an empty compound unit admits"),
            ),
        },
        WitnessValue::Quantity {
            magnitude: QuantityMagnitude::Decimal {
                coefficient: 125_i64.into(),
                scale: 2_i64.into(),
            },
            unit: UnitId::Declared(declaration()),
        },
        WitnessValue::Reference {
            universe: UniverseId::construct(declaration(), fixture_bounds(), fixture_storage())
                .expect("a universe"),
            object_type: crate::test_support::fixture_effective(9),
            identity: vec![0, 1, 255],
        },
        WitnessValue::Option(None),
    ]
}

fn wrap(child: WitnessValue, index: usize) -> (WitnessValue, &'static str, u64) {
    match index % 8 {
        0 => (WitnessValue::Option(Some(Box::new(child))), "option", 1),
        1 => (
            WitnessValue::Record {
                declaration: declaration(),
                fields: vec![
                    WitnessField {
                        name: "absent".into(),
                        slot: WitnessSlot::Absent,
                    },
                    WitnessField {
                        name: "nested".into(),
                        slot: WitnessSlot::Present(child),
                    },
                    WitnessField {
                        name: "null".into(),
                        slot: WitnessSlot::Null,
                    },
                    WitnessField {
                        name: "tail".into(),
                        slot: WitnessSlot::Present(WitnessValue::Boolean(false)),
                    },
                ],
            },
            "record",
            2,
        ),
        2 => (
            WitnessValue::Tuple {
                declaration: declaration(),
                components: vec![WitnessValue::Boolean(false), child],
            },
            "tuple",
            2,
        ),
        3 => (
            WitnessValue::Union {
                declaration: declaration(),
                member: "sensitive-case".into(),
                components: vec![child, WitnessValue::String("sensitive-tail".into())],
            },
            "union",
            2,
        ),
        4 => (
            WitnessValue::Sequence(vec![WitnessValue::Boolean(false), child]),
            "sequence",
            2,
        ),
        5 => (
            WitnessValue::OrderedSet(vec![child, WitnessValue::Boolean(true)]),
            "ordered-set",
            2,
        ),
        6 => (
            WitnessValue::Set(vec![WitnessValue::Boolean(false), child]),
            "set",
            2,
        ),
        _ => (
            WitnessValue::Bag(vec![child, WitnessValue::Integer(-3)]),
            "bag",
            2,
        ),
    }
}

fn recursive_copy(value: &WitnessValue) -> WitnessValue {
    value
        .with_children(
            value.children().into_iter().map(recursive_copy).collect(),
            fixture_bounds(),
            fixture_storage(),
        )
        .expect("a fixture copy admits")
}

fn copy_of(value: &WitnessValue) -> WitnessValue {
    value
        .checked_copy(fixture_bounds(), fixture_storage())
        .expect("a fixture copy admits")
}

fn assert_redacted_modes(value: &WitnessValue, kind: &'static str, nodes: u64) {
    let expected = expected::WitnessValue { kind, nodes };
    let actual = [
        format!("{value:?}"),
        format!("{value:#?}"),
        format!("{value:x?}"),
        format!("{value:X?}"),
        format!("{value:#x?}"),
        format!("{value:#X?}"),
    ];
    let expected = [
        format!("{expected:?}"),
        format!("{expected:#?}"),
        format!("{expected:x?}"),
        format!("{expected:X?}"),
        format!("{expected:#x?}"),
        format!("{expected:#X?}"),
    ];
    assert_eq!(actual, expected);
    assert!(actual.iter().all(|text| !text.contains("sensitive")));
}

#[trace("FR-356-AC-14")]
#[test]
fn witness_owned_operations_keep_generated_shapes_and_redacted_debug() {
    for (seed, leaf) in leaves().into_iter().enumerate() {
        let mut value = leaf;
        for depth in 0..8 {
            let copied = copy_of(&value);
            let recursive = recursive_copy(&value);
            assert_eq!(copied, recursive);
            assert_eq!(copied, value);
            assert_eq!(
                copied
                    .to_value_text(fixture_bounds(), fixture_storage())
                    .map_err(|error| error.to_string()),
                value
                    .to_value_text(fixture_bounds(), fixture_storage())
                    .map_err(|error| error.to_string())
            );
            let (wrapped, kind, added) = wrap(value, seed + depth);
            let nodes = copied.node_count() + added;
            assert_redacted_modes(&wrapped, kind, nodes);
            value = wrapped;
        }
    }
}

fn deepest_mut(mut current: &mut WitnessValue) -> &mut WitnessValue {
    loop {
        current = match current {
            WitnessValue::Option(Some(child)) => child,
            WitnessValue::Record { fields, .. } => match &mut fields[1].slot {
                WitnessSlot::Present(child) => child,
                WitnessSlot::Absent | WitnessSlot::Null => {
                    panic!("the mixed fixture's nested slot is present")
                }
            },
            WitnessValue::Tuple { components, .. } => &mut components[1],
            WitnessValue::Union { components, .. } => &mut components[0],
            WitnessValue::Sequence(children) | WitnessValue::Set(children) => &mut children[1],
            WitnessValue::OrderedSet(children) | WitnessValue::Bag(children) => &mut children[0],
            leaf => return leaf,
        };
    }
}

#[trace("FR-356-AC-14")]
#[test]
fn witness_actual_mixed_owners_clone_compare_redact_and_release_on_a_small_stack() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            let mut value = WitnessValue::Integer(255);
            let mut nodes = 1;
            let mut kind = "integer";
            for index in 0..100_000 {
                let (next, next_kind, added) = wrap(value, index);
                value = next;
                kind = next_kind;
                nodes += added;
            }
            assert_eq!(value.node_count(), nodes);
            let mut copied = copy_of(&value);
            assert_eq!(value, copied);
            assert_redacted_modes(&copied, kind, nodes);
            *deepest_mut(&mut copied) = WitnessValue::Integer(256);
            assert_ne!(value, copied);
            assert_eq!(value.node_count(), nodes);
            assert_eq!(copied.node_count(), nodes);
        })
        .expect("small-stack worker starts")
        .join()
        .expect("actual witness operations and normal owner cleanup finish");
}
