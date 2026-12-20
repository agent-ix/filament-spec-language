// SPDX-License-Identifier: AGPL-3.0-or-later
//! Widening of `Int[lo, hi]` declarations and the values that carry them,
//! for the closure of a post-state that holds an out-of-range integer.

use super::*;
use crate::small_stack::on_small_stack;
use filament_exact::{CollectionType, MapType, OptionValue, StorageClass, ValueType};

/// Levels of nesting in the deep cases: past what a recursive walk over the
/// 512 KiB test stack survives.
const DEEP: usize = 100_000;

/// The test bounds with a storage owner roomy enough to retain a deep chain
/// and its widened copy: the shared test owner's 16 MiB is not.
fn deep_context() -> (Bounds, StorageBudget) {
    let (bounds, _) = fsl_semantics_value::test_context::context();
    (bounds, StorageBudget::new(StorageClass::Builder, 1 << 30))
}

/// The type `value_type` is the payload, element or map value type of, one
/// level down, or `None` for a type that nests none.
fn inner(value_type: &ValueType) -> Option<&ValueType> {
    match value_type {
        ValueType::Option(option) => Some(option.payload()),
        ValueType::Collection(collection) => Some(collection.element()),
        ValueType::Map(map) => Some(map.values()),
        _ => None,
    }
}

/// A 100,000-deep chain of options, sets and maps over `Int[0, 1000]`
/// widens on 512 KiB to the same chain over `Integer`, each map keeping its
/// `String` key.
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn widen_range_widens_a_deep_chain_on_a_small_stack() {
    on_small_stack(|| {
        let (bounds, storage) = deep_context();
        let (bounds, storage) = (&bounds, &storage);
        let mut deep = range_0_1000();
        for level in 0..DEEP {
            deep = match level % 3 {
                0 => ValueType::option(deep, bounds, storage),
                1 => ValueType::collection(
                    CollectionType::new(CollectionKind::Set, deep, None),
                    bounds,
                    storage,
                ),
                _ => ValueType::map(
                    MapType::new(ValueType::String, deep, None).expect("a String key"),
                    bounds,
                    storage,
                ),
            }
            .expect("the chain fits the test bounds");
        }
        let widened = widen_range(&deep, bounds, storage).expect("the chain widens");
        let mut at = &widened;
        let mut levels = 0;
        while let Some(next) = inner(at) {
            if let ValueType::Map(map) = at {
                assert!(matches!(map.key(), ValueType::String), "{levels}");
            }
            at = next;
            levels += 1;
        }
        assert_eq!(levels, DEEP);
        assert!(matches!(at, ValueType::Integer), "{at:?}");
    });
}

/// A `Sequence<Option<Int[0, 1000]>>` holding an out-of-range `1001` and a
/// `none` widens to a `Sequence<Option<Integer>>` whose elements, in order,
/// are the same integer and `none`, each option carrying `Integer`.
#[trace("FR-106-AC-12")]
#[test]
fn widen_value_keeps_elements_and_widens_their_carried_types() {
    let (bounds, storage) = ctx();
    let payload = range_0_1000();
    let option_type = ValueType::option(
        payload.checked_copy(bounds, storage).expect("copy"),
        bounds,
        storage,
    )
    .expect("an option type");
    let present = completed(OptionValue::construct_admitted(
        payload.checked_copy(bounds, storage).expect("copy"),
        Some(Value::Integer(Integer::from(1001_i64))),
        bounds,
        storage,
    ))
    .expect("an out-of-range post-state element is admitted as witnessed");
    let absent = none_of(&payload, bounds, storage).expect("none");
    let sequence = CollectionType::new(CollectionKind::Sequence, option_type, None);
    let value = completed(filament_exact::form_grouped(
        &sequence,
        vec![present, absent],
        bounds,
        storage,
    ))
    .expect("the sequence forms");

    let widened = widen_value(&value, bounds, storage).expect("the value widens");
    let Value::Collection(collection) = &widened else {
        panic!("a collection: {widened:?}");
    };
    let ValueType::Option(element) = collection.collection_type().element() else {
        panic!("an option element type");
    };
    assert!(matches!(element.payload(), ValueType::Integer));
    let [Value::Option(first), Value::Option(second)] = collection.elements() else {
        panic!("two options: {widened:?}");
    };
    assert!(matches!(first.payload_type(), ValueType::Integer));
    assert!(matches!(second.payload_type(), ValueType::Integer));
    assert!(
        matches!(first.payload(), Some(Value::Integer(integer)) if *integer == Integer::from(1001_i64))
    );
    assert!(second.payload().is_none());
}

/// A 1,000-deep chain of present options over an `Int[0, 1000]` value
/// widens on 512 KiB, every level carrying a payload type with no `Int`
/// left and the integer kept. (Each level widens its own carried type, as
/// deep as the levels below it, so the cost is quadratic in the depth.)
#[trace("TC-902", "FR-356-AC-11")]
#[test]
fn widen_value_widens_a_deep_option_chain_on_a_small_stack() {
    on_small_stack(|| {
        let (bounds, storage) = deep_context();
        let (bounds, storage) = (&bounds, &storage);
        let mut value = Value::Integer(Integer::from(4_i64));
        let mut value_type = range_0_1000();
        for _ in 0..1_000 {
            value = completed(OptionValue::construct_admitted(
                value_type.checked_copy(bounds, storage).expect("copy"),
                Some(value),
                bounds,
                storage,
            ))
            .expect("an option level");
            value_type =
                ValueType::option(value_type, bounds, storage).expect("an option type level");
        }
        let widened = widen_value(&value, bounds, storage).expect("the chain widens");
        let mut at = &widened;
        let mut levels = 0;
        while let Value::Option(option) = at {
            let mut payload_type = option.payload_type();
            while let Some(next) = inner(payload_type) {
                payload_type = next;
            }
            assert!(matches!(payload_type, ValueType::Integer), "{levels}");
            at = option.payload().expect("a present payload");
            levels += 1;
        }
        assert_eq!(levels, 1_000);
        assert!(matches!(at, Value::Integer(integer) if *integer == Integer::from(4_i64)));
    });
}
