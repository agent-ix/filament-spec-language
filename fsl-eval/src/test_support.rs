// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared, finite value limits for evaluator unit tests.

use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass, ValueLimits};

pub(crate) const fn value_limits() -> ValueLimits {
    ValueLimits {
        integer_bits: 65_536,
        decimal_digits: 65_536,
        scale_expansion: 65_536,
        text_input_bytes: 1_048_576,
        text_scalars: 1_048_576,
        normalized_scalars: 18_874_368,
        unit_edges: 65_536,
        value_occurrences: 1_000_000,
    }
}

/// Generous value limits and a one-mebibyte builder owner, never cancelled,
/// for fixtures that construct kernel values outside a route.
pub(crate) fn context() -> (Bounds, StorageBudget) {
    (
        Bounds::new(value_limits(), Cancel::new()),
        StorageBudget::new(StorageClass::Builder, 1 << 20),
    )
}

/// Count physical allocation/reallocation requests through the installed failure allocator.
/// The observer owns no allocator and leaves failure injection unchanged.
pub(crate) fn count_allocations(run: impl FnOnce()) -> u64 {
    struct Scope;
    impl Drop for Scope {
        fn drop(&mut self) {
            let _ = fsv_failing_allocator::end_counting();
        }
    }
    fsv_failing_allocator::begin_counting();
    let scope = Scope;
    run();
    let count = fsv_failing_allocator::end_counting();
    drop(scope);
    u64::try_from(count).expect("physical allocation request count fits u64")
}

/// Bounds and a 4 GiB builder owner for fixture values of any depth.
pub(crate) fn roomy() -> (Bounds, StorageBudget) {
    (
        Bounds::new(value_limits(), filament_exact::Cancel::new()),
        StorageBudget::new(filament_exact::StorageClass::Builder, 1 << 32),
    )
}

/// The value a fixture builds under [`context`]; a stop is a broken fixture.
pub(crate) fn built<T>(result: Result<T, filament_exact::Stop>) -> T {
    result.expect("the fixture limits stop nothing")
}

/// The completed value of a kernel construction under [`context`].
pub(crate) fn completed(
    outcome: filament_exact::Outcome<filament_exact::Value>,
) -> filament_exact::Value {
    match outcome {
        filament_exact::Outcome::Completed(value) => value,
        other => panic!("the fixture construction completes: {other:?}"),
    }
}

/// A bounded copy of `value`.
pub(crate) fn copy(value: &filament_exact::Value) -> filament_exact::Value {
    let (bounds, storage) = roomy();
    built(value.checked_copy(&bounds, &storage))
}

/// A bounded copy of `value_type`.
pub(crate) fn copy_type(value_type: &filament_exact::ValueType) -> filament_exact::ValueType {
    let (bounds, storage) = roomy();
    built(value_type.checked_copy(&bounds, &storage))
}

/// The collection of `collection_type` formed from `elements`.
pub(crate) fn collection(
    collection_type: filament_exact::CollectionType,
    elements: Vec<filament_exact::Value>,
) -> filament_exact::Value {
    let (bounds, storage) = roomy();
    completed(filament_exact::form_collection(
        &collection_type,
        elements,
        &bounds,
        &storage,
    ))
}

/// The record or tuple of `declaration` over `slots`.
pub(crate) fn composite(
    declaration: filament_exact::NodeKey,
    slots: Box<[filament_exact::FieldValue]>,
) -> filament_exact::Value {
    let (bounds, storage) = roomy();
    completed(filament_exact::from_admitted_slots(
        declaration,
        slots,
        &bounds,
        &storage,
    ))
}

/// The option of `payload_type` holding `payload`.
pub(crate) fn option(
    payload_type: filament_exact::ValueType,
    payload: Option<filament_exact::Value>,
) -> filament_exact::Value {
    let (bounds, storage) = roomy();
    completed(filament_exact::OptionValue::construct_admitted(
        payload_type,
        payload,
        &bounds,
        &storage,
    ))
}

/// The union value of `member` over `payload`.
pub(crate) fn union(
    member: filament_exact::UnionMember,
    payload: Vec<filament_exact::Value>,
) -> filament_exact::Value {
    let (bounds, storage) = roomy();
    completed(filament_exact::UnionValue::construct_admitted(
        member, payload, &bounds, &storage,
    ))
}

/// The member `name` of the union `declaration`.
pub(crate) fn union_member(
    declaration: filament_exact::NodeKey,
    name: &str,
) -> filament_exact::UnionMember {
    let (bounds, storage) = roomy();
    built(filament_exact::UnionMember::construct(
        declaration,
        name.to_owned(),
        &bounds,
        &storage,
    ))
}

/// The map of `map_type` over `entries`; a duplicate key is the kernel stop.
pub(crate) fn map(
    map_type: filament_exact::MapType,
    entries: Vec<(filament_exact::Value, filament_exact::Value)>,
) -> Result<filament_exact::Value, filament_exact::Stop> {
    let (bounds, storage) = roomy();
    filament_exact::from_admitted_map(map_type, entries, &bounds, &storage)
}

/// The absent option of `payload_type`.
pub(crate) fn option_none(payload_type: filament_exact::ValueType) -> filament_exact::Value {
    option(payload_type, None)
}
