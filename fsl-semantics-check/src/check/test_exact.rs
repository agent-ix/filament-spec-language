// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test fixtures: one roomy execution context per test thread, and the
//! bounded constructors tests build kernel values through.

use crate::check::exact_ops::Exact;
use crate::check::stage_exec::StageExec;
use filament_exact::{
    Bounds, CarriedQuantityType, CollectionType, Identifier, Integer, MapType, NodeKey,
    PathSegment, Rational, StorageBox, StorageBudget, ValueType,
};

thread_local! {
    /// One roomy execution context per test thread, which the fixtures below
    /// borrow for every bounded construction.
    static EXEC: &'static StageExec = Box::leak(Box::new(StageExec::roomy()));
}

/// The test thread's roomy execution context.
pub(crate) fn exec() -> &'static StageExec {
    EXEC.with(|exec| *exec)
}

/// Bounded arithmetic under the test thread's roomy context.
pub(crate) fn exact() -> Exact<'static> {
    let exec = exec();
    Exact::new(exec.bounds(), exec.storage())
}

/// Bounds of the test thread's roomy context.
pub(crate) fn bounds() -> &'static Bounds {
    exec().bounds()
}

/// Storage of the test thread's roomy context.
pub(crate) fn storage() -> &'static StorageBudget {
    exec().storage()
}

/// The collection type `collection`, formed under the roomy context.
pub(crate) fn collection_of(collection: CollectionType) -> ValueType {
    ValueType::collection(collection, bounds(), storage()).expect("within the fixture limits")
}

/// The option type over `payload`, formed under the roomy context.
pub(crate) fn option_of(payload: ValueType) -> ValueType {
    ValueType::option(payload, bounds(), storage()).expect("within the fixture limits")
}

/// The map type `map`, formed under the roomy context.
pub(crate) fn map_of(map: MapType) -> ValueType {
    ValueType::map(map, bounds(), storage()).expect("within the fixture limits")
}

/// The carried quantity type `quantity`, formed under the roomy context.
pub(crate) fn carried_quantity_of(quantity: CarriedQuantityType) -> ValueType {
    ValueType::carried_quantity(quantity, bounds(), storage()).expect("within the fixture limits")
}

/// The node key `(package, path, ordinal)`, admitted under the roomy context.
pub(crate) fn node_key(
    package: &str,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, filament_exact::Stop> {
    NodeKey::construct(package.to_owned(), path, ordinal, bounds(), storage())
}

/// The identifier `text`, admitted under the roomy context.
pub(crate) fn identifier(text: &str) -> Identifier {
    Identifier::construct(text.to_owned(), bounds(), storage()).expect("a fixture identifier")
}

/// A copy of `value_type` under the roomy context.
pub(crate) fn copied(value_type: &ValueType) -> ValueType {
    value_type
        .checked_copy(bounds(), storage())
        .expect("within the fixture limits")
}

/// The decimal text of `value`.
pub(crate) fn integer_text(value: &Integer) -> String {
    exact().text(value).expect("within the fixture limits")
}

/// The `numerator/denominator` text of `value`.
pub(crate) fn rational_text(value: &Rational) -> String {
    exact()
        .rational_text(value)
        .expect("within the fixture limits")
}

/// The integer `value` as a retained rational.
pub(crate) fn rational(value: Integer) -> StorageBox<Rational> {
    retained(
        exact()
            .of_integer(&value)
            .expect("within the fixture limits"),
    )
}

/// `value`, retained under the roomy context.
pub(crate) fn retained<T>(value: T) -> StorageBox<T> {
    exact().retain(value).expect("within the fixture limits")
}
