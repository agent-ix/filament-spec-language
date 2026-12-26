// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared test fixtures: one roomy execution context per test thread, and the
//! kernel values tests build under it through the kernel's public bounded
//! constructors. Append-only; add a helper here only when no module already
//! has it.

use filament_exact::{
    Bounds, CarriedQuantityType, CollectionType, Identifier, Integer, MapType, NodeKey,
    PathSegment, Rational, Stop, StorageBox, StorageBudget, ValueType,
};

use crate::check::exact_ops::Exact;
use crate::check::stage_exec::StageExec;

thread_local! {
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

/// The identifier `name`, admitted under the roomy context.
pub(crate) fn identifier(name: &str) -> Identifier {
    Identifier::construct(name.to_owned(), bounds(), storage())
        .expect("an admissible fixture identifier")
}

/// The node key `(package, path, ordinal)`, admitted under the roomy context.
pub(crate) fn node_key_of(
    package: impl Into<String>,
    path: Vec<PathSegment>,
    ordinal: u64,
) -> Result<NodeKey, Stop> {
    NodeKey::construct(package.into(), path, ordinal, bounds(), storage())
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

/// A copy of `value_type` under the roomy context.
pub(crate) fn copied(value_type: &ValueType) -> ValueType {
    value_type
        .checked_copy(bounds(), storage())
        .expect("within the fixture limits")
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

/// The origin `(role, ordinal)`, admitted under the roomy context.
pub(crate) fn origin(role: &str, ordinal: u64) -> filament_exact::Origin {
    let role = filament_exact::Role::construct(role.to_owned(), bounds(), storage())
        .expect("an admissible fixture role");
    filament_exact::Origin::construct(role, ordinal, bounds(), storage())
        .expect("an admissible fixture origin")
}

/// The original declaration key `(package, node)`, admitted under the roomy
/// context.
pub(crate) fn original_key(package: &str, node: &str) -> filament_exact::OriginalDeclarationKey {
    filament_exact::OriginalDeclarationKey::construct(
        package.to_owned(),
        node.to_owned(),
        bounds(),
        storage(),
    )
    .expect("an admissible fixture declaration key")
}

/// The effective id of `(package, node)` under `owner`, admitted under the
/// roomy context.
pub(crate) fn effective_id(
    owner: Option<&filament_exact::EffectiveId>,
    package: &str,
    node: &str,
) -> filament_exact::EffectiveId {
    filament_exact::EffectiveId::construct(owner, original_key(package, node), bounds(), storage())
        .expect("an admissible fixture effective id")
}

/// A scope over `types` with no operations, enums, aliases or dispatch,
/// admitted under the roomy context.
pub(crate) fn scope_over(
    types: filament_semantic_value::declaration::TypeEnvironment,
) -> crate::check::Scope {
    crate::check::Scope::new(
        types,
        filament_checked::model::operation::OperationTable::default(),
        vec![],
        vec![],
        vec![],
        None,
        vec![],
        bounds(),
        storage(),
    )
    .expect("the fixture scope fits the roomy context")
}

/// The closed type environment of `composites` and `object_types`, admitted
/// under the roomy context.
pub(crate) fn type_environment(
    composites: impl IntoIterator<Item = filament_semantic_value::declaration::CompositeDeclaration>,
    object_types: impl IntoIterator<Item = filament_semantic_value::declaration::ObjectTypeDeclaration>,
) -> filament_semantic_value::declaration::TypeEnvironment {
    filament_semantic_value::declaration::TypeEnvironment::bounded(
        composites,
        object_types,
        filament_semantic_value::declaration::TypeEnvironmentLimits::default(),
        bounds(),
        storage(),
    )
    .expect("an admissible fixture type environment")
}

/// An execution context whose cancellation was already requested: its first
/// poll stops.
pub(crate) fn cancelled_exec() -> StageExec {
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    StageExec::observing(cancel)
}

/// An exact copy of `term`.
pub(crate) fn copy_hybrid_term(term: &crate::check::HybridTerm) -> crate::check::HybridTerm {
    term.checked_copy(bounds(), storage())
        .expect("within the fixture limits")
}

/// An exact copy of `formula`.
pub(crate) fn copy_hybrid_formula(
    formula: &crate::check::HybridFormula,
) -> crate::check::HybridFormula {
    formula
        .checked_copy(bounds(), storage())
        .expect("within the fixture limits")
}

/// An exact copy of the optional interval `interval`.
pub(crate) fn copy_hybrid_interval(
    interval: &Option<crate::check::HybridInterval>,
) -> Option<crate::check::HybridInterval> {
    interval.as_ref().map(|interval| {
        interval
            .checked_copy(bounds(), storage())
            .expect("within the fixture limits")
    })
}

/// The rational `numerator / denominator`, built under the roomy context.
pub(crate) fn rational_of(numerator: i64, denominator: i64) -> Rational {
    let exact = exact();
    exact
        .ratio(&Integer::from(numerator), &Integer::from(denominator))
        .expect("a nonzero fixture denominator")
}

/// The canonical text of `key`, under the roomy context.
pub(crate) fn key_text(key: &NodeKey) -> String {
    exact().key_text(key).expect("within the fixture limits")
}

/// The full owner-chain text of `id`, under the roomy context. Outside the
/// kernel's own tests an `EffectiveId`'s `Debug` names only its depth.
pub(crate) fn effective_id_text(id: &filament_exact::EffectiveId) -> String {
    id.to_debug_text(bounds(), storage())
        .expect("within the fixture limits")
        .as_str()
        .to_owned()
}

/// The bounded quantity type `quantity`, formed under the roomy context.
pub(crate) fn bounded_quantity_of(quantity: filament_exact::BoundedQuantityType) -> ValueType {
    ValueType::bounded_quantity(quantity, bounds(), storage()).expect("within the fixture limits")
}
