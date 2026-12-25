// SPDX-License-Identifier: AGPL-3.0-or-later
//! Domain fixtures run under bounds wide enough that no fixture stops, so the
//! tests read as plain enumeration.

use filament_exact::{
    Bounds, Cancel, ClockPlaceReference, EffectiveId, Integer, IntegerInterval, NodeKey, ObjectId,
    ObjectReference, OriginalDeclarationKey, UnionMember, UniverseId, Value, ValueLimits,
    ValueType,
};
use filament_semantic_value::declaration::{
    Admission, CompositeDeclaration, ObjectTypeDeclaration, TypeEnvironment, TypeEnvironmentLimits,
};

use super::values::tests::{roomy_bounds, storage, SETTINGS};
use super::{Domain, RecordOrders};
use crate::context::EvalContext;
use crate::simulation::model::ModelKeyExpansionError;

/// The model tests' roomy limits with room for the deep walks, whose values
/// hold more than 100,000 occurrences.
fn deep_bounds() -> Bounds {
    let limits = ValueLimits {
        value_occurrences: 10_000_000,
        ..*roomy_bounds(Cancel::new()).limits()
    };
    Bounds::new(limits, Cancel::new())
}

/// 100,000 levels need a little over 1 GiB of builder storage.
fn context(bounds: &Bounds) -> EvalContext<'_> {
    EvalContext::route_root(bounds, storage(4 << 30), SETTINGS)
}

/// Runs `run` under roomy bounds.
pub(super) fn run<R>(run: impl FnOnce(&EvalContext<'_>) -> R) -> R {
    let bounds = deep_bounds();
    let ctx = context(&bounds);
    run(&ctx)
}

pub(super) fn of(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
) -> Option<Domain> {
    run(|ctx| Domain::of(value_type, objects, types, orders, ctx).expect("roomy bounds"))
}

pub(super) fn of_with_clocks(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
) -> Option<Domain> {
    run(|ctx| {
        Domain::of_with_clock_references(value_type, objects, clock_references, types, orders, ctx)
            .expect("roomy bounds")
    })
}

pub(super) fn of_bounded(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    max_value_bits: Option<u8>,
) -> Option<Domain> {
    run(|ctx| {
        Domain::of_bounded(value_type, objects, types, orders, max_value_bits, ctx)
            .expect("roomy bounds")
    })
}

pub(super) fn map_size(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
) -> Option<u128> {
    run(|ctx| Domain::map_size(value_type, objects, types, orders, ctx).expect("roomy bounds"))
}

pub(super) fn map_size_with_clocks(
    value_type: &ValueType,
    objects: &[ObjectReference],
    clock_references: &[ClockPlaceReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
) -> Option<u128> {
    run(|ctx| {
        Domain::map_size_with_clock_references(
            value_type,
            objects,
            clock_references,
            types,
            orders,
            ctx,
        )
        .expect("roomy bounds")
    })
}

pub(super) fn finite(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    run(|ctx| super::finite(value_type, types, ctx).expect("roomy bounds"))
}

pub(super) fn enumerable_in(value_type: &ValueType, types: &TypeEnvironment) -> bool {
    run(|ctx| super::enumerable_in(value_type, types, ctx).expect("roomy bounds"))
}

pub(super) fn unenumerable_paths(value_type: &ValueType, types: &TypeEnvironment) -> Vec<Vec<u32>> {
    run(|ctx| super::unenumerable_paths(value_type, types, ctx).expect("roomy bounds"))
}

pub(super) fn clock_reference_paths(
    value_type: &ValueType,
    types: &TypeEnvironment,
) -> Vec<Vec<u32>> {
    run(|ctx| super::clock_reference_paths(value_type, types, ctx).expect("roomy bounds"))
}

pub(super) fn composite_values<E: From<ModelKeyExpansionError>>(
    value_type: &ValueType,
    objects: &[ObjectReference],
    types: &TypeEnvironment,
    orders: &RecordOrders,
    charge: impl FnMut() -> Result<(), E>,
) -> Result<Option<Vec<Value>>, E> {
    let bounds = deep_bounds();
    let mut ctx = context(&bounds);
    super::composite_values(value_type, objects, types, orders, &mut ctx, charge)
}

pub(super) fn clock_reference_as_object(
    reference: &ClockPlaceReference,
) -> Option<ObjectReference> {
    run(|ctx| super::clock_reference_as_object(reference, ctx).expect("roomy bounds"))
}

/// The union member `name` of `declaration`.
pub(super) fn member(declaration: &NodeKey, name: &str) -> UnionMember {
    run(|ctx| {
        UnionMember::construct(
            declaration.clone(),
            name.to_owned(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("a member name")
    })
}

/// Read access to a domain without threading the context through every call.
pub(super) trait Enumerated {
    fn size(&self) -> u128;
    fn at(&self, index: u128) -> Option<Value>;
}

impl Enumerated for Domain {
    fn size(&self) -> u128 {
        run(|ctx| self.len(ctx).expect("roomy bounds"))
    }

    fn at(&self, index: u128) -> Option<Value> {
        run(|ctx| self.nth(index, ctx).expect("roomy bounds"))
    }
}

/// The interval `[lower, upper]`.
pub(super) fn interval(lower: Integer, upper: Integer) -> IntegerInterval {
    run(|ctx| {
        IntegerInterval::construct(lower, upper, ctx.bounds(), ctx.builder())
            .expect("a nonempty interval")
    })
}

/// The sum of two integers.
pub(super) fn sum(left: &Integer, right: &Integer) -> Integer {
    run(|ctx| {
        let mut values = super::values::Values::new(ctx);
        let sum = values.integer_add(left, right);
        values.required(sum).expect("roomy bounds")
    })
}

/// The closed environment of `composites` and `object_types`.
pub(super) fn environment(
    composites: impl IntoIterator<Item = CompositeDeclaration>,
    object_types: impl IntoIterator<Item = ObjectTypeDeclaration>,
) -> Admission<TypeEnvironment> {
    run(|ctx| {
        TypeEnvironment::bounded(
            composites,
            object_types,
            TypeEnvironmentLimits::default(),
            ctx.bounds(),
            ctx.builder(),
        )
    })
}

/// A copy of `value_type`.
pub(super) fn copy(value_type: &ValueType) -> ValueType {
    run(|ctx| {
        value_type
            .checked_copy(ctx.bounds(), ctx.builder())
            .expect("roomy bounds")
    })
}

/// The type `Option<payload>`.
pub(super) fn option_type(payload: ValueType) -> ValueType {
    run(|ctx| ValueType::option(payload, ctx.bounds(), ctx.builder()).expect("roomy bounds"))
}

/// The collection type `collection`.
pub(super) fn collection_type(collection: filament_exact::CollectionType) -> ValueType {
    run(|ctx| ValueType::collection(collection, ctx.bounds(), ctx.builder()).expect("roomy bounds"))
}

/// The canonical decimal spelling of `integer`.
pub(super) fn integer_text(integer: &Integer) -> String {
    run(|ctx| {
        integer
            .to_decimal_text(ctx.bounds(), ctx.builder())
            .expect("roomy bounds")
            .to_string()
    })
}

/// A copy of `types`.
pub(super) fn copy_types(types: &TypeEnvironment) -> TypeEnvironment {
    run(|ctx| {
        types
            .checked_copy(ctx.bounds(), ctx.builder())
            .expect("roomy bounds")
    })
}

/// The declaration of `key`, if `types` declares one.
pub(super) fn composite<'t>(
    types: &'t TypeEnvironment,
    key: &NodeKey,
) -> Option<&'t CompositeDeclaration> {
    run(|ctx| {
        types
            .composite(key, ctx.bounds(), ctx.builder())
            .expect("roomy bounds")
    })
}

/// A copy of `reference`.
pub(super) fn copy_reference(reference: &ObjectReference) -> ObjectReference {
    run(|ctx| {
        ObjectReference::construct(
            reference.universe().clone(),
            reference.object_type().clone(),
            reference.object().clone(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("roomy bounds")
    })
}

/// The effective identity of the declaration `node` of `package`.
pub(super) fn effective(package: &str, node: &str) -> EffectiveId {
    run(|ctx| {
        let original = OriginalDeclarationKey::construct(
            package.to_owned(),
            node.to_owned(),
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("roomy bounds");
        EffectiveId::construct(None, original, ctx.bounds(), ctx.builder()).expect("roomy bounds")
    })
}

/// The object `name` of `object_type` in `universe`.
pub(super) fn object_reference(
    universe: UniverseId,
    object_type: &EffectiveId,
    name: &str,
) -> ObjectReference {
    run(|ctx| {
        let object = ObjectId::construct(name.to_owned(), ctx.bounds(), ctx.builder())
            .expect("an object id");
        ObjectReference::construct(
            universe,
            object_type.clone(),
            object,
            ctx.bounds(),
            ctx.builder(),
        )
        .expect("roomy bounds")
    })
}

/// The map type `map`.
pub(super) fn map_type(map: filament_exact::MapType) -> ValueType {
    run(|ctx| ValueType::map(map, ctx.bounds(), ctx.builder()).expect("roomy bounds"))
}
