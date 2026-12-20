// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of protocol systems: delivery, slots,
//! populations, footprints and supplied phases.

#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;

#[path = "../support/state_model_fixtures.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod state_model_family;

mod footprints;
mod one_occurrence;
mod protocol_delivery_interval;
mod protocol_duplicate_effect;
mod protocol_observe_only;
mod protocol_over;
mod protocol_population;
mod protocol_retry_bound;
mod protocol_slots;
mod supplied_phases;
mod witnessed_environment;

/// The collection of `elements` the test route admits.
pub(crate) fn admitted(
    collection_type: filament_exact::CollectionType,
    elements: Vec<filament_exact::Value>,
) -> filament_exact::Value {
    filament_exact::form_collection(
        &collection_type,
        elements,
        &support::route::bounds(),
        &support::route::builder(support::route::STORAGE_BYTES),
    )
    .completed()
    .expect("the fixture collection is admitted")
}

/// The option of `payload` the test route admits.
pub(crate) fn admitted_option(
    payload_type: filament_exact::ValueType,
    payload: Option<filament_exact::Value>,
) -> filament_exact::Value {
    filament_exact::OptionValue::construct(
        payload_type,
        payload,
        &support::route::bounds(),
        &support::route::builder(support::route::STORAGE_BYTES),
    )
    .completed()
    .expect("the fixture option is admitted")
}

/// The authored object identity `text`, carried under the route bounds.
pub(crate) fn object_id(text: &str) -> filament_exact::ObjectId {
    filament_exact::ObjectId::construct(
        text.to_owned(),
        &support::route::bounds(),
        &support::route::builder(support::route::STORAGE_BYTES),
    )
    .expect("a nonempty object identity")
}

/// The object reference `(universe, object_type, object)` under the route
/// bounds.
pub(crate) fn object_reference(
    universe: filament_exact::UniverseId,
    object_type: filament_exact::EffectiveId,
    object: filament_exact::ObjectId,
) -> filament_exact::ObjectReference {
    filament_exact::ObjectReference::construct(
        universe,
        object_type,
        object,
        &support::route::bounds(),
        &support::route::builder(support::route::STORAGE_BYTES),
    )
    .expect("the route bounds admit a reference")
}

/// A copy of a kernel value made under the route bounds, for fixtures that
/// supply the same value twice.
pub(crate) trait RouteCopy: Sized {
    /// The copy, made with the kernel's bounded copy.
    fn route_copy(&self) -> Self;
}

impl RouteCopy for filament_exact::Value {
    fn route_copy(&self) -> Self {
        self.checked_copy(
            &support::route::bounds(),
            &support::route::builder(support::route::STORAGE_BYTES),
        )
        .expect("the route bounds admit the copy")
    }
}

impl RouteCopy for filament_exact::ValueType {
    fn route_copy(&self) -> Self {
        self.checked_copy(
            &support::route::bounds(),
            &support::route::builder(support::route::STORAGE_BYTES),
        )
        .expect("the route bounds admit the type copy")
    }
}

impl<T: RouteCopy> RouteCopy for Vec<T> {
    fn route_copy(&self) -> Self {
        self.iter().map(RouteCopy::route_copy).collect()
    }
}

impl<A: Clone, B: RouteCopy> RouteCopy for (A, B) {
    fn route_copy(&self) -> Self {
        (self.0.clone(), self.1.route_copy())
    }
}

impl RouteCopy for fsl_eval::value::SuppliedValue {
    fn route_copy(&self) -> Self {
        match self {
            Self::Value(value) => Self::Value(value.route_copy()),
            Self::Unavailable(code) => Self::Unavailable(code.clone()),
        }
    }
}

impl RouteCopy for fsl_eval::value::ProtocolSuppliedValue {
    fn route_copy(&self) -> Self {
        Self {
            value: self.value.route_copy(),
            references: self.references.clone(),
        }
    }
}
