// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-eval`'s integration tests of model evaluation: model simulation,
//! queries, relationships, refinement populations and source objects.

#[path = "../../../tests/support/ring_queue.rs"]
pub(crate) mod ring_queue;
#[allow(
    dead_code,
    unused_imports,
    reason = "this binary uses part of the shared support"
)]
pub(crate) mod support;
pub(crate) use support::kernel;

/// The package name test fixtures assemble under.
const TEST_PACKAGE_NAME: &str = "fsl-eval-integration-tests";

#[macro_use]
#[path = "support/cause_assertions.rs"]
mod cause_assertions;

mod child_composite;
mod clock_reference_v2;
mod deep_values;
mod dispatch_calls;
mod finite_simulation;
mod finite_execution_contract;
mod inherited_attributes;
mod model_based_tests;
mod model_operation_coverage;
mod model_operations;
mod model_reference_queries;
mod model_simulation;
mod named_population;
mod package_binder_names;
mod protocol_reference;
mod reference_adapter;
mod refinement_populations;
mod refinement_row_clock_places;
mod relationship_navigation;
mod relationship_reachability;
mod source_call;
mod source_clock_scope;
mod source_object_probabilistic;
mod source_objects;
mod source_operation_origins;
mod stack_safe_domain;
mod state_model_family;
mod weighted_sampler;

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

/// `value` held in a shared box whose bytes the test route admits.
pub(crate) fn boxed<T>(value: T) -> filament_exact::StorageBox<T> {
    filament_exact::StorageBox::admitted(
        value,
        &support::route::bounds(),
        &support::route::builder(support::route::STORAGE_BYTES),
    )
    .expect("the route bounds admit the box")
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
            Self::Unavailable(code) => Self::Unavailable(*code),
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
