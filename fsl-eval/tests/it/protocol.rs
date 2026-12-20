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
