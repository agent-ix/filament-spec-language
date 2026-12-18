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
mod protocol_slot_grants;
mod protocol_slots;
mod supplied_phases;
mod witnessed_environment;
