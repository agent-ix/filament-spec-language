// SPDX-License-Identifier: AGPL-3.0-or-later
#![forbid(unsafe_code)]
//! ADR-039 rank 1: source compilation, request admission and unit lifecycle.

mod admitted;
mod application;
pub mod backends;
mod build_inventory;
mod object_environment;
mod object_reference_witness;
mod replay_model_input;
mod request;
pub mod source_inventory;
pub mod spine;
mod spine_eval_api;

mod execute {
    mod scalar_site {
        mod walk;
    }
}

mod scalar {
    mod operator;
}

#[cfg(test)]
#[path = "../../tests/support/refinement_cas.rs"]
mod refinement_cas;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/world.rs"]
mod shared_world;
#[cfg(test)]
#[allow(
    dead_code,
    reason = "private checker tests reuse only concrete timed hand models"
)]
#[path = "../../fsl-analyze/tests/support/timed_hand_models.rs"]
mod timed_hand_models;
#[cfg(test)]
#[path = "../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;
