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
pub mod source_inventory;
pub mod spine;
mod spine_eval_api;

mod execute {
    pub(crate) mod scalar_site {
        pub(crate) mod walk;
    }
}

mod scalar {
    pub(crate) mod operator;
}
