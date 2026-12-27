// SPDX-License-Identifier: AGPL-3.0-or-later
//! Narrow integration target for the compiled native model-check oracle.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/route.rs"]
mod route;
#[path = "../support/world.rs"]
mod shared_world;

#[allow(
    dead_code,
    reason = "shared fixture support is broader than this target"
)]
#[path = "../support/counter.rs"]
mod counter;
mod fill;
mod fixture_ids;
mod graph_world;
#[path = "../support/letters.rs"]
mod letters;
mod native_model_oracle;
#[path = "../support/state_space_catalogue.rs"]
mod state_space_catalogue;
