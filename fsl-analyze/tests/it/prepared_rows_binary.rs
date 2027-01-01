// SPDX-License-Identifier: AGPL-3.0-or-later
//! Prepared action and predicate differentials over borrowed rows.

#![allow(dead_code, reason = "this target uses a subset of the shared fixtures")]

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/counter.rs"]
mod counter;
#[path = "../support/letters.rs"]
mod letters;
#[path = "../support/route.rs"]
mod route;
#[path = "../support/world.rs"]
mod shared_world;

mod compiled_rows;
mod fill;
mod fixture_ids;
mod graph_world;
mod model_intake_support;
mod model_settle_support;
mod native_model_oracle {
    mod borrowed_families;
}
