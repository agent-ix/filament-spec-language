// SPDX-License-Identifier: AGPL-3.0-or-later
//! Probabilistic product integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;
#[path = "../support/route.rs"]
mod route;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod exact_probabilistic;
mod fixture_ids;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod long_run_support;
mod prob_world;
#[path = "../support/timed_world.rs"]
mod timed_world;
