// SPDX-License-Identifier: AGPL-3.0-or-later
//! statistical integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/route.rs"]
mod route;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod exact_vs_statistical;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod long_run_support;
mod prob_world;
mod provider_schema_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod statistical_coverage;
mod statistical_fr192;
mod statistical_manifest;
mod statistical_model;
mod statistical_settlement;
mod statistical_witness_support;
mod statistical_witness_wire;
mod timed_probability_checker;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod ue6_statistical;
