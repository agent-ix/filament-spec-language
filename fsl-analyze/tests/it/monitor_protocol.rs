// SPDX-License-Identifier: AGPL-3.0-or-later
//! monitor_protocol integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod fixture_ids;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
#[path = "../support/units.rs"]
mod units;

mod hidden_choice_source;
mod monitor;
mod monitor_aggregate_rendering;
mod monitor_authority;
mod monitor_entries;
mod monitor_incremental;
mod monitor_inputs;
mod monitor_plan;
mod monitor_plan_vectors;
mod monitor_root;
mod provider_request_seam;
#[allow(dead_code, reason = "this split target uses only the answer fixture")]
mod provider_test_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod recording_population;
mod stack_safe_monitor;
