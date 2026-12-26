// SPDX-License-Identifier: AGPL-3.0-or-later
//! zone integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;
#[path = "../support/route.rs"]
mod route;
#[path = "../support/schedule_source.rs"]
mod schedule_source;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod analyze_family_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod certificate_rejection_support;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/component_certificate_fixtures.rs"]
mod component_certificate;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod false_claim_zone;
mod family_constants;
mod fixture_ids;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod open_upper_rover;
mod provider_schema_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod schedulability;
mod schedulability_routing;
mod stack_safe_certificate_routes;
#[allow(
    dead_code,
    reason = "shared deep fixture helpers span split integration binaries"
)]
mod stack_safe_support;
mod stack_safe_zone_live;
mod task_automaton_crosscheck;
mod task_automaton_lowering;
mod prepared_key_paths;
mod task_product_certificate;
mod task_product_producer;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/timed_refinement_fixtures.rs"]
mod timed_refinement;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod timed_zone_checker;
mod zone_certificate;
mod zone_clock_collections;
mod zone_dense;
mod zone_live_certificate;
mod zone_liveness;
mod zone_mitl;
mod zone_replay;
mod zone_search;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "zone_support.rs"]
mod zone_support;
