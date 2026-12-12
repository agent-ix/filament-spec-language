// SPDX-License-Identifier: AGPL-3.0-or-later
//! state_graph integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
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
mod dense_route_support;
mod derived_request_support;
mod fill;
mod fixture_ids;
mod graph_core;
mod graph_world;
mod hyper_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod liveness_support;
mod model_check_oracle;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod model_world;
mod provider_schema_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod state_graph;
mod state_graph_certificate;
mod state_graph_settle;
#[path = "../support/state_space_catalogue.rs"]
mod state_space_catalogue;
mod task_product;
mod terminal_two_models;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod ue6_routes;
#[path = "../support/units.rs"]
mod units;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_search_fixtures.rs"]
mod zone_search;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "zone_support.rs"]
mod zone_support;

use fsl_replay::spine::default_accounting as units_default_accounting;
