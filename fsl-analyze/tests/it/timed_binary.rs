// SPDX-License-Identifier: AGPL-3.0-or-later
//! timed integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod analyze_family_support;
mod analyze_timed_cli;
mod carried_clocks;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod certificate_rejection_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod dense_route;
mod dense_route_support;
mod derived_request;
mod derived_request_support;
mod digital_clocks;
mod digitisation;
mod elapsed_vacuous;
mod external_oracle_rows;
mod external_oracle_timed;
mod fixture_ids;
mod free_delays;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod long_run_support;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/model_instances_fixtures.rs"]
mod model_instances;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod prob_world;
mod probabilistic_request_support;
mod provider_schema_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod qualified_time_owner;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
mod time_lock_item;
mod time_owner_per_unit;
mod time_owner_refusal_region;
mod timed_admitted_program_route;
mod timed_hidden_candidates;
mod timed_probability_checker;
mod timed_product_certificate;
mod timed_refinement;
mod timed_refinement_certificate;
mod timed_refinement_liveness;
mod timed_state_graph;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod timed_zone_checker;
mod undefined_guard_refutes;
#[path = "../support/units.rs"]
mod units;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_certificate_fixtures.rs"]
mod zone_certificate;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_dense_fixtures.rs"]
mod zone_dense;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/zone_replay_fixtures.rs"]
mod zone_replay;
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
mod task_product_inputs;
