// SPDX-License-Identifier: AGPL-3.0-or-later
//! protocol integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
mod capture_vectors;
mod claim_family;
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
mod graph_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod loop_proof;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod native_correlation;
mod package_protocol_forms;
mod protocol_analysis_differential;
mod protocol_analysis_vectors;
mod protocol_bounded_lasso;
mod protocol_bounded_support;
mod protocol_compensation;
mod protocol_constructs;
mod protocol_counted_steps;
mod protocol_counted_support;
mod protocol_docs_examples;
mod protocol_footprint_support;
mod protocol_footprints;
mod protocol_outcomes;
mod protocol_projection;
mod protocol_read_back;
mod protocol_realizability;
mod protocol_monitor_session;
mod protocol_recording;
mod protocol_replay_mode;
mod protocol_roles;
mod protocol_step_view;
mod protocol_system;
mod protocol_transition_identity;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod provider_test_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod recording_fixture;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
mod refinement_protocol_support;
mod related_by;
mod related_by_support;
mod scheduler_fairness;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/state_graph_fixtures.rs"]
mod state_graph;
mod step_identity_reads;
#[path = "../support/timed_world.rs"]
mod timed_world;
#[path = "../support/units.rs"]
mod units;
mod value_validity_support;
mod weak_memory_support;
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
