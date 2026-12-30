// SPDX-License-Identifier: AGPL-3.0-or-later
//! model_check integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;
#[path = "../support/route.rs"]
mod route;

mod analyze_cli_support;
mod analyze_coverage_cli;
mod analyze_family_cli;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod analyze_family_support;
mod analyze_package_selection;
mod analyze_reach_rulings;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod certificate_rejection_support;
mod check_mode_record;
mod clause_route;
mod closure_replay;
mod component_certificate;
mod config_lasso_fairness;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod counterexample_instance;
mod deadlock_item;
mod dense_route_support;
mod derived_request_support;
mod example_units;
mod fill;
mod fixture_ids;
mod graph_world;
#[expect(dead_code, reason = "QSL-3535 uses the hybrid plan fixture helpers")]
mod hybrid_requests;
mod hyper_instances;
mod hyper_world;
mod invariant_item;
mod lasso_replay;
mod lasso_support;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod liveness;
mod liveness_support;
mod model_check;
mod model_check_captures;
mod model_check_input;
mod model_check_safety;
mod model_instances;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle;
mod model_runtime_settlement;
mod model_settle_support;
mod model_trace_run;
mod model_world;
mod object_sets;
mod package_forms;
mod por_world;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/protocol_conformance_fixtures.rs"]
mod protocol_conformance;
mod provider_schema_support;
mod provider_state_search;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod provider_test_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod recording_fixture;
#[expect(
    dead_code,
    reason = "some shared reduction fixture helpers are used by sibling test binaries"
)]
#[path = "reduction_world.rs"]
mod reduction_world;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
#[path = "../../../tests/support/refinement_smt_proofs.rs"]
mod refinement_proofs;
mod relation_claims_support;
mod repeat_guard;
mod require_certified;
mod simulation_findings;
#[path = "../../../tests/support/step_simulation_native.rs"]
mod step_simulation_native;
mod step_simulation;
mod strong_fairness;
mod strong_hint;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod tso_fairness;
#[path = "../support/units.rs"]
mod units;
mod universe_obligation;
mod weak_memory_support;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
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

