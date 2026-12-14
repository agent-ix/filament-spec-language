// SPDX-License-Identifier: AGPL-3.0-or-later
//! package route integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
mod analyze_package_deadlock_models;
mod analyze_package_protocol;
mod analyze_package_provider;
mod analyze_package_replay_conformance;
mod analyze_package_schedulability;
mod analyze_package_value;
mod caller_engine_limits;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod fill;
mod fixture_ids;
mod graph_world;
mod hybrid_provider;
mod hybrid_reference;
mod hybrid_requests;
mod hyper_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod manifest_registry;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod package_authored_operation_contract;
mod package_clause_facts;
mod package_dense_timed_clauses;
mod package_enum;
mod package_generated_contract_isolation;
mod package_loop_invariant;
mod package_model_relation;
mod package_model_rule_manifest_admission;
mod package_recommendation_bridge;
mod package_refinement_operation_contract;
mod package_refusal_route;
mod package_relation_operation_contract;
mod package_simulation;
mod package_step_relation_parity;
mod protocol_composition;
mod protocol_conformance;
mod protocol_read_back;
mod protocol_recording_fixture_handoffs;
mod protocol_recording_recommend;
mod provider_schema_support;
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
mod recording_public_refusals;
mod recording_root_input;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
mod related_by_support;
mod relation_claims_support;
mod shared_wire_conformance;
#[path = "../support/timed_world.rs"]
mod timed_world;
