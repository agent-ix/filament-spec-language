// SPDX-License-Identifier: AGPL-3.0-or-later
//! analyze API and CLI integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod alias_identity;
mod analysis_view;
mod analyze;
mod analyze_cli;
mod analyze_cli_support;
mod analyze_composition_cli;
mod analyze_last_stage;
mod analyze_liveness_cli;
mod analyze_protocol_refinement;
mod analyze_protocol_subject;
mod analyze_reduction_cli;
mod analyze_request_wire;
mod analyze_source_universe;
mod analyze_state_graph_cli;
mod analyze_tp3_package;
mod analyze_wire;
mod clause_item;
mod closure_certificate;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
mod dense_route_support;
mod derived_request_support;
mod fill;
mod finite_hyper_proof_certification;
mod fixture_ids;
mod fr114_process_attempt;
mod fr400_clause_claims;
#[path = "graph_world.rs"]
mod graph_world;
mod hyper;
mod hyper_identity_limit;
mod hyper_projected;
mod hyper_projected_support;
mod hyper_spill;
mod hyper_support;
mod hyper_world;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod model_intake_support;
mod model_settle_support;
mod model_world;
mod model_ordered_witness;
mod native_join_replay_limits;
mod native_model_oracle;
mod observation_mapping;
mod plan;
mod plan_search;
mod plan_search_world;
mod prob_world;
mod protocol_bounded_support;
mod protocol_counted_support;
mod protocol_item_bounds;
mod protocol_por;
mod protocol_reduction_precheck;
mod provider_external_contract;
mod provider_schema_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod provider_test_support;
mod provision_contract;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod recording_fixture;
mod reference_literal_binding;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
mod relation_claims;
mod relation_claims_support;
mod resource_exhausted_exit;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/route.rs"]
mod route;
mod route_parity;
mod temporal_row_adapter;
mod shared_world_contract;
mod stack_safe_analysis_request;
mod stack_safe_operation_contract;
mod stack_safe_recording;
mod stack_safe_statistical;
mod stack_safe_support;
mod stack_safe_window;
#[path = "../support/state_space_catalogue.rs"]
mod state_space_catalogue;
#[path = "../support/state_space_oracle.rs"]
mod state_space_oracle_support;
mod statistical_witness_replay;
mod statistical_witness_support;
#[path = "../support/timed_world.rs"]
mod timed_world;
#[path = "../support/units.rs"]
mod units;
mod value_validity;
mod value_validity_support;
mod borrowed_results;

mod borrowed_membership;
