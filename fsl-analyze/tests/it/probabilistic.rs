// SPDX-License-Identifier: AGPL-3.0-or-later
//! probabilistic integration tests.

#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
mod counter;
mod fill;
mod fixture_ids;
mod graph_world;
mod hyper_parameters;
mod hyper_projected_support;
mod hyper_support;
mod hyper_world;
mod lasso_support;
mod letters;
mod litmus;
mod liveness_support;
mod long_run_support;
mod model_intake_support;
mod prob_world;
mod probabilistic_request_support;
mod probability_forgery_support;
mod provider_schema_support;
mod relation_claims_support;
mod source_value_support;
mod statistical_witness_support;
mod timed_world;
mod ue6_exact;
mod ue6_statistical;
mod undefined_draw_refutation;
mod units;

mod bounded_closure;
mod bounded_fair_certificate;
mod bounded_probabilistic_replay;
mod bounded_successors;
mod cyclic_key_admission;
mod cyclic_mdp_certificate;
mod cyclic_mdp_reward_certificate;
mod cyclic_reward_certificate;
mod cyclic_state_certificate;
mod exact_mdp_avoidance;
mod exact_probabilistic;
mod exact_probabilistic_fr196;
mod exact_probabilistic_item;
mod exact_probabilistic_zero_binding;
mod exact_route;
mod exact_vs_statistical;
mod external_oracle;
mod external_oracle_rows;
mod fair_exact_value_budget;
mod false_claim_probability;
mod false_claim_profiles;
mod false_claim_witnesses;
mod finite_hyper_request;
mod hyper_closed;
mod hyper_lowering;
mod hyper_object_free;
mod hyper_reductions;
mod hyper_replay;
mod hyper_settle;
mod hyper_single;
mod hyper_swap;
mod hyper_ue6;
mod hyper_wire;
mod hyper_witness;
mod long_run_certificate;
mod long_run_key_admission;
mod package_hyper_analysis;
mod package_hyper_match;
mod package_hyper_models;
mod package_probabilistic_parity;
mod package_probabilistic_refutation;
mod package_probabilistic_source;
mod probabilistic_replay;
mod probabilistic_request_items;
mod probability_from_source;
mod probability_identity_guard;
mod probability_subject_api;
mod probability_value_guard;
mod producer_fairness_records;
mod producer_proof_document;
mod producer_reward_admission;
mod producer_subject_shape;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod reward_evaluator_port;
mod stack_safe_exact;
mod state_probabilistic_replay;
mod statistical_coverage;
mod statistical_fr192;
mod statistical_manifest;
mod statistical_model;
mod statistical_witness_wire;
mod weighted_long_run_certificate;
