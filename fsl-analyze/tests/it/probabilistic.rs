// SPDX-License-Identifier: AGPL-3.0-or-later
//! probabilistic integration tests.

#[path = "../support/claims.rs"]
pub mod claims;
#[path = "../support/world.rs"]
mod shared_world;

mod analyze_cli_support;
mod bounded_closure;
mod bounded_fair_certificate;
mod bounded_probabilistic_replay;
mod bounded_successors;
#[allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
#[path = "../support/counter.rs"]
mod counter;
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
mod external_oracle;
mod external_oracle_rows;
mod fair_exact_value_budget;
mod false_claim_probability;
mod false_claim_profiles;
mod false_claim_witnesses;
mod fill;
mod fixture_ids;
mod lasso_support;
#[path = "../support/letters.rs"]
mod letters;
mod litmus;
mod liveness_support;
mod long_run_certificate;
mod long_run_key_admission;
mod long_run_support;
mod package_probabilistic_parity;
mod package_probabilistic_refutation;
mod package_probabilistic_source;
mod prob_world;
mod probabilistic_replay;
mod probabilistic_request_items;
mod probabilistic_request_support;
mod probability_analysis_inputs;
mod probability_checker_rules;
mod probability_forgery_support;
mod probability_from_source;
mod probability_identity_guard;
mod probability_settlement_identity;
mod probability_subject_api;
mod probability_value_guard;
mod producer_fairness_records;
mod producer_proof_document;
mod producer_reward_admission;
mod producer_subject_shape;
mod provider_schema_support;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
mod reward_evaluator_port;
mod several_initial_bounds;
mod source_effect_inputs;
mod source_value_support;
mod stack_safe_exact;
mod state_probabilistic_replay;
#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/statistical_witness_wire_fixtures.rs"]
mod statistical_witness_wire;
mod timed_probability_checker;
#[path = "../support/timed_world.rs"]
mod timed_world;
mod ue6_exact;
mod undefined_draw_refutation;
#[path = "../support/units.rs"]
mod units;
mod weighted_long_run_certificate;
mod weighted_terminal_policy;
mod weighted_zero_pairs;

use fsl_replay::spine::default_accounting as units_default_accounting;
