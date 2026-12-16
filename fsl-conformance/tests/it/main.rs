// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests of the lifecycle conformance matrix.

#[path = "../../../fsl-analyze/tests/support/world.rs"]
mod shared_world;

#[path = "../../../tests/support/input_replay_fixture.rs"]
mod input_replay_fixture;

mod admitted_unit_equivalences;
#[path = "../../../fsl-replay/tests/it/altered_clause.rs"]
#[expect(
    dead_code,
    reason = "the shared altered-clause helpers are used by the vault fixture and fsl-replay tests"
)]
mod altered_clause;
mod analyze_row;
mod backend_conformance;
mod call_replay_package_binding;
mod call_replay_root_consumer;
mod catalog_coverage;
mod differential_routes;
mod effective_declaration_preimages;
mod execute_row;
mod front_end_rows;
mod fspec_finite_window;
mod fspec_state_core;
mod fspec_vectors;
mod hyper_product_identity;
mod hyper_smt_encoding_limits;
mod matrix_shape;
mod monitor_row;
mod parity;
mod plugin_invariance;
mod prove_row;
mod published_fspec;
#[path = "../../../tests/support/replay_source_documents.rs"]
pub(crate) mod replay_source_documents;
mod s2_clock_quantity_type_positions;
mod support;
mod temporal_clock_identity;
mod temporal_evaluation;
mod timed_interval_stage_boundaries;
#[path = "../../../fsl-analyze/tests/support/timed_world.rs"]
mod timed_world;
mod tso_certificate;
mod type_decision_cases;
mod unsupported_entry_contract;
#[path = "../../../fsl-replay/tests/it/vault_world.rs"]
#[expect(
    dead_code,
    reason = "the shared vault fixture exposes helpers used by fsl-replay tests"
)]
mod vault_world;
