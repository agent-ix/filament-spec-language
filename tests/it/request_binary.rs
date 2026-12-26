// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request, plan and planner surfaces that cross the layer crates.
//! Modules keep the names they had in the single root binary, so every test
//! keeps its `module::test` path.

#[allow(
    dead_code,
    reason = "only some root binaries load a module that names it"
)]
const TEST_PACKAGE_NAME: &str = "root-integration-tests";

#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
mod command_harness;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
#[path = "../support/package_inputs_helpers.rs"]
mod package_inputs_helpers;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
pub(crate) mod examples;
pub(crate) mod negotiation;
#[allow(
    dead_code,
    unused_imports,
    reason = "each root binary uses the part of the shared helpers its modules need"
)]
#[path = "../../fsl-semantics/tests/support/reward_evaluator.rs"]
mod reward_evaluator;
#[path = "../support/mod.rs"]
pub(crate) mod support;

mod call_replay_context_items;
mod call_requirements_items;
mod composition_planner;
mod export_deep_nesting;
mod export_rulings;
mod export_state_lowering;
mod export_surface;
mod export_target_accounting;
mod export_temporal_lowering;
mod fairness_item_path;
mod float_member_literals;
mod fr400_canonical_labels;
mod guarantee_planner;
mod hybrid_request_items;
mod mbt_result_record;
mod plan_export_surface;
mod planner_chain;
mod planner_result_v1;
mod request_builder;
mod request_surface_s1;
mod request_surface_s1_16;
mod requirement_item_proof_bounds;
mod synthesis_request;
mod synthesis_verify_check;
mod unbounded_declarations;
