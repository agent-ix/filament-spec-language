// SPDX-License-Identifier: AGPL-3.0-or-later
//! Run, replay and size-limit routes of the command API, moved from the root crate.
//! The modules moved here from the root crate's `it` binary (QSL-4402) keep
//! their names, so every test keeps its `module::test` path.

#[allow(
    dead_code,
    reason = "only some root binaries load a module that names it"
)]
const TEST_PACKAGE_NAME: &str = "root-integration-tests";

#[allow(
    dead_code,
    reason = "each binary uses the part of the shared harness its modules need"
)]
#[path = "../../../tests/it/command_harness.rs"]
mod command_harness;
#[path = "../../../tests/it/examples.rs"]
pub(crate) mod examples;
#[path = "negotiation.rs"]
pub(crate) mod negotiation;
#[path = "../support/run_support.rs"]
pub(crate) mod support;

mod backend_conformance;
mod bounded_fixtures;
pub(crate) use bounded_fixtures::{fixture_package_input, read_wire_graph};
mod clock_derivation;
mod clock_selection;
mod compile_command;
mod formal_source;
mod function_claim_selection;
mod mltl_differential;
mod model_conformance_locus;
mod model_object_clause_run;
mod native_join_charging_routes;
mod native_join_route_limits;
mod native_run_relationships;
mod native_run_result_root;
mod outcome_correction_repair;
mod outcome_diagnostic_details;
mod public_jit_execution;
mod replay_request_file;
mod route_monitor;
mod route_plan_lowering;
mod route_temp025;
mod run_filament_fence;
mod run_friction;
mod run_items;
mod run_items_many;
mod run_value_spellings;
mod run_values;
mod run_wire;
mod run_witness_members;
mod spine_run;
mod temporal_capture_run;
mod typed_size_run;
mod value_invariants_run;
mod verb_limits;
mod workflow_population_aggregates;
mod workflow_relationship_navigation;
