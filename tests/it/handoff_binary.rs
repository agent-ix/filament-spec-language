// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked-handoff acceptance modules, built only with `checked-handoff`.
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
#[path = "../support/handoff_support.rs"]
pub(crate) mod support;

mod bare_equality;
mod bare_package;
mod bare_recovery_binder;
mod checked_handoff;
mod checked_handoff_healthy;
mod checked_handoff_realizability;
mod checked_views;
mod checker_value_boundaries;
mod mapping_support;
mod model_type_unit_roots;
mod probability_source_routes;
mod protocol_saga_route;
mod protocol_source_routes;
mod selected_object_closure;
mod source_object_emission;
mod temporal_package_route;
mod temporal_package_route_formula;
mod temporal_result_evidence;
