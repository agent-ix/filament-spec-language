// SPDX-License-Identifier: AGPL-3.0-or-later
//! Compile, emit and result-record routes of the command API, moved from the root crate.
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
#[path = "negotiation.rs"]
pub(crate) mod negotiation;
#[path = "../support/mod.rs"]
pub(crate) mod support;
#[path = "../../../tests/support/package_inputs_helpers.rs"]
mod package_inputs_helpers;

#[path = "check_imports_root.rs"]
mod check_imports;
mod compile_package_output;
mod compound_quantity_types;
mod control_node_lowered_type;
mod mapping_support_occurrences;
mod quantity_negation_v2;
mod quantity_power_v2;
mod text_size_v2;
