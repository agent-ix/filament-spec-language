// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-semantics`' integration tests of temporal and behavioural
//! declarations: timed and clock declarations, task sets, probabilistic
//! declarations, state clauses and refinement.
//!
//! The modules gated on `feature = "test-support"` call this crate's
//! test-only fixture constructors (`DeclarationKey::fixture`,
//! `DomainPackageRef::fixture` and friends), which exist only under that
//! feature; `cargo test --all-features` turns it on. Gating the `mod` line
//! keeps a default-feature build from compiling them at all.

#[path = "../support/kernel.rs"]
#[allow(dead_code, reason = "shared by several test binaries")]
mod kernel_core;
#[path = "../support/kernel_model.rs"]
#[allow(dead_code, reason = "shared by several test binaries")]
mod kernel_model;
mod kernel {
    pub(crate) use super::kernel_core::*;
    pub(crate) use super::kernel_model::*;
}
#[path = "../support/reward_evaluator.rs"]
mod reward_evaluator;
#[cfg(feature = "test-support")]
#[path = "../../../tests/support/ring_queue.rs"]
pub(crate) mod ring_queue;

// Integration units declare this source package name explicitly. Imported model
// identities in individual fixtures remain independent of the source package.
const TEST_PACKAGE_NAME: &str = "fsl-semantics-integration-tests";

#[path = "../support/package_input.rs"]
mod package_input;
pub(crate) use package_input::package_input;

#[path = "../support/model_operations_fixtures.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod model_operations;

#[cfg(feature = "test-support")]
mod business_meanings;
#[cfg(feature = "test-support")]
mod clock_places;
#[cfg(feature = "test-support")]
mod hyper_clauses;
#[cfg(feature = "test-support")]
mod induction_declarations;
mod probabilistic_declarations;
#[cfg(feature = "test-support")]
mod refinement_class_catalog;
#[cfg(feature = "test-support")]
mod refinement_declarations;
#[cfg(feature = "test-support")]
mod refinement_protocol;
#[cfg(feature = "test-support")]
mod refinement_step_simulation;
#[cfg(feature = "test-support")]
mod refinement_wire_path;
mod state_clauses;
#[cfg(feature = "test-support")]
mod state_graph_claims;
#[cfg(feature = "test-support")]
mod strong_fairness;
#[cfg(feature = "test-support")]
mod symmetric_population;
#[cfg(feature = "test-support")]
mod task_set_releases;
#[cfg(feature = "test-support")]
mod task_sets;
#[cfg(feature = "test-support")]
mod temporal_clock_names;
#[cfg(feature = "test-support")]
mod temporal_fairness;
mod terminal_declarations;
#[cfg(feature = "test-support")]
mod timed_declarations;
#[cfg(feature = "test-support")]
mod timed_intervals;
#[cfg(feature = "test-support")]
mod timed_model;

/// A checked copy of a rational under the roomy limits.
pub(crate) fn rat_copy(value: &filament_exact::Rational) -> filament_exact::Rational {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// A checked copy of a value type under the roomy limits.
pub(crate) fn type_copy(value: &filament_exact::ValueType) -> filament_exact::ValueType {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// The text segments of a node key's direct path.
pub(crate) fn path_texts(key: &filament_exact::NodeKey) -> Vec<&str> {
    key.view()
        .path()
        .map(|segment| match segment {
            filament_exact::PathSegmentView::Text(text) => text,
            filament_exact::PathSegmentView::Node(_) => panic!("a text segment: {key:?}"),
        })
        .collect()
}

/// A checked copy of an operation declaration under the roomy limits.
pub(crate) fn operation_copy(
    declaration: &filament_checked::model::operation::OperationDeclaration,
) -> filament_checked::model::operation::OperationDeclaration {
    kernel::built(declaration.checked_copy(&kernel::bounds(), &kernel::storage()))
}
