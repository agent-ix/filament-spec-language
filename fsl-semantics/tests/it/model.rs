// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-semantics`' integration tests of the model: intake, normalization,
//! identity, operations, populations, relationships and observations.
//!
//! The modules gated on `feature = "test-support"` call this crate's
//! test-only fixture constructors (`DeclarationKey::fixture`,
//! `DomainPackageRef::fixture` and friends), which exist only under that
//! feature; `cargo test --all-features` turns it on. Gating the `mod` line
//! keeps a default-feature build from compiling them at all.

#[path = "../support/kernel.rs"]
mod kernel;
#[path = "../support/reward_evaluator.rs"]
mod reward_evaluator;
#[cfg(feature = "test-support")]
#[path = "../../../tests/support/ring_queue.rs"]
pub(crate) mod ring_queue;

// Integration units declare this source package name explicitly. Imported model
// identities in individual fixtures remain independent of the source package.
const TEST_PACKAGE_NAME: &str = "fsl-semantics-integration-tests";

#[cfg(feature = "test-support")]
#[path = "../support/package_input.rs"]
mod package_input;
pub(crate) use package_input::package_input;

#[cfg(feature = "test-support")]
#[path = "../support/tc235_k2.rs"]
mod tc235_k2;

#[cfg(feature = "test-support")]
mod checker_rulings;
mod dispatch_linking;
mod model_admission_limits;
#[cfg(feature = "test-support")]
mod model_conformance;
#[cfg(feature = "test-support")]
mod model_conformance_boundary;
#[cfg(feature = "test-support")]
mod model_identity_contracts;
#[cfg(feature = "test-support")]
mod model_identity_cost;
#[cfg(feature = "test-support")]
mod model_identity_full_size;
#[cfg(feature = "test-support")]
mod model_identity_links;
#[cfg(feature = "test-support")]
mod model_intake;
#[cfg(feature = "test-support")]
mod model_normalization;
mod model_operations;
#[cfg(feature = "test-support")]
mod model_population;
mod model_receiver_frames;
#[cfg(feature = "test-support")]
mod model_relationship;
#[cfg(feature = "test-support")]
mod model_state;
#[cfg(feature = "test-support")]
mod model_subject_bound;
#[cfg(feature = "test-support")]
mod model_systems;
#[cfg(feature = "test-support")]
mod model_systems_resolve;
#[cfg(feature = "test-support")]
mod model_view_rows;
mod named_population;
mod native_snapshot_values;
mod observation_composites;
mod operation_bodies;
mod operation_clauses;
mod operation_uniqueness;
#[cfg(feature = "test-support")]
mod population_bound;
#[cfg(feature = "test-support")]
mod record_valued_model;
#[cfg(feature = "test-support")]
mod refinement_populations;
#[cfg(feature = "test-support")]
mod relationship_extents;
#[cfg(feature = "test-support")]
mod relationship_navigation;
#[cfg(feature = "test-support")]
mod relationship_reachability;
#[cfg(feature = "test-support")]
mod relationship_snapshots;
#[cfg(feature = "test-support")]
mod source_objects;
#[cfg(feature = "test-support")]
mod tc235_business_meanings;
#[cfg(feature = "test-support")]
mod type_environment_model;

/// The canonical decimal spelling of an integer.
pub(crate) fn int_text(value: &filament_exact::Integer) -> String {
    kernel::built(value.to_decimal_text(&kernel::bounds(), &kernel::storage()))
        .as_str()
        .to_owned()
}

/// A rational spelled `numerator/denominator`.
pub(crate) fn rat_text(value: &filament_exact::Rational) -> String {
    format!(
        "{}/{}",
        int_text(value.numerator()),
        int_text(value.denominator())
    )
}

/// A checked copy of a rational under the roomy limits.
pub(crate) fn rat_copy(value: &filament_exact::Rational) -> filament_exact::Rational {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}

/// A checked copy of a value type under the roomy limits.
pub(crate) fn type_copy(value: &filament_exact::ValueType) -> filament_exact::ValueType {
    kernel::built(value.checked_copy(&kernel::bounds(), &kernel::storage()))
}
