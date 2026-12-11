// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-semantics`' integration tests of types, values, names and profiles.
//! `temporal.rs` and `model.rs` beside this file hold the other areas. All
//! use only ADR-011 §6.1 layer 3.
//!
//! The modules gated on `feature = "test-support"` call this crate's
//! test-only fixture constructors (`DeclarationKey::fixture`,
//! `DomainPackageRef::fixture` and friends), which exist only under that
//! feature; `cargo test --all-features` turns it on. Gating the `mod` line
//! keeps a default-feature build from compiling them at all.

#[path = "../../../tests/support/cargo_artifacts.rs"]
mod cargo_artifacts;
#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
#[path = "../support/reward_evaluator.rs"]
mod reward_evaluator;

// Integration units declare this source package name explicitly. Imported model
// identities in individual fixtures remain independent of the source package.
const TEST_PACKAGE_NAME: &str = "fsl-semantics-integration-tests";

#[path = "../../../tests/support/admitted_charge.rs"]
mod admitted_charge;
pub(crate) use admitted_charge::admitted_charge_points;
#[path = "../support/package_input.rs"]
mod package_input;
pub(crate) use package_input::package_input;

#[path = "../support/model_operations_fixtures.rs"]
#[allow(dead_code, reason = "this binary uses part of the shared support")]
mod model_operations;
#[cfg(feature = "test-support")]
#[path = "../support/timed_fixtures.rs"]
mod timed_declarations;

mod aggregate_threshold;
mod annotated_let;
mod bare_native_members;
mod check_mode;
mod checked_term_privacy;
mod child_composite;
mod collection_index;
mod complete_value_lock;
mod decimal_value_types;
mod diagnostic_messages;
#[cfg(feature = "test-support")]
mod dimension_equivalence;
mod division_law_selection;
#[cfg(feature = "test-support")]
mod enum_type_admission;
mod fr400_checked_graph;
mod fr400_graph_charges;
mod ieee_profiles;
mod import_view_names;
mod imported_call;
mod integer_division;
mod interval_soundness;
mod library_resolution;
mod moved_item_paths;
mod narrowing_conversions;
mod native_literals;
mod native_scalar_equality;
mod null_value;
mod one_checked_type;
mod option_values;
mod optionals;
mod profile_defaults;
mod quantities;
mod rational_value_types;
mod readme_first_rule_checks;
mod reserved_declaration_names;
mod some_constructor;
mod text_to_number;
mod type_decisions;
mod typed_size;
mod union_payload_widening;
mod unit_typed_members;
mod variant_fields;
mod variant_type;
