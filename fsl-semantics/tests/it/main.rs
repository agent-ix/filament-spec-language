// SPDX-License-Identifier: AGPL-3.0-or-later
//! `fsl-semantics`' integration tests: the ones that exercise only ADR-011
//! §6.1 layer 3, moved from the root crate's `tests/it/`. One
//! binary, one link step, the same shape as the root crate's `it` target.
//!
//! The modules gated on `feature = "test-support"` call this crate's
//! test-only fixture constructors (`DeclarationKey::fixture`,
//! `DomainPackageRef::fixture` and friends), which exist only under that
//! feature; `cargo test --all-features` turns it on. Gating the `mod` line
//! keeps a default-feature build from compiling them at all.

#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;
#[path = "../support/reward_evaluator.rs"]
mod reward_evaluator;
#[cfg(feature = "test-support")]
#[path = "../../../tests/support/ring_queue.rs"]
pub(crate) mod ring_queue;

// Integration units declare this source package name explicitly. Imported model
// identities in individual fixtures remain independent of the source package.
const TEST_PACKAGE_NAME: &str = "fsl-semantics-integration-tests";

mod aggregate_threshold;
mod annotated_let;
mod bare_native_members;
#[cfg(feature = "test-support")]
mod business_meanings;
mod check_mode;
mod checked_term_privacy;
#[cfg(feature = "test-support")]
mod checker_rulings;
mod child_composite;
#[cfg(feature = "test-support")]
mod clock_places;
mod collection_index;
mod complete_value_lock;
mod decimal_value_types;
mod diagnostic_messages;
#[cfg(feature = "test-support")]
mod dimension_equivalence;
mod dispatch_linking;
mod division_law_selection;
#[cfg(feature = "test-support")]
mod enum_type_admission;
#[cfg(feature = "test-support")]
mod hyper_clauses;
mod ieee_profiles;
mod import_view_names;
mod imported_call;
#[cfg(feature = "test-support")]
mod induction_declarations;
mod integer_division;
mod interval_soundness;
mod library_resolution;
mod model_admission_limits;
#[cfg(feature = "test-support")]
mod model_conformance;
#[cfg(feature = "test-support")]
mod model_conformance_boundary;
#[cfg(feature = "test-support")]
#[cfg(feature = "test-support")]
mod model_identity_contracts;
#[cfg(feature = "test-support")]
mod model_identity_cost;
#[cfg(feature = "test-support")]
mod model_identity_full_size;
#[cfg(feature = "test-support")]
mod model_identity_links;
#[cfg(feature = "test-support")]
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
mod moved_item_paths;
mod named_population;
mod narrowing_conversions;
mod native_literals;
mod native_scalar_equality;
mod native_snapshot_values;
mod null_value;
mod observation_composites;
mod operation_bodies;
mod operation_clauses;
mod operation_uniqueness;
mod option_values;
mod optionals;
#[cfg(feature = "test-support")]
mod population_bound;
mod probabilistic_declarations;
mod profile_defaults;
mod quantities;
mod rational_value_types;
mod readme_first_rule_checks;
#[cfg(feature = "test-support")]
mod record_valued_model;
#[cfg(feature = "test-support")]
mod refinement_class_catalog;
#[cfg(feature = "test-support")]
mod refinement_declarations;
#[cfg(feature = "test-support")]
mod refinement_populations;
#[cfg(feature = "test-support")]
mod refinement_protocol;
#[cfg(feature = "test-support")]
mod refinement_step_simulation;
#[cfg(feature = "test-support")]
mod refinement_wire_path;
#[cfg(feature = "test-support")]
mod relationship_extents;
#[cfg(feature = "test-support")]
mod relationship_navigation;
#[cfg(feature = "test-support")]
mod relationship_reachability;
#[cfg(feature = "test-support")]
mod relationship_snapshots;
mod reserved_declaration_names;
mod some_constructor;
#[cfg(feature = "test-support")]
mod source_objects;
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
mod tc235_business_meanings;
#[cfg(feature = "test-support")]
#[path = "../support/tc235_k2.rs"]
mod tc235_k2;
#[cfg(feature = "test-support")]
mod temporal_clock_names;
#[cfg(feature = "test-support")]
mod temporal_fairness;
mod terminal_declarations;
mod text_to_number;
#[cfg(feature = "test-support")]
mod timed_declarations;
#[cfg(feature = "test-support")]
mod timed_intervals;
#[cfg(feature = "test-support")]
mod timed_model;
mod type_decisions;
#[cfg(feature = "test-support")]
mod type_environment_model;
mod typed_size;
mod union_payload_widening;
mod unit_typed_members;
mod variant_fields;
mod variant_type;

#[path = "../../../tests/support/admitted_charge.rs"]
mod admitted_charge;
pub(crate) use admitted_charge::admitted_charge_points;

/// Builds a neutral FSL input for pure semantics tests from hand-authored
/// JSON fixtures. This deliberately performs no FCD parsing or validation.
pub(crate) fn package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<fsl_semantics::model::intake::ModelPackageInput, String> {
    use fsl_semantics::model::intake::{ModelPackageDocument, ModelPackageInput};

    let mut input = ModelPackageInput::new();
    for bytes in documents {
        let mut deserializer = serde_json::Deserializer::from_slice(bytes);
        deserializer.disable_recursion_limit();
        let value: serde_json::Value = serde::Deserialize::deserialize(&mut deserializer)
            .map_err(|error| error.to_string())?;
        let identity = value
            .get("package")
            .and_then(|package| package.get("identity"))
            .and_then(serde_json::Value::as_str)
            .ok_or_else(|| "fixture has no package.identity".to_owned())?
            .to_owned();
        input
            .insert(
                identity,
                ModelPackageDocument::from_value(value),
                bytes.len() as u64,
            )
            .map_err(|duplicate| duplicate.to_string())?;
    }
    Ok(input)
}
