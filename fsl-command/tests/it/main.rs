// SPDX-License-Identifier: AGPL-3.0-or-later
//! External consumers of the non-core request-file owner.

pub use fsl_command::render_sources;

/// Read a wire graph through its bounded native-join account for integration
/// fixtures that inspect checked package identities.
pub(crate) fn read_wire_graph(bytes: &[u8]) -> fsl_replay::WireGraph {
    let native = filament_contract_model::NativeJoinBudget::new(u64::MAX, u64::MAX)
        .with_read_storage_limit(u64::MAX);
    fsl_replay::WireGraph::read_package_bytes_accounted(
        bytes,
        &native,
        filament_semantic_value::identity_limits::IdentityLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the package wire graph is admitted under the fixture bounds")
}

mod certification_default_sites;
mod check_imports;
mod check_source_identity;
mod cli_contract;
mod compile_limits;
#[path = "../../../examples/config-version/spine_corpus.rs"]
pub mod config_version_spine;
mod dependency_handoff;
mod diagnostic_message_text;
mod dispatch_field_compare;
mod effect_decision;
mod emit_checked_v2;
#[cfg(feature = "test-support")]
mod emit_memory;
mod evidence_attachment;
mod evidence_settings;
#[path = "../../../tests/it/examples.rs"]
mod examples;
mod export_selection;
mod extension_input_locus;
mod extraction_request_refusals;
mod finite_record_synthesis;
mod fr311_s3_forms;
mod generate_public;
mod inspect_handoff_locus;
mod integer_division_request;
mod limit_outcomes;
mod missing_selection_schema;
mod model_systems_admission;
mod model_unit_request;
mod model_unit_subsets;
mod monitor_second_snapshot;
mod native_join_checker_limits;
mod native_source_projection;
mod native_workflow_family_cases;
mod negotiation;
mod operation_range_preconditions;
mod override_members;
#[path = "../../../tests/support/package_inputs_helpers.rs"]
mod package_inputs_helpers;
mod package_run;
mod package_workflows;
mod prepared_command;
mod probabilistic_package_locus;
mod protocol_recommendation;
mod protocol_refusal_names;
mod protocol_refusal_text;
mod qsl_2093_refinement_forms;
mod qsl_3206_class_c;
mod qualified_core_environment;
mod quantity_scaling;
mod reaches_optional_reference;
mod related_step;
mod replay_depth;
mod request_diagnostics;
mod request_overrides;
mod review_process_extraction;
mod revision_validation;
mod run_error_operation;
mod run_override_routes;
mod run_requirement_items;
mod run_text_record_name;
mod run_text_witness;
mod runtime_monitor_generation;
mod selection_text;
mod short_circuit_integer_division;
mod spill_ceiling;
#[path = "../support/mod.rs"]
pub(crate) mod support;

/// Read package documents under a fresh bounded fixture context.
pub(crate) fn fixture_package_input<'a>(
    documents: impl IntoIterator<Item = &'a [u8]>,
) -> Result<
    fsl_model_intake::ModelPackageInput,
    fsl_semantics::model::intake::ReadFailure<fsl_semantics::model::intake::ModelRefusal>,
> {
    let context = fsl_replay_base::test_support::FixtureContext::new();
    fsl_model_intake::package_input(documents, context.bounds(), context.storage())
}
mod temporal_clause_run;
mod temporal_owner_cohort;
mod wire_schema;
