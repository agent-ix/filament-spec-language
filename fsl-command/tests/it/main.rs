// SPDX-License-Identifier: AGPL-3.0-or-later
//! External consumers of the non-core request-file owner.

/// Test the driver-owned rendering adapter over FSL's retained sources.
pub fn render_sources(sources: &fsl_command::Sources) -> fsl_inspect::RenderSources {
    let render_sources =
        fsl_inspect::RenderSources::from_sources(sources.as_slice().iter().cloned());
    match sources.source_map_shared() {
        Some(source_map) => render_sources.with_source_map(source_map),
        None => render_sources,
    }
}

mod check_imports;
mod check_source_identity;
mod cli_contract;
mod compile_limits;
#[path = "../../../examples/config-version/spine_corpus.rs"]
pub mod config_version_spine;
mod dependency_handoff;
mod effect_decision;
#[cfg(feature = "test-support")]
mod emit_memory;
mod export_selection;
mod extension_input_locus;
mod extraction_request_refusals;
mod fr311_s3_forms;
mod generate_public;
mod inspect_handoff_locus;
mod integer_division_request;
mod missing_selection_schema;
mod model_systems_admission;
mod model_unit_request;
mod monitor_second_snapshot;
mod native_source_projection;
mod native_workflow_family_cases;
mod negotiation;
mod override_members;
mod package_run;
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
mod replay_depth;
mod request_diagnostics;
mod request_overrides;
mod review_process_extraction;
mod revision_validation;
mod run_override_routes;
mod run_requirement_items;
mod run_text_witness;
mod selection_text;
mod short_circuit_integer_division;
mod temporal_clause_run;
mod temporal_owner_cohort;
mod wire_schema;
