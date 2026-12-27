// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integration tests that reach `fsl-replay` through its public facade only.

pub(crate) fn replay_with_model_input(
    wire: fsl_replay::ReplayRequestWire,
    limits: fsl_replay::ReplayLimits,
) -> Result<fsl_replay::ReplayResult, fsl_replay::ReplayRefusal> {
    let fixture = fsl_replay_base::test_support::FixtureContext::new();
    let packages = fsl_model_intake::package_input_from_documents(
        wire.documents.iter().map(Vec::as_slice),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("fixture model packages admit");
    let route = fixture.with_limits(wire.effective_value_limits());
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: 1 << 30,
        },
    );
    let mut ctx =
        fsl_replay_spine::route::route_ctx(route.bounds(), filament_eval::StorageLimits::default());
    fsl_replay::replay(fsl_replay::ReplayJob::new(
        fsl_replay::decode_replay_request(wire, limits),
        &packages,
        limits,
        &mut ctx,
        &mut output_owner,
        route.storage(),
    ))
}

/// A copy of `wire`. `ReplayRequestWire` is no longer `Clone`: its declared
/// domains hold exact numbers, which are copied under bounds and storage.
pub(crate) fn clone_wire(wire: &fsl_replay::ReplayRequestWire) -> fsl_replay::ReplayRequestWire {
    let bounds = fsl_replay_base::test_support::fixture_bounds();
    let storage = fsl_replay_base::test_support::fixture_storage();
    fsl_replay::ReplayRequestWire {
        package: wire.package.clone(),
        profile_selections: wire.profile_selections.clone(),
        dependencies: wire.dependencies.clone(),
        replay_target: wire.replay_target.clone(),
        source: std::sync::Arc::clone(&wire.source),
        invocation: wire.invocation.clone(),
        observation: wire.observation.clone(),
        source_invocation: wire.source_invocation.clone(),
        certificate: wire.certificate.clone(),
        obligation_identity: wire.obligation_identity.clone(),
        backend: wire.backend.clone(),
        state_environment: wire.state_environment.clone(),
        value_limits: wire.value_limits,
        stage_limits: wire.stage_limits.clone(),
        supplied_limits: wire.supplied_limits,
        object_environment: wire.object_environment.clone(),
        declared_domains: wire
            .declared_domains
            .iter()
            .map(|domain| {
                domain
                    .checked_copy(bounds, storage)
                    .expect("a declared domain copies under the fixture bounds")
            })
            .collect(),
        byte_provision: wire.byte_provision.clone(),
        documents: wire.documents.clone(),
    }
}

#[path = "../../../fsl-analyze/tests/support/world.rs"]
mod shared_world;

#[path = "../../../tests/support/input_replay_fixture.rs"]
mod input_replay_fixture;
pub(crate) use input_replay_fixture::settle_plugin_request;

#[path = "../../../tests/support/published_fspec.rs"]
pub(crate) mod published_fspec;

mod admitted_composite_facade;
mod admitted_composite_root_only;
mod admitted_context_facade;
mod admitted_record_chain;
mod admitted_root_only;
mod admitted_unit_facade;
mod admitted_unit_root_only;
mod admitted_wire_lookup;
mod aggregate_dispatch;
mod altered_clause;
mod application_live_occurrences;
mod call_replay_context;
mod call_replay_context_root_only;
mod call_requirements_facade;
mod call_requirements_root_only;
mod category_facade;
mod checked_body_failure;
mod checked_nominal_declaration;
mod clause_evaluation_facade;
mod clause_evaluation_root_only;
mod compile_ieee_profile;
mod compile_package_facade;
mod compile_protocol_profile;
mod compile_text_literals;
mod conditioned_product_key;
mod contract_state_read;
mod declaration_only_unit;
mod declared_domain_facade;
mod diagnostic_stream;
mod dispatch_link_compile;
mod emit_admit_agreement;
mod format_outcome_facade;
mod hyper_finite_replay;
mod hyper_identity;
mod hyper_per_trace_clock;
mod hyper_query;
mod hyper_smt_settle;
mod imported_function_replay;
mod imported_function_site;
mod indexed_read_stage;
mod intake_refusal_outcome;
mod integer_division_check;
mod item_evidence_read;
mod large_check_node_limit;
mod native_allocation;
mod native_fence_failure;
mod native_result_v2_contract;
mod native_run_result_reader;
mod outcome_facade;
mod parse_outcome_facade;
mod probability_certificate;
mod protocol_round_trip;
mod quantity_namespace_source;
mod quantity_type_source;
mod query_proof;
#[path = "../../../tests/support/refinement_aux.rs"]
mod refinement_aux;
#[path = "../../../tests/support/refinement_cas.rs"]
mod refinement_fixture;
mod refinement_hidden;
mod refinement_history;
mod refinement_mapping;
#[path = "../../../tests/support/refinement_smt_proofs.rs"]
mod refinement_proofs;
mod refinement_query_facade;
mod refinement_ring;
mod refinement_smt;
#[path = "../../../tests/support/cvc5_proof.rs"]
mod cvc5_proof;
mod refinement_step;
mod refinement_unmapped;
mod replay_accounting_limit;
mod replay_cancellation_boundary;
mod replay_result_rows;
mod request_clocks_for_replay;
#[path = "../../../tests/support/ring_world.rs"]
mod ring_world;
mod root_name_collision;
mod run_axes;
mod script_search;
mod size_route_matrix;
mod smt_setting_operation;
mod source_diagnostic_outcome;
mod stack_safe_smt_proof;
mod stage_limit_named_root_only;
mod static_subject;
mod terminal_record_facade;
mod tool_failure;
mod undeclared_variant_case_message;
mod value_family_end_to_end;
mod vault_world;
mod wire_probability_certificate;
mod witness_entry_name;
