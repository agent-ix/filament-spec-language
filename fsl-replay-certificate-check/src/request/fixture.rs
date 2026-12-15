// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared request wire inputs for checker and facade tests.
#![cfg(test)]
use fsl_replay_base::identity::{ProfileSelection, SourceRefWire};
use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_base::target::RequestTargetWire;
use fsl_replay_base::result::ReplaySource;
use filament_exact::{Identifier, ScalarLimits};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::QualifiedName;
use std::collections::BTreeMap;

/// Test oracle for the settings the replay wire omits, independent of the
/// production eligibility predicate.
#[cfg(test)]
pub(crate) const REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES: &[&str] = &[
    "extraction.source_bytes",
    "extraction.lines",
    "replay.input_bytes",
    "format.output_bytes",
    "render.output_bytes",
    "export.output_bytes",
    "export.nodes",
    "export.work_units",
    "export_evidence.max_wall_time",
    "export_evidence.max_memory",
    "export_evidence.max_output",
    "export_evidence.max_artifact",
    "explore.states",
    "explore.transitions",
    "inspect.max_view_entries",
    "prepare.compile_work_units",
    "prepare.code_bytes",
    "progress.covered_positions",
    "simulation.max_steps",
    "expansion.max_candidates",
    "exact_prob.max_witness_paths",
    "exact_prob.max_clocks",
    "exact_prob.max_clock_scale",
    "exact_prob.max_clock_cap",
    "model_check.witness_samples",
    "model_check.max_walk_steps",
    "model_check.max_witness_set",
    "model_check.max_relation_tuples",
    "model_check.max_live_instances",
    "model_check.max_store_buffer",
    "model_check.max_messages",
    "model_check.spill_memory_ceiling_bytes",
    "temporal_evidence.formula_nodes",
    "temporal_evidence.instances",
    "temporal_evidence.positions",
    "temporal_evidence.valuations",
    "temporal_evidence.captures",
    "temporal_evidence.support",
    "temporal_evidence.history_span",
    "temporal_evidence.evaluation_steps",
    "temporal_evidence.lineage",
    "temporal_evidence.visited",
    "temporal_evidence.request_bytes",
    "temporal_evidence.result_bytes",
    "temporal_evidence.member_bytes",
    "monitor.max_window_values",
    "monitor.retained_positions",
    "monitor.retained_identities",
    "monitor.max_activations",
    "monitor.preparation_work_units",
    "monitor.preparation_storage",
    "generate.output_bytes",
    "generate.work_units",
    "exact_prob.max_states",
    "exact_prob.max_transitions",
    "exact_prob.max_automaton_states",
    "exact_prob.max_iterations",
    "exact_prob.precision_bits",
    "exact_prob.max_precision_bits",
    "exact_prob.max_rational_bits",
    "exact_prob.max_policy_iterations",
    "statistical.max_samples",
    "statistical.max_draws",
    "statistical.max_cycle_steps",
    "statistical.max_sample_steps",
    "zone_check.max_symbolic_states",
    "zone_check.max_symbolic_transitions",
    "zone_check.max_automaton_states",
    "zone_check.max_zone_bytes",
    "zone_check.max_check_work",
    "task_product.max_work",
    "analysis.retained_bytes",
    "certificate_check.max_certificate_edges",
    "certificate_check.max_certificate_bytes",
    "certificate_check.max_working_bytes",
    "certificate_check.max_rank",
    "schedule.max_demand_points",
    "hybrid.max_solver_steps",
    "hybrid.max_solver_time",
    "smt_encoding.max_constants",
    "smt_encoding.max_applications",
    "smt_encoding.max_monitor_atoms",
    "smt_encoding.max_monitor_states",
    "smt_encoding.max_candidates",
    "smt_encoding.max_script_bytes",
    "smt.max_solver_steps",
    "smt.max_solver_time",
    "plan_search.max_states",
    "plan_search.max_work",
    "plan_search.max_certificate_entries",
    "plan_search.max_check_work",
    "plan_search.max_state_key_bytes",
];
/// Deliberately mutate an unadmitted input document for decoder/admission controls.
#[cfg(test)]
pub(crate) fn mutate_raw_package(
    package: &ReplayPackage,
    mutate: impl FnOnce(&mut serde_json::Value),
) -> ReplayPackage {
    let mut value: serde_json::Value = serde_json::from_slice(package.bytes()).unwrap();
    mutate(&mut value);
    let bytes = serde_json::to_vec(&value).unwrap();
    let document = filament_canonical::read(&bytes, u64::MAX).unwrap();
    let bytes =
        filament_canonical::to_vec(&document.root(), filament_canonical::Limits::new(u64::MAX))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}

/// Partial JSON descriptor for decoder and claim-receipt tests only; never native authority.
#[cfg(test)]
pub(crate) fn raw_package_descriptor(name: &str, sources: &[SourceRefWire]) -> ReplayPackage {
    let sources = sources.iter().map(|(authority, identity)| serde_json::json!({"authority": authority, "identity": identity})).collect::<Vec<_>>();
    let bytes =
        serde_json::to_vec(&serde_json::json!({"name": name, "lock": {"sources": sources}}))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}

fn scalar_limits(seed: u64) -> ScalarLimits {
    ScalarLimits {
        integer_bits: seed,
        decimal_digits: seed,
        scale_expansion: seed,
        text_input_bytes: seed,
        text_scalars: seed,
        normalized_scalars: seed,
        unit_edges: seed,
        value_occurrences: seed,
        work_units: seed,
        result_units: seed,
        projection_bytes: seed,
    }
}

fn stage_limits(seed: u64) -> BTreeMap<String, u64> {
    BTreeMap::from([
        ("s1.tokens".to_owned(), seed),
        ("s3.nodes".to_owned(), seed),
    ])
}

pub(crate) fn source_bytes(fill: u8, len: usize) -> Vec<u8> {
    vec![fill; len]
}


pub(crate) fn wire(stage_seed: u64) -> ReplayRequestWire {
    let source_bytes = source_bytes(0xAB, 64);
    let invocation = fsl_replay_base::test_support::test_invocation_ref();
    let observation = ObservationIdentity {
        authority: "test".to_owned(),
        identity: "request-test-observation".to_owned(),
    };
    let documents = fsl_replay_base::test_support::function_source_documents(&invocation, &observation);
    ReplayRequestWire {
        certificate: None,
        package: raw_package_descriptor("fixture", &[("registry".to_owned(), "pkg-a".to_owned())]),
        profile_selections: vec![ProfileSelection::new(
            "filament.profile.v1".to_owned(),
            "finite-state".to_owned(),
        )],
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(
            QualifiedName::new(vec![
                Identifier::new("module").unwrap(),
                Identifier::new("f").unwrap(),
            ])
            .unwrap(),
            fsl_replay_base::target::test_key(),
        ),
        source: ReplaySource::Input(vec![fsl_replay_base::witness::CanonicalAssignment {
            parameter: filament_exact::NodeKey::new(
                "fixture",
                vec![filament_exact::PathSegment::Text("node".into())],
                9,
            )
            .expect("a fixture key"),
            value: fsl_replay_base::witness::WitnessValue::Integer(42),
        }]),
        invocation: Some(invocation.clone()),
        observation: Some(observation),
        source_invocation: Some(invocation),
        obligation_identity: fsl_package_base::ObligationIdentity::new(fsl_replay_base::test_support::fixture_node(1), None, 0),
        backend: "kani-backend-1".to_owned(),
        state_environment: StateEnvironment::new(vec![("x".to_owned(), "1".to_owned())]),
        accounting_limits: scalar_limits(128),
        stage_limits: stage_limits(stage_seed),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![("registry".to_owned(), "pkg-a".to_owned(), source_bytes)],
        documents,
    }
}
