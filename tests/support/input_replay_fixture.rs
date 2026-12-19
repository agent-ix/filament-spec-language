// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked function-request fixture shared by replay and terminal controls.

use std::collections::BTreeMap;

use filament_exact::ScalarLimits;
use fsl_replay::{
    call_site, CallSiteUnit, CanonicalAssignment, DependencyInput, Identifier, QualifiedName,
    ReplayLimits, ReplayPackage, ReplayRequestWire, ReplaySource, RequestClocks,
    RequestTargetWire, SourceIdentity, StateEnvironment, WitnessValue,
};

const UNLIMITED: ScalarLimits = ScalarLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
    work_units: u64::MAX,
    result_units: u64::MAX,
    projection_bytes: u64::MAX,
};

const OBSERVATION_IDENTITY: &str = "ix://test/observation/tc-921-replay-accounting-limit";

fn source_documents() -> Vec<Vec<u8>> {
    let invocation = fsl_replay::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: OBSERVATION_IDENTITY.to_owned(),
    };
    fsl_replay_base::test_support::function_source_documents(&invocation, &observation)
}

pub(crate) fn request_with_value(
    source_text: &str,
    function: &str,
    value: WitnessValue,
) -> ReplayRequestWire {
    let source = SourceIdentity::new("agent-ix", "test:tc-921");
    let name = QualifiedName::new(vec![Identifier::new(function).expect("function identifier")])
        .expect("qualified function name");
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", source_text.as_bytes()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        &RequestClocks::default(),
        &name,
    )
    .expect("the fixture compiles");
    ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes)
            .expect("the checked package reads"),
        dependencies: vec![],
        replay_target: RequestTargetWire::function(name, site.site.declaration.clone()),
        source: ReplaySource::Input(vec![CanonicalAssignment {
            parameter: site.site.parameters[0].1.clone(),
            value,
        }]),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: OBSERVATION_IDENTITY.to_owned(),
        }),
        source_invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        obligation_identity: site.site.obligation_identity().clone(),
        backend: "kani-backend-1".to_owned(),
        state_environment: StateEnvironment::new(vec![]),
        accounting_limits: UNLIMITED,
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:tc-921".to_owned(),
            source_text.as_bytes().to_vec(),
        )],
        documents: source_documents(),
    }
}

pub(crate) fn settle_plugin_request(
    wire: fsl_replay::ReplayRequestWire,
    index: fsl_replay::RequestIndex,
    backend: fsl_replay::BackendId,
    limits: fsl_replay::ReplayLimits,
) -> fsl_replay::TerminalRecord {
    let packages =
        fsl_model_intake::package_input_from_documents(wire.documents.iter().map(Vec::as_slice))
            .expect("fixture model packages admit");
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            output_bytes: u64::MAX,
        },
    );
    fsl_replay::settle::plugin_counterexample_record(
        index,
        backend,
        fsl_replay::ReplayJob::new(
            fsl_replay::decode_replay_request(wire, limits),
            &packages,
            limits,
            &mut output_owner,
        ),
    )
}
