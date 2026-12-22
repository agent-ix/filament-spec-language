// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checked function-request fixture shared by replay and terminal controls.

use std::collections::BTreeMap;

use fsl_replay::{
    call_site, CallSiteUnit, CanonicalAssignment, DependencyInput, QualifiedName, ReplayLimits,
    ReplayPackage, ReplayRequestWire, ReplaySource, RequestClocks, RequestTargetWire,
    SourceIdentity, StateEnvironment, WitnessValue,
};
use fsl_replay_base::test_support::{fixture_identifier, FixtureContext};
use fsl_replay_spine::spine::call_site::CallSiteInputs;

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
    let name =
        QualifiedName::new(vec![fixture_identifier(function)]).expect("qualified function name");
    let fixture = FixtureContext::new();
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", source_text.as_bytes()),
        CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &RequestClocks::default(),
        },
        &name,
        &fixture.exec(),
    )
    .expect("the fixture compiles");
    ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes)
            .expect("the checked package reads"),
        dependencies: vec![],
        replay_target: RequestTargetWire::function(name, site.site.declaration.clone()),
        source: std::sync::Arc::new(ReplaySource::Input(vec![CanonicalAssignment {
            parameter: site.site.parameters[0].1.clone(),
            value,
        }])),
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
        value_limits: fsl_replay_base::limits::default_value_limits(),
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
) -> Result<fsl_replay::TerminalRecord, fsl_replay::ReplayRefusal> {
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
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let mut ctx =
        fsl_replay_spine::route::route_ctx(route.bounds(), filament_eval::StorageLimits::default());
    fsl_replay::settle::plugin_counterexample_record(
        index,
        backend,
        fsl_replay::ReplayJob::new_with_owner(
            fsl_replay::decode_replay_request(wire, limits),
            &packages,
            limits,
            &mut ctx,
            &mut output_owner,
            route.storage(),
        ),
    )
}
