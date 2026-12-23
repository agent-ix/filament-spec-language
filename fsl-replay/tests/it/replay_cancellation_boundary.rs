// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay-owned cancellation behavior for TC-757.

use std::collections::BTreeMap;
use std::sync::Arc;

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use fsl_replay::{
    decode_with_owner, replay, CallSiteUnit, CanonicalAssignment, DependencyInput, QualifiedName,
    ReplayLimits, ReplayPackage, ReplayRefusal, ReplayRequestWire, ReplaySource, RequestClocks,
    RequestTargetWire, SourceIdentity, StateEnvironment, WitnessValue,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::spine::call_site::CallSiteInputs;
use ix_trace_rs::trace;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n";

/// TC-757: a handle cancelled before the call denies replay before evaluation.
#[trace("TC-757", "FR-100-AC-18", "FR-071-AC-7", "FR-255-AC-8")]
#[test]
fn replay_denies_a_pre_cancelled_request_before_evaluation() {
    let source = SourceIdentity::new("agent-ix", "test:replay-cancellation");
    let name = QualifiedName::unqualified("p", fixture_bounds(), fixture_storage())
        .expect("qualified function name");
    let exec = fsl_replay_spine::route::route_exec(fixture_bounds());
    let site = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", SOURCE.as_bytes()),
        CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &RequestClocks::default(),
        },
        &name,
        &exec,
    )
    .expect("the replay fixture compiles");
    let wire = ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes)
            .expect("the call-site package reads"),
        dependencies: vec![],
        replay_target: RequestTargetWire::function(name, site.site.declaration.clone()),
        source: Arc::new(ReplaySource::Input(vec![CanonicalAssignment {
            parameter: site.site.parameters[0].1.clone(),
            value: WitnessValue::Integer(5),
        }])),
        invocation: Some(filament_semantic_value::value_path::InvocationDocumentRef {
            authority: "test".to_owned(),
            identity: "ix://test/invocation".to_owned(),
            revision_namespace: "test-revisions".to_owned(),
            revision: "test-revision-1".to_owned(),
        }),
        observation: Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "ix://test/observation/tc-757-replay-cancellation".to_owned(),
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
        value_limits: fsl_replay_spine::route::test_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:replay-cancellation".to_owned(),
            SOURCE.as_bytes().to_vec(),
        )],
        documents: vec![],
    };

    for cause in [CancelCause::Requested, CancelCause::Deadline] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let fixture = fsl_replay_base::test_support::FixtureContext::new()
            .with_limits(wire.effective_value_limits())
            .with_cancel(cancel);
        let mut ctx = fsl_replay_spine::route::route_ctx(
            fixture.bounds(),
            filament_eval::StorageLimits::default(),
        );
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            },
        );
        let refusal = replay(fsl_replay::ReplayJob::new(
            decode_with_owner(
                wire.fixture_copy(),
                ReplayLimits::default(),
                fixture.bounds(),
                fixture.storage(),
            ),
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            ReplayLimits::default(),
            &mut ctx,
            &mut output_owner,
            fixture.storage(),
        ));
        assert!(
            matches!(&refusal, Err(ReplayRefusal::Stopped(stop)) if stop.cause == StopCause::from(cause)),
            "{refusal:?}"
        );
        assert_eq!(output_owner.projected_nodes(), 0);
    }

    let mut malformed = wire;
    malformed.backend.clear();
    let admission = fsl_replay::decode_replay_request(malformed, ReplayLimits::default());
    assert!(matches!(
        admission,
        Err(fsl_replay::ReplayRequestRefusal::EmptyBackendIdentity)
    ));
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel);
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
        },
    );
    let refusal = replay(fsl_replay::ReplayJob::new(
        admission,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        ReplayLimits::default(),
        &mut ctx,
        &mut output_owner,
        fixture.storage(),
    ));
    assert!(
        matches!(&refusal, Err(ReplayRefusal::Stopped(stop)) if stop.cause == StopCause::Cancelled),
        "{refusal:?}"
    );
    assert_eq!(output_owner.projected_nodes(), 0);
}
