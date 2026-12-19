// SPDX-License-Identifier: AGPL-3.0-or-later
//! Replay-owned cancellation behavior for TC-757.

use std::collections::BTreeMap;

use filament_exact::{Cancel, CancelCause};
use fsl_replay::{
    replay, CallSiteUnit, CanonicalAssignment, DependencyInput, Identifier, QualifiedName,
    ReplayLimits, ReplayPackage, ReplayRefusal, ReplayRequestWire, ReplaySource,
    RequestClocks, RequestTargetWire, SourceIdentity, StateEnvironment, WitnessValue,
};
use ix_trace_rs::trace;

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function p using v(x: Int[0, 9]): Boolean pure { x > 3 }\n";

/// TC-757: a handle cancelled before the call denies replay before evaluation.
#[trace("TC-757", "FR-100-AC-18")]
#[test]
fn replay_denies_a_pre_cancelled_request_before_evaluation() {
    let source = SourceIdentity::new("agent-ix", "test:replay-cancellation");
    let name = QualifiedName::new(vec![Identifier::new("p").expect("function name")])
        .expect("qualified function name");
    let site = fsl_replay::call_site(
        &fsl_cst::ParserContext::new(),
        source.clone(),
        CallSiteUnit::new("fixture".to_owned(), "unit.native", SOURCE.as_bytes()),
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        &DependencyInput::default(),
        &RequestClocks::default(),
        &name,
    )
    .expect("the replay fixture compiles");
    let wire = ReplayRequestWire {
        certificate: None,
        profile_selections: vec![],
        package: ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes)
            .expect("the call-site package reads"),
        dependencies: vec![],
        replay_target: RequestTargetWire::function(name, site.site.declaration.clone()),
        source: ReplaySource::Input(vec![CanonicalAssignment {
            parameter: site.site.parameters[0].1.clone(),
            value: WitnessValue::Integer(5),
        }]),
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
        accounting_limits: filament_exact::ScalarLimits {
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
        },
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
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: u64::MAX,
            },
        );
        let refusal = replay(
            fsl_replay::ReplayJob::new(
                fsl_replay::decode_replay_request(wire.clone(), ReplayLimits::default()),
                &fsl_semantics::model::intake::ModelPackageInput::new(),
                ReplayLimits::default(),
                &mut output_owner,
            )
            .with_cancel(&cancel),
        );
        assert!(matches!(refusal, Err(ReplayRefusal::Cancelled(found)) if found == cause));
        assert_eq!(output_owner.work_units(), 0);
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
    let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
        fsl_foundation::budget::OutputAdmissionLimits {
            work_units: u64::MAX,
            output_bytes: u64::MAX,
        },
    );
    let refusal = replay(
        fsl_replay::ReplayJob::new(
            admission,
            &fsl_semantics::model::intake::ModelPackageInput::new(),
            ReplayLimits::default(),
            &mut output_owner,
        )
        .with_cancel(&cancel),
    );
    assert!(matches!(
        refusal,
        Err(ReplayRefusal::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(output_owner.work_units(), 0);
}
