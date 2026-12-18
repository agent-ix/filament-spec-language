// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(test)]
//! Original private replay wire input shared by frame and temporal tests.
use fsl_replay_base::request::StateEnvironment;
use fsl_replay_base::result::ReplaySource;
use fsl_replay_base::target::ReplayTarget;
use fsl_replay_base::witness::Witness;
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_spine::spine::default_accounting;
use fsl_semantics::model::observation::DocumentRef;
/// The labels `source()` gives the unit, as the request's source reference
/// spells them; the recompile displays the unit under its identity.
pub(crate) const AUTHORITY: &str = "agent-ix";
pub(crate) const IDENTITY: &str = "clause-run-fixture";
pub(crate) fn witness_source() -> ReplaySource {
    ReplaySource::Witness(Witness::parse("<<<assertion|frame_harness|frame|>>>").unwrap())
}
/// A request retaining the genuine package emitted by a caller's explicit compile.
pub(crate) fn request_from_package(
    package_bytes: &[u8],
    source_bytes: &[u8],
    domain_document: &[u8],
    documents: &[(DocumentRef, Vec<u8>)],
    target: ReplayTarget,
) -> ReplayRequestWire {
    let function_target = target.member() == Ok(fsl_replay_base::target::TargetMember::Function);
    let byte_provision = vec![(
        AUTHORITY.to_owned(),
        IDENTITY.to_owned(),
        source_bytes.to_vec(),
    )];
    let mut provided = vec![domain_document.to_vec()];
    for (_, bytes) in documents {
        provided.push(bytes.clone());
    }
    let mut wire = ReplayRequestWire {
        certificate: None,
        package: fsl_replay_base::request::ReplayPackage::read(
            package_bytes,
            fsl_replay_base::bounds::ReplayLimits::default().input_bytes,
        )
        .unwrap(),
        profile_selections: Vec::new(),
        dependencies: Vec::new(),
        replay_target: target
            .try_into()
            .expect("the fixture replay target is external"),
        source: witness_source(),
        invocation: None,
        observation: None,
        source_invocation: None,
        obligation_identity: fsl_package_base::ObligationIdentity::new(
            fsl_replay_base::test_support::fixture_node(2),
            None,
            0,
        ),
        backend: "kani-backend-1".to_owned(),
        state_environment: StateEnvironment::new(Vec::new()),
        accounting_limits: default_accounting(1_000_000),
        stage_limits: std::collections::BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision,
        documents: provided,
    };
    if function_target {
        wire.invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
        wire.observation = Some(filament_semantic_value::value_path::ObservationIdentity {
            authority: "test".to_owned(),
            identity: "frame-replay-function-observation".to_owned(),
        });
        wire.source_invocation = Some(fsl_replay_base::test_support::test_invocation_ref());
    }
    wire
}
