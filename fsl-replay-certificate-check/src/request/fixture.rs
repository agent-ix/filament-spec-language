// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared request wire inputs for checker and facade tests.
#![cfg(test)]
use fsl_replay_base::identity::{ProfileSelection, SourceRefWire};
use fsl_replay_base::request::{ReplayPackage, StateEnvironment};
use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
use fsl_replay_base::target::RequestTargetWire;
use fsl_replay_base::result::ReplaySource;
use filament_exact::{Identifier, NodeKey, PathSegment, Stop, ValueLimits};
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::QualifiedName;
use std::collections::BTreeMap;

/// Partial JSON descriptor for decoder and claim-receipt tests only; never native authority.
#[cfg(test)]
pub(crate) fn raw_package_descriptor(name: &str, sources: &[SourceRefWire]) -> ReplayPackage {
    let sources = sources.iter().map(|(authority, identity)| serde_json::json!({"authority": authority, "identity": identity})).collect::<Vec<_>>();
    let bytes =
        serde_json::to_vec(&serde_json::json!({"name": name, "lock": {"sources": sources}}))
            .unwrap();
    ReplayPackage::read(&bytes, u64::MAX).unwrap()
}

fn value_limits(seed: u64) -> ValueLimits {
    ValueLimits {
        integer_bits: seed,
        decimal_digits: seed,
        scale_expansion: seed,
        text_input_bytes: seed,
        text_scalars: seed,
        normalized_scalars: seed,
        unit_edges: seed,
        value_occurrences: seed,
    }
}

/// A fixture identifier admitted under the fixture root's limits.
pub(crate) fn ident(text: &str) -> Result<Identifier, Stop> {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    Identifier::construct(text.to_owned(), exec.bounds(), exec.storage().budget())
}

/// A fixture node key admitted under the fixture root's limits.
pub(crate) fn node_key(package: &str, path: Vec<PathSegment>, ordinal: u64) -> Result<NodeKey, Stop> {
    let root = crate::exec_fixture::Root::new();
    let exec = root.exec();
    NodeKey::construct(package.to_owned(), path, ordinal, exec.bounds(), exec.storage().budget())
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
                ident("module").unwrap(),
                ident("f").unwrap(),
            ])
            .unwrap(),
            fsl_replay_base::target::test_key(),
        ),
        source: ReplaySource::Input(vec![fsl_replay_base::witness::CanonicalAssignment {
            parameter: node_key(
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
        accounting_limits: value_limits(128),
        stage_limits: stage_limits(stage_seed),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![("registry".to_owned(), "pkg-a".to_owned(), source_bytes)],
        documents,
    }
}
