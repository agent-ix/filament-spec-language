// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-484-AC-11 (TC-1252 VP-11): a unit whose lock selects a temporal and a
//! protocol profile still replays a function-value parity claim with
//! `profile_selections` `[]`: lock rows are
//! never read or mapped into the request.

use std::collections::BTreeMap;

use filament_exact::{Integer, Value, ValueLimits};
use fsl_foundation::SourceIdentity;
use fsl_replay::{
    call_site, replay_value_parity, CanonicalAssignment, DependencyInput, EnvelopeSource,
    Identifier, NoPayload, ProfileSelection, QualifiedName, ReplayLimits, ReplayRequest,
    ReplayRequestWire, RequestTargetWire, ScalarOutcome, StateEnvironment, TracePosition,
    ValueClaim, ValueParityResult, WitnessEnvelope, WitnessValue,
};
use fsl_replay::{ReplayTargetMembers, WitnessPacket};
use fsl_replay_base::test_support::prelude::*;
use ix_trace_rs::trace;
use serde_json::json;

const UNLIMITED: ValueLimits = ValueLimits {
    integer_bits: u64::MAX,
    decimal_digits: u64::MAX,
    scale_expansion: u64::MAX,
    text_input_bytes: u64::MAX,
    text_scalars: u64::MAX,
    normalized_scalars: u64::MAX,
    unit_edges: u64::MAX,
    value_occurrences: u64::MAX,
};

fn source_identity() -> SourceIdentity {
    SourceIdentity::new("agent-ix", "test:value-parity-uc")
}

/// TC-1252's unit `UC`.
fn uc() -> String {
    String::from(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         profile t = \"filament.temporal.infinite-trace/v1\";\n\
         profile p = \"filament.protocol.finite-global/v1\";\n\
         model Config = \"example/config-version\";\n\
         temporal ReachesTwo using t over (c: Config::ConfigVersion) clock \"model-steps\" on origin { always eventually holds(c.versionNumber = 2) }\n\
         protocol Flow using p over (input: Config::ConfigVersion) on origin {\n\
         role R on Config::ConfigVersion;\n\
         run sequence Main { }\n\
         finish End as (outcome: Boolean) { true };\n\
         }\n\
         function inc using v(x: Int[0, 9]): Integer pure { x + 1 }\n",
    )
}

fn inc() -> QualifiedName {
    QualifiedName::new(vec![Identifier::new("inc").unwrap()]).unwrap()
}

fn integer(value: i64) -> ScalarOutcome {
    ScalarOutcome::Value(Value::Integer(fixture_integer_value(i128::from(value))).into())
}

/// FR-484-AC-11: the lock holds the two rows, the packet and the request
/// carry `[]`, the request decodes and replays, and each claim holds `UC`'s
/// package name.
#[trace("TC-1252", "FR-484-AC-11")]
#[test]
fn a_unit_whose_lock_selects_profiles_replays_with_an_empty_selection_list() {
    let document = crate::support::config_version_spine::spine::DOMAIN_PACKAGE.as_bytes();
    let source = uc();
    let located = call_site(
        &fsl_cst::ParserContext::new(),
        source_identity(),
        fsl_replay::CallSiteUnit::new("fixture".to_owned(), "uc.native", source.as_bytes()),
        &fsl_model_intake::package_input(
            [document],
            fsl_replay_base::test_support::fixture_bounds(),
            fsl_replay_base::test_support::fixture_storage(),
        )
        .expect("fixture model packages admit"),
        &DependencyInput::default(),
        &fsl_replay::RequestClocks::default(),
        &inc(),
    )
    .expect("UC compiles and inc is located");

    let package: serde_json::Value = serde_json::from_slice(&located.package).unwrap();
    let mut rows = package["lock"]["profile_selections"]
        .as_array()
        .expect("the lock lists its profile selections")
        .clone();
    rows.sort_by_key(|row| row["role"].as_str().unwrap_or_default().to_owned());
    assert_eq!(
        rows,
        vec![
            json!({"definition": {"authority": "agent-ix", "identity": "filament.protocol.finite-global/v1"}, "role": "protocol_profile"}),
            json!({"definition": {"authority": "agent-ix", "identity": "filament.temporal.infinite-trace/v1"}, "role": "temporal_profile"}),
        ]
    );

    let site = &located.site;
    let parity = site.value_parity.as_ref().expect("inc is a value function");
    let bindings = vec![CanonicalAssignment {
        parameter: site.parameters[0].1.clone(),
        value: WitnessValue::Integer(3),
    }];

    // The packet's profile_selections is the empty list, whatever the lock.
    let packet = WitnessPacket {
        obligation_identity: Some(parity.obligation_identity.clone()),
        occurrence_key: Some(site.declaration.clone()),
        clause_node: Some(site.function.clone()),
        replay_target: ReplayTargetMembers::function(inc()),
        profile_selections: Some(Vec::<ProfileSelection>::new()),
        run_limits: Some(UNLIMITED),
        declared_domains: Some(Vec::new()),
        backend: Some("generator-under-test".to_owned()),
        trace_position: Some(None::<TracePosition>),
        source: Some(EnvelopeSource::Input(bindings.clone())),
        family_payload: Some(NoPayload),
    };
    let envelope = WitnessEnvelope::reconstruct(packet, ReplayLimits::default()).expect("admitted");
    assert!(envelope.profile_selections().is_empty());

    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/invocation".to_owned(),
        revision_namespace: "test-revisions".to_owned(),
        revision: "test-revision-1".to_owned(),
    };
    let observation = filament_semantic_value::value_path::ObservationIdentity {
        authority: "test".to_owned(),
        identity: "ix://test/observations/value-parity-profile-selections".to_owned(),
    };
    let mut documents = vec![document.to_vec()];
    documents.extend(
        crate::support::replay_source_documents::function_source_documents(
            &invocation,
            &observation,
        ),
    );
    let wire = ReplayRequestWire {
        certificate: None,
        profile_selections: envelope.profile_selections().to_vec(),
        package: fsl_replay::ReplayPackage::read(
            &located.package,
            ReplayLimits::default().input_bytes,
        )
        .unwrap(),
        dependencies: Vec::new(),
        replay_target: RequestTargetWire::function(inc(), envelope.occurrence_key().clone()),
        source: envelope.source().clone().into(),
        invocation: Some(invocation.clone()),
        observation: Some(observation.clone()),
        source_invocation: Some(invocation),
        obligation_identity: envelope.obligation_identity(),
        backend: envelope.backend().as_str().to_owned(),
        state_environment: StateEnvironment::new(vec![]),
        value_limits: envelope.run_limits(),
        stage_limits: BTreeMap::new(),
        supplied_limits: None,
        object_environment: None,
        declared_domains: Vec::new(),
        byte_provision: vec![(
            "agent-ix".to_owned(),
            "test:value-parity-uc".to_owned(),
            source.as_bytes().to_vec(),
        )],
        documents,
    };
    assert!(
        fsl_replay::decode_replay_request(wire.fixture_copy(), ReplayLimits::default()).is_ok(),
        "the request decodes: no unsupported-selection refusal"
    );
    for (generated, agrees) in [(4, true), (5, false)] {
        let packages = crate::support::replay_model_packages(&wire);
        let mut output_owner = fsl_foundation::budget::OutputAdmission::new(
            fsl_foundation::budget::OutputAdmissionLimits {
                work_units: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
                output_bytes: u64::MAX,
            },
        );
        let report = replay_value_parity(
            wire.fixture_copy(),
            &packages,
            ValueClaim {
                generated: integer(generated),
            },
            ReplayLimits::default(),
            &mut output_owner,
        );
        match (report.result(), agrees) {
            (ValueParityResult::Agrees { .. }, true)
            | (ValueParityResult::Diverged { .. }, false) => {}
            (other, _) => panic!("generated {generated}: {other:?}"),
        }
        assert_eq!(report.claim().package, wire.package);
    }
}
