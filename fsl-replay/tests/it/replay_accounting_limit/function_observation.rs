// SPDX-License-Identifier: AGPL-3.0-or-later
//! Function replay selects a state-v1 document pair on either intake route.

use super::{request, ReplayLimits, ReplayRefusal, ReplayRequestWire};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_replay::{
    call_site, CallSiteUnit, DependencyInput, EvaluatedValue, InputSettlement,
    InvocationIdentityCause, QualifiedName, ReplayJob, ReplayPackage, ReplayRequestRefusal,
    ReplayResult, ReplayRoute, ReplaySource, RequestClocks, RequestTargetWire, SourceIdentity,
    Witness, WitnessSettlement,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use fsl_replay_spine::spine::call_site::CallSiteInputs;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::sync::Arc;

fn fixture() -> ReplayRequestWire {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(x: Int[0, 9]): Boolean pure { x < 5 }\n";
    let wire = request(SOURCE, "p", 7);
    let reference = wire.source_invocation.as_ref().unwrap();
    assert_eq!(wire.invocation.as_ref(), Some(reference));
    assert_eq!(reference.revision_namespace, "test-revisions");
    assert_eq!(reference.revision, "test-revision-1");
    let document: Value = serde_json::from_slice(&wire.documents[0]).unwrap();
    assert_eq!(
        document["identity"],
        json!({
            "authority": reference.authority,
            "identity": reference.identity,
        })
    );
    wire
}

fn run(mut wire: ReplayRequestWire, package: bool) -> Result<ReplayResult, ReplayRefusal> {
    let limits = ReplayLimits::default();
    if !package {
        return crate::replay_with_model_input(wire, limits);
    }
    // This pure scalar function has no nominal identities or dependencies.
    const EMPTY_IDENTITIES: &[u8] = br#"{"format":"filament.checked-handoff.identities/8","model_aliases":[],"declarations":[],"fields":[],"source_records":[],"source_tuples":[],"source_unions":[],"source_enums":[],"source_objects":[],"source_operations":[],"model_enum_declarations":[],"model_enum_members":[],"model_enum_shapes":[],"model_tuples":[],"model_unions":[]}"#;
    wire.byte_provision
        .retain(|(a, i, _)| a != "agent-ix" || i != "test:tc-921");
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
    });
    let fixture = fsl_replay_base::test_support::FixtureContext::new()
        .with_limits(wire.effective_value_limits());
    let mut ctx = fsl_replay_spine::route::route_ctx(
        fixture.bounds(),
        filament_eval::StorageLimits::default(),
    );
    fsl_replay::replay(ReplayJob {
        route: ReplayRoute::CheckedPackage(fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: EMPTY_IDENTITIES,
            equality: None,
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        }),
        ..ReplayJob::new_with_owner(
            fsl_replay::decode_replay_request_package_route(wire, limits),
            &packages,
            limits,
            &mut ctx,
            &mut owner,
            fixture.storage(),
        )
    })
}

fn assert_input(wire: ReplayRequestWire, package: bool) {
    let ReplayResult::Input(result) = run(wire, package).expect("the function replays") else {
        panic!("the input arm must remain an input replay");
    };
    assert_eq!(result.value(), Some(EvaluatedValue::Boolean(false)));
    assert_eq!(
        result.settlement(),
        InputSettlement::ReproducedWithoutWitness
    );
}

#[trace("FSpec-FR-197-AC-24", "FSpec-FR-197-AC-29")]
#[test]
fn source_replay_accepts_a_two_label_invocation_document() {
    assert_input(fixture(), false);
}

#[trace("FSpec-FR-197-AC-24", "FSpec-FR-197-AC-29")]
#[test]
fn strict_replay_accepts_a_two_label_invocation_document() {
    assert_input(fixture(), true);
}

fn with_witness(mut wire: ReplayRequestWire) -> ReplayRequestWire {
    let ReplaySource::Input(assignments) = &*wire.source else {
        panic!("an input fixture supplies the original parameter key")
    };
    let parameter = fsl_replay_base::test_support::pn(&assignments[0].parameter);
    wire.source = Arc::new(ReplaySource::Witness(
        Witness::parse(format!("<<<assertion|p|c|{parameter}=7>>>")).unwrap(),
    ));
    wire
}

fn assert_refusal(wire: ReplayRequestWire, expected: ReplayRequestRefusal) {
    for arm in [with_witness(crate::clone_wire(&wire)), wire] {
        for package in [false, true] {
            assert_route_refusal(crate::clone_wire(&arm), package, &expected);
        }
    }
}

fn assert_route_refusal(wire: ReplayRequestWire, package: bool, expected: &ReplayRequestRefusal) {
    let refusal = run(wire, package).expect_err("invalid provenance refused");
    assert_eq!(refusal.code(), expected.code(), "{refusal:?}");
    assert_eq!(refusal.cause(), Some("invalid-value"), "{refusal:?}");
    assert_eq!(
        refusal.pointer().as_deref(),
        expected.pointer(),
        "{refusal:?}"
    );
    let ReplayRefusal::Request(found) = refusal else {
        panic!("expected a request refusal: {refusal:?}");
    };
    assert_eq!(&found, expected);
}

fn observation_failure(cause: InvocationIdentityCause) -> ReplayRequestRefusal {
    ReplayRequestRefusal::ObservationIdentity {
        pointer: "/replay/observation",
        cause,
    }
}

fn edit_document(wire: &mut ReplayRequestWire, index: usize, edit: impl FnOnce(&mut Value)) {
    let mut document: Value = serde_json::from_slice(&wire.documents[index]).unwrap();
    edit(&mut document);
    wire.documents[index] = serde_json::to_vec(&document).unwrap();
}

fn claim_free_without_source_invocation(mut wire: ReplayRequestWire, package: bool) {
    wire.source = Arc::new(ReplaySource::ClaimFree);
    wire.source_invocation = None;
    assert_route_refusal(
        wire,
        package,
        &observation_failure(InvocationIdentityCause::SourceUnavailable),
    );
}

#[trace("FR-071-AC-33")]
#[test]
fn source_replay_refuses_claim_free_before_argument_binding() {
    claim_free_without_source_invocation(fixture(), false);
}

#[trace("FR-071-AC-33")]
#[test]
fn strict_replay_refuses_claim_free_before_argument_binding() {
    claim_free_without_source_invocation(fixture(), true);
}

fn nullary_fixture() -> ReplayRequestWire {
    const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function p using v(): Boolean pure { false }\n";
    let mut wire = fixture();
    let (authority, identity, bytes) = &mut wire.byte_provision[0];
    *bytes = SOURCE.as_bytes().to_vec();
    let name = QualifiedName::unqualified("p", fixture_bounds(), fixture_storage()).unwrap();
    let exec = fsl_replay_spine::route::route_exec(fixture_bounds());
    let site = call_site(
        &fsl_cst::ParserContext::new(),
        SourceIdentity::new(authority.as_str(), identity.as_str()),
        CallSiteUnit::new("fixture", "unit.native", bytes),
        CallSiteInputs {
            packages: &fsl_semantics::model::intake::ModelPackageInput::new(),
            dependencies: &DependencyInput::default(),
            clocks: &RequestClocks::default(),
        },
        &name,
        &exec,
    )
    .unwrap();
    assert!(site.site.parameters.is_empty());
    wire.package = ReplayPackage::read(&site.package, ReplayLimits::default().input_bytes).unwrap();
    wire.replay_target = RequestTargetWire::function(name, site.site.declaration.clone());
    wire.obligation_identity = site.site.obligation_identity().clone();
    wire.source = Arc::new(ReplaySource::Input(Vec::new()));
    wire
}

#[trace("FR-071-AC-33", "FSpec-FR-197-AC-24", "FSpec-FR-197-AC-29")]
#[test]
fn both_routes_replay_supplied_nullary_input_without_parameters() {
    let wire = nullary_fixture();
    assert_input(crate::clone_wire(&wire), false);
    assert_input(wire, true);
}

#[trace("FR-071-AC-33")]
#[test]
fn source_replay_refuses_claim_free_even_without_parameters() {
    claim_free_without_source_invocation(nullary_fixture(), false);
}

#[trace("FR-071-AC-33")]
#[test]
fn strict_replay_refuses_claim_free_even_without_parameters() {
    claim_free_without_source_invocation(nullary_fixture(), true);
}

fn malformed_pre_reference(package: bool) {
    let mut wire = fixture();
    edit_document(&mut wire, 0, |document| {
        document["pre"]["identity"]
            .as_object_mut()
            .unwrap()
            .remove("identity")
            .unwrap();
    });
    let expected = observation_failure(InvocationIdentityCause::Invalid);
    assert_route_refusal(with_witness(crate::clone_wire(&wire)), package, &expected);
    assert_route_refusal(wire, package, &expected);
}

#[trace("FR-071-AC-33", "FSpec-FR-197-AC-27", "FSpec-FR-197-AC-29")]
#[test]
fn source_replay_refuses_malformed_pre_reference_at_observation() {
    malformed_pre_reference(false);
}

#[trace("FR-071-AC-33", "FSpec-FR-197-AC-27", "FSpec-FR-197-AC-29")]
#[test]
fn strict_replay_refuses_malformed_pre_reference_at_observation() {
    malformed_pre_reference(true);
}

#[trace("FR-071-AC-33", "FSpec-FR-197-AC-27", "FSpec-FR-197-AC-29")]
#[test]
fn both_routes_refuse_invalid_document_shapes_and_non_pre_snapshots() {
    let original = fixture();
    for (index, member, value) in [
        (0, "pre", json!(false)),
        (0, "unexpected", json!(true)),
        (1, "unexpected", json!(true)),
        (1, "observation", json!("current")),
        (1, "observation", json!("post")),
    ] {
        let mut wire = crate::clone_wire(&original);
        edit_document(&mut wire, index, |document| document[member] = value);
        assert_refusal(wire, observation_failure(InvocationIdentityCause::Invalid));
    }
}

#[trace(
    "FR-071-AC-33",
    "FSpec-FR-197-AC-23",
    "FSpec-FR-197-AC-24",
    "FSpec-FR-197-AC-29"
)]
#[test]
fn both_revision_labels_are_external_and_must_match_on_both_routes() {
    let mut wire = fixture();
    for namespace in [false, true] {
        let reference = wire.invocation.as_mut().unwrap();
        if namespace {
            reference.revision_namespace = "different-namespace".to_owned();
        } else {
            reference.revision = "different-revision".to_owned();
        }
        assert_refusal(
            crate::clone_wire(&wire),
            ReplayRequestRefusal::InvocationIdentity {
                pointer: "/replay/invocation",
                cause: InvocationIdentityCause::Invalid,
            },
        );
        wire.source_invocation = wire.invocation.clone();
        for package in [false, true] {
            assert_input(crate::clone_wire(&wire), package);
            let ReplayResult::Witness(result) =
                run(with_witness(crate::clone_wire(&wire)), package).unwrap()
            else {
                panic!("the witness transcript selects the witness arm");
            };
            assert_eq!(result.value(), Some(EvaluatedValue::Boolean(false)));
            assert_eq!(
                result.settlement(),
                WitnessSettlement::ReproducedWithEvaluatedWitness
            );
        }
    }
}

#[trace(
    "FR-071-AC-33",
    "FSpec-FR-197-AC-25",
    "FSpec-FR-197-AC-27",
    "FSpec-FR-197-AC-28",
    "FSpec-FR-197-AC-29"
)]
#[test]
fn both_routes_require_the_selected_invocation_and_its_bound_pre_snapshot() {
    let original = fixture();
    for index in [0, 1] {
        let mut missing = crate::clone_wire(&original);
        missing.documents.remove(index);
        assert_refusal(
            missing,
            observation_failure(InvocationIdentityCause::SourceUnavailable),
        );
    }

    let mut bound = crate::clone_wire(&original);
    let reference = bound.invocation.as_ref().unwrap();
    let pair = json!({"authority": reference.authority, "identity": reference.identity});
    edit_document(&mut bound, 1, |snapshot| snapshot["invocation"] = pair);
    for package in [false, true] {
        assert_input(crate::clone_wire(&bound), package);
    }
    let invalid = observation_failure(InvocationIdentityCause::Invalid);
    for label in ["authority", "identity"] {
        let mut wrong = crate::clone_wire(&bound);
        edit_document(&mut wrong, 1, |snapshot| {
            snapshot["invocation"][label] = json!("foreign")
        });
        assert_refusal(wrong, invalid.clone());
    }
    let mut changed_observation = crate::clone_wire(&original);
    changed_observation.observation.as_mut().unwrap().identity = "other-pre".to_owned();
    assert_refusal(changed_observation, invalid);
}

#[trace("FR-071-AC-33", "FSpec-FR-197-AC-27", "FSpec-FR-197-AC-29")]
#[test]
fn invocation_header_is_exactly_the_selected_pair_on_both_routes() {
    let original = fixture();
    let invalid = observation_failure(InvocationIdentityCause::Invalid);
    let reference = original.invocation.as_ref().unwrap();
    for label in ["authority", "identity"] {
        let mut keyed = crate::clone_wire(&original);
        edit_document(&mut keyed, 0, |document| {
            document["identity"][label] = json!("foreign")
        });
        keyed.byte_provision.push((
            reference.authority.clone(),
            reference.identity.clone(),
            keyed.documents.remove(0),
        ));
        assert_refusal(keyed, invalid.clone());
    }
    for (label, value) in [
        ("revision_namespace", &reference.revision_namespace),
        ("revision", &reference.revision),
        ("extra", &reference.identity),
    ] {
        let mut extra = crate::clone_wire(&original);
        edit_document(&mut extra, 0, |document| {
            document["identity"][label] = json!(value)
        });
        assert_refusal(extra, invalid.clone());
    }
    let mut old = crate::clone_wire(&original);
    edit_document(&mut old, 0, |document| {
        document["identity"]["revision_namespace"] = json!(reference.revision_namespace);
        document["identity"]["revision"] = json!(reference.revision);
    });
    assert_refusal(old, invalid);
}

#[trace("FSpec-FR-197-AC-26", "FSpec-FR-197-AC-29")]
#[test]
fn both_routes_compare_selected_document_bytes_across_provisions() {
    let original = fixture();
    for index in [0, 1] {
        let mut repeated = crate::clone_wire(&original);
        let bytes = &original.documents[index];
        let document: Value = serde_json::from_slice(bytes).unwrap();
        let pair = &document["identity"];
        repeated.byte_provision.push((
            pair["authority"].as_str().unwrap().to_owned(),
            pair["identity"].as_str().unwrap().to_owned(),
            bytes.clone(),
        ));
        for package in [false, true] {
            assert_input(crate::clone_wire(&repeated), package);
        }
        // Equivalent JSON with different raw bytes is still a conflict.
        let mut conflict = crate::clone_wire(&repeated);
        conflict.byte_provision.last_mut().unwrap().2.push(b' ');
        assert_refusal(conflict, ReplayRequestRefusal::IdentityContentConflict);
        repeated.documents[index].push(b' ');
        assert_refusal(repeated, ReplayRequestRefusal::IdentityContentConflict);
    }
}
