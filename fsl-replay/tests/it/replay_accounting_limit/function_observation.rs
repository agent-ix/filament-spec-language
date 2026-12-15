// SPDX-License-Identifier: AGPL-3.0-or-later
//! Function replay selects a state-v1 document pair on either intake route.

use super::{request, ReplayLimits, ReplayRefusal, ReplayRequestWire, SOURCE};
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_replay::{EvaluatedValue, InputSettlement, ReplayJob, ReplayResult, ReplayRoute};
use ix_trace_rs::trace;
use serde_json::{json, Value};

fn fixture() -> ReplayRequestWire {
    let mut wire = request(SOURCE, "p", 7);
    let reference = wire.source_invocation.as_ref().unwrap();
    assert_eq!(wire.invocation.as_ref(), Some(reference));
    assert_eq!(reference.revision_namespace, "test-revisions");
    assert_eq!(reference.revision, "test-revision-1");
    let mut document: Value = serde_json::from_slice(&wire.documents[0]).unwrap();
    document["identity"] = json!({
        "authority": reference.authority,
        "identity": reference.identity,
    });
    wire.documents[0] = serde_json::to_vec(&document).unwrap();
    wire
}

fn run(mut wire: ReplayRequestWire, package: bool) -> Result<ReplayResult, ReplayRefusal> {
    let limits = ReplayLimits::default();
    if !package {
        return crate::replay_with_model_input(wire, limits);
    }
    // This pure scalar function has no nominal identities or dependencies.
    const EMPTY_IDENTITIES: &[u8] = br#"{"format":"filament.checked-handoff.identities/7","declarations":[],"fields":[],"source_records":[],"source_tuples":[],"source_unions":[],"source_enums":[],"source_objects":[],"source_operations":[],"model_enum_declarations":[],"model_enum_members":[],"model_enum_shapes":[],"model_tuples":[],"model_unions":[]}"#;
    wire.byte_provision
        .retain(|(a, i, _)| a != "agent-ix" || i != "test:tc-921");
    let packages = fsl_semantics::model::intake::ModelPackageInput::new();
    let mut owner = OutputAdmission::new(OutputAdmissionLimits {
        work_units: u64::MAX,
        output_bytes: u64::MAX,
    });
    fsl_replay::replay(ReplayJob {
        route: ReplayRoute::CheckedPackage(fsl_replay::HandoffSupply {
            dependencies: &[],
            identities: EMPTY_IDENTITIES,
            equality: None,
            definition_catalog: &fsl_semantics::library::bundle::DefinitionCatalog::default(),
        }),
        ..ReplayJob::new(
            fsl_replay::decode_replay_request_package_route(wire, limits),
            &packages,
            limits,
            &mut owner,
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
