// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeSet;

use filament_contract_model::{ArtifactRef, LanguageRef, SemanticProfileRef, WireRef};
use fsl_package::{
    consume_semantic_reference, SemanticReferenceErrorCode, SemanticReferenceSupport,
};
use ix_trace_rs::trace;

fn artifact() -> ArtifactRef {
    ArtifactRef {
        ref_version: "ix.artifact-ref/3-draft".into(),
        kind: "source".into(),
        authority: "fsl-test".into(),
        identity: "source/example".into(),
        wire: WireRef {
            identity: "ix.native.source".into(),
            version: "1-draft".into(),
        },
        language: Some(LanguageRef {
            identity: "ix:native".into(),
            edition: "1-draft".into(),
        }),
        semantic_profile: Some(SemanticProfileRef {
            identity: "filament.model.complete".into(),
            version: "v1".into(),
        }),
        required_features: BTreeSet::from(["bounded-integer".into(), "optional-reference".into()]),
    }
}

fn support() -> (
    BTreeSet<String>,
    BTreeSet<WireRef>,
    Vec<SemanticProfileRef>,
    BTreeSet<String>,
) {
    (
        BTreeSet::from(["ix.artifact-ref/3-draft".into()]),
        BTreeSet::from([WireRef {
            identity: "ix.native.source".into(),
            version: "1-draft".into(),
        }]),
        vec![SemanticProfileRef {
            identity: "filament.model.complete".into(),
            version: "v1".into(),
        }],
        BTreeSet::from(["bounded-integer".into(), "optional-reference".into()]),
    )
}

#[test]
#[trace("FSpec-FR-494-AC-1", "FSpec-FR-494-AC-2")]
fn consumer_derives_exact_projection_from_artifact_reference() {
    let (versions, wires, profiles, features) = support();
    let artifact = artifact();
    let semantic = consume_semantic_reference(
        artifact.clone(),
        "source",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap();

    assert_eq!(semantic.artifact(), &artifact);
    assert_eq!(semantic.language(), artifact.language.as_ref());
    assert_eq!(
        semantic.semantic_profile(),
        artifact.semantic_profile.as_ref()
    );
    assert_eq!(semantic.required_features(), &artifact.required_features);
}

#[test]
#[trace("FSpec-FR-014-AC-3")]
fn consumer_refuses_unknown_reference_and_selected_wire_versions() {
    let (versions, wires, profiles, features) = support();
    let mut unknown_ref = artifact();
    unknown_ref.ref_version = "ix.artifact-ref/99".into();
    let error = consume_semantic_reference(
        unknown_ref,
        "source",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap_err();
    assert_eq!(error.code, SemanticReferenceErrorCode::UnsupportedVersion);

    let mut unknown_wire = artifact();
    unknown_wire.wire.version = "future/99".into();
    let error = consume_semantic_reference(
        unknown_wire,
        "source",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap_err();
    assert_eq!(error.code, SemanticReferenceErrorCode::UnsupportedVersion);
}

#[test]
#[trace("FSpec-FR-494-AC-2")]
fn consumer_refuses_an_unsupported_semantic_profile() {
    let (versions, wires, profiles, features) = support();
    let mut candidate = artifact();
    candidate.semantic_profile = Some(SemanticProfileRef {
        identity: "filament.model.complete".into(),
        version: "v2".into(),
    });
    let error = consume_semantic_reference(
        candidate,
        "source",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap_err();
    assert_eq!(
        error.code,
        SemanticReferenceErrorCode::UnsupportedSemanticProfile
    );
}

#[test]
#[trace("FSpec-FR-032-AC-3")]
fn consumer_refuses_any_unsupported_required_feature() {
    let (versions, wires, profiles, features) = support();
    let mut candidate = artifact();
    candidate.required_features.insert("future-feature".into());
    let error = consume_semantic_reference(
        candidate,
        "source",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap_err();
    assert_eq!(error.code, SemanticReferenceErrorCode::UnsupportedFeature);
}

#[test]
#[trace("FSpec-FR-017-AC-2")]
fn consumer_refuses_an_artifact_with_the_wrong_role() {
    let (versions, wires, profiles, features) = support();
    let error = consume_semantic_reference(
        artifact(),
        "model",
        SemanticReferenceSupport {
            artifact_ref_versions: &versions,
            wire_versions: &wires,
            semantic_profiles: &profiles,
            required_features: &features,
        },
    )
    .unwrap_err();
    assert_eq!(error.code, SemanticReferenceErrorCode::WrongArtifactRole);
}
