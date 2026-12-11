// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSL's typed consumer of shared artifact references (FSpec FR-014, FR-494).

use std::collections::BTreeSet;

use filament_contract_model::{ArtifactRef, SemanticProfileRef, SemanticRef, WireRef};
use ix_trace_rs::implements;

/// Caller-owned support sets for interpreting one artifact reference.
#[derive(Clone, Copy, Debug)]
pub struct SemanticReferenceSupport<'a> {
    /// Supported artifact-reference versions.
    pub artifact_ref_versions: &'a BTreeSet<String>,
    /// Supported artifact wire identities and versions.
    pub wire_versions: &'a BTreeSet<WireRef>,
    /// Semantic profiles interpreted by this consumer.
    pub semantic_profiles: &'a [SemanticProfileRef],
    /// Required semantic features implemented by this consumer.
    pub required_features: &'a BTreeSet<String>,
}

/// Stable category for a semantic-reference consumption refusal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum SemanticReferenceErrorCode {
    /// The reference or selected artifact wire version is not supported.
    UnsupportedVersion,
    /// The artifact's semantic profile is not supported.
    UnsupportedSemanticProfile,
    /// The consumer does not implement one of the reference's required features.
    UnsupportedFeature,
    /// The selected artifact kind does not match the requested role.
    WrongArtifactRole,
    /// The value is structurally invalid or violates the semantic projection contract.
    InvalidWire,
}

/// Failure while consuming an artifact reference as semantic input.
#[derive(Debug, thiserror::Error)]
#[error("semantic reference {code:?}: {message}")]
pub struct SemanticReferenceError {
    /// Stable refusal category.
    pub code: SemanticReferenceErrorCode,
    /// Human-readable explanation.
    pub message: &'static str,
}

fn refusal(code: SemanticReferenceErrorCode, message: &'static str) -> SemanticReferenceError {
    SemanticReferenceError { code, message }
}

/// Validate caller-selected support and derive the exact SemanticRef projection.
///
/// The supplied support sets belong to the consuming application. This crate
/// does not embed authority, wire, profile, or feature registries.
#[implements(
    "FSpec-FR-014-AC-3",
    "FSpec-FR-032-AC-3",
    "FSpec-FR-494-AC-1",
    "FSpec-FR-494-AC-2"
)]
pub fn consume_semantic_reference(
    artifact: ArtifactRef,
    expected_kind: &str,
    support: SemanticReferenceSupport<'_>,
) -> Result<SemanticRef, SemanticReferenceError> {
    if artifact.kind.is_empty()
        || artifact.authority.is_empty()
        || artifact.identity.is_empty()
        || artifact.wire.identity.is_empty()
        || artifact.wire.version.is_empty()
        || artifact.required_features.iter().any(String::is_empty)
        || artifact
            .language
            .as_ref()
            .is_some_and(|language| language.identity.is_empty() || language.edition.is_empty())
        || artifact
            .semantic_profile
            .as_ref()
            .is_some_and(|profile| profile.identity.is_empty() || profile.version.is_empty())
    {
        return Err(refusal(
            SemanticReferenceErrorCode::InvalidWire,
            "ArtifactRef contains an empty or invalid member",
        ));
    }
    if !support
        .artifact_ref_versions
        .contains(&artifact.ref_version)
        || !support.wire_versions.contains(&artifact.wire)
    {
        return Err(refusal(
            SemanticReferenceErrorCode::UnsupportedVersion,
            "ArtifactRef or selected wire version is unsupported",
        ));
    }
    if artifact.kind != expected_kind {
        return Err(refusal(
            SemanticReferenceErrorCode::WrongArtifactRole,
            "ArtifactRef kind does not match the requested role",
        ));
    }
    if artifact
        .required_features
        .iter()
        .any(|feature| !support.required_features.contains(feature))
    {
        return Err(refusal(
            SemanticReferenceErrorCode::UnsupportedFeature,
            "ArtifactRef requires an unsupported feature",
        ));
    }
    if artifact
        .semantic_profile
        .as_ref()
        .is_some_and(|profile| !support.semantic_profiles.contains(profile))
    {
        return Err(refusal(
            SemanticReferenceErrorCode::UnsupportedSemanticProfile,
            "semantic profile is not supported",
        ));
    }
    SemanticRef::from_artifact(artifact).map_err(|_| {
        refusal(
            SemanticReferenceErrorCode::InvalidWire,
            "ArtifactRef metadata violates the SemanticRef projection invariant",
        )
    })
}
