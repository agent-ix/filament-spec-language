// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-071 (ADR-013 O-26): the typed replay request.
//!
//! The request carries the O-25 packet's package reference, selection,
//! replay-source members, and the independently selected function invocation
//! references, plus the FR-070 envelope's state environment, accounting
//! limits and S1-to-S4 stage limits (ADR-013 O-26's "Public type" row), and
//! nothing else. In particular it has no field, accessor or
//! constructor argument typed as a filesystem path, environment-variable
//! name or search location: every recompilation input is reachable only by
//! source lookup in [`ByteProvision`] (QC-1). This module performs no
//! recompilation and no package recomputation -- that is #243's E9.

use std::collections::BTreeMap;
use std::sync::Arc;

use crate::bounds::BoundExceeded;
use crate::identity::{DefinitionSourceRef, ProfileSelection, SourceRefWire};
use crate::target::TargetMember;
use fsl_foundation::Code;
use fsl_semantics::library::LibraryName;

pub mod package;
use filament_contract_model::CheckedRefinementInternal;
pub use package::FunctionRecord;
pub use package::{ReplayPackage, ReplayPackageAdmissionRefusal};

/// The `filament.value.accounting/v1` scalar environment a replay starts from
/// (FR-071's "state environment"). Opaque to #231: only the executor (#243)
/// interprets individual entries; this type only stores and round-trips
/// them.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct StateEnvironment(Vec<(String, String)>);

impl StateEnvironment {
    /// Wrap an already-read `filament.value.accounting/v1` entry list.
    pub fn new(entries: Vec<(String, String)>) -> Self {
        Self(entries)
    }

    /// The stored `(name, value)` entries, in their original order.
    pub fn entries(&self) -> &[(String, String)] {
        &self.0
    }
}

/// The request's byte provision: every recompilation input the package
/// reference names, keyed by the source's authority and identity. This type
/// defines no path-, environment-variable- or search-location-typed
/// accessor anywhere (FR-071-AC-2): [`Self::get`] is the only way to reach
/// an entry, and it takes a source reference.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct ByteProvision {
    bytes: BTreeMap<(String, String), Arc<Vec<u8>>>,
    entries: Vec<(String, String, Arc<Vec<u8>>)>,
    documents: Vec<Arc<Vec<u8>>>,
}

/// FR-073-AC-2: never the entries' raw bytes -- only each entry's source and
/// byte length.
impl std::fmt::Debug for ByteProvision {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_map()
            .entries(
                self.bytes
                    .iter()
                    .map(|(source, bytes)| (source, bytes.len())),
            )
            .finish()
    }
}

impl ByteProvision {
    /// Construct a source-keyed provision and require every named source.
    /// Names retain the caller's contextual location in a missing-input refusal.
    pub fn admit<'a>(
        entries: Vec<(String, String, Vec<u8>)>,
        documents: Vec<Vec<u8>>,
        named: impl IntoIterator<Item = (String, &'a DefinitionSourceRef)>,
    ) -> Result<Self, ReplayRequestRefusal> {
        let mut bytes = BTreeMap::new();
        let mut preserved = Vec::with_capacity(entries.len());
        for (authority, identity, content) in entries {
            let content = Arc::new(content);
            bytes.insert((authority.clone(), identity.clone()), Arc::clone(&content));
            preserved.push((authority, identity, content));
        }
        let provision = Self {
            bytes,
            entries: preserved,
            documents: documents.into_iter().map(Arc::new).collect(),
        };
        for (named_by, source) in named {
            if provision.get(source).is_none() {
                return Err(ReplayRequestRefusal::IncompleteByteProvision {
                    requested: format!("{} {}", source.authority(), source.identity()),
                    named_by,
                });
            }
        }
        Ok(provision)
    }

    /// Look up an entry by the source it is provided for. The only public
    /// accessor this type has; there is no path- or location-typed
    /// alternative.
    pub fn get(&self, source: &DefinitionSourceRef) -> Option<&[u8]> {
        self.bytes
            .get(&(source.authority().to_owned(), source.identity().to_owned()))
            .map(|bytes| bytes.as_slice())
    }



    test_support_public!(pub(crate),
    /// The domain package documents among them: every document that is no
    /// state document.
    fn package_documents(&self) -> impl Iterator<Item = Arc<Vec<u8>>> + '_ {
        self.documents()
            .zip(&self.documents)
            .filter(|(bytes, _)| {
                fsl_semantics::model::observation::document_reference(bytes).is_none()
            })
            .map(|(_, bytes)| Arc::clone(bytes))
    }
    );
}

/// Internal operations on [`ByteProvision`] used by higher replay layers.
#[doc(hidden)]
pub trait ByteProvisionExt: Sized {
    /// Every named source occurrence, retaining duplicates until replay has
    /// resolved whether they bind the same selected observation artifact.
    fn entries(&self) -> impl Iterator<Item = (&str, &str, &[u8])>;
    /// The domain package and state documents the provision carries, each
    /// identified by what it declares (QC-1).
    fn documents(&self) -> impl Iterator<Item = &[u8]>;
    /// The state documents among them, keyed by the reference each declares.
    fn snapshots(&self) -> fsl_semantics::model::observation::DocumentProvision;
}

impl ByteProvisionExt for ByteProvision {
    fn entries(&self) -> impl Iterator<Item = (&str, &str, &[u8])> {
        self.entries.iter().map(|(authority, identity, bytes)| {
            (authority.as_str(), identity.as_str(), bytes.as_slice())
        })
    }
    fn documents(&self) -> impl Iterator<Item = &[u8]> {
        self.documents.iter().map(|bytes| bytes.as_slice())
    }
    fn snapshots(&self) -> fsl_semantics::model::observation::DocumentProvision {
        self.documents()
            .filter_map(|bytes| {
                fsl_semantics::model::observation::document_reference(bytes)
                    .map(|reference| (reference, bytes.to_vec()))
            })
            .collect()
    }
}

/// One entry of the package reference's `dependencies` (FSpec FR-323,
/// ADR-015 D-4): a dependency of the proved package, with its own lock
/// `sources`.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DependencyEntry {
    identity: LibraryName,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
}

/// Assemble a dependency after the request decoder validates its identity.
#[doc(hidden)]
pub fn decoded_dependency(
    identity: LibraryName,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
) -> DependencyEntry {
    DependencyEntry { identity, sources, refinement_internals }
}

impl DependencyEntry {
    /// The library identity.
    pub fn identity(&self) -> &LibraryName {
        &self.identity
    }
    /// The dependency's own lock `sources`.
    pub fn sources(&self) -> &[DefinitionSourceRef] {
        &self.sources
    }
    /// The optional internal-step lists supplied for this dependency.
    pub fn refinement_internals(&self) -> Option<&[CheckedRefinementInternal]> {
        self.refinement_internals.as_deref()
    }
}

/// A [`DependencyEntry`] in wire-packet shape: `identity`,
/// and its source references.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DependencyEntryWire {
    /// The library identity; non-empty.
    pub identity: String,
    /// The dependency's lock `sources`.
    pub sources: Vec<SourceRefWire>,
    /// The dependency lock's internal-step lists; omission supplies no list.
    pub refinement_internals: Option<Vec<CheckedRefinementInternal>>,
}

/// The plain `object_environment` member carried by a replay request.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ObjectEnvironmentRef {
    identity: fsl_semantics::model::observation::EnvironmentLabels,
}

impl ObjectEnvironmentRef {
    /// Construct the member from its two identity labels.
    pub fn new(identity: fsl_semantics::model::observation::EnvironmentLabels) -> Self {
        Self { identity }
    }

    /// The labels naming the document.
    pub fn identity(&self) -> &fsl_semantics::model::observation::EnvironmentLabels {
        &self.identity
    }

    /// The member in its canonical wire shape.
    pub fn to_value(&self) -> serde_json::Value {
        let labels = &self.identity;
        let mut identity = serde_json::Map::new();
        identity.insert(
            "authority".to_owned(),
            serde_json::Value::String(labels.authority.clone()),
        );
        identity.insert(
            "identity".to_owned(),
            serde_json::Value::String(labels.identity.clone()),
        );
        let mut member = serde_json::Map::new();
        member.insert("identity".to_owned(), serde_json::Value::Object(identity));
        serde_json::Value::Object(member)
    }
}

fn join_members(members: &[TargetMember]) -> String {
    members
        .iter()
        .map(|member| member.name())
        .collect::<Vec<_>>()
        .join(", ")
}

/// `fsl_replay::decode_replay_request`'s structured refusal.
///
/// An external caller cannot bypass byte measurement or provision admission.
///
/// ```compile_fail,E0432
/// use fsl_replay_base::request::{ByteProvision, ReplayRequest, ReplayRequestExt, ReplayRequestParts};
/// use ix_trace_rs::trace;
/// #[trace("FR-071-AC-5", "FR-071-AC-7")]
/// fn inject(mut parts: ReplayRequestParts) -> ReplayRequest {
///     parts.encoded_input_bytes = 0;
///     parts.byte_provision = ByteProvision::default();
///     ReplayRequest::from_decoded_parts(parts)
/// }
/// ```
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReplayRequestRefusal {
    /// The replay job differs from the request's original route or input allowance.
    #[error("invalid_runtime_input/invalid-value: replay route or limit differs from admission")]
    AdmissionMismatch,
    /// A field needed to construct the raw package input descriptor is absent
    /// or has the wrong JSON shape. This is not whole-package admission.
    #[error("invalid_package/{cause} at {pointer}: malformed replay package descriptor")]
    PackageMember {
        /// Request-relative RFC 6901 pointer of the descriptor member.
        pointer: String,
        /// The structural input condition.
        cause: PackageMemberCause,
    },
    /// A profile selection names a semantic profile outside the closed
    /// known set: catalog `unknown_profile`/`unsupported-selection`. It
    /// retains the supplied selection and the role it was supplied for, as
    /// that catalog row requires.
    #[error(
        "unknown_profile/unsupported-selection: semantic profile {:?} (value {:?}) is outside the closed set for role {required_role}",
        selection.profile(),
        selection.value()
    )]
    UnknownSemanticProfile {
        /// The supplied selection.
        selection: ProfileSelection,
        /// The role the selection was supplied for.
        required_role: &'static str,
    },
    /// The package reference names a source with no matching
    /// byte-provision entry (`missing_import`/`missing-selection`).
    #[error("missing_import/missing-selection: {named_by} names {requested} with no matching byte-provision entry")]
    IncompleteByteProvision {
        /// The requested source: its authority and identity.
        requested: String,
        /// Where the package reference names it.
        named_by: String,
    },
    /// The `backend` member is empty (`invalid_identifier`, ADR-013 O-19).
    #[error("invalid_identifier: the backend identity is empty")]
    EmptyBackendIdentity,
    /// A `dependencies` entry has an empty identity
    /// (`invalid_identifier`, FR-071-AC-9).
    #[error("invalid_identifier: dependencies entry {index} has an empty identity")]
    EmptyDependencySelection {
        /// The entry's position in `dependencies`.
        index: usize,
    },
    /// A `stage_limits` entry names no setting of FR-255's table, or names
    /// `replay.input_bytes` or `format.output_bytes`, which a request does not carry
    /// (`invalid_runtime_input`/`unknown-member`, FR-263 B2).
    #[error("invalid_runtime_input/unknown-member: stage_limits entry `{name}` is not a setting a request carries")]
    StageLimitEntry {
        /// The entry's name as the request wrote it.
        name: String,
    },
    /// FSpec FR-323 decode rule 1: the request carries none of the three
    /// replay target members
    /// (`invalid_runtime_input`/`missing-member` at `/replay`).
    #[error(
        "invalid_runtime_input/missing-member at /replay: the request carries no replay target"
    )]
    MissingReplayTarget,
    /// FSpec FR-323 decode rule 1: the request carries more than one replay
    /// target member, named in FR-323's order
    /// (`invalid_runtime_input`/`invalid-value` at the last one's pointer).
    #[error("invalid_runtime_input/invalid-value at {}: the request carries more than one replay target ({})", .members.last().map_or("/replay", |member| member.pointer()), join_members(.members))]
    ConflictingReplayTarget {
        /// The members present, in FR-323's order.
        members: Vec<TargetMember>,
    },
    /// FSpec FR-323 decode rule 1: a frame or state-clause request carries
    /// `arguments` (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/arguments`).
    #[error("invalid_runtime_input/unknown-member at /replay/arguments: a {target} request carries no arguments")]
    UnexpectedArguments {
        /// The request's target member.
        target: TargetMember,
    },
    /// FSpec FR-323 decode rule 1: a `function` request carries no
    /// `occurrence_key` (`invalid_runtime_input`/`missing-member` at
    /// `/replay/occurrence_key`).
    #[error("invalid_runtime_input/missing-member at /replay/occurrence_key: a function request carries no occurrence key")]
    MissingOccurrenceKey,
    /// FSpec FR-323 decode rule 1: a frame or state-clause request carries
    /// an occurrence key (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/occurrence_key`).
    #[error("invalid_runtime_input/unknown-member at /replay/occurrence_key: a {target} request carries no occurrence key")]
    UnexpectedOccurrenceKey {
        /// The request's target member.
        target: TargetMember,
    },
    /// A request carries `function_owner` without `function`
    /// (`invalid_runtime_input`/`unknown-member` at
    /// `/replay/function_owner`).
    #[error("invalid_runtime_input/unknown-member at /replay/function_owner: a function_owner names the owner of a `function` and the request carries none")]
    FunctionOwnerWithoutFunction,
    /// The request supplies an observed `over` binding for a function or
    /// frame target, which has no temporal clause binding.
    #[error("invalid_runtime_input/unknown-member at /replay/over: only a state-clause target accepts over")]
    UnexpectedOverBinding,
    /// A replay request supplies a certificate for a non-hybrid source.
    #[error("invalid_runtime_input/unknown-member at /replay/certificate: only a hybrid request carries a certificate")]
    UnexpectedCertificate,
    /// A hybrid replay request's certificate names a form other than
    /// `validated-witness`.
    #[error("invalid_runtime_input/invalid-value at /replay/certificate/type: hybrid replay accepts only a validated-witness certificate")]
    InvalidCertificateType,
    /// A model-graph request carries a generic target instead of selecting
    /// its claim from the evidence envelope identity.
    #[error("invalid_runtime_input/unknown-member at {pointer}: model-graph replay selects its claim from the evidence envelope", pointer = .member.map_or("/replay", TargetMember::pointer))]
    UnexpectedModelGraphTarget {
        /// The supplied target member, when present.
        member: Option<TargetMember>,
    },
    /// Function replay must carry matching, well-formed source and request
    /// invocation document identities; other targets carry neither.
    #[error("invalid_runtime_input/{cause} at {pointer}: function replay invocation identity is refused", cause = .cause.as_str())]
    InvocationIdentity {
        /// The exact member whose presence or value is refused.
        pointer: &'static str,
        /// The request member refusal category.
        cause: InvocationIdentityCause,
    },
    /// A function request must carry an observation identity selected by its
    /// source metadata; this wire source currently exposes no such metadata.
    /// Other target kinds cannot carry one (FSpec FR-207).
    #[error(
        "invalid_runtime_input/{cause_name} at {pointer}: function observation cannot be bound to source metadata",
        cause_name = .cause.as_str()
    )]
    ObservationIdentity {
        /// The exact member whose presence or value is refused.
        pointer: &'static str,
        /// The request member refusal category.
        cause: InvocationIdentityCause,
    },
    /// The source-selected invocation or snapshot identity is provisioned
    /// more than once with different raw bytes.
    #[error("identity_content_conflict/invalid-value at /replay/observation: selected source artifact has conflicting bytes")]
    IdentityContentConflict,
    /// The encoded request exceeds the configured reader bound.
    #[error(transparent)]
    BoundExceeded(#[from] BoundExceeded),
}

/// Why a function invocation or observation identity member is refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum InvocationIdentityCause {
    /// A required invocation reference is absent.
    Missing,
    /// A reference is malformed or conflicts with the other selection.
    Invalid,
    /// A non-function target carries an invocation reference.
    Unknown,
    /// The source does not expose an independently selected observation.
    SourceUnavailable,
}

impl InvocationIdentityCause {
    /// The stable catalog cause.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Missing => "missing-member",
            Self::Invalid => "invalid-value",
            Self::Unknown => "unknown-member",
            Self::SourceUnavailable => "invalid-value",
        }
    }
}

/// A structural field condition in a raw replay package descriptor.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageMemberCause {
    /// The required member is absent.
    #[error("missing-member")]
    Missing,
    /// The member has the wrong JSON kind.
    #[error("wrong-value-kind")]
    WrongKind,
    /// A function node records a `check_mode` other than the one its
    /// recompile gives (FR-098-AC-34).
    #[error("check-mode-mismatch")]
    CheckModeMismatch,
}

impl PackageMemberCause {
    /// The stable structural-input cause spelling.
    #[must_use]
    pub fn as_str(self) -> &'static str {
        match self {
            Self::Missing => "missing-member",
            Self::WrongKind => "wrong-value-kind",
            Self::CheckModeMismatch => "check-mode-mismatch",
        }
    }

    /// Every structural-input cause in catalog order.
    #[must_use]
    pub fn all() -> &'static [Self] {
        &[Self::Missing, Self::WrongKind, Self::CheckModeMismatch]
    }

    /// Resolve only a catalogued spelling.
    #[must_use]
    pub fn from_code(code: &str) -> Option<Self> {
        Self::all()
            .iter()
            .copied()
            .find(|cause| cause.as_str() == code)
    }
}

impl ReplayRequestRefusal {
    /// The catalog code of this refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::PackageMember { .. } => Code::InvalidPackage,
            Self::UnknownSemanticProfile { .. } => Code::UnknownProfile,
            Self::IncompleteByteProvision { .. } => Code::MissingImport,
            Self::EmptyDependencySelection { .. } | Self::EmptyBackendIdentity => {
                Code::InvalidIdentifier
            }
            Self::AdmissionMismatch
            | Self::StageLimitEntry { .. }
            | Self::MissingReplayTarget
            | Self::MissingOccurrenceKey
            | Self::FunctionOwnerWithoutFunction
            | Self::ConflictingReplayTarget { .. }
            | Self::UnexpectedArguments { .. }
            | Self::UnexpectedOccurrenceKey { .. }
            | Self::UnexpectedOverBinding
            | Self::UnexpectedCertificate
            | Self::InvalidCertificateType
            | Self::UnexpectedModelGraphTarget { .. } => Code::InvalidRuntimeInput,
            Self::IdentityContentConflict => Code::IdentityContentConflict,
            Self::InvocationIdentity { .. } | Self::ObservationIdentity { .. } => {
                Code::InvalidRuntimeInput
            }
            Self::BoundExceeded(_) => Code::StageLimitExceeded,
        }
    }

    /// The catalog cause tag of a replay-target refusal (FSpec FR-323 decode
    /// rule 1); `None` for every other refusal, whose text names its own.
    pub fn cause(&self) -> Option<&'static str> {
        match self {
            Self::PackageMember { cause, .. } => Some(cause.as_str()),
            Self::MissingReplayTarget | Self::MissingOccurrenceKey => Some("missing-member"),
            Self::ConflictingReplayTarget { .. } => Some("invalid-value"),
            Self::UnexpectedArguments { .. }
            | Self::UnexpectedOccurrenceKey { .. }
            | Self::FunctionOwnerWithoutFunction
            | Self::UnexpectedOverBinding
            | Self::UnexpectedCertificate
            | Self::UnexpectedModelGraphTarget { .. } => Some("unknown-member"),
            Self::InvalidCertificateType => Some("invalid-value"),
            Self::IncompleteByteProvision { .. } => Some("missing-selection"),
            Self::InvocationIdentity { cause, .. } => Some(cause.as_str()),
            Self::ObservationIdentity { cause, .. } => Some(cause.as_str()),
            Self::AdmissionMismatch | Self::IdentityContentConflict => Some("invalid-value"),
            _ => None,
        }
    }

    /// The RFC 6901 pointer of a replay-target refusal; `None` for every
    /// other refusal.
    pub fn pointer(&self) -> Option<&str> {
        match self {
            Self::PackageMember { pointer, .. } => Some(pointer),
            Self::MissingReplayTarget => Some("/replay"),
            Self::MissingOccurrenceKey => Some("/replay/occurrence_key"),
            Self::ConflictingReplayTarget { members } => {
                Some(members.last().map_or("/replay", |member| member.pointer()))
            }
            Self::UnexpectedArguments { .. } => Some("/replay/arguments"),
            Self::FunctionOwnerWithoutFunction => Some(crate::target::FUNCTION_OWNER_POINTER),
            Self::UnexpectedOccurrenceKey { .. } => Some("/replay/occurrence_key"),
            Self::UnexpectedOverBinding => Some("/replay/over"),
            Self::UnexpectedCertificate => Some("/replay/certificate"),
            Self::InvalidCertificateType => Some("/replay/certificate/type"),
            Self::UnexpectedModelGraphTarget { member } => {
                Some(member.map_or("/replay", TargetMember::pointer))
            }
            Self::InvocationIdentity { pointer, .. } => Some(pointer),
            Self::ObservationIdentity { pointer, .. } => Some(pointer),
            Self::IdentityContentConflict => Some("/replay/observation"),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
#[trace("NFR-141-AC-5")]
#[test]
fn package_documents_share_byte_provision_storage() {
    let provision = ByteProvision::admit(
        Vec::new(),
        vec![b"{}".to_vec()],
        std::iter::empty::<(String, &DefinitionSourceRef)>(),
    )
    .expect("a provision with no required source entries admits");

    let package = provision
        .package_documents()
        .next()
        .expect("a non-state document is a package document");
    assert!(Arc::ptr_eq(&package, &provision.documents[0]));
}
}
