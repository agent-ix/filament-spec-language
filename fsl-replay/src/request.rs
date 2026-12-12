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

use filament_exact::ScalarLimits;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::identity::{DeclaredDomain, DefinitionSourceRef, ProfileSelection, SourceRefWire};
pub(crate) use crate::limits::spine_limits::{ExternalPackageBytes, StageLimits};
use crate::target::{
    ModelSubjectTarget, ReplayOverBinding, ReplayTarget, ReplayTargetConversionRefusal,
    RequestTargetWire, TargetMember, TargetSelectionRefusal,
};
use crate::witness::ReplaySource;
use filament_semantic_value::supplied_stop::SuppliedLimits;
use filament_semantic_value::value_path::InvocationDocumentRef;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::BackendId;
use fsl_foundation::Code;
use fsl_foundation::SettingName;
use fsl_package_base::ObligationIdentity;
use fsl_semantics::library::LibraryName;

pub(crate) mod decoder;
mod package;
use filament_contract_model::CheckedRefinementInternal;
pub(crate) use package::FunctionRecord;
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

/// Test oracle for the settings the replay wire omits, independent of the
/// production eligibility predicate.
#[cfg(test)]
pub(crate) const REPLAY_WIRE_OMITTED_STAGE_LIMIT_NAMES: &[&str] = &[
    "replay.input_bytes",
    "format.output_bytes",
    "render.output_bytes",
    "export.output_bytes",
    "export.nodes",
    "export.work_units",
    "export_evidence.max_wall_time",
    "export_evidence.max_memory",
    "export_evidence.max_output",
    "export_evidence.max_artifact",
    "explore.states",
    "explore.transitions",
    "inspect.max_view_entries",
    "prepare.compile_work_units",
    "prepare.code_bytes",
    "progress.covered_positions",
    "simulation.max_steps",
    "expansion.max_candidates",
    "exact_prob.max_witness_paths",
    "exact_prob.max_clocks",
    "exact_prob.max_clock_scale",
    "exact_prob.max_clock_cap",
    "model_check.witness_samples",
    "model_check.max_walk_steps",
    "model_check.max_witness_set",
    "model_check.max_relation_tuples",
    "model_check.max_live_instances",
    "model_check.max_store_buffer",
    "model_check.max_messages",
    "temporal_evidence.formula_nodes",
    "temporal_evidence.instances",
    "temporal_evidence.positions",
    "temporal_evidence.valuations",
    "temporal_evidence.captures",
    "temporal_evidence.support",
    "temporal_evidence.history_span",
    "temporal_evidence.evaluation_steps",
    "temporal_evidence.lineage",
    "temporal_evidence.visited",
    "temporal_evidence.request_bytes",
    "temporal_evidence.result_bytes",
    "temporal_evidence.member_bytes",
    "monitor.max_window_values",
    "monitor.retained_positions",
    "monitor.retained_identities",
    "monitor.max_activations",
    "monitor.preparation_work_units",
    "monitor.preparation_storage",
    "generate.output_bytes",
    "generate.work_units",
    "exact_prob.max_states",
    "exact_prob.max_transitions",
    "exact_prob.max_automaton_states",
    "exact_prob.max_iterations",
    "exact_prob.precision_bits",
    "exact_prob.max_precision_bits",
    "exact_prob.max_rational_bits",
    "exact_prob.max_policy_iterations",
    "statistical.max_samples",
    "statistical.max_draws",
    "statistical.max_cycle_steps",
    "statistical.max_sample_steps",
    "zone_check.max_symbolic_states",
    "zone_check.max_symbolic_transitions",
    "zone_check.max_automaton_states",
    "zone_check.max_zone_bytes",
    "zone_check.max_check_work",
    "task_product.max_work",
    "analysis.retained_bytes",
    "certificate_check.max_certificate_edges",
    "certificate_check.max_certificate_bytes",
    "certificate_check.max_working_bytes",
    "certificate_check.max_rank",
    "schedule.max_demand_points",
    "hybrid.max_solver_steps",
    "hybrid.max_solver_time",
    "smt_encoding.max_constants",
    "smt_encoding.max_applications",
    "smt_encoding.max_monitor_atoms",
    "smt_encoding.max_monitor_states",
    "smt_encoding.max_candidates",
    "smt_encoding.max_script_bytes",
    "smt.max_solver_steps",
    "smt.max_solver_time",
    "plan_search.max_states",
    "plan_search.max_work",
    "plan_search.max_certificate_entries",
    "plan_search.max_check_work",
    "plan_search.max_state_key_bytes",
];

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

    /// Every named source occurrence, retaining duplicates until replay has
    /// resolved whether they bind the same selected observation artifact.
    pub(crate) fn entries(&self) -> impl Iterator<Item = (&str, &str, &[u8])> {
        self.entries.iter().map(|(authority, identity, bytes)| {
            (authority.as_str(), identity.as_str(), bytes.as_slice())
        })
    }

    /// The domain package and state documents the provision carries, each
    /// identified by what it declares (QC-1).
    pub(crate) fn documents(&self) -> impl Iterator<Item = &[u8]> {
        self.documents.iter().map(|bytes| bytes.as_slice())
    }

    /// The state documents among them, keyed by the reference each declares.
    pub(crate) fn snapshots(&self) -> fsl_semantics::model::observation::DocumentProvision {
        self.documents()
            .filter_map(|bytes| {
                fsl_semantics::model::observation::document_reference(bytes)
                    .map(|reference| (reference, bytes.to_vec()))
            })
            .collect()
    }

    /// The domain package documents among them: every document that is no
    /// state document.
    pub(crate) fn package_documents(&self) -> impl Iterator<Item = Arc<Vec<u8>>> + '_ {
        self.documents()
            .zip(&self.documents)
            .filter(|(bytes, _)| {
                fsl_semantics::model::observation::document_reference(bytes).is_none()
            })
            .map(|(_, bytes)| Arc::clone(bytes))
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

/// FR-071/ADR-013 O-26: the typed replay request. Every
/// recompilation input is reachable only through [`ByteProvision::get`].
#[derive(Clone, Debug)]
pub struct ReplayRequest {
    encoded_input_bytes: usize,
    package: ReplayPackage,
    package_name: String,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
    dependencies: Vec<DependencyEntry>,
    replay_target: Option<ReplayTarget>,
    model_subject_target: Option<ModelSubjectTarget>,
    over: Option<ReplayOverBinding>,
    source: ReplaySource,
    source_invocation: Option<InvocationDocumentRef>,
    invocation: Option<InvocationDocumentRef>,
    observation: Option<ObservationIdentity>,
    /// The `validated-witness` certificate supplied with a hybrid replay.
    hybrid_certificate: Option<serde_json::Value>,
    profile_selections: Vec<ProfileSelection>,
    obligation_identity: ObligationIdentity,
    backend: BackendId,
    state_environment: StateEnvironment,
    accounting_limits: ScalarLimits,
    stage_limits: StageLimits,
    supplied_limits: SuppliedLimits,
    object_environment: Option<ObjectEnvironmentRef>,
    declared_domains: Vec<DeclaredDomain>,
    byte_provision: ByteProvision,
    replay_limits: ReplayLimits,
}

/// Decoder-validated data passed to the request owner's constructor.
pub(crate) struct ReplayRequestParts {
    pub(crate) encoded_input_bytes: usize,
    pub(crate) package: ReplayPackage,
    pub(crate) package_name: String,
    pub(crate) sources: Vec<DefinitionSourceRef>,
    pub(crate) refinement_internals: Option<Vec<CheckedRefinementInternal>>,
    pub(crate) dependencies: Vec<DependencyEntry>,
    pub(crate) replay_target: Option<ReplayTarget>,
    pub(crate) model_subject_target: Option<ModelSubjectTarget>,
    pub(crate) over: Option<ReplayOverBinding>,
    pub(crate) source: ReplaySource,
    pub(crate) source_invocation: Option<InvocationDocumentRef>,
    pub(crate) invocation: Option<InvocationDocumentRef>,
    pub(crate) observation: Option<ObservationIdentity>,
    pub(crate) hybrid_certificate: Option<serde_json::Value>,
    pub(crate) profile_selections: Vec<ProfileSelection>,
    pub(crate) obligation_identity: ObligationIdentity,
    pub(crate) backend: BackendId,
    pub(crate) state_environment: StateEnvironment,
    pub(crate) accounting_limits: ScalarLimits,
    pub(crate) stage_limits: StageLimits,
    pub(crate) supplied_limits: SuppliedLimits,
    pub(crate) object_environment: Option<ObjectEnvironmentRef>,
    pub(crate) declared_domains: Vec<DeclaredDomain>,
    pub(crate) byte_provision: ByteProvision,
    pub(crate) replay_limits: ReplayLimits,
}

impl ReplayRequest {
    /// Construct the request after the upper decoder has checked its invariants.
    pub(crate) fn from_decoded_parts(parts: ReplayRequestParts) -> Self {
        Self {
            encoded_input_bytes: parts.encoded_input_bytes,
            package: parts.package,
            package_name: parts.package_name,
            sources: parts.sources,
            refinement_internals: parts.refinement_internals,
            dependencies: parts.dependencies,
            replay_target: parts.replay_target,
            model_subject_target: parts.model_subject_target,
            over: parts.over,
            source: parts.source,
            source_invocation: parts.source_invocation,
            invocation: parts.invocation,
            observation: parts.observation,
            hybrid_certificate: parts.hybrid_certificate,
            profile_selections: parts.profile_selections,
            obligation_identity: parts.obligation_identity,
            backend: parts.backend,
            state_environment: parts.state_environment,
            accounting_limits: parts.accounting_limits,
            stage_limits: parts.stage_limits,
            supplied_limits: parts.supplied_limits,
            object_environment: parts.object_environment,
            declared_domains: parts.declared_domains,
            byte_provision: parts.byte_provision,
            replay_limits: parts.replay_limits,
        }
    }

    /// Extend the original FR-071 measurement by the unique external package
    /// artifacts consumed after decode. Callers supply no root length here.
    pub(crate) fn check_external_package_bytes(
        &self,
        lengths: impl IntoIterator<Item = usize>,
    ) -> Result<(), ReplayRequestRefusal> {
        let actual = lengths
            .into_iter()
            .fold(self.encoded_input_bytes as u128, |total, length| {
                total.saturating_add(length as u128)
            });
        if actual > u128::from(self.replay_limits.input_bytes) {
            return Err(BoundExceeded {
                bound: self.replay_limits.input_bytes,
                actual,
            }
            .into());
        }
        Ok(())
    }

    /// The `replay.input_bytes` allowance a recompile charges each library
    /// package against as the package is emitted, so the bound refuses before
    /// the closure's later libraries and the root unit are compiled.
    pub(crate) fn external_package_allowance(&self) -> ExternalPackageBytes {
        ExternalPackageBytes {
            spent: self.encoded_input_bytes as u128,
            bound: self.replay_limits.input_bytes,
        }
    }

    /// The complete raw package retained for native admission before evaluation.
    pub fn package(&self) -> &ReplayPackage {
        &self.package
    }

    /// The request's input-size limit, retained from decode for every later
    /// recompilation of this request.
    pub fn limits(&self) -> ReplayLimits {
        self.replay_limits
    }

    /// The proved package lock's supplied internal-step lists.
    pub fn refinement_internals(&self) -> Option<&[CheckedRefinementInternal]> {
        self.refinement_internals.as_deref()
    }
    /// The package manifest's top-level name this request replays.
    pub fn package_name(&self) -> &str {
        &self.package_name
    }
    /// The package's declared source references.
    pub fn sources(&self) -> &[DefinitionSourceRef] {
        &self.sources
    }
    /// The package reference's `dependencies`, in request order (FSpec
    /// FR-323, ADR-015 D-4).
    pub fn dependencies(&self) -> &[DependencyEntry] {
        &self.dependencies
    }
    /// The replay target (FSpec FR-323), when this source selects through
    /// one. A model-graph request selects its claim from the evidence
    /// envelope identity. A present target is held as typed names only. No
    /// constructor or decoder on this type ever accepts a bare `&str` or
    /// `String` in a target position (FR-071-AC-3), and no `impl
    /// From<&str>`/`impl From<String>` exists that could satisfy one
    /// implicitly.
    pub fn replay_target(&self) -> Option<&ReplayTarget> {
        self.replay_target.as_ref()
    }

    /// The typed internal model selector, absent for external FR-323 replay.
    pub(crate) fn model_subject_target(&self) -> Option<&ModelSubjectTarget> {
        self.model_subject_target.as_ref()
    }
    /// The object selected for a temporal clause's `over` parameter, when
    /// this is an observed temporal replay request (FR-331).
    pub fn over(&self) -> Option<&ReplayOverBinding> {
        self.over.as_ref()
    }
    /// The replay source: a witness transcript, canonical inputs, or a typed
    /// observed-temporal or hybrid counterexample (FR-331).
    pub fn source(&self) -> &ReplaySource {
        &self.source
    }
    /// The certificate supplied with a hybrid replay, as the request wrote it.
    pub fn hybrid_certificate(&self) -> Option<&serde_json::Value> {
        self.hybrid_certificate.as_ref()
    }
    /// The semantic profile selections in effect for the proving run
    /// (ADR-013 O-25/QC-8: one of the #231 envelope members O-26 carries
    /// into the request). Each was validated against the closed known set
    /// at decode time.
    pub fn profile_selections(&self) -> &[ProfileSelection] {
        &self.profile_selections
    }
    /// The obligation this request replays: the ADR-013 O-09 obligation
    /// digest, as on the frame and state-clause paths (ADR-013 O-26).
    pub fn obligation_identity(&self) -> ObligationIdentity {
        self.obligation_identity.clone()
    }
    /// The backend that produced the originating counterexample.
    pub fn backend(&self) -> &BackendId {
        &self.backend
    }
    /// The scalar environment the replay starts from.
    pub fn state_environment(&self) -> &StateEnvironment {
        &self.state_environment
    }
    /// The accounting limits the replay run itself is charged against: the
    /// wire's `accounting_limits` with each counter its `stage_limits` names
    /// replaced by the entry (FR-255 Behavior 10).
    pub fn accounting_limits(&self) -> ScalarLimits {
        self.accounting_limits
    }
    /// The stage limits copied from the proving run, by setting.
    pub fn stage_limits(&self) -> &StageLimits {
        &self.stage_limits
    }

    /// The effective supplied-value helper ceilings (FSpec FR-323
    /// `limits.supplied`): the request's own, or each published default when
    /// the caller stated none. A defaulted request and one that states the
    /// defaults are the same request.
    pub fn supplied_limits(&self) -> SuppliedLimits {
        self.supplied_limits
    }
    /// The snapshot document that supplies the call's object environment
    /// (FR-071, FR-098), when the request names one. The request never
    /// reads it: the executor admits it by FR-106.
    pub fn object_environment(&self) -> Option<&ObjectEnvironmentRef> {
        self.object_environment.as_ref()
    }
    /// The declared domains of the proving run: the caller-substituted
    /// ADR-014 B-4 bounds the obligation was proved over (FR-071).
    pub fn declared_domains(&self) -> &[DeclaredDomain] {
        &self.declared_domains
    }
    /// The invocation reference selected by the replay source. This remains
    /// separate from the product request's selected invocation so source
    /// metadata survives minimization and request round trips.
    pub fn source_invocation(&self) -> Option<&InvocationDocumentRef> {
        self.source_invocation.as_ref()
    }
    /// The exact function invocation document selected by the product replay
    /// request. Decode requires it to equal the source-selected reference.
    pub fn invocation(&self) -> Option<&InvocationDocumentRef> {
        self.invocation.as_ref()
    }
    /// The independently selected observation identity for function parameter paths (FSpec FR-207).
    pub fn observation(&self) -> Option<&ObservationIdentity> {
        self.observation.as_ref()
    }
    /// The source-keyed byte provision. The only way to reach a
    /// recompilation input's bytes (FR-071-AC-2).
    pub fn byte_provision(&self) -> &ByteProvision {
        &self.byte_provision
    }
}

fn join_members(members: &[TargetMember]) -> String {
    members
        .iter()
        .map(|member| member.name())
        .collect::<Vec<_>>()
        .join(", ")
}

/// [`crate::decode_replay_request`]'s structured refusal.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ReplayRequestRefusal {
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
            Self::StageLimitEntry { .. }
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
            Self::IdentityContentConflict => Some("invalid-value"),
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
