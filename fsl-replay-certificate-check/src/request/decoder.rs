// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request wire decoding and upper-layer replay entry adapters.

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
pub(crate) fn decoded_dependency(
    identity: LibraryName,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
) -> DependencyEntry {
    DependencyEntry {
        identity,
        sources,
        refinement_internals,
    }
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

use super::*;
use filament_contract_model::CheckedRefinementInternal;
use fsl_replay_base::identity::DefinitionSourceRefExt as _;
use fsl_replay_base::limits::spine_limits::StageLimitsExt as _;
use fsl_replay_base::request::package;
use fsl_replay_base::request::package::ReplayPackageExt as _;
use fsl_replay_base::request::ByteProvisionExt as _;
use fsl_replay_base::result::ReplaySourceExt as _;
use fsl_replay_base::target::ReplayTargetMembersExt as _;
use std::collections::BTreeMap;

use filament_exact::ValueLimits;

use crate::bounds::{BoundExceeded, ReplayLimits};
use crate::identity::{DeclaredDomain, DefinitionSourceRef, ProfileSelection, SourceRefWire};
use crate::target::{
    ModelSubjectTarget, ReplayOverBinding, ReplayTarget, ReplayTargetConversionRefusal,
    RequestTargetWire, TargetMember, TargetSelectionRefusal,
};
use filament_semantic_value::supplied_stop::SuppliedLimits;
use filament_semantic_value::value_path::InvocationDocumentRef;
use filament_semantic_value::value_path::ObservationIdentity;
use fsl_foundation::BackendId;
use fsl_foundation::Setting;
use fsl_package_base::ObligationIdentity;
use fsl_replay_base::result::ReplaySource;
use fsl_semantics::library::LibraryName;
use ix_trace_rs::implements;

fn capacity_stop(len: usize, element_size: usize) -> filament_exact::Stop {
    filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
        requested: filament_exact::Needed::from_size(
            (len as u128).saturating_mul(element_size as u128),
        ),
    })
}

fn json_string_bytes(value: &str) -> usize {
    2 + value
        .chars()
        .map(|character| match character {
            '\"' | '\\' | '\u{8}' | '\u{c}' | '\n' | '\r' | '\t' => 2,
            '\u{0}'..='\u{1f}' => 6,
            other => other.len_utf8(),
        })
        .sum::<usize>()
}

fn json_encoded_bytes(
    value: &serde_json::Value,
    bounds: &filament_exact::Bounds,
) -> Result<usize, filament_exact::Stop> {
    bounds.poll()?;
    Ok(match value {
        serde_json::Value::Null => 4,
        serde_json::Value::Bool(true) => 4,
        serde_json::Value::Bool(false) => 5,
        serde_json::Value::Number(number) => number.to_string().len(),
        serde_json::Value::String(text) => json_string_bytes(text),
        serde_json::Value::Array(values) => {
            let mut bytes = 2usize.saturating_add(values.len().saturating_sub(1));
            for item in values {
                bytes = bytes.saturating_add(json_encoded_bytes(item, bounds)?);
            }
            bytes
        }
        serde_json::Value::Object(values) => {
            let mut bytes = 2usize.saturating_add(values.len().saturating_sub(1));
            for (key, item) in values {
                bytes = bytes
                    .saturating_add(json_string_bytes(key))
                    .saturating_add(1)
                    .saturating_add(json_encoded_bytes(item, bounds)?);
            }
            bytes
        }
    })
}

fn json_retained_slots(
    value: &serde_json::Value,
    bounds: &filament_exact::Bounds,
) -> Result<u128, filament_exact::Stop> {
    bounds.poll()?;
    let mut bytes = std::mem::size_of::<serde_json::Value>() as u128;
    match value {
        serde_json::Value::Array(values) => {
            bytes = bytes.saturating_add(
                (values.len() as u128)
                    .saturating_mul(std::mem::size_of::<serde_json::Value>() as u128),
            );
            for item in values {
                bytes = bytes.saturating_add(json_retained_slots(item, bounds)?);
            }
        }
        serde_json::Value::Object(values) => {
            let map_entry = std::mem::size_of::<(String, serde_json::Value)>()
                .saturating_add(3 * std::mem::size_of::<usize>());
            bytes = bytes.saturating_add((values.len() as u128).saturating_mul(map_entry as u128));
            for item in values.values() {
                bytes = bytes.saturating_add(json_retained_slots(item, bounds)?);
            }
        }
        _ => {}
    }
    Ok(bytes)
}

impl ReplayRequestWire {
    /// A fixture copy that rechecks every declared proof bound under test limits.
    ///
    /// The source stays shared through its immutable `Arc`; all other plain
    /// wire fields are copied as retained request data.
    ///
    /// ```no_run
    /// use fsl_replay_certificate_check::request::decoder::ReplayRequestWire;
    /// # let request: ReplayRequestWire = todo!();
    /// let _copy = request.fixture_copy();
    /// ```
    #[cfg(any(test, feature = "test-support"))]
    #[track_caller]
    pub fn fixture_copy(&self) -> Self {
        let context = fsl_replay_base::test_support::FixtureContext::new();
        self.copy_after_admission(context.bounds(), context.storage())
            .unwrap_or_else(|stop| {
                panic!("fixture replay request proof bounds copy within limits: {stop:?}")
            })
    }

    fn copy_after_admission(
        &self,
        bounds: &filament_exact::Bounds,
        storage: &filament_exact::StorageBudget,
    ) -> Result<Self, filament_exact::Stop> {
        bounds.poll()?;
        let mut profile_selections = Vec::new();
        profile_selections
            .try_reserve_exact(self.profile_selections.len())
            .map_err(|_| {
                capacity_stop(
                    self.profile_selections.len(),
                    std::mem::size_of::<ProfileSelection>(),
                )
            })?;
        for selection in &self.profile_selections {
            bounds.poll()?;
            profile_selections.push(selection.clone());
        }
        let mut dependencies = Vec::new();
        dependencies
            .try_reserve_exact(self.dependencies.len())
            .map_err(|_| {
                capacity_stop(
                    self.dependencies.len(),
                    std::mem::size_of::<DependencyEntryWire>(),
                )
            })?;
        for dependency in &self.dependencies {
            bounds.poll()?;
            dependencies.push(dependency.clone());
        }
        let mut byte_provision = Vec::new();
        byte_provision
            .try_reserve_exact(self.byte_provision.len())
            .map_err(|_| {
                capacity_stop(
                    self.byte_provision.len(),
                    std::mem::size_of::<(String, String, Vec<u8>)>(),
                )
            })?;
        for entry in &self.byte_provision {
            bounds.poll()?;
            byte_provision.push(entry.clone());
        }
        let mut documents = Vec::new();
        documents
            .try_reserve_exact(self.documents.len())
            .map_err(|_| capacity_stop(self.documents.len(), std::mem::size_of::<Vec<u8>>()))?;
        for document in &self.documents {
            bounds.poll()?;
            documents.push(document.clone());
        }
        let mut declared_domains = Vec::new();
        declared_domains
            .try_reserve_exact(self.declared_domains.len())
            .map_err(|_| {
                capacity_stop(
                    self.declared_domains.len(),
                    std::mem::size_of::<DeclaredDomain>(),
                )
            })?;
        for domain in &self.declared_domains {
            bounds.poll()?;
            declared_domains.push(domain.checked_copy(bounds, storage)?);
        }
        bounds.poll()?;
        Ok(Self {
            package: self.package.clone(),
            profile_selections,
            dependencies,
            replay_target: self.replay_target.clone(),
            source: std::sync::Arc::clone(&self.source),
            invocation: self.invocation.clone(),
            observation: self.observation.clone(),
            source_invocation: self.source_invocation.clone(),
            certificate: self.certificate.clone(),
            obligation_identity: self.obligation_identity.clone(),
            backend: self.backend.clone(),
            state_environment: self.state_environment.clone(),
            value_limits: self.value_limits,
            stage_limits: self.stage_limits.clone(),
            supplied_limits: self.supplied_limits,
            object_environment: self.object_environment.clone(),
            declared_domains,
            byte_provision,
            documents,
        })
    }

    /// The checked package's identity and document-type contract version.
    #[implements("FR-404-AC-2", "FR-404-AC-5")]
    pub fn package_id(&self) -> Result<crate::identity::PackageId, ReplayRequestRefusal> {
        self.package.package_id()
    }

    /// The value limits the replay runs under and any identity binds
    /// (FR-255 Behavior 10): `value_limits` with each counter a
    /// `stage_limits` entry names replaced by the entry's bound. Computed
    /// here once; [`ReplayRequest::value_limits`] returns it, so the
    /// split between the two members never reaches a claim.
    pub fn effective_value_limits(&self) -> ValueLimits {
        <filament_exact::ValueLimits as fsl_replay_base::limits::ValueLimitsExt>::with_entries(
            self.value_limits,
            self.stage_limits.iter().filter_map(|(name, bound)| {
                Setting::from_name(name).map(|setting| (setting, *bound))
            }),
        )
    }
}

/// The in-process shape `decode_replay_request` reads: the FR-323
/// members (`package`, `selection`, `state_environment`, `limits`,
/// `replay`) plus the QC-1 byte provision. It is never read from bytes, so
/// its complete raw package retains its own contract version. Decoding this
/// input descriptor does not grant native package authority.
pub struct ReplayRequestWire {
    /// The complete raw checked-package document, admitted natively before replay.
    pub package: ReplayPackage,
    /// The semantic profile selections; each must name a known profile.
    pub profile_selections: Vec<ProfileSelection>,
    /// The package reference's `dependencies`, one per entry of the proved
    /// package's `dependency_selections`.
    pub dependencies: Vec<DependencyEntryWire>,
    /// The replay target: the FSpec FR-323 target members, exactly one of
    /// which a decodable request carries.
    pub replay_target: RequestTargetWire,
    /// The replay source: a witness transcript, canonical inputs, or a typed
    /// observed-temporal or hybrid counterexample (FR-331).
    pub source: std::sync::Arc<ReplaySource>,
    /// The exact function invocation document selected by the replay request
    /// (FSpec FR-323). It is required for every function target, including
    /// ClaimFree, and forbidden for other target kinds.
    pub invocation: Option<InvocationDocumentRef>,
    /// The caller-selected observation identity for a function replay target (FSpec FR-207).
    pub observation: Option<ObservationIdentity>,
    /// The independently selected invocation identity carried by a
    /// Witness/Input source; it must equal `invocation`. ClaimFree has no
    /// source invocation member.
    pub source_invocation: Option<InvocationDocumentRef>,
    /// The `validated-witness` certificate accompanying a hybrid replay (FSpec
    /// FR-652); a request of another source refuses it at `/replay/certificate`.
    pub certificate: Option<serde_json::Value>,
    /// The obligation this request replays.
    pub obligation_identity: ObligationIdentity,
    /// The provider identity of the backend that produced the originating
    /// counterexample (ADR-013 O-19: the identity string alone).
    pub backend: String,
    /// The scalar environment the replay starts from.
    pub state_environment: StateEnvironment,
    /// The value limits the replay run itself is charged against.
    pub value_limits: ValueLimits,
    /// The stage limits copied from the proving run: setting name (FR-255)
    /// to bound. Decode refuses a name that is no setting of either table,
    /// and `replay.input_bytes` or `format.output_bytes`. A name that is a value counter
    /// replaces that counter of `value_limits`.
    pub stage_limits: BTreeMap<String, u64>,
    /// The supplied-value helper ceilings (FSpec FR-323 `limits.supplied`),
    /// not a stage setting. `None` is a caller who stated none: each ceiling
    /// resolves to its published default before the request is read, so the
    /// request is the same one a caller stating those defaults makes. A
    /// wire object that names only one ceiling, an unknown member or a
    /// value past `u64` never reaches here: see `read_supplied_limits`.
    pub supplied_limits: Option<SuppliedLimits>,
    /// The snapshot document that supplies the call's object environment
    /// (FR-071), or `None` for a request that supplies none.
    pub object_environment: Option<ObjectEnvironmentRef>,
    /// The declared domains of the proving run: the caller-substituted
    /// ADR-014 B-4 bounds the obligation was proved over.
    pub declared_domains: Vec<DeclaredDomain>,
    /// `(authority, identity, raw bytes)` per source entry.
    pub byte_provision: Vec<(String, String, Vec<u8>)>,
    /// The domain package and state documents, each identified by what it
    /// declares.
    pub documents: Vec<Vec<u8>>,
}

const KNOWN_SEMANTIC_PROFILES: &[&str] = &["filament.profile.v1"];
/// The role a semantic-profile selection fills in a replay request.
const SEMANTIC_PROFILE_ROLE: &str = "replay.semantic_profile_selections";

/// FSpec FR-323 decode rule 1 over a request's target: exactly one target
/// member, and `arguments` or an occurrence key only on a function request.
fn decode_target(wire: RequestTargetWire) -> Result<ReplayTarget, ReplayRequestRefusal> {
    let RequestTargetWire {
        members,
        arguments,
        occurrence_key,
        over: _,
    } = wire;
    let target = members.select().map_err(|refusal| match refusal {
        TargetSelectionRefusal::Missing => ReplayRequestRefusal::MissingReplayTarget,
        TargetSelectionRefusal::Conflicting { members } => {
            ReplayRequestRefusal::ConflictingReplayTarget { members }
        }
        TargetSelectionRefusal::OwnerWithoutFunction => {
            ReplayRequestRefusal::FunctionOwnerWithoutFunction
        }
    })?;
    let member = target
        .member()
        .map_err(|_| ReplayRequestRefusal::MissingReplayTarget)?;
    if member == TargetMember::Function {
        let Some(key) = occurrence_key else {
            return Err(ReplayRequestRefusal::MissingOccurrenceKey);
        };
        return Ok(match target {
            ReplayTarget::Declaration {
                kind, name, owner, ..
            } => ReplayTarget::Declaration {
                kind,
                name,
                owner,
                occurrence_key: Some(key),
            },
            other @ (ReplayTarget::FrameOperation(_) | ReplayTarget::ModelSubject(_)) => other,
        });
    }
    if arguments {
        return Err(ReplayRequestRefusal::UnexpectedArguments { target: member });
    }
    if occurrence_key.is_some() {
        return Err(ReplayRequestRefusal::UnexpectedOccurrenceKey { target: member });
    }
    Ok(target)
}

/// The reader's own measurement of `wire`'s encoded size (FR-071-AC-7): the
/// sum of every variable-length member's own byte length -- the
/// byte-provision entries' actual raw bytes among them -- never a
/// caller-declared number a request could understate to launder an
/// oversized byte provision past the bound (B3).
#[implements("FR-071-AC-7")]
pub(super) fn measured_encoded_bytes(
    wire: &ReplayRequestWire,
) -> Result<usize, filament_exact::Stop> {
    // The no-context decode measures under the wire's own serde bounds.
    let (bounds, storage) = fsl_replay_base::shared_wire::serde_context();
    measured_encoded_bytes_with(wire, bounds, storage)
}

#[implements("FR-071-AC-35", "FR-121-AC-40", "FR-121-AC-43")]
pub(crate) fn measured_encoded_bytes_with(
    wire: &ReplayRequestWire,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<usize, filament_exact::Stop> {
    let poll = || bounds.poll();
    poll()?;
    let mut bytes = 0usize;
    let mut add = |length| {
        poll()?;
        bytes = bytes.saturating_add(length);
        Ok::<_, filament_exact::Stop>(())
    };
    add(wire.package.bytes().len())?;
    if let Some(certificate) = &wire.certificate {
        add(json_encoded_bytes(certificate, bounds)?)?;
    }
    for selection in &wire.profile_selections {
        add(selection.profile().len())?;
        add(selection.value().len())?;
    }
    for name in wire.stage_limits.keys() {
        add(name.len())?;
        add(std::mem::size_of::<u64>())?;
    }
    for entry in &wire.dependencies {
        add(entry.identity.len())?;
        for source in &entry.sources {
            add(DefinitionSourceRef::wire_len(source))?;
        }
        if let Some(rows) = &entry.refinement_internals {
            for row in rows {
                // Typed sequence slots also bound empty names and entries;
                // no serialization or retained clone is needed to count them.
                add(std::mem::size_of::<CheckedRefinementInternal>())?;
                add(row.refinement.len())?;
                for internal in &row.internal {
                    add(std::mem::size_of::<Box<str>>())?;
                    add(internal.len())?;
                }
            }
        }
    }
    add(wire.replay_target.members.measured_bytes())?;
    if let Some(over) = &wire.replay_target.over {
        add(over.population.as_str().len())?;
        add(over.key.len())?;
    }
    add(wire.backend.len())?;
    for (name, value) in wire.state_environment.entries() {
        add(name.len())?;
        add(value.len())?;
    }
    for (authority, identity, value) in &wire.byte_provision {
        add(authority.len())?;
        add(identity.len())?;
        add(value.len())?;
    }
    for document in &wire.documents {
        add(document.len())?;
    }
    for declared in &wire.declared_domains {
        add(crate::witness::finite_bound_bytes(declared.bound()))?;
    }
    for reference in [&wire.source_invocation, &wire.invocation]
        .into_iter()
        .flatten()
    {
        add(reference.authority.len())?;
        add(reference.identity.len())?;
        add(reference.revision_namespace.len())?;
        add(reference.revision.len())?;
    }
    if let Some(observation) = &wire.observation {
        add(observation.authority.len())?;
        add(observation.identity.len())?;
    }
    if let Some(environment) = &wire.object_environment {
        let labels = environment.identity();
        add(labels.authority.len())?;
        add(labels.identity.len())?;
    }
    Ok(bytes.saturating_add(wire.source.measured_bytes(bounds, storage)?))
}

/// Measure retained allocation bytes separately from encoded input bytes.
/// Empty rows still allocate collection slots and must be charged to the
/// caller's storage ledger.
fn measured_retained_bytes_with(
    wire: &ReplayRequestWire,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<u64, filament_exact::Stop> {
    let payload = measured_encoded_bytes_with(wire, bounds, storage)? as u128;
    let mut slots = 0u128;
    if let Some(certificate) = &wire.certificate {
        slots = slots.saturating_add(json_retained_slots(certificate, bounds)?);
    }
    let mut add_slots = |len: usize, element_size: usize| -> Result<(), filament_exact::Stop> {
        bounds.poll()?;
        slots = slots.saturating_add((len as u128).saturating_mul(element_size as u128));
        Ok(())
    };
    add_slots(
        wire.profile_selections.len(),
        std::mem::size_of::<ProfileSelection>(),
    )?;
    add_slots(
        wire.dependencies.len(),
        std::mem::size_of::<DependencyEntryWire>(),
    )?;
    add_slots(
        wire.byte_provision.len(),
        std::mem::size_of::<(String, String, Vec<u8>)>(),
    )?;
    add_slots(wire.documents.len(), std::mem::size_of::<Vec<u8>>())?;
    add_slots(
        wire.declared_domains.len(),
        std::mem::size_of::<DeclaredDomain>(),
    )?;
    add_slots(
        wire.state_environment.entries().len(),
        std::mem::size_of::<(String, String)>(),
    )?;
    add_slots(
        wire.stage_limits.len(),
        std::mem::size_of::<(String, u64)>() + 3 * std::mem::size_of::<usize>(),
    )?;
    for dependency in &wire.dependencies {
        add_slots(
            dependency.sources.len(),
            std::mem::size_of::<SourceRefWire>(),
        )?;
        if let Some(rows) = &dependency.refinement_internals {
            add_slots(rows.len(), std::mem::size_of::<CheckedRefinementInternal>())?;
            for row in rows {
                add_slots(row.internal.len(), std::mem::size_of::<Box<str>>())?;
            }
        }
    }
    u64::try_from(payload.saturating_add(slots)).map_err(|_| {
        filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
            requested: filament_exact::Needed::Unrepresentable,
        })
    })
}
/// FR-071/ADR-013 O-26: the admitted replay request. Every
/// recompilation input is reachable only through [`ByteProvision::get`].
///
/// ```compile_fail,E0616
/// use fsl_replay_certificate_check::request::ReplayRequest;
/// use ix_trace_rs::trace;
/// #[trace("FR-071-AC-7")]
/// fn reset(mut request: ReplayRequest) {
///     request.encoded_input_bytes = 0;
/// }
/// ```
#[derive(Debug)]
pub struct ReplayRequest {
    admission: std::sync::Arc<()>,
    provision: Provision,
    encoded_input_bytes: usize,
    package: ReplayPackage,
    package_name: String,
    sources: Vec<DefinitionSourceRef>,
    refinement_internals: Option<Vec<CheckedRefinementInternal>>,
    dependencies: Vec<DependencyEntry>,
    replay_target: Option<ReplayTarget>,
    model_subject_target: Option<ModelSubjectTarget>,
    over: Option<ReplayOverBinding>,
    source: std::sync::Arc<ReplaySource>,
    source_invocation: Option<InvocationDocumentRef>,
    invocation: Option<InvocationDocumentRef>,
    observation: Option<ObservationIdentity>,
    /// The `validated-witness` certificate supplied with a hybrid replay.
    hybrid_certificate: Option<serde_json::Value>,
    profile_selections: Vec<ProfileSelection>,
    obligation_identity: ObligationIdentity,
    backend: BackendId,
    state_environment: StateEnvironment,
    value_limits: ValueLimits,
    stage_limits: StageLimits,
    supplied_limits: SuppliedLimits,
    object_environment: Option<ObjectEnvironmentRef>,
    declared_domains: Vec<DeclaredDomain>,
    byte_provision: ByteProvision,
    replay_limits: ReplayLimits,
    _wire_storage: Option<filament_exact::StorageLease>,
}

impl ReplayRequest {
    pub(crate) fn encoded_input_bytes(&self) -> usize {
        self.encoded_input_bytes
    }
    /// Only clones of this particular admission share its compilation.
    pub(crate) fn admission(&self) -> &std::sync::Arc<()> {
        &self.admission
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
    /// The value limits the replay run itself is charged against: the
    /// wire's `value_limits` with each counter its `stage_limits` names
    /// replaced by the entry (FR-255 Behavior 10).
    pub fn value_limits(&self) -> ValueLimits {
        self.value_limits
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

    /// Recheck the job after its cancellation poll, before either route consumes inputs.
    #[implements("FR-071-AC-5", "FR-071-AC-7")]
    pub fn validate_execution(
        &self,
        limits: ReplayLimits,
        package_route: bool,
    ) -> Result<(), ReplayRequestRefusal> {
        BoundExceeded::check(self.encoded_input_bytes, limits)?;
        if self.replay_limits != limits || (self.provision == Provision::Documents) != package_route
        {
            return Err(ReplayRequestRefusal::AdmissionMismatch);
        }
        Ok(())
    }

    /// Include external artifact bytes against the original input bound.
    pub fn check_external_package_bytes(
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
    pub(crate) fn model_subject_target(&self) -> Option<&ModelSubjectTarget> {
        self.model_subject_target.as_ref()
    }
}

/// Start a ledger from this decoder's measured request and its own limit.
#[implements("FR-071-AC-7")]
pub(crate) fn external_package_allowance(
    encoded_input_bytes: usize,
    replay_limits: ReplayLimits,
) -> impl Fn(usize) -> Result<(), fsl_foundation::diagnostic::LimitExceeded> {
    let spent = std::cell::Cell::new(encoded_input_bytes as u128);
    let bound = replay_limits.input_bytes;
    move |length| {
        let total = spent.get().saturating_add(length as u128);
        spent.set(total);
        if total > u128::from(bound) {
            return Err(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::ReplayInputBytes,
                bound,
                total,
            ));
        }
        Ok(())
    }
}

/// Which sources a decoded request's byte provision must cover.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Provision {
    /// Every source the package and its dependencies name (FR-071-AC-5).
    Sources,
    /// None: the replay reads the package bytes alone (FR-850).
    Documents,
}

/// Decode a request from `wire`. The size-bound and semantic-profile
/// checks happen before the byte provision or package reference is read
/// at all: no package lookup or byte-provision access is observed
/// before either refusal.
#[implements("FR-071-AC-33")]
pub fn decode(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    decode_with(wire, limits, Provision::Sources)
}

/// Decode a request while retaining its measured input against the caller's
/// bounds and shared storage ledger.
#[implements("FR-071-AC-7", "FR-255-AC-8")]
pub fn decode_with_owner(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    decode_with_target(
        wire,
        limits,
        Provision::Sources,
        None,
        Some((bounds, storage)),
        None,
    )
}

/// Admit a borrowed wire's size before making a bounded owned copy, then
/// decode that copy against the same caller owner.
#[implements("FR-071-AC-7", "FR-255-AC-8")]
pub fn decode_borrowed_with_owner(
    wire: &ReplayRequestWire,
    limits: ReplayLimits,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    let measured = measured_encoded_bytes_with(wire, bounds, storage)?;
    BoundExceeded::check(measured, limits)?;
    bounds.poll()?;
    let copy_bytes = measured_retained_bytes_with(wire, bounds, storage)?;
    let copy_storage = storage.reserve(copy_bytes)?;
    let owned = wire.copy_after_admission(bounds, storage)?;
    let decoded = decode_with_target(
        owned,
        limits,
        Provision::Sources,
        None,
        Some((bounds, storage)),
        Some(copy_storage),
    )?;
    Ok(decoded)
}

/// FR-850, FR-940: `decode_replay_request` for a replay over checked package
/// bytes. The request's documents supply package inputs; source entries do
/// not resolve or compile package sources, but remain available for the
/// function-source observation admission selected by FR-197.
#[implements("FR-850-AC-1", "FR-940-AC-1")]
pub fn decode_package_route(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    decode_with(wire, limits, Provision::Documents)
}

/// Decode the shared request members for an internal typed model replay.
/// This path is constructed in process and never decodes FR-323 JSON.
#[implements("FR-071-AC-34")]
pub(crate) fn decode_model_subject(
    wire: ReplayRequestWire,
    target: ModelSubjectTarget,
    limits: ReplayLimits,
    package_route: bool,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    let expected_model = fsl_package_base::obligation_identity::ModelIdentity::new(
        target.model_root().package().to_owned(),
    );
    if wire.obligation_identity.node() != target.model_root()
        || wire.obligation_identity.model() != Some(&expected_model)
        || wire.obligation_identity.ordinal() != 0
    {
        return Err(ReplayRequestRefusal::MissingReplayTarget);
    }
    decode_with_target(
        wire,
        limits,
        if package_route {
            Provision::Documents
        } else {
            Provision::Sources
        },
        Some(target),
        None,
        None,
    )
}

#[ix_trace_rs::string_edge]
#[implements("FR-071-AC-33")]
fn decode_with(
    wire: ReplayRequestWire,
    limits: ReplayLimits,
    provision: Provision,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    decode_with_target(wire, limits, provision, None, None, None)
}

#[implements("FR-071-AC-33", "FR-071-AC-34")]
#[implements("FR-255-AC-49", "FSpec-FR-461-AC-16")]
#[implements("FR-121-AC-44")]
/// Shared native target/profile admission without consuming or rewriting the wire.
pub(crate) fn validate_wire_target(
    wire: &ReplayRequestWire,
    model_subject_target: Option<&ModelSubjectTarget>,
) -> Result<(Option<ReplayTarget>, Option<ReplayOverBinding>), ReplayRequestRefusal> {
    if let Some(certificate) = &wire.certificate {
        if !matches!(&*wire.source, ReplaySource::Hybrid(_))
            || wire.replay_target.members.state_clause.is_none()
        {
            return Err(ReplayRequestRefusal::UnexpectedCertificate);
        }
        if certificate.get("type").and_then(serde_json::Value::as_str) != Some("validated-witness")
        {
            return Err(ReplayRequestRefusal::InvalidCertificateType);
        }
    }
    // FSpec FR-323 decode rule 1: before any byte-provision rule.
    let (replay_target, over) = if model_subject_target.is_some() {
        if wire.replay_target != RequestTargetWire::default()
            || wire.invocation.is_some()
            || wire.observation.is_some()
            || wire.source_invocation.is_some()
            || !matches!(&*wire.source, ReplaySource::ModelTrace)
        {
            return Err(ReplayRequestRefusal::MissingReplayTarget);
        }
        (None, None)
    } else if matches!(&*wire.source, ReplaySource::ModelTrace) {
        return Err(ReplayRequestRefusal::MissingReplayTarget);
    } else if matches!(
        &*wire.source,
        ReplaySource::ModelGraph(_) | ReplaySource::ProtocolAnalysis(_)
    ) {
        let target = wire.replay_target.clone();
        let member = if target.members.function.is_some() {
            Some(TargetMember::Function)
        } else if target.members.frame_operation.is_some() {
            Some(TargetMember::FrameOperation)
        } else if target.members.state_clause.is_some() {
            Some(TargetMember::StateClause)
        } else {
            None
        };
        if member.is_some()
            || target.arguments
            || target.occurrence_key.is_some()
            || target.over.is_some()
        {
            return Err(ReplayRequestRefusal::UnexpectedModelGraphTarget { member });
        }
        (None, None)
    } else {
        let over = wire.replay_target.over.clone();
        let replay_target = decode_target(wire.replay_target.clone())?;
        if matches!(&*wire.source, ReplaySource::Hybrid(_))
            && (replay_target.member() != Ok(TargetMember::StateClause)
                || replay_target.occurrence_key().is_some()
                || over.is_some())
        {
            return Err(ReplayRequestRefusal::UnexpectedModelGraphTarget {
                member: replay_target.member().ok(),
            });
        }
        if over.is_some() && replay_target.member() != Ok(TargetMember::StateClause) {
            return Err(ReplayRequestRefusal::UnexpectedOverBinding);
        }
        (Some(replay_target), over)
    };
    let function_target = replay_target
        .as_ref()
        .is_some_and(|target| target.member() == Ok(TargetMember::Function));
    if function_target {
        let Some(observation) = wire.observation.as_ref() else {
            return Err(ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: InvocationIdentityCause::Missing,
            });
        };
        if observation.authority.is_empty() || observation.identity.is_empty() {
            return Err(ReplayRequestRefusal::ObservationIdentity {
                pointer: "/replay/observation",
                cause: InvocationIdentityCause::Invalid,
            });
        }
    } else if wire.observation.is_some() {
        return Err(ReplayRequestRefusal::ObservationIdentity {
            pointer: "/replay/observation",
            cause: InvocationIdentityCause::Unknown,
        });
    }
    let source_selects_invocation = matches!(
        &*wire.source,
        ReplaySource::Witness(_) | ReplaySource::Input(_)
    );
    if function_target {
        if source_selects_invocation {
            let Some(source) = wire.source_invocation.as_ref() else {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/source/invocation",
                    cause: InvocationIdentityCause::Missing,
                });
            };
            if !source.is_named() {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/source/invocation",
                    cause: InvocationIdentityCause::Invalid,
                });
            }
            let Some(request) = wire.invocation.as_ref() else {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/invocation",
                    cause: InvocationIdentityCause::Missing,
                });
            };
            if !request.is_named() || request != source {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/invocation",
                    cause: InvocationIdentityCause::Invalid,
                });
            }
        } else {
            if wire.source_invocation.is_some() {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/source/invocation",
                    cause: InvocationIdentityCause::Unknown,
                });
            }
            let Some(request) = wire.invocation.as_ref() else {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/invocation",
                    cause: InvocationIdentityCause::Missing,
                });
            };
            if !request.is_named() {
                return Err(ReplayRequestRefusal::InvocationIdentity {
                    pointer: "/replay/invocation",
                    cause: InvocationIdentityCause::Invalid,
                });
            }
        }
    } else if wire.source_invocation.is_some() {
        return Err(ReplayRequestRefusal::InvocationIdentity {
            pointer: "/replay/source/invocation",
            cause: InvocationIdentityCause::Unknown,
        });
    } else if wire.invocation.is_some() {
        return Err(ReplayRequestRefusal::InvocationIdentity {
            pointer: "/replay/invocation",
            cause: InvocationIdentityCause::Unknown,
        });
    }
    for selection in &wire.profile_selections {
        if !KNOWN_SEMANTIC_PROFILES.contains(&selection.profile()) {
            return Err(ReplayRequestRefusal::UnknownSemanticProfile {
                selection: selection.clone(),
                required_role: SEMANTIC_PROFILE_ROLE,
            });
        }
    }

    if wire.backend.is_empty() {
        return Err(ReplayRequestRefusal::EmptyBackendIdentity);
    }
    Ok((replay_target, over))
}

#[implements("FR-263-AC-4")]
fn decode_with_target(
    mut wire: ReplayRequestWire,
    limits: ReplayLimits,
    provision: Provision,
    model_subject_target: Option<ModelSubjectTarget>,
    owner: Option<(&filament_exact::Bounds, &filament_exact::StorageBudget)>,
    precharged_storage: Option<filament_exact::StorageLease>,
) -> Result<ReplayRequest, ReplayRequestRefusal> {
    let (encoded_input_bytes, wire_storage) = match owner {
        Some((bounds, storage)) => {
            let encoded = measured_encoded_bytes_with(&wire, bounds, storage)?;
            BoundExceeded::check(encoded, limits)?;
            bounds.poll()?;
            let retained = match precharged_storage {
                Some(lease) => lease,
                None => storage.reserve(measured_retained_bytes_with(&wire, bounds, storage)?)?,
            };
            (encoded, Some(retained))
        }
        None => (measured_encoded_bytes(&wire)?, None),
    };
    BoundExceeded::check(encoded_input_bytes, limits)?;
    let (replay_target, over) = validate_wire_target(&wire, model_subject_target.as_ref())?;
    // Once, before the wire is taken apart: this is the value the call
    // runs under and any claim binds (FR-255 Behavior 10).
    let value_limits = wire.effective_value_limits();
    for setting in fsl_foundation::setting::VALUE_SETTINGS {
        let _ = wire.stage_limits.remove(setting.name());
    }
    let model_graph_certificate = match &*wire.source {
        ReplaySource::ModelGraph(envelope) => envelope.zone_certificate().is_some(),
        _ => false,
    };
    let stage_limits = StageLimits::decode(wire.stage_limits, model_graph_certificate)
        .map_err(|refusal| ReplayRequestRefusal::StageLimitEntry { name: refusal.name })?;
    let supplied_limits = wire.supplied_limits.unwrap_or_default();

    // Only past this point does decoding touch the package reference or
    // the byte provision.
    let package::Descriptor {
        name: package_name,
        sources,
        refinement_internals,
    } = wire.package.descriptor()?;
    let sources = sources
        .into_iter()
        .map(|wire: SourceRefWire| DefinitionSourceRef::from_wire(wire))
        .collect::<Vec<_>>();

    let dependencies = wire
        .dependencies
        .into_iter()
        .enumerate()
        .map(|(index, entry)| {
            let identity = LibraryName::new(entry.identity)
                .map_err(|_| ReplayRequestRefusal::EmptyDependencySelection { index })?;
            let sources = entry
                .sources
                .into_iter()
                .map(|wire: SourceRefWire| DefinitionSourceRef::from_wire(wire))
                .collect::<Vec<_>>();
            Ok::<_, ReplayRequestRefusal>(decoded_dependency(
                identity,
                sources,
                entry.refinement_internals,
            ))
        })
        .collect::<Result<Vec<_>, _>>()?;

    // Completeness: every named source, the proved package's and each
    // dependency's, must have a matching entry (FR-071-AC-5, AC-9).
    let named = sources
        .iter()
        .enumerate()
        .map(|(index, source)| (format!("sources[{index}]"), source))
        .chain(dependencies.iter().enumerate().flat_map(|(index, entry)| {
            entry.sources().iter().map(move |source| {
                (
                    format!("dependencies[{index}] ({})", entry.identity().as_str()),
                    source,
                )
            })
        }));
    let byte_provision = match provision {
        Provision::Sources => ByteProvision::admit(wire.byte_provision, wire.documents, named)?,
        Provision::Documents => {
            ByteProvision::admit(wire.byte_provision, wire.documents, std::iter::empty())?
        }
    };

    Ok(ReplayRequest {
        admission: std::sync::Arc::new(()),
        provision,
        encoded_input_bytes,
        package: wire.package,
        package_name,
        sources,
        refinement_internals,
        dependencies,
        replay_target,
        model_subject_target,
        over,
        source: wire.source,
        source_invocation: wire.source_invocation,
        invocation: wire.invocation,
        observation: wire.observation,
        hybrid_certificate: wire.certificate,
        profile_selections: wire.profile_selections,
        obligation_identity: wire.obligation_identity.clone(),
        backend: BackendId::new(wire.backend),
        state_environment: wire.state_environment,
        value_limits,
        stage_limits,
        supplied_limits,
        object_environment: wire.object_environment,
        declared_domains: wire.declared_domains,
        byte_provision,
        replay_limits: limits,
        _wire_storage: wire_storage,
    })
}

/// This request's members, in wire-packet shape, for round-tripping
/// through `replay_request_to_wire` (FR-071-AC-1's construct -> serialize ->
/// read round trip).
///
/// # Errors
///
/// The outer error is the kernel stop that copying a declared domain under
/// the caller's `bounds` and `storage` raised. The inner one is
/// [`ReplayTargetConversionRefusal::ModelSubject`] for an internal typed
/// model request, which has no FR-323 wire target.
#[implements("FR-071-AC-1", "FR-071-AC-34")]
pub fn to_wire(
    request: &ReplayRequest,
    bounds: &filament_exact::Bounds,
    storage: &filament_exact::StorageBudget,
) -> Result<Result<ReplayRequestWire, ReplayTargetConversionRefusal>, filament_exact::Stop> {
    if request.model_subject_target().is_some() {
        return Ok(Err(ReplayTargetConversionRefusal::ModelSubject));
    }
    let mut declared_domains = Vec::new();
    declared_domains
        .try_reserve_exact(request.declared_domains.len())
        .map_err(|_| {
            filament_exact::Stop::Physical(filament_exact::PhysicalStop::Capacity {
                requested: filament_exact::Needed::from_size(
                    (request.declared_domains.len() as u128)
                        .saturating_mul(std::mem::size_of::<DeclaredDomain>() as u128),
                ),
            })
        })?;
    for domain in &request.declared_domains {
        bounds.poll()?;
        declared_domains.push(domain.checked_copy(bounds, storage)?);
    }
    let mut replay_target = match request.replay_target().cloned() {
        Some(target) => match RequestTargetWire::try_from(target) {
            Ok(target) => target,
            Err(refusal) => return Ok(Err(refusal)),
        },
        None => RequestTargetWire::default(),
    };
    replay_target.over = request.over().cloned();
    Ok(Ok(ReplayRequestWire {
        package: request.package().clone(),
        profile_selections: request.profile_selections().to_vec(),
        dependencies: request
            .dependencies()
            .iter()
            .map(|entry| DependencyEntryWire {
                identity: entry.identity().as_str().to_owned(),
                sources: entry
                    .sources()
                    .iter()
                    .map(DefinitionSourceRef::to_wire)
                    .collect(),
                refinement_internals: entry.refinement_internals().map(<[_]>::to_vec),
            })
            .collect(),
        replay_target,
        source: std::sync::Arc::clone(&request.source),
        invocation: request.invocation().cloned(),
        observation: request.observation().cloned(),
        source_invocation: request.source_invocation().cloned(),
        certificate: request.hybrid_certificate().cloned(),
        obligation_identity: request.obligation_identity(),
        backend: request.backend().as_str().to_owned(),
        state_environment: request.state_environment().clone(),
        value_limits: request.value_limits(),
        stage_limits: request.stage_limits().to_wire(),
        supplied_limits: Some(request.supplied_limits()),
        object_environment: request.object_environment().cloned(),
        declared_domains,
        documents: request
            .byte_provision()
            .documents()
            .map(<[u8]>::to_vec)
            .collect(),
        byte_provision: request
            .byte_provision()
            .entries()
            .map(|(authority, identity, bytes)| {
                (authority.to_owned(), identity.to_owned(), bytes.to_vec())
            })
            .collect(),
    }))
}

#[cfg(test)]
#[path = "decoder_tests.rs"]
pub(crate) mod tests;

use fsl_replay_base::proof_result::scalar_agreement::{
    ValueClaim, ValueClaimSource, ValueIdentity,
};
impl ValueClaimSource for ReplayRequestWire {
    fn sent_identity(&self, claim: ValueClaim) -> ValueIdentity {
        ValueIdentity {
            obligation: self.obligation_identity.clone(),
            package: self.package.clone(),
            function: self.replay_target.members.function.clone(),
            occurrence_key: self.replay_target.occurrence_key.clone(),
            source: std::sync::Arc::clone(&self.source),
            limits: self.effective_value_limits(),
            supplied: self.supplied_limits.unwrap_or_default(),
            generated: claim.generated,
        }
    }
}
