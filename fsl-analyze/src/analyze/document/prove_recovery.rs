// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private recovery data for an acknowledged native proof worker.

use filament_canonical::Encode as _;
use filament_exact::{Needed, PhysicalStop, Stop, StorageClass, StorageLease};
use filament_semantic_value::catalog::Category;
use fsl_foundation::budget::{OutputAdmission, OutputAdmissionLimits};
use fsl_foundation::canonical_json;
use fsl_foundation::identity_text::WireLimits;
use fsl_foundation::stop_record::{StopCause, StopNeeded, StopRecord, StopUnit};
use fsl_foundation::Setting;
use fsl_replay::{
    Certification, CertificationPolicy, Operation, OutcomeDocument, OutcomeDocumentRead,
    OutcomeItem, OutcomeStage,
};
use serde::{de, Deserialize, Serialize};
use serde_json::{json, Value};
use sha2::{Digest, Sha256};

use super::{
    accounting_document_error, attach_run_inventory, has_activation_scope, held_identity,
    item_document, outcome_document_data_value, outcome_item_document_error, project_prove_results,
    registry_entries, AnalyzeDocumentError, AnalyzeLimits, AnalyzeSelection, Engines, EvalContext,
    ItemMembers, OutcomeAxes, RegistryEntry, RequestIndex, SettledLedger, TerminalRecord,
};

/// The private supervisor's request/session binding.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecoveryBinding {
    pub run: [u8; 32],
    pub request_sha256: [u8; 32],
}

/// Commitment issued by the original FSL admission owner. The supervisor
/// obtains this independently of the receipt bytes over its private endpoint.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct RecoveryCommitment {
    binding: RecoveryBinding,
    canonical_request_sha256: [u8; 32],
    receipt_sha256: [u8; 32],
    explicit_members: usize,
    resolved_members: usize,
}

impl RecoveryCommitment {
    pub fn binding(&self) -> RecoveryBinding {
        self.binding
    }
}

/// The private worker's terminal commitment, carried by the authenticated
/// post-ACK transport. The worker emits this only after native settlement.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub struct NativeTerminalCommitment {
    admission: RecoveryCommitment,
    outcome_sha256: [u8; 32],
    render_sha256: [u8; 32],
}

impl NativeTerminalCommitment {
    #[doc(hidden)]
    pub fn for_verified_native(
        admission: RecoveryCommitment,
        outcome: &[u8],
        render: &[u8],
    ) -> Self {
        Self {
            admission,
            outcome_sha256: Sha256::digest(outcome).into(),
            render_sha256: Sha256::digest(render).into(),
        }
    }
}

/// Caller-authorized receipt and publication ceilings.
#[derive(Clone, Copy)]
pub struct RecoveryLimits {
    pub bytes: u64,
    /// The original effective request may embed more material than its receipt.
    pub meaning_bytes: u64,
    pub projected_nodes: u64,
    pub workspace_bytes: u64,
}

/// Measured denial from an original registered proof-result limit.
#[derive(Debug, Clone, Copy, Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
pub enum ProofProjectionLimit {
    ProjectedNodes {
        bound: u64,
        consumed: u64,
        requested: u64,
    },
    ReplayBytes {
        bound: u64,
        needed: u64,
    },
}

impl From<fsl_foundation::budget::OutputAdmissionFailure> for ProofProjectionLimit {
    fn from(failure: fsl_foundation::budget::OutputAdmissionFailure) -> Self {
        let fsl_foundation::budget::OutputAdmissionFailure::ProjectedNodes {
            limit,
            consumed,
            requested,
        } = failure;
        Self::ProjectedNodes {
            bound: limit,
            consumed,
            requested,
        }
    }
}

#[derive(Debug, thiserror::Error)]
pub enum RecoveryRefusal {
    #[error("the native prove admission has no complete recovery inventory")]
    Inventory,
    #[error("the proof recovery receipt does not belong to the supervised request")]
    Association,
    #[error("terminal request echo differs from the admitted item at index {index}")]
    TerminalRequestEcho { index: usize },
    #[error("the proof recovery projection requires its live worker owner")]
    Unavailable,
    #[error("the proof recovery projection requires {0} from its live worker owner")]
    UnavailableProjection(&'static str),
    #[error("the retained effective proof request cannot be encoded: {0}")]
    CanonicalMeaning(#[source] filament_canonical::Error),
    #[error("the private proof recovery receipt exceeds its authorized bound")]
    Limit,
    #[error("the native proof result reached its registered projection limit: {0:?}")]
    ChargedProjection(ProofProjectionLimit),
    #[error("the private proof recovery receipt is malformed")]
    Malformed,
    #[error("proof recovery storage or execution stopped: {0:?}")]
    Stopped(Stop),
    #[error("the supervisor has already stopped the proof worker: {stop:?}")]
    TerminalStopped {
        stop: Box<StopRecord>,
        recovery: Box<AcknowledgedRecovery>,
    },
    #[error(transparent)]
    Projection(#[from] AnalyzeDocumentError),
    #[error(transparent)]
    Outcome(#[from] fsl_replay::OutcomeReadError),
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct WireReceipt {
    binding: RecoveryBinding,
    canonical_request_sha256: [u8; 32],
    projected_nodes: u64,
    replay_bytes: u64,
    configured_projected_nodes: u64,
    configured_replay_bytes: u64,
    require_certified: bool,
    registry: Vec<Value>,
    explicit_members: usize,
    member_count: usize,
    members: Vec<Member>,
}

#[derive(Serialize, Deserialize)]
#[serde(deny_unknown_fields)]
struct Member {
    index: usize,
    claim_name: Option<String>,
    occurrence: Option<Value>,
    kind: Option<String>,
    owning_model: Option<String>,
    component_package: Option<String>,
    request_echo_sha256: Option<[u8; 32]>,
    identity_sha256: Option<[u8; 32]>,
    backend: Option<String>,
    linked_smt_cross_check: bool,
    scoped: bool,
    required: bool,
    pre_engine: Option<Value>,
}

/// FSL-authored receipt bytes and the caller's retained memory reservation.
pub struct EncodedRecovery {
    bytes: Vec<u8>,
    commitment: RecoveryCommitment,
    _storage: StorageLease,
}

impl EncodedRecovery {
    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn commitment(&self) -> RecoveryCommitment {
        self.commitment
    }
}

/// A receipt admitted from the private associated worker endpoint.
pub struct AdmittedRecovery {
    wire: WireReceipt,
    registry: Vec<RegistryEntry>,
    limits: RecoveryLimits,
    commitment: RecoveryCommitment,
    _storage: StorageLease,
}

/// The validated private receipt after the supervisor has emitted its ACK.
pub struct AcknowledgedRecovery(AdmittedRecovery);

impl std::fmt::Debug for AcknowledgedRecovery {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("AcknowledgedRecovery")
            .finish_non_exhaustive()
    }
}

/// Recovery outcome and the host reservation held through publication.
pub struct RecoveredProof {
    outcome: OutcomeDocumentRead,
    _storage: StorageLease,
    _receipt_storage: StorageLease,
}

impl RecoveredProof {
    pub fn outcome(&self) -> &OutcomeDocumentRead {
        &self.outcome
    }
}

/// A terminal outcome verified against an acknowledgment still owned by
/// the supervisor. Its reservation remains live while the outcome is used.
pub struct VerifiedProof<'a> {
    outcome: OutcomeDocumentRead,
    _storage: StorageLease,
    _acknowledged: &'a AcknowledgedRecovery,
}

impl VerifiedProof<'_> {
    pub fn outcome(&self) -> &OutcomeDocumentRead {
        &self.outcome
    }

    /// Workspace already retained when the private renderer is decoded.
    #[doc(hidden)]
    pub fn retained_workspace_bytes(&self) -> u64 {
        self._storage.bytes() + self._acknowledged.0._storage.bytes()
    }
}

impl SettledLedger {
    /// Project a native admission while its original ledger is still live.
    /// Graph-dependent pre-engine rows require the worker's normal writer.
    pub fn project_prove_recovery(
        &self,
        binding: RecoveryBinding,
        canonical_request_sha256: [u8; 32],
        explicit_members: usize,
        selection: &AnalyzeSelection<'_>,
        own_package_bytes: &[u8],
        engines: &Engines,
        limits: &AnalyzeLimits,
        ceiling: RecoveryLimits,
        exec: &EvalContext<'_>,
    ) -> Result<EncodedRecovery, RecoveryRefusal> {
        if limits.diagnostics.is_some() {
            return Err(RecoveryRefusal::UnavailableProjection("diagnostic context"));
        }
        let members = self.prove_members().ok_or(RecoveryRefusal::Inventory)?;
        let open = self.open.borrow();
        let open = open.as_deref().ok_or(RecoveryRefusal::Inventory)?;
        let records = self.records.borrow();
        if explicit_members == 0
            || explicit_members > members.len()
            || members.len() != open.len()
            || records
                .keys()
                .any(|index| members.get(index.get()).is_none())
        {
            return Err(RecoveryRefusal::Inventory);
        }
        let bytes = limits.replay.input_bytes.min(ceiling.bytes);
        let mut storage = reserve_workspace(0, ceiling, exec)?;
        let projected_nodes = limits
            .subject
            .emit
            .projected_nodes
            .min(ceiling.projected_nodes);
        let mut output = OutputAdmission::new(OutputAdmissionLimits { projected_nodes });
        let mut remaining = bytes;
        for (descriptor, tool) in engines.tools() {
            spend_wire(&mut remaining, 48)?;
            for label in [descriptor.id().as_str(), tool.name(), tool.version()] {
                spend_wire(&mut remaining, label.len())?;
            }
        }
        let registry_bytes = bytes - remaining;
        grow_workspace(
            &mut storage,
            projection_size(registry_bytes, 1024)?,
            0,
            ceiling,
        )?;
        let mut registry: Vec<_> = registry_entries(engines).collect();
        registry.sort_unstable_by(|left, right| left.backend.as_str().cmp(right.backend.as_str()));
        let mut requests = selection.requests().iter().peekable();
        let mut providers = selection.indexed_providers().peekable();
        let mut own_graph = None;
        let mut projected = Vec::new();
        for (member, open) in members.iter().zip(open) {
            exec.bounds().poll().map_err(RecoveryRefusal::Stopped)?;
            let index = member.request_index.get();
            let already_settled = records.get(&member.request_index);
            let request_echo = requests
                .next_if(|request| request["request_index"].as_u64() == u64::try_from(index).ok())
                .map(|request| {
                    let current = storage
                        .bytes()
                        .checked_add(
                            own_graph
                                .as_ref()
                                .map_or(0, |(_, lease): &(_, StorageLease)| lease.bytes()),
                        )
                        .ok_or(RecoveryRefusal::Limit)?;
                    let echo_storage = reserve_projection_workspace(
                        structural_echo_workspace(request, 0)?,
                        current,
                        ceiling,
                        exec,
                    )?;
                    if !held_identity::needs_hold(request) {
                        let digest = canonical_digest(request, bytes)?;
                        return Ok((
                            digest,
                            already_settled.map(|_| (request.clone(), echo_storage)),
                        ));
                    }
                    if member.component_package.is_some() || request["kind"] == "composition" {
                        return Err(RecoveryRefusal::UnavailableProjection(
                            "the component graph for a request echo",
                        ));
                    }
                    if own_graph.is_none() {
                        use fsl_package_base::wire_id::BoundedWireGraphError;
                        let graph_bytes = byte_count(own_package_bytes)?
                            .checked_mul(64)
                            .ok_or(RecoveryRefusal::Limit)?;
                        // Retain a separate lease for the rebuilt index after
                        // the existing graph reader releases its build scratch.
                        // The rows, index entries and operand slots are all
                        // backed by fields in these exact package bytes.
                        let graph_storage = reserve_projection_workspace(
                            graph_bytes,
                            current
                                .checked_add(echo_storage.bytes())
                                .ok_or(RecoveryRefusal::Limit)?,
                            ceiling,
                            exec,
                        )?;
                        own_graph = Some((
                            super::super::DocumentGraphs::of_bytes(
                                own_package_bytes,
                                super::super::reference_output::identity_limits(limits),
                                exec.bounds(),
                                exec.builder(),
                            )
                            .map_err(|error| match error {
                                BoundedWireGraphError::Stop(stop) => RecoveryRefusal::Stopped(stop),
                                BoundedWireGraphError::Graph(_) => {
                                    RecoveryRefusal::UnavailableProjection(
                                        "the admitted document graph",
                                    )
                                }
                            })?,
                            graph_storage,
                        ));
                    }
                    let (graph, _) = own_graph.as_ref().ok_or(RecoveryRefusal::Inventory)?;
                    let held = held_identity::hold(
                        request,
                        graph,
                        None,
                        member.owning_model.as_ref().map(|model| model.as_str()),
                        exec.bounds(),
                        exec.builder(),
                    )
                    .map_err(|error| match error {
                        held_identity::HeldIdentityError::Stopped(stop) => {
                            RecoveryRefusal::Stopped(stop)
                        }
                        _ => RecoveryRefusal::UnavailableProjection("the held request echo"),
                    })?;
                    let digest = canonical_digest(&held, bytes)?;
                    Ok((digest, already_settled.map(|_| (held, echo_storage))))
                })
                .transpose()?;
            let provider = providers
                .next_if(|(request, _)| *request == member.request_index)
                .map(|(_, provider)| provider);
            let backend = provider.map(|provider| provider.id().as_str());
            let mut room = remaining;
            for text in [
                member.claim_name.as_deref(),
                member.owning_model.as_ref().map(|model| model.as_str()),
                member.component_package.as_deref(),
                backend,
            ]
            .into_iter()
            .flatten()
            {
                spend_wire(&mut room, text.len())?;
            }
            if let Some(occurrence) = &member.occurrence {
                spend_wire(&mut room, occurrence.origin().role().as_str().len())?;
                check_occurrence_size(occurrence.node().view(), &mut room, 0)?;
            }
            let mut projected_row_bytes = projection_size(remaining - room, 1024)?;
            if let Some(settled) = already_settled {
                for detail in [
                    settled.record.diagnostic_detail(),
                    settled.record.disposition_detail(),
                ]
                .into_iter()
                .flatten()
                {
                    for (name, value) in detail {
                        projected_row_bytes = projected_row_bytes
                            .checked_add(byte_count(name.as_bytes())?)
                            .and_then(|size| {
                                size.checked_add(structural_echo_workspace(value, 0).ok()?)
                            })
                            .ok_or(RecoveryRefusal::Limit)?;
                    }
                }
            }
            let (request_echo_sha256, pre_engine_echo) =
                request_echo.map_or((None, None), |(digest, echo)| (Some(digest), echo));
            let held_graph_bytes = own_graph.as_ref().map_or(0, |(_, lease)| lease.bytes());
            grow_workspace(
                &mut storage,
                projection_size(registry_bytes, bytes - remaining - registry_bytes)?
                    .checked_add(projected_row_bytes)
                    .ok_or(RecoveryRefusal::Limit)?,
                held_graph_bytes
                    .checked_add(
                        pre_engine_echo
                            .as_ref()
                            .map_or(0, |(_, lease)| lease.bytes()),
                    )
                    .ok_or(RecoveryRefusal::Limit)?,
                ceiling,
            )?;
            let pre_engine = if let Some(settled) = already_settled {
                if !settled.record.settled_by_disposition()
                    || member.component_package.is_some()
                    || (member.occurrence.is_some() != pre_engine_echo.is_some())
                {
                    return Err(RecoveryRefusal::UnavailableProjection(
                        "pre-engine item graph",
                    ));
                }
                if let Some(name) = &settled.claim_name {
                    spend_wire(&mut room, name.len())?;
                }
                let (echo, echo_storage) = pre_engine_echo.unzip();
                let item = project_record(
                    &settled.record,
                    settled
                        .claim_name
                        .clone()
                        .or_else(|| member.claim_name.clone()),
                    settled.scoped || open.scoped,
                    echo,
                    &mut output,
                    exec,
                )?;
                // Transfer the echo's live ownership to the receipt allowance
                // before releasing its separate structural projection scratch.
                let measured = canonical_json::encode_value_with_limit(&item, remaining)
                    .map_err(|_| RecoveryRefusal::Limit)?;
                grow_workspace(
                    &mut storage,
                    projection_size(registry_bytes, bytes - remaining - registry_bytes)?
                        .checked_add(byte_count(&measured)?)
                        .and_then(|size| size.checked_add(projected_row_bytes))
                        .ok_or(RecoveryRefusal::Limit)?,
                    held_graph_bytes
                        .checked_add(echo_storage.as_ref().map_or(0, StorageLease::bytes))
                        .ok_or(RecoveryRefusal::Limit)?,
                    ceiling,
                )?;
                Some(item)
            } else {
                None
            };
            let occurrence = member
                .occurrence
                .as_ref()
                .map(fsl_replay::claim_locus_wire)
                .transpose()
                .map_err(|_| {
                    RecoveryRefusal::UnavailableProjection("checked occurrence spelling")
                })?;
            let identity_sha256 = member
                .occurrence
                .as_ref()
                .zip(member.owning_model.as_ref())
                .map(|(occurrence, model)| {
                    let identity = fsl_replay::certificate_identity_wire(
                        occurrence,
                        model.as_str(),
                    )
                    .map_err(|_| {
                        RecoveryRefusal::UnavailableProjection("checked obligation identity")
                    })?;
                    canonical_digest(&identity, bytes)
                })
                .transpose()?;
            let row = Member {
                index,
                claim_name: member.claim_name.clone(),
                occurrence,
                kind: member
                    .kind
                    .map(|kind| super::capability_wire(kind).to_owned()),
                owning_model: member
                    .owning_model
                    .as_ref()
                    .map(|model| model.as_str().to_owned()),
                component_package: member.component_package.clone(),
                request_echo_sha256,
                identity_sha256,
                backend: backend.map(str::to_owned),
                linked_smt_cross_check: provider.is_some_and(|provider| {
                    !provider.obligation_forms().is_empty()
                        && engines.get(provider.id()).is_some_and(|engine| {
                            engine.has_trusted_linked_smt_grant()
                        })
                }),
                scoped: member.kind.map_or(open.scoped, has_activation_scope),
                required: selection.required(member.request_index).unwrap_or(true),
                pre_engine,
            };
            let tree = serde_json::to_value(&row).map_err(|_| RecoveryRefusal::Malformed)?;
            let encoded = canonical_json::encode_value_with_limit(&tree, remaining)
                .map_err(|_| RecoveryRefusal::Limit)?;
            spend_wire(&mut remaining, encoded.len())?;
            projected.push(row);
        }
        if requests.next().is_some() || providers.next().is_some() {
            return Err(RecoveryRefusal::Inventory);
        }
        drop(own_graph);
        grow_workspace(
            &mut storage,
            projection_size(registry_bytes, bytes - remaining - registry_bytes)?
                .checked_add(1024)
                .ok_or(RecoveryRefusal::Limit)?,
            0,
            ceiling,
        )?;
        let wire = WireReceipt {
            binding,
            canonical_request_sha256,
            projected_nodes,
            replay_bytes: bytes,
            configured_projected_nodes: limits.subject.emit.projected_nodes,
            configured_replay_bytes: limits.replay.input_bytes,
            require_certified: selection.certification == CertificationPolicy::RequireCertified,
            registry: registry.iter().map(RegistryEntry::wire).collect(),
            explicit_members,
            member_count: members.len(),
            members: projected,
        };
        let value = serde_json::to_value(wire).map_err(|_| RecoveryRefusal::Malformed)?;
        let bytes = canonical_json::encode_value_with_limit(&value, bytes)
            .map_err(|_| RecoveryRefusal::Limit)?;
        drop(value);
        storage
            .resize(filament_exact::length_amount(bytes.capacity()))
            .map_err(RecoveryRefusal::Stopped)?;
        Ok(EncodedRecovery {
            commitment: RecoveryCommitment {
                binding,
                canonical_request_sha256,
                receipt_sha256: Sha256::digest(&bytes).into(),
                explicit_members,
                resolved_members: members.len(),
            },
            bytes,
            _storage: storage,
        })
    }
}

impl AdmittedRecovery {
    /// Check the separately obtained producer commitment against the retained
    /// raw request and these exact bytes before materializing the receipt.
    /// Canonical public terminal rows are validated by FSL's existing reader.
    pub fn from_worker(
        bytes: &[u8],
        binding: RecoveryBinding,
        explicit_members: usize,
        expected: RecoveryCommitment,
        ceiling: RecoveryLimits,
        exec: &EvalContext<'_>,
    ) -> Result<Self, RecoveryRefusal> {
        let size = byte_count(bytes)?;
        if size > ceiling.bytes {
            return Err(RecoveryRefusal::Limit);
        }
        let digest: [u8; 32] = Sha256::digest(bytes).into();
        if expected.binding != binding || expected.receipt_sha256 != digest {
            return Err(RecoveryRefusal::Association);
        }
        let (wire, storage) = read_receipt(bytes, ceiling, exec)?;
        if wire.binding != binding
            || wire.canonical_request_sha256 != expected.canonical_request_sha256
        {
            return Err(RecoveryRefusal::Association);
        }
        if explicit_members == 0
            || explicit_members != expected.explicit_members
            || wire.explicit_members != explicit_members
            || wire.member_count != expected.resolved_members
            || wire.member_count != wire.members.len()
            || explicit_members > wire.member_count
        {
            return Err(RecoveryRefusal::Inventory);
        }
        let registry: Vec<_> = wire
            .registry
            .iter()
            .map(RegistryEntry::read)
            .collect::<Result<_, _>>()
            .map_err(|_| RecoveryRefusal::Malformed)?;
        if registry
            .windows(2)
            .any(|pair| pair[0].backend.as_str() >= pair[1].backend.as_str())
        {
            return Err(RecoveryRefusal::Malformed);
        }
        for (index, member) in wire.members.iter().enumerate() {
            exec.bounds().poll().map_err(RecoveryRefusal::Stopped)?;
            if member.index != index || member.occurrence.is_some() != member.kind.is_some() {
                return Err(RecoveryRefusal::Inventory);
            }
            if let Some(occurrence) = &member.occurrence {
                if fsl_replay_base::shared_wire::WireLocus::read_json(
                    occurrence,
                    exec.bounds(),
                    exec.builder(),
                )
                .map_err(RecoveryRefusal::Stopped)?
                .is_none()
                {
                    return Err(RecoveryRefusal::Malformed);
                }
            } else if member.component_package.is_some() || member.owning_model.is_some() {
                return Err(RecoveryRefusal::Inventory);
            }
            if let Some(item) = &member.pre_engine {
                let echo = item.get("request").filter(|value| !value.is_null());
                if item["request_index"].as_u64() != u64::try_from(index).ok()
                    || item["claim_name"].as_str() != member.claim_name.as_deref()
                    || item["record"]["settled_by"] != "disposition"
                    || !valid_pre_engine_context(item)
                    || echo
                        .map(|request| canonical_digest(request, wire.replay_bytes))
                        .transpose()?
                        != member.request_echo_sha256
                {
                    return Err(RecoveryRefusal::Inventory);
                }
            }
        }
        let partial = wire
            .members
            .iter()
            .filter_map(|member| {
                member
                    .pre_engine
                    .clone()
                    .map(|item| (member.required, item))
            })
            .collect();
        read_projected(partial, &registry)?;
        Ok(Self {
            wire,
            registry,
            limits: ceiling,
            commitment: expected,
            _storage: storage,
        })
    }

    /// The effective canonical request admitted by the worker.
    pub fn canonical_request_sha256(&self) -> [u8; 32] {
        self.wire.canonical_request_sha256
    }

    /// Emit the ACK for this exact commitment before granting settlement.
    pub fn acknowledge<E>(
        self,
        emit_ack: impl FnOnce(RecoveryCommitment) -> Result<(), E>,
    ) -> Result<AcknowledgedRecovery, E> {
        emit_ack(self.commitment)?;
        Ok(AcknowledgedRecovery(self))
    }
}

impl AcknowledgedRecovery {
    /// Validate an authenticated denial against the original registered proof limits.
    pub fn projection_stop(&self, limit: ProofProjectionLimit) -> Result<StopRecord, RecoveryRefusal> {
        let wire = &self.0.wire;
        let (cause, setting, bound, amount, unit) = match limit {
            ProofProjectionLimit::ProjectedNodes {
                bound,
                consumed,
                requested,
            }
                if bound == wire.configured_projected_nodes
                    && consumed <= bound
                    && u128::from(consumed) + u128::from(requested) > u128::from(bound) =>
            {
                (
                    StopCause::SearchLimit,
                    Setting::OutputProjectedNodes,
                    bound,
                    consumed.checked_add(requested).map_or(Needed::Unrepresentable, Needed::Exact),
                    StopUnit::Count,
                )
            }
            ProofProjectionLimit::ReplayBytes { bound, needed }
                if bound == wire.configured_replay_bytes && needed > bound =>
            {
                (StopCause::InputLimit, Setting::ReplayInputBytes, bound, Needed::AtLeast(needed), StopUnit::Bytes)
            }
            _ => return Err(RecoveryRefusal::Association),
        };
        Ok(StopRecord {
            cause,
            setting: Some(setting.name()),
            bound: Some(bound),
            needed: Some(StopNeeded { amount, unit }),
            location: None,
            call_stack: Vec::new(),
            position: None,
            steps: None,
        })
    }

    /// The expected commitment must come from the FSL-owned terminal of the
    /// authenticated worker, following the ACK of this exact admission.
    pub fn verify_native_worker(
        &self,
        bytes: &[u8],
        render: &[u8],
        expected: NativeTerminalCommitment,
        exec: &EvalContext<'_>,
    ) -> Result<VerifiedProof<'_>, RecoveryRefusal> {
        if byte_count(bytes)? > self.0.limits.bytes || byte_count(render)? > self.0.wire.replay_bytes
        {
            return Err(RecoveryRefusal::Limit);
        }
        if NativeTerminalCommitment::for_verified_native(self.0.commitment, bytes, render)
            != expected
        {
            return Err(RecoveryRefusal::Association);
        }
        let (outcome, storage) = self.read_terminal(bytes, expected.admission, true, exec)?;
        Ok(VerifiedProof {
            outcome,
            _storage: storage,
            _acknowledged: self,
        })
    }

    /// Verify the authenticated terminal without consuming recovery custody.
    /// The supervisor checks the original first stop before verification and
    /// before publication. If a stop wins, drop the verification and settle
    /// from this same acknowledgment after teardown.
    pub fn verify_worker(
        &self,
        bytes: &[u8],
        echoed: RecoveryCommitment,
        exec: &EvalContext<'_>,
    ) -> Result<VerifiedProof<'_>, RecoveryRefusal> {
        let (outcome, storage) = self.read_terminal(bytes, echoed, false, exec)?;
        Ok(VerifiedProof {
            outcome,
            _storage: storage,
            _acknowledged: self,
        })
    }

    /// Admit one terminal frame from the authenticated, post-ACK worker.
    /// The transport checks its fresh ACK token before handing over the
    /// echoed commitment and the unmodified canonical outcome bytes.
    pub fn finish_worker(
        self,
        bytes: &[u8],
        echoed: RecoveryCommitment,
        mut first_stop: impl FnMut() -> Option<Box<StopRecord>>,
        exec: &EvalContext<'_>,
    ) -> Result<RecoveredProof, RecoveryRefusal> {
        let check_stop = |first_stop: &mut dyn FnMut() -> Option<Box<StopRecord>>| {
            first_stop().or_else(|| exec.poll().err())
        };
        if let Some(stop) = check_stop(&mut first_stop) {
            return Err(RecoveryRefusal::TerminalStopped {
                stop,
                recovery: Box::new(self),
            });
        }
        let terminal = self.read_terminal(bytes, echoed, false, exec);
        if let Some(stop) = check_stop(&mut first_stop) {
            return Err(RecoveryRefusal::TerminalStopped {
                stop,
                recovery: Box::new(self),
            });
        }
        let (outcome, storage) = terminal?;
        Ok(RecoveredProof {
            outcome,
            _storage: storage,
            _receipt_storage: self.0._storage,
        })
    }

    fn read_terminal(
        &self,
        bytes: &[u8],
        echoed: RecoveryCommitment,
        contextual: bool,
        exec: &EvalContext<'_>,
    ) -> Result<(OutcomeDocumentRead, StorageLease), RecoveryRefusal> {
        let admitted = &self.0;
        if echoed != admitted.commitment {
            return Err(RecoveryRefusal::Association);
        }
        let size = byte_count(bytes)?;
        let limit = admitted.wire.replay_bytes.min(admitted.limits.bytes);
        if size > limit {
            let bound = admitted.wire.configured_replay_bytes;
            if contextual && size > bound {
                return Err(RecoveryRefusal::ChargedProjection(ProofProjectionLimit::ReplayBytes {
                    bound, needed: size,
                }));
            }
            return Err(RecoveryRefusal::Limit);
        }
        let storage = reserve_terminal_read(
            bytes,
            admitted.wire.projected_nodes,
            admitted._storage.bytes(),
            admitted.limits,
            exec,
        )?;
        require_canonical(bytes, size)?;
        let wire = serde_json::from_slice(bytes).map_err(|_| RecoveryRefusal::Malformed)?;
        let outcome = fsl_replay::outcome::read_outcome_document_owned(wire)?;
        check_terminal(admitted, &outcome, size, contextual)?;
        Ok((outcome, storage))
    }

    /// Settle only open items after an acknowledged worker stops. The caller
    /// supplies the supervisor's original first stop after confirmed teardown.
    pub fn settle(
        self,
        stop: StopRecord,
        exec: &EvalContext<'_>,
    ) -> Result<RecoveredProof, RecoveryRefusal> {
        let projected = match (stop.cause, stop.setting, stop.bound, stop.needed.as_ref().map(|needed| (needed.unit, needed.amount))) {
            (StopCause::SearchLimit, Some(setting), Some(bound), Some((StopUnit::Count, amount)))
                if setting == Setting::OutputProjectedNodes.name() && bound == self.0.wire.configured_projected_nodes =>
            {
                matches!(amount, Needed::Exact(count) if count > bound) || amount == Needed::Unrepresentable
            }
            (StopCause::InputLimit, Some(setting), Some(bound), Some((StopUnit::Bytes, Needed::AtLeast(needed))))
                if setting == Setting::ReplayInputBytes.name() && bound == self.0.wire.configured_replay_bytes => needed > bound,
            _ => false,
        };
        if (!projected && !matches!(
            stop.cause,
            StopCause::Cancelled | StopCause::Deadline | StopCause::StorageLimit
        )) || stop.location.is_some()
            || !stop.call_stack.is_empty()
            || stop.position.is_some()
        {
            return Err(RecoveryRefusal::Unavailable);
        }
        let projection = super::super::SettledProjection::of(exec);
        let exec = projection.exec();
        let admitted = self.0;
        let bytes = admitted.limits.bytes.min(admitted.wire.replay_bytes);
        let mut result_bytes = 1024_u64;
        for member in &admitted.wire.members {
            let name = member.claim_name.as_ref().map_or(0, String::len);
            let size = if let Some(item) = &member.pre_engine {
                structural_echo_workspace(item, 0)?
            } else {
                projection_size(filament_exact::length_amount(name), 1024)?
            };
            result_bytes = result_bytes
                .checked_add(size)
                .ok_or(RecoveryRefusal::Limit)?;
        }
        for entry in &admitted.wire.registry {
            result_bytes = result_bytes
                .checked_add(structural_echo_workspace(entry, 0)?)
                .ok_or(RecoveryRefusal::Limit)?;
        }
        let mut storage = exec.builder().reserve(0).map_err(RecoveryRefusal::Stopped)?;
        resize_terminal_workspace(
            &mut storage,
            terminal_workspace(result_bytes, bytes.min(result_bytes.saturating_mul(6))),
            admitted._storage.bytes(),
            admitted.limits,
        )?;
        let mut output = OutputAdmission::new(OutputAdmissionLimits {
            projected_nodes: admitted.wire.projected_nodes,
        });
        let stage = if admitted
            .wire
            .members
            .iter()
            .any(|member| member.pre_engine.is_none())
        {
            OutcomeStage::S6c
        } else {
            OutcomeStage::S4
        };
        let items = admitted
            .wire
            .members
            .into_iter()
            .map(|member| {
                let item = match member.pre_engine {
                    Some(item) => item,
                    None => project_record(
                        &TerminalRecord::open_item_stopped(
                            RequestIndex::new(member.index),
                            stop.clone(),
                        ),
                        member.claim_name,
                        member.scoped,
                        None,
                        &mut output,
                        &exec,
                    )?,
                };
                Ok((member.required, item))
            })
            .collect::<Result<_, RecoveryRefusal>>()?;
        let document = projected_document(items, &admitted.registry, stage)?;
        canonical_json::encode_value_with_limit(&document, bytes)
            .map_err(|_| RecoveryRefusal::Limit)?;
        let outcome = fsl_replay::outcome::read_outcome_document_owned(document)?;
        Ok(RecoveredProof {
            outcome,
            _storage: storage,
            _receipt_storage: admitted._storage,
        })
    }
}

fn check_terminal(
    admitted: &AdmittedRecovery,
    outcome: &OutcomeDocumentRead,
    bytes: u64,
    contextual: bool,
) -> Result<(), RecoveryRefusal> {
    let receipt = &admitted.wire;
    if outcome.operation() != Operation::Prove
        || outcome.registry() != Some(receipt.registry.as_slice())
    {
        return Err(RecoveryRefusal::Association);
    }
    if (!outcome.diagnostics().is_empty()
        && (!contextual || !outcome.diagnostics().iter().all(location_free_diagnostic)))
        || !outcome.artifacts().is_empty()
        || outcome.result().is_some()
    {
        return Err(RecoveryRefusal::Unavailable);
    }
    if outcome.items().len() != receipt.members.len() {
        return Err(RecoveryRefusal::Inventory);
    }
    let aggregate = outcome.aggregate().ok_or(RecoveryRefusal::Inventory)?;
    let gaps = aggregate["gaps"]
        .as_array()
        .ok_or(RecoveryRefusal::Inventory)?;
    let mut gaps_in_order = gaps.iter();
    let mut categories = Vec::new();
    for (position, (member, item)) in receipt.members.iter().zip(outcome.items()).enumerate() {
        if item["request_index"].as_u64() != u64::try_from(member.index).ok()
            || item.get("claim_name").is_none()
            || !(item["claim_name"].is_null() || item["claim_name"].is_string())
            || item["claim_name"].as_str() != member.claim_name.as_deref()
        {
            return Err(RecoveryRefusal::Inventory);
        }
        if let Some(original) = &member.pre_engine {
            if item != original {
                return Err(RecoveryRefusal::Association);
            }
        } else {
            check_terminal_item(member, item, bytes, receipt.require_certified, contextual)?;
            let accounting = outcome
                .accounting(position)
                .ok_or(RecoveryRefusal::Malformed)?;
            // The strict accounting reader admits the worker-observed installed
            // tool. The selected backend and frozen registry bind the producer.
            if accounting.tool().is_some() && member.backend.is_none() {
                return Err(RecoveryRefusal::Association);
            }
            if let Some(tool) = accounting.cross_check_tool() {
                // The native owner admitted this attribution against the
                // provider batch. The ACK also binds the engine's host grant.
                if !contextual
                    || !member.linked_smt_cross_check
                    || fsl_replay::SmtCrossCheckTool::from_name(tool.name()).is_none()
                {
                    return Err(RecoveryRefusal::Unavailable);
                }
            }
        }
        let category = Category::ALL
            .into_iter()
            .find(|category| item["category"].as_str() == Some(category.as_str()))
            .ok_or(RecoveryRefusal::Malformed)?;
        categories.push(category);
        let result = item["record"]["result"].as_str();
        if member.required && !matches!(result, Some("proved" | "measured")) {
            let gap = gaps_in_order.next().ok_or(RecoveryRefusal::Inventory)?;
            if gap["request_index"] != item["request_index"]
                || gap["reason"] != "not-proved"
                || gap["result"] != result.unwrap_or("invalid-request")
            {
                return Err(RecoveryRefusal::Inventory);
            }
        }
    }
    let status = if gaps.is_empty() {
        "complete"
    } else {
        "incomplete"
    };
    if gaps_in_order.next().is_some() || aggregate["status"] != status {
        return Err(RecoveryRefusal::Inventory);
    }
    let category = Category::most_severe(categories.iter().map(|category| category.exit_code()))
        .and_then(|exit| {
            categories
                .into_iter()
                .find(|category| category.exit_code() == exit)
        })
        .ok_or(RecoveryRefusal::Inventory)?;
    if outcome.category() != category.as_str() {
        return Err(RecoveryRefusal::Malformed);
    }
    Ok(())
}

fn check_terminal_item(
    member: &Member,
    item: &Value,
    bytes: u64,
    require_certified: bool,
    contextual: bool,
) -> Result<(), RecoveryRefusal> {
    let request = item.get("request").filter(|value| !value.is_null());
    if request
        .map(|value| canonical_digest(value, bytes))
        .transpose()?
        != member.request_echo_sha256
    {
        return Err(RecoveryRefusal::TerminalRequestEcho {
            index: member.index,
        });
    }
    if item
        .get("package")
        .is_some_and(|package| !package.is_string())
        || item.get("package").and_then(Value::as_str) != member.component_package.as_deref()
        || request.is_some_and(|request| request["kind"].as_str() != member.kind.as_deref())
    {
        return Err(RecoveryRefusal::Association);
    }
    if let Some(identity) = item.get("identity") {
        if Some(canonical_digest(identity, bytes)?) != member.identity_sha256 {
            return Err(RecoveryRefusal::Association);
        }
    }
    let members = item.as_object().ok_or(RecoveryRefusal::Malformed)?;
    let replayed = item["replay"]["reproduced"] == true;
    let ordinary_finding = ordinary_model_witness(item);
    let native_refutation = contextual
        && member.backend.as_deref() == Some("en-1")
        && member.kind.as_deref() == Some("temporal-satisfaction")
        && item["record"]["result"] == "refuted"
        && (replayed || ordinary_finding)
        && item["counterexample"].is_object();
    if native_refutation && item["counterexample"]["subject"]["type"] == "protocol-subject" {
        check_native_protocol_refutation(member, item, replayed)?;
    }
    let native_closure = if let Some(certificate) = item.get("certificate").filter(|_| contextual) {
        check_native_closure_summary(member, item, certificate, bytes)?;
        true
    } else {
        false
    };
    // A held operand in the exact hash-checked request echo was derived by the
    // admitted graph owner. Other payloads have no such authority.
    if members.iter().any(|(name, value)| {
        if (native_refutation && matches!(name.as_str(), "counterexample" | "replay"))
            || (native_closure && name == "certificate")
        {
            return false;
        }
        name != "request"
            && (held_identity::needs_hold(value)
                || has_held_operand(value)
                || (name != "identity"
                    && if contextual {
                        contextual_member_needs_context(name, value)
                    } else {
                        terminal_member_needs_context(name, value)
                    }))
    }) {
        return Err(RecoveryRefusal::Unavailable);
    }
    let record = &item["record"];
    let backend = match record["settled_by"].as_str() {
        Some("result") if item["result"] == record["result"] => {
            let label = fsl_replay::ItemLabel::deserialize(&record["result"])
                .map_err(|_| RecoveryRefusal::Malformed)?;
            if label == fsl_replay::ItemLabel::Proved {
                check_proved_record(record, require_certified)?;
            }
            if label == fsl_replay::ItemLabel::Measured && item.get("identity").is_none() {
                return Err(RecoveryRefusal::Association);
            }
            member.backend.as_deref()
        }
        Some("disposition") if item.get("result").is_none() => None,
        _ => return Err(RecoveryRefusal::Malformed),
    };
    if record
        .get("backend")
        .is_some_and(|backend| !backend.is_string())
        || record["backend"].as_str() != backend
    {
        return Err(RecoveryRefusal::Association);
    }
    Ok(())
}

fn ordinary_model_witness(item: &Value) -> bool {
    item["checking"] == "not-checked"
        && matches!(
            item["axes"]["settlement"].as_str(),
            Some("engine-finding" | "decisive-counterexample")
        )
        && item["counterexample"]["trace"] == "model"
        && item.get("replay").is_none()
}

fn check_native_protocol_refutation(
    member: &Member,
    item: &Value,
    replayed: bool,
) -> Result<(), RecoveryRefusal> {
    let claim = member
        .claim_name
        .as_deref()
        .ok_or(RecoveryRefusal::Association)?;
    if !item["request"]["temporal"]["subject"]["protocol"].is_object()
        || (replayed && item["replay"]["target"]["state_clause"] != claim.replace("::", "."))
    {
        return Err(RecoveryRefusal::Association);
    }
    // The authenticated writer binds the finding to the checked protocol.
    // The parent requires the exact protocol wire shape within its lease.
    fsl_replay::read_protocol_counterexample(&item["counterexample"])
        .map_err(|_| RecoveryRefusal::Malformed)?;
    Ok(())
}

fn check_native_closure_summary(
    member: &Member,
    item: &Value,
    certificate: &Value,
    bytes: u64,
) -> Result<(), RecoveryRefusal> {
    let record = &item["record"];
    if member.backend.as_deref() != Some("en-1")
        || member.kind.as_deref() != Some("temporal-satisfaction")
        || certificate["checker"] != fsl_replay::CertificateChecker::Closure.as_str()
        || record["settled_by"] != "result"
        || record["result"] != "proved"
        || Certification::deserialize(&record["certification"]).ok()
            != Some(Certification::Certified)
        || !matches!(
            fsl_replay::read_plugin_basis(&record["basis"]),
            Ok(Ok(fsl_replay::ProofBasis::Exhaustive))
        )
    {
        return Err(RecoveryRefusal::Unavailable);
    }
    let summary = certificate.as_object().ok_or(RecoveryRefusal::Malformed)?;
    let identity = summary.get("identity").ok_or(RecoveryRefusal::Malformed)?;
    if summary.len() != 3 || summary.get("accepted").and_then(Value::as_bool) != Some(true) {
        return Err(RecoveryRefusal::Malformed);
    }
    if Some(canonical_digest(identity, bytes)?) != member.identity_sha256 {
        return Err(RecoveryRefusal::Association);
    }
    Ok(())
}

/// Admit native terminal encoding scratch from the actual settled tree.
#[doc(hidden)]
pub fn reserve_native_terminal(
    outcome: &Value,
    limits: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<StorageLease, RecoveryRefusal> {
    let tree = structural_echo_workspace(outcome, 0)?;
    let mut storage = exec.builder().reserve(0).map_err(RecoveryRefusal::Stopped)?;
    resize_terminal_workspace(
        &mut storage,
        terminal_workspace(tree, limits.bytes.min(tree.saturating_mul(6))),
        0,
        limits,
    )?;
    Ok(storage)
}

// Allow for the native or decoded tree, the reader's normalized values and
// typed context, and the wire buffers, including canonical re-encoding.
fn terminal_workspace(tree: u64, wire: u64) -> Option<u64> {
    tree.checked_mul(3)?
        .checked_add(wire.checked_mul(6)?)?
        .checked_add(4096)
}

/// Resize a lease whose requested size already expresses allocated bytes.
#[doc(hidden)]
pub fn resize_terminal_workspace(
    storage: &mut StorageLease,
    allocated: Option<u64>,
    retained: u64,
    limits: RecoveryLimits,
) -> Result<(), RecoveryRefusal> {
    let total = allocated.and_then(|size| retained.checked_add(size));
    let total = total
        .filter(|size| *size <= limits.workspace_bytes)
        .ok_or_else(|| {
            RecoveryRefusal::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
                class: StorageClass::Workspace,
                bound: limits.workspace_bytes,
                requested: total.map_or(Needed::Unrepresentable, Needed::Exact),
            }))
        })?;
    storage
        .resize(total - retained)
        .map_err(RecoveryRefusal::Stopped)
}

/// Admit measured private terminal decode scratch before owning its tree.
#[doc(hidden)]
pub fn reserve_terminal_read(
    bytes: &[u8],
    nodes: u64,
    retained: u64,
    limits: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<StorageLease, RecoveryRefusal> {
    let size = byte_count(bytes)?;
    let mut storage = exec.builder().reserve(0).map_err(RecoveryRefusal::Stopped)?;
    // This pass retains no tree. A JSON string may require decoder scratch
    // up to the wire size before the visitor sees it.
    resize_terminal_workspace(
        &mut storage,
        size.checked_mul(2)
            .and_then(|bytes| bytes.checked_add(4096)),
        retained,
        limits,
    )?;
    let count = terminal_node_count(bytes, nodes)?;
    resize_terminal_workspace(
        &mut storage,
        count
            .checked_mul(TERMINAL_NODE_BYTES)
            .and_then(|tree| tree.checked_add(size))
            .and_then(|tree| terminal_workspace(tree, size)),
        retained,
        limits,
    )?;
    Ok(storage)
}

const TERMINAL_NODE_BYTES: u64 = 240;

fn terminal_node_count(bytes: &[u8], maximum: u64) -> Result<u64, RecoveryRefusal> {
    use serde::de::DeserializeSeed as _;

    let mut remaining = Some(maximum);
    let mut input = serde_json::Deserializer::from_slice(bytes);
    if TerminalNodeCounter(&mut remaining).deserialize(&mut input).is_err() {
        return Err(if remaining.is_none() {
            RecoveryRefusal::Limit
        } else {
            RecoveryRefusal::Malformed
        });
    }
    input.end().map_err(|_| RecoveryRefusal::Malformed)?;
    Ok(maximum - remaining.ok_or(RecoveryRefusal::Limit)?)
}

struct TerminalNodeCounter<'a>(&'a mut Option<u64>);

impl<'de> de::DeserializeSeed<'de> for TerminalNodeCounter<'_> {
    type Value = ();

    fn deserialize<D: de::Deserializer<'de>>(self, input: D) -> Result<(), D::Error> {
        *self.0 = self.0.and_then(|remaining| remaining.checked_sub(1));
        if self.0.is_none() {
            return Err(de::Error::custom("terminal node ceiling"));
        }
        input.deserialize_any(self)
    }
}

impl<'de> de::Visitor<'de> for TerminalNodeCounter<'_> {
    type Value = ();

    fn expecting(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str("a JSON value")
    }

    fn visit_map<A: de::MapAccess<'de>>(self, mut map: A) -> Result<(), A::Error> {
        while map.next_key::<de::IgnoredAny>()?.is_some() {
            map.next_value_seed(TerminalNodeCounter(self.0))?;
        }
        Ok(())
    }

    fn visit_seq<A: de::SeqAccess<'de>>(self, mut sequence: A) -> Result<(), A::Error> {
        while sequence.next_element_seed(TerminalNodeCounter(self.0))?.is_some() {}
        Ok(())
    }

    fn visit_unit<E: de::Error>(self) -> Result<(), E> {
        Ok(())
    }

    fn visit_bool<E: de::Error>(self, _: bool) -> Result<(), E> {
        Ok(())
    }

    fn visit_i64<E: de::Error>(self, _: i64) -> Result<(), E> {
        Ok(())
    }

    fn visit_u64<E: de::Error>(self, _: u64) -> Result<(), E> {
        Ok(())
    }

    fn visit_f64<E: de::Error>(self, _: f64) -> Result<(), E> {
        Ok(())
    }

    fn visit_str<E: de::Error>(self, _: &str) -> Result<(), E> {
        Ok(())
    }
}

fn check_proved_record(record: &Value, require_certified: bool) -> Result<(), RecoveryRefusal> {
    let certification = Certification::deserialize(&record["certification"])
        .map_err(|_| RecoveryRefusal::Malformed)?;
    if require_certified && certification != Certification::Certified {
        return Err(RecoveryRefusal::Association);
    }
    let basis = &record["basis"];
    if basis["type"] == "bounded-proof" {
        let checks = basis["checks"]
            .as_u64()
            .and_then(|count| u32::try_from(count).ok())
            .filter(|count| *count != 0)
            .ok_or(RecoveryRefusal::Malformed)?;
        let expected = serde_json::to_value(fsl_replay::ProofBasis::Checks {
            success_checks: checks,
        })
        .map_err(|_| RecoveryRefusal::Malformed)?;
        if *basis != expected {
            return Err(RecoveryRefusal::Malformed);
        }
    } else {
        fsl_replay::read_plugin_basis(basis)
            .map_err(|_| RecoveryRefusal::Malformed)?
            .map_err(|_| RecoveryRefusal::Unavailable)?;
    }
    Ok(())
}

fn terminal_member_needs_context(name: &str, value: &Value) -> bool {
    match name {
        "diagnostics" | "call_stack" => {
            !value.is_null() && !value.as_array().is_some_and(Vec::is_empty)
        }
        "diagnostic"
        | "load_buffering_diagnostics"
        | "location"
        | "locus"
        | "where"
        | "certificate"
        | "certificate_document"
        | "counterexample"
        | "replay"
        | "identity"
        | "discharge" => !value.is_null(),
        _ => match value {
            Value::Object(object) => {
                (object.contains_key("package")
                    && object.contains_key("path")
                    && object.contains_key("ordinal"))
                    || object
                        .iter()
                        .any(|(name, value)| terminal_member_needs_context(name, value))
            }
            Value::Array(items) => items
                .iter()
                .any(|item| terminal_member_needs_context("", item)),
            _ => false,
        },
    }
}

fn graph_free(item: &Value) -> bool {
    !matches!(
        item["result"].as_str(),
        Some("proved" | "refuted" | "tested" | "measured")
    ) && !matches!(
        item["record"]["result"].as_str(),
        Some("proved" | "refuted" | "tested" | "measured")
    ) && !held_identity::needs_hold(item)
        && !has_held_operand(item)
}

fn valid_pre_engine_context(item: &Value) -> bool {
    item.as_object().is_some_and(|members| {
        members.iter().all(|(name, value)| {
            // The retained request is checked against the exact graph-held
            // echo digest on admission, before any recovered outcome.
            name == "request"
                || (graph_free(value) && !contextual_member_needs_context(name, value))
        })
    })
}

fn location_free_diagnostic(value: &Value) -> bool {
    value.as_object().is_some_and(|members| {
        members
            .iter()
            .all(|(name, member)| !terminal_member_needs_context(name, member))
    })
}

fn contextual_member_needs_context(name: &str, value: &Value) -> bool {
    match name {
        "diagnostic" => !value.is_null() && !location_free_diagnostic(value),
        "diagnostics" => {
            !value.is_null()
                && !value
                    .as_array()
                    .is_some_and(|items| items.iter().all(location_free_diagnostic))
        }
        "record" => value.as_object().is_none_or(|members| {
            members
                .iter()
                .any(|(name, value)| contextual_member_needs_context(name, value))
        }),
        _ => terminal_member_needs_context(name, value),
    }
}

fn has_held_operand(value: &Value) -> bool {
    match value {
        Value::Object(object) => {
            object
                .get("path")
                .and_then(Value::as_array)
                .is_some_and(|path| {
                    path.iter().any(|segment| {
                        segment.get("index").is_some()
                            || segment.get("operand").is_some()
                            || segment.get("node").is_some_and(Value::is_number)
                    })
                })
                || object.values().any(has_held_operand)
        }
        Value::Array(items) => items.iter().any(has_held_operand),
        _ => false,
    }
}

fn project_record(
    record: &TerminalRecord,
    claim_name: Option<String>,
    scoped: bool,
    request: Option<Value>,
    output: &mut OutputAdmission,
    exec: &EvalContext<'_>,
) -> Result<Value, RecoveryRefusal> {
    let wire = WireLimits::new(exec.bounds(), exec.builder());
    let written = OutcomeItem::wire_from_analyze_using(record, None, None, output, &wire)
        .map_err(outcome_item_document_error)?;
    let disposed = record.settled_by_disposition();
    let accounting = fsl_replay::outcome::accounting::ItemAccounting::from_terminal_using(
        record,
        output,
        exec.bounds(),
        exec.builder(),
    )
    .map_err(|error| accounting_document_error(exec, error))?;
    let mut item = item_document(
        written,
        ItemMembers {
            recording_payload: None,
            accounting,
            claim_name,
            request,
            identity: None,
            target: None,
            detail: None,
            scoped,
            axes: OutcomeAxes::of_record(record.value(), disposed),
            producer: None,
            disposed,
            smt_cross_check_disagreement: None,
        },
        Some(output),
        Some(wire),
    )?;
    if !valid_pre_engine_context(&item) {
        return Err(RecoveryRefusal::UnavailableProjection(
            "graph-free disposition",
        ));
    }
    project_prove_results(std::slice::from_mut(&mut item))?;
    Ok(item)
}

fn read_receipt(
    bytes: &[u8],
    ceiling: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<(WireReceipt, StorageLease), RecoveryRefusal> {
    let size = byte_count(bytes)?;
    if size > ceiling.bytes {
        return Err(RecoveryRefusal::Limit);
    }
    let storage = reserve_workspace(size, ceiling, exec)?;
    require_canonical(bytes, size)?;
    let wire: WireReceipt =
        serde_json::from_slice(bytes).map_err(|_| RecoveryRefusal::Malformed)?;
    if wire.members.is_empty()
        || wire.replay_bytes > ceiling.bytes
        || wire.projected_nodes > ceiling.projected_nodes
        || wire.replay_bytes > wire.configured_replay_bytes
        || wire.projected_nodes > wire.configured_projected_nodes
        || size > wire.replay_bytes
    {
        return Err(RecoveryRefusal::Limit);
    }
    Ok((wire, storage))
}

fn require_canonical(bytes: &[u8], size: u64) -> Result<(), RecoveryRefusal> {
    let value = filament_canonical::read(bytes, size).map_err(|_| RecoveryRefusal::Malformed)?;
    let mut canonical = Vec::new();
    let mut writer =
        filament_canonical::Writer::new(&mut canonical, filament_canonical::Limits::new(size));
    value
        .encode_into(&mut writer)
        .map_err(|_| RecoveryRefusal::Malformed)?;
    writer.finish().map_err(|_| RecoveryRefusal::Malformed)?;
    if canonical != bytes {
        return Err(RecoveryRefusal::Malformed);
    }
    Ok(())
}

fn canonical_digest(value: &Value, max_bytes: u64) -> Result<[u8; 32], RecoveryRefusal> {
    let bytes = canonical_json::encode_value_with_limit(value, max_bytes)
        .map_err(|_| RecoveryRefusal::Limit)?;
    Ok(Sha256::digest(bytes).into())
}

fn byte_count(bytes: &[u8]) -> Result<u64, RecoveryRefusal> {
    u64::try_from(bytes.len()).map_err(|_| RecoveryRefusal::Limit)
}

fn reserve_projection_workspace(
    additional: u64,
    retained: u64,
    ceiling: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<StorageLease, RecoveryRefusal> {
    if retained
        .checked_add(additional)
        .is_none_or(|total| total > ceiling.workspace_bytes)
    {
        return Err(RecoveryRefusal::Limit);
    }
    exec.builder()
        .reserve(additional)
        .map_err(RecoveryRefusal::Stopped)
}

// Charge the full structural tree before cloning it. Its held encoding is
// often much smaller, so the terminal wire limit is not a clone allowance.
fn structural_echo_workspace(value: &Value, depth: u8) -> Result<u64, RecoveryRefusal> {
    if depth == 96 {
        return Err(RecoveryRefusal::Limit);
    }
    let total = match value {
        Value::Object(object) => object.iter().try_fold(1_u64, |total, (key, value)| {
            let child = structural_echo_workspace(value, depth + 1)?;
            let key_bytes = byte_count(key.as_bytes())?;
            total
                .checked_add(child)
                .and_then(|total| total.checked_add(key_bytes))
                .ok_or(RecoveryRefusal::Limit)
        })?,
        Value::Array(items) => items.iter().try_fold(1_u64, |total, value| {
            total
                .checked_add(structural_echo_workspace(value, depth + 1)?)
                .ok_or(RecoveryRefusal::Limit)
        })?,
        Value::String(text) => byte_count(text.as_bytes())?
            .checked_add(1)
            .ok_or(RecoveryRefusal::Limit)?,
        _ => 1,
    };
    total.checked_add(TERMINAL_NODE_BYTES).ok_or(RecoveryRefusal::Limit)
}

fn spend_wire(remaining: &mut u64, bytes: usize) -> Result<(), RecoveryRefusal> {
    let bytes = u64::try_from(bytes).map_err(|_| RecoveryRefusal::Limit)?;
    *remaining = remaining.checked_sub(bytes).ok_or(RecoveryRefusal::Limit)?;
    Ok(())
}

fn check_occurrence_size(
    node: filament_exact::NodeKeyView<'_>,
    remaining: &mut u64,
    depth: u8,
) -> Result<(), RecoveryRefusal> {
    // Leave headroom for the enclosing typed receipt and serde reader.
    if depth == 48 {
        return Err(RecoveryRefusal::Limit);
    }
    spend_wire(remaining, 32)?;
    spend_wire(remaining, node.package().len())?;
    for segment in node.path() {
        match segment {
            filament_exact::PathSegmentView::Text(text) => {
                spend_wire(remaining, 2)?;
                spend_wire(remaining, text.len())?;
            }
            filament_exact::PathSegmentView::Node(node) => {
                check_occurrence_size(node, remaining, depth + 1)?;
            }
        }
    }
    Ok(())
}

#[doc(hidden)]
pub fn reserve_workspace(
    bytes: u64,
    limits: RecoveryLimits,
    exec: &EvalContext<'_>,
) -> Result<StorageLease, RecoveryRefusal> {
    let mut lease = exec
        .builder()
        .reserve(0)
        .map_err(RecoveryRefusal::Stopped)?;
    grow_workspace(&mut lease, bytes, 0, limits)?;
    Ok(lease)
}

fn projection_size(escaped_fields: u64, fixed_or_measured: u64) -> Result<u64, RecoveryRefusal> {
    escaped_fields
        .checked_mul(6)
        .and_then(|size| size.checked_add(fixed_or_measured))
        .ok_or(RecoveryRefusal::Limit)
}

fn grow_workspace(
    lease: &mut StorageLease,
    bytes: u64,
    other_live: u64,
    limits: RecoveryLimits,
) -> Result<(), RecoveryRefusal> {
    // Each wire token may occupy a map slot or typed row. Allow for the
    // parser tree, normalized tree, typed copies and writer scratch together.
    let amount = bytes
        .checked_mul(512)
        .and_then(|bytes| bytes.checked_add(4096))
        .filter(|amount| {
            amount
                .checked_add(other_live)
                .is_some_and(|total| total <= limits.workspace_bytes)
        })
        .ok_or(RecoveryRefusal::Limit)?;
    lease.resize(amount).map_err(RecoveryRefusal::Stopped)
}

#[cfg(test)]
mod tests {
    use super::{
        graph_free, held_identity, json, location_free_diagnostic, ordinary_model_witness,
        reserve_native_terminal, reserve_terminal_read, terminal_node_count, RecoveryLimits,
        RecoveryRefusal,
    };
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-127-AC-21")]
    fn authenticated_prove_accepts_an_ordinary_model_counterexample_basis() {
        let item = json!({
            "checking": "not-checked",
            "axes": {"settlement": "decisive-counterexample"},
            "counterexample": {"trace": "model"},
            "record": {"result": "refuted"}
        });
        assert!(ordinary_model_witness(&item));

        let mut replayed = item.clone();
        replayed["replay"] = json!({"reproduced": true});
        assert!(!ordinary_model_witness(&replayed));

        let mut checked = item;
        checked["checking"] = json!("checked");
        assert!(!ordinary_model_witness(&checked));
    }

    #[test]
    fn private_terminal_diagnostics_require_location_free_payloads() {
        let plain = json!({"code":"invalid_capability","cause":"unknown-claim",
            "message":"unknown claim","locus":null,"details":{"claim":"Missing"}});
        assert!(location_free_diagnostic(&plain));
        let mut located = plain.clone();
        located["locus"] = json!({"kind":"document","pointer":"/items/1"});
        assert!(!location_free_diagnostic(&located));
        let mut nested = plain;
        nested["details"]["stop"] = json!({"call_stack":[{"callee":"evaluate"}]});
        assert!(!location_free_diagnostic(&nested));
    }

    #[test]
    fn terminal_projection_obeys_the_admitted_node_ceiling() {
        let bytes = br#"{"items":[{"claim_name":"checked"}]}"#;
        assert_eq!(terminal_node_count(bytes, 4).unwrap(), 4);
        assert!(matches!(
            terminal_node_count(bytes, 3),
            Err(RecoveryRefusal::Limit)
        ));
    }

    #[test]
    fn native_trace_workspace_depends_on_measured_wire_and_tree() {
        use filament_exact::{Cancel, Needed, PhysicalStop, Stop};

        let cancel = Cancel::new();
        let bounds = fsl_replay_spine::route::route_bounds(
            fsl_replay_base::limits::default_value_limits(),
            &cancel,
        );
        let exec =
            fsl_replay_spine::route::route_ctx(&bounds, filament_eval::StorageLimits::default());
        let limits = RecoveryLimits {
            bytes: fsl_replay_base::bounds::DEFAULT_REPLAY_INPUT_BYTES,
            meaning_bytes: 257 * 1024 * 1024,
            projected_nodes: fsl_foundation::setting::DEFAULT_OUTPUT_PROJECTED_NODES,
            workspace_bytes: filament_eval::StorageLimits::default().builder_bytes,
        };
        let step = json!({"transition":{"type":"protocol-transition","operation":"review"},
            "post_state":{"type":"state-key","value":"0123456789abcdef"}});
        let trace = json!({"counterexample":{"prefix": vec![step; 8192], "loop":[]}});
        let wire = fsl_foundation::canonical_json::encode_value(&trace).unwrap();
        assert!(u64::try_from(wire.len()).unwrap() > limits.workspace_bytes / 512);
        let writing = reserve_native_terminal(&trace, limits, &exec).unwrap();
        let reading = reserve_terminal_read(&wire, limits.projected_nodes, 0, limits, &exec).unwrap();
        let bound = reading.bytes() - 1;
        drop(reading);
        drop(writing);
        let constrained = RecoveryLimits {
            workspace_bytes: bound,
            ..limits
        };
        assert!(matches!(
            reserve_terminal_read(&wire, limits.projected_nodes, 0, constrained, &exec),
            Err(RecoveryRefusal::Stopped(Stop::Physical(PhysicalStop::WorkspaceLimit {
                bound: actual, requested: Needed::Exact(needed), ..
            }))) if actual == bound && needed == bound + 1
        ));
    }

    #[test]
    fn recovery_refuses_pre_engine_rows_with_already_held_operands() {
        for segment in [json!({"index": 3}), json!({"operand": 3})] {
            let item = json!({"record": {"location": {
                "package": "test/model", "path": ["check", segment], "ordinal": 0
            }}});
            assert!(!held_identity::needs_hold(&item));
            assert!(!graph_free(&item));
        }
    }
}

fn read_projected(
    rows: Vec<(bool, Value)>,
    registry: &[RegistryEntry],
) -> Result<OutcomeDocumentRead, RecoveryRefusal> {
    Ok(fsl_replay::outcome::read_outcome_document_owned(
        projected_document(rows, registry, OutcomeStage::S4)?,
    )?)
}

fn projected_document(
    rows: Vec<(bool, Value)>,
    registry: &[RegistryEntry],
    stage: OutcomeStage,
) -> Result<Value, RecoveryRefusal> {
    let mut categories = Vec::new();
    let mut gaps = Vec::new();
    let mut items = Vec::new();
    for (required, item) in rows {
        let category = Category::ALL
            .into_iter()
            .find(|category| item["category"].as_str() == Some(category.as_str()))
            .ok_or(RecoveryRefusal::Malformed)?;
        categories.push(category);
        if required {
            gaps.push(json!({
                "request_index": item["request_index"],
                "reason": "not-proved",
                "result": item["record"]["result"].as_str().unwrap_or("invalid-request"),
            }));
        }
        items.push(item);
    }
    let category = Category::most_severe(categories.iter().map(|category| category.exit_code()))
        .and_then(|exit| {
            categories
                .into_iter()
                .find(|category| category.exit_code() == exit)
        })
        .unwrap_or(Category::Success);
    let mut document = outcome_document_data_value(
        &OutcomeDocument::new(Operation::Prove, Some(stage), category),
        Operation::Prove,
    )?;
    attach_run_inventory(&mut document, items, gaps, registry);
    Ok(document)
}
