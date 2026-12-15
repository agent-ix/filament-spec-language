// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: canonical breadth-first discovery retaining all explored edges.
//!
//! Under a symmetry group (ADR-021 EI-2, EI-3) every initial state and every
//! successor is canonicalised through the system's `canonical` hook before
//! it is keyed, and each retained edge keeps the permutation its target was
//! canonicalised by: the annotated quotient (AQ-1).

use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use std::collections::BTreeMap;

use filament_canonical::Encode;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_eval::simulation::protocol::ProtocolSystem;
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{
    ExpansionStop, ExplorationLimits, Limit, Outcome, Permutation, Stats, SymmetryGroup,
    TransitionSystem,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use ix_trace_rs::implements;

use super::fingerprint::{fingerprint, FingerprintOptions};
use super::spill::{Frontier, Resident, Scratch, SeenSet, SpillStorageError};
use crate::model_check::refusal::ModelCheckRefusal;
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};

/// The successors a state is expanded through under partial-order reduction.
pub enum Choice<T> {
    /// Every successor: the state is fully expanded.
    All,
    /// The successors reached through these transitions: an ample set.
    Only(Vec<T>),
}

/// ADR-021 EI-2 and POR-6: the choice of an ample set at one state of a
/// system, made by the caller that knows the system's footprints and the
/// item's visibility.
pub trait Ample<S: TransitionSystem> {
    /// The transitions to expand `state` through. `findings` are the
    /// expansion's, and `successors` its canonical successors in
    /// exploration order, each with the transition that reaches it and
    /// whether its target is a state not yet discovered (C3).
    ///
    /// # Errors
    ///
    /// The [`ExpansionStop`] that ends the run when no choice can be made.
    fn choose(
        &self,
        state: &S::State,
        findings: &[S::Finding],
        successors: &[(&S::TransitionId, bool)],
    ) -> Result<Choice<S::TransitionId>, ExpansionStop>;
}

/// A state handle in one retained graph, assigned in discovery order.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ProductStateId(pub usize);

impl ProductStateId {
    /// Construct a handle for a state's zero-based discovery index.
    pub const fn from_index(index: usize) -> Self {
        Self(index)
    }

    /// Zero-based discovery index; meaningful only within its graph.
    pub const fn index(self) -> usize {
        self.0
    }
}

/// The result of checking whether an identified candidate fits the retained
/// state budget. A new candidate enters the route's retained representation
/// only after `New`.
pub enum CandidateAdmission<T = ()> {
    /// The candidate coalesces with an already retained state.
    Existing(usize),
    /// The candidate is distinct and has a state slot reserved for it.
    New(T),
    /// An existing key whose route must also retain a rejecting candidate.
    ExistingAndNew(usize, T),
    /// The candidate is distinct, but no state slot remains.
    OverLimit,
}

/// Drive one FIFO breadth-first frontier. A route step expands the next
/// frontier item (or ordered batch), admits its candidates, and returns
/// `false` when its frontier is empty or the run has stopped.
#[implements("FR-126-AC-26")]
pub fn drive_fifo<E>(mut step: impl FnMut() -> Result<bool, E>) -> Result<(), E> {
    while step()? {}
    Ok(())
}

/// Check a lightweight candidate identity before constructing its retained
/// route representation. Duplicate identity extraction is required to
/// preserve state coalescing; a new candidate past `max_states` is refused
/// before its route node or payload is built or stored.
#[implements("FR-126-AC-26")]
pub fn admit_candidate<T>(
    known: &mut SeenSet,
    identity: &[u8],
    state_count: usize,
    max_states: usize,
    retain_existing: bool,
    materialize: impl FnOnce() -> T,
) -> Result<CandidateAdmission<T>, SpillStorageError> {
    Ok(admit_candidate_from_lookup(
        known.get(identity)?,
        state_count,
        max_states,
        retain_existing,
        materialize,
    ))
}

/// Apply the same admission order to borrowed keys and streamed lookups.
#[implements("FR-126-AC-26")]
pub fn admit_candidate_from_lookup<T>(
    existing: Option<usize>,
    state_count: usize,
    max_states: usize,
    retain_existing: bool,
    materialize: impl FnOnce() -> T,
) -> CandidateAdmission<T> {
    if let Some(index) = existing {
        if !retain_existing {
            return CandidateAdmission::Existing(index);
        }
        if state_count >= max_states {
            return CandidateAdmission::OverLimit;
        }
        return CandidateAdmission::ExistingAndNew(index, materialize());
    }
    if state_count >= max_states {
        return CandidateAdmission::OverLimit;
    }
    CandidateAdmission::New(materialize())
}

/// A transition system that can retain compact data and restore a state
/// without re-expanding it.
pub trait RetainedTransitionSystem: TransitionSystem {
    /// Per-state reconstruction data retained after the live payload drops.
    type Reconstruction: Clone + std::fmt::Debug;

    /// Capture reconstruction data while the state is live.
    fn reconstruction(
        &self,
        state: &Self::State,
    ) -> Result<Self::Reconstruction, filament_canonical::Error>;

    /// Capture reconstruction under the operation's canonical identity allowance.
    fn reconstruction_with_identity(
        &self,
        state: &Self::State,
        _identity: IdentityLimits,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        self.reconstruction(state)
    }

    /// Restore under the operation's canonical identity allowance.
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        _identity: IdentityLimits,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore(reconstruction)
    }

    /// Rebuild a state from its captured data without calling `successors`.
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
    ) -> Result<Self::State, StateRebuildError>;
}

impl RetainedTransitionSystem for ModelSystem<'_> {
    type Reconstruction = ModelReconstruction;

    #[implements("FR-101-AC-21")]
    fn reconstruction(
        &self,
        state: &ModelSimState,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        self.reconstruction_with_identity(state, IdentityLimits::default())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn reconstruction_with_identity(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        if let Some(payload) = self.packed_state(state) {
            return Ok(ModelReconstruction::Packed(payload));
        }
        encode(&self.key(state), identity).map(ModelReconstruction::CanonicalKey)
    }

    #[implements("FR-101-AC-21")]
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_with_identity(reconstruction, IdentityLimits::default())
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        identity: IdentityLimits,
    ) -> Result<Self::State, StateRebuildError> {
        match reconstruction {
            ModelReconstruction::Packed(payload) => self
                .restore_packed_state(payload)
                .ok_or_else(|| {
                    StateRebuildError::Restore("packed model restore is unavailable".into())
                })?
                .map_err(|stop| StateRebuildError::Restore(format!("{:?}", stop.cause))),
            ModelReconstruction::CanonicalKey(key) => self
                .restore_state_key_for_reconstruction(key, identity)
                .map_err(model_restore_error),
        }
    }
}

/// Compact reconstruction retained by the generic explorer for model states.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ModelReconstruction {
    /// Typed finite layout or canonical-byte fallback from the model system.
    Packed(fsl_eval::simulation::PackedPayload),
    /// Fallback when the model has no in-process snapshot hook.
    CanonicalKey(Vec<u8>),
}

impl<M> RetainedTransitionSystem for ProtocolSystem<'_, M>
where
    M: fsl_eval::simulation::protocol::MemoryModel,
{
    type Reconstruction = fsl_eval::simulation::protocol::ProtocolStateReconstruction<M::Component>;

    fn reconstruction(
        &self,
        state: &Self::State,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        ProtocolSystem::reconstruction(self, state)
    }

    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_reconstruction(reconstruction)
            .map_err(|error| StateRebuildError::Restore(error.to_string()))
    }
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn reconstruction_with_identity(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
    ) -> Result<Self::Reconstruction, filament_canonical::Error> {
        ProtocolSystem::reconstruction_with_identity(self, state, identity)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        identity: IdentityLimits,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_reconstruction_with_identity(reconstruction, identity)
            .map_err(model_restore_error)
    }
}

/// `runtime_invariant`/`established-invariant-broken`: a system asked to
/// canonicalise under a group it does not offer symmetry for.
const NOT_OFFERED: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");

/// Every explored edge, including incoming, back, self and parallel edges.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetainedEdge<T> {
    /// Source state handle.
    pub source: ProductStateId,
    /// Actual transition identity, never a formatted display surrogate.
    pub transition: usize,
    /// Coalesced target state handle.
    pub target: ProductStateId,
    /// The permutation `π` the target was canonicalised by: the target is
    /// `π(t(source))` (ADR-021 AQ-1). The identity under the trivial group.
    pub permutation: Option<Permutation>,
    _transition: std::marker::PhantomData<fn() -> T>,
}

/// A discovered state with its canonical identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetainedState<S, F, R> {
    /// Live payload while the node waits for expansion.
    pub state: Option<S>,
    /// Full RFC 8785 bytes in exact mode; absent when the run retains only a
    /// fixed-width fingerprint identity.
    pub key: Option<Vec<u8>>,
    /// The truncated HMAC identity in fingerprint mode; absent in exact mode.
    pub identity: Option<Vec<u8>>,
    /// Shortest breadth-first depth.
    pub depth: usize,
    /// Findings, only when every successor was processed.
    pub findings: Vec<F>,
    /// Whether all successors were processed; false on a partial expansion.
    pub expanded: bool,
    /// First-discovery edge, absent for initial states.
    pub parent: Option<usize>,
    /// Compact system-owned data for callback-free state reconstruction.
    pub reconstruction: R,
}

/// An immutable retained graph, possibly partial when exploration stopped.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetainedGraph<S, T, F, R> {
    pub(super) states: Vec<RetainedState<S, F, R>>,
    pub(super) edges: Vec<RetainedEdge<T>>,
    /// Distinct transition identities referenced by retained edges.
    transitions: Vec<T>,
    pub(super) outgoing: Vec<Vec<usize>>,
    initial: Vec<ProductStateId>,
    fingerprint_key_inputs: u64,
}

impl<S, T, F, R> RetainedGraph<S, T, F, R> {
    /// States in canonical breadth-first discovery order.
    pub fn states(&self) -> &[RetainedState<S, F, R>] {
        &self.states
    }
    /// The bytes used for coalescing: a full key in exact mode or a
    /// fixed-width fingerprint in fingerprint mode.
    pub fn identity(&self, id: ProductStateId) -> Option<&[u8]> {
        let state = self.states.get(id.0)?;
        state.identity.as_deref().or(state.key.as_deref())
    }
    /// Edges in exploration order, including repeated edges.
    pub fn edges(&self) -> &[RetainedEdge<T>] {
        &self.edges
    }
    /// Distinct transition identities referenced by retained edges.
    pub fn transitions(&self) -> &[T] {
        &self.transitions
    }
    /// The transition identity interned for a retained edge.
    pub fn transition(&self, edge: &RetainedEdge<T>) -> Option<&T> {
        self.transitions.get(edge.transition)
    }
    /// The target permutation, or identity when symmetry is trivial.
    pub fn permutation(&self, edge: &RetainedEdge<T>) -> Permutation {
        edge.permutation
            .clone()
            .unwrap_or_else(Permutation::identity)
    }
    /// Distinct admitted initial states, in canonical key order.
    pub fn initial(&self) -> &[ProductStateId] {
        &self.initial
    }
    /// Fingerprint-key input occurrences recorded by its exploration.
    #[implements("FR-126-AC-33")]
    pub fn fingerprint_key_inputs(&self) -> u64 {
        self.fingerprint_key_inputs
    }
    /// Look up a handle; a handle from another graph may be out of range.
    pub fn state(&self, id: ProductStateId) -> Option<&RetainedState<S, F, R>> {
        self.states.get(id.0)
    }
    /// Retained outgoing edges of a handle, in canonical successor order.
    pub fn outgoing(&self, id: ProductStateId) -> impl Iterator<Item = &RetainedEdge<T>> {
        self.outgoing
            .get(id.0)
            .into_iter()
            .flatten()
            .filter_map(|index| self.edges.get(*index))
    }

    /// Retained edge indices out of `id`, in canonical successor order.
    pub(crate) fn outgoing_indices(&self, id: ProductStateId) -> &[usize] {
        self.outgoing.get(id.0).map_or(&[], Vec::as_slice)
    }

    /// Rebuild a node's model state without repeating its expansion.
    #[implements("FR-126-AC-32")]
    pub fn state_at<System>(
        &self,
        system: &System,
        id: ProductStateId,
    ) -> Result<S, StateRebuildError>
    where
        System:
            RetainedTransitionSystem<State = S, TransitionId = T, Finding = F, Reconstruction = R>,
        S: Clone,
    {
        let Some(node) = self.states.get(id.0) else {
            return Err(StateRebuildError::UnknownState);
        };
        if let Some(state) = &node.state {
            return Ok(state.clone());
        }
        system.restore(&node.reconstruction)
    }

    /// An empty graph for a producer that drives its own discovery order and
    /// uses the graph as its node and edge store (the untimed EN-5 product).
    /// Such a graph keeps no canonical identity: states have no `key` or
    /// `identity`, no `parent` edge and no `initial` list; the producer keeps
    /// whatever of those it needs in its own payload.
    pub fn store() -> Self {
        Self {
            states: Vec::new(),
            edges: Vec::new(),
            transitions: Vec::new(),
            outgoing: Vec::new(),
            initial: Vec::new(),
            fingerprint_key_inputs: 0,
        }
    }

    /// Number of stored states.
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    /// Number of stored edges.
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Store `state` as the next handle, expanded by its producer.
    pub fn push_state(&mut self, state: S, reconstruction: R) -> ProductStateId {
        self.insert(state, reconstruction, None, None, 0, None)
    }

    /// Store one edge with its own label. Labels are never merged, so parallel
    /// edges with equal labels stay distinct.
    pub fn push_edge(&mut self, source: ProductStateId, target: ProductStateId, label: T) {
        let transition = self.transitions.len();
        self.transitions.push(label);
        self.outgoing[source.0].push(self.edges.len());
        self.edges.push(RetainedEdge {
            source,
            transition,
            target,
            permutation: None,
            _transition: std::marker::PhantomData,
        });
    }

    /// The payload of a stored state.
    pub fn payload(&self, id: ProductStateId) -> &S {
        self.states[id.0]
            .state
            .as_ref()
            .expect("a stored state keeps its payload")
    }

    /// The payload of a stored state, mutably.
    pub fn payload_mut(&mut self, id: ProductStateId) -> &mut S {
        self.states[id.0]
            .state
            .as_mut()
            .expect("a stored state keeps its payload")
    }

    /// Hand over the states and, in edge order, each edge's source, target and
    /// label, moving the labels out of the graph.
    pub fn into_store(self) -> (Vec<S>, Vec<(ProductStateId, ProductStateId, T)>) {
        let states = self
            .states
            .into_iter()
            .map(|state| state.state.expect("a stored state keeps its payload"))
            .collect();
        let mut labels = self.transitions.into_iter().map(Some).collect::<Vec<_>>();
        let edges = self
            .edges
            .into_iter()
            .map(|edge| {
                let label = labels[edge.transition]
                    .take()
                    .expect("each edge of a store owns its label");
                (edge.source, edge.target, label)
            })
            .collect();
        (states, edges)
    }

    #[implements("FR-126-AC-33")]
    fn insert(
        &mut self,
        state: S,
        reconstruction: R,
        key: Option<Vec<u8>>,
        identity: Option<Vec<u8>>,
        depth: usize,
        parent: Option<usize>,
    ) -> ProductStateId {
        let id = ProductStateId(self.states.len());
        self.states.push(RetainedState {
            state: Some(state),
            key,
            identity,
            depth,
            findings: Vec::new(),
            expanded: false,
            parent,
            reconstruction,
        });
        self.outgoing.push(Vec::new());
        id
    }

    fn stats(&self, transitions: usize) -> Stats {
        Stats {
            states: self.states.len(),
            transitions,
            depth: self
                .states
                .iter()
                .map(|state| state.depth)
                .max()
                .unwrap_or(0),
        }
    }

    #[implements("FR-126-AC-34")]
    fn frontier(
        &self,
        head: ProductStateId,
        queue: &mut Frontier,
    ) -> Result<Vec<StateKey>, SpillStorageError> {
        let mut frontier = Vec::new();
        let mut next = Some(head.0);
        while let Some(id) = next {
            frontier.push(StateKey::from_canonical_bytes(
                self.identity(ProductStateId(id))
                    .expect("each retained state has an identity")
                    .to_vec(),
            ));
            next = queue.peek_at(frontier.len() - 1)?;
        }
        Ok(frontier)
    }
}

/// Why an expanded graph state could not be reconstructed from its parent path.
#[derive(Debug, thiserror::Error)]
pub enum StateRebuildError {
    /// The requested handle is outside the graph.
    #[error("the retained graph has no such state")]
    UnknownState,
    /// The system could not rebuild a state from its retained metadata.
    #[error("restoring a retained state failed: {0}")]
    Restore(String),
    /// Recreating an initial state failed.
    #[error("recreating a retained root failed: {0}")]
    Initial(ProtocolRefusal),
    /// Replaying an edge stopped during expansion.
    #[error("replaying a retained edge stopped: {0:?}")]
    Expansion(ExpansionStop),
    /// Canonicalizing the replayed state stopped.
    #[error("canonicalizing a replayed state stopped: {0}")]
    Canonicalization(CatalogCode),
    /// Encoding the replayed state failed.
    #[error(transparent)]
    Encoding(#[from] filament_canonical::Error),
    /// A retained identity reader stopped under the operation allowance.
    #[error(transparent)]
    KeyEncoding(EncodingRefusal),
    /// A retained root did not match any initial state.
    #[error("the retained graph root no longer matches an initial state")]
    MissingRoot,
    /// A parent index did not refer to a retained edge.
    #[error("the retained graph parent edge is missing")]
    MissingParentEdge,
    /// The retained transition and target key no longer occur in the expansion.
    #[error("the retained transition no longer reaches its state")]
    MissingTransition,
}

#[implements("FR-259-AC-7")]
/// Convert a model-state restoration failure to the graph kernel's typed refusal.
pub fn model_restore_error(
    error: fsl_eval::simulation::model::ModelRestoreError,
) -> StateRebuildError {
    use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError};
    match error {
        ModelRestoreError::Key(ModelKeyError::Encoding(error)) => {
            StateRebuildError::KeyEncoding(error)
        }
        other => StateRebuildError::Restore(other.to_string()),
    }
}

impl StateRebuildError {
    /// Map a reconstruction failure to its model-check refusal at the requested identity limit.
    pub fn model_refusal(self, identity: IdentityLimits) -> ModelCheckRefusal {
        match self {
            Self::Initial(refusal) => ModelCheckRefusal::Protocol(refusal),
            Self::Encoding(error) => {
                ModelCheckRefusal::Encoding(EncodingRefusal::of(&error, identity))
            }
            Self::Expansion(stop) => ModelCheckRefusal::StateUnobservable(stop),
            Self::KeyEncoding(error) => ModelCheckRefusal::Encoding(error),
            Self::UnknownState
            | Self::Restore(_)
            | Self::Canonicalization(_)
            | Self::MissingRoot
            | Self::MissingParentEdge
            | Self::MissingTransition => crate::model_check::refusal::fault(
                "a-retained-state-restores-from-its-captured-metadata",
            ),
        }
    }
}

/// FR-101 exploration outcome together with the graph it actually retained.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct GraphExploration<S, T, F, R> {
    /// Retained states and edges; incomplete runs keep their explored prefix.
    pub graph: RetainedGraph<S, T, F, R>,
    /// Exploration status, not a temporal verdict or certificate.
    pub outcome: Outcome,
    /// Fingerprint-key input occurrences, including repeats.
    pub fingerprint_key_inputs: u64,
}

#[allow(type_alias_bounds)]
type RetainResult<S: RetainedTransitionSystem> = Result<
    GraphExploration<
        <S as TransitionSystem>::State,
        <S as TransitionSystem>::TransitionId,
        <S as TransitionSystem>::Finding,
        <S as RetainedTransitionSystem>::Reconstruction,
    >,
    RetainError,
>;

/// Why a graph could not be retained.
#[derive(Debug, thiserror::Error)]
pub enum RetainError {
    /// Canonical symmetry stopped with its original key cause.
    #[error(transparent)]
    Key(ModelKeyError),
    /// An initial state failed while it settled.
    #[error(transparent)]
    Initial(ProtocolRefusal),
    /// A state or transition identity has no canonical encoding.
    #[error(transparent)]
    Encoding(#[from] filament_canonical::Error),
    /// Frontier or exact-key index storage failed.
    #[error(transparent)]
    SpillStorage(#[from] SpillStorageError),
}

impl RetainError {
    /// Convert a retained-graph failure to the model-check refusal used by the producer.
    #[implements("FR-126-AC-35")]
    pub fn model_refusal(self, identity: IdentityLimits) -> ModelCheckRefusal {
        match self {
            Self::Key(ModelKeyError::Encoding(error)) => ModelCheckRefusal::Encoding(error),
            Self::Key(other) => ModelCheckRefusal::KeyConstruction(other),
            Self::Initial(error) => ModelCheckRefusal::Protocol(error),
            Self::Encoding(error) => {
                ModelCheckRefusal::Encoding(EncodingRefusal::of(&error, identity))
            }
            Self::SpillStorage(error) => ModelCheckRefusal::SpillStorage(error),
        }
    }
}

/// A bounded graph can only start with enough workspace for all its stores.
#[derive(Clone, Copy, Debug)]
pub struct AdmittedSpill(u64);

/// On denial the owner reports the original byte value, before any key input.
#[implements("FR-126-AC-35")]
pub fn admit_spill(
    ceiling: Option<u64>,
    fingerprint: Option<FingerprintOptions>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> Result<Option<AdmittedSpill>, u64> {
    let Some(bytes) = ceiling else {
        return Ok(None);
    };
    if Resident::new(ceiling).fits(0) {
        return Ok(Some(AdmittedSpill(bytes)));
    }
    if let Some(accounting) = accounting {
        crate::analyze::accounting::update(accounting, |record| {
            record.set_spill_memory_ceiling(bytes)?;
            if let Some(options) = fingerprint {
                record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)?;
            }
            Ok(())
        });
    }
    Err(bytes)
}

/// Limits and identity settings for one retained graph exploration.
pub struct RetainConfig {
    /// State, edge, and work limits applied during exploration.
    pub limits: ExplorationLimits,
    /// Canonical key bounds for retained state identities.
    pub identity: IdentityLimits,
    /// Optional inclusive depth horizon; states at the horizon remain unexpanded.
    pub max_depth: Option<usize>,
    /// Optional keyed fingerprint mode for state identities.
    pub fingerprint: Option<FingerprintOptions>,
    /// Optional in-memory ceiling before the graph's spill indexes are used.
    pub spill_memory_ceiling_bytes: Option<AdmittedSpill>,
}

/// Callbacks used while expanding, keying, and admitting states in a retained graph.
pub struct RetainHooks<S, Prefetch, Poll, Key, Admit>
where
    S: TransitionSystem,
{
    prefetch: Prefetch,
    poll: Poll,
    key: Key,
    /// Called with a new state and its key length before the graph stores it;
    /// a refusal stops the run with its cause.
    admit: Admit,
    _system: std::marker::PhantomData<fn(&S)>,
}

impl<S, Prefetch, Poll, Key, Admit> RetainHooks<S, Prefetch, Poll, Key, Admit>
where
    S: TransitionSystem,
{
    /// Assemble the transition prefetch, cancellation poll, key encoder, and admission callback.
    pub fn new(prefetch: Prefetch, poll: Poll, key: Key, admit: Admit) -> Self {
        Self {
            prefetch,
            poll,
            key,
            admit,
            _system: std::marker::PhantomData,
        }
    }
}

fn encode(
    value: &impl Encode,
    identity: IdentityLimits,
) -> Result<Vec<u8>, filament_canonical::Error> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(identity.input_bytes))
}

/// Retain the reachable graph in FR-101's canonical breadth-first order.
///
/// This low-level graph primitive accepts an already selected system; domain
/// admission and temporal settlement belong to its caller. Limits are inclusive.
/// A depth horizon leaves states at that depth unexpanded. Cancellation polls
/// before each expansion. Coalescing full keys never discards an explored edge.
/// `Stats::transitions` counts examined transitions, including the transition
/// whose new target could not be admitted at the state cap; that edge is not
/// retained because it has no admitted target. Findings require a full expansion.
///
/// # Errors
/// The original construction refusal, or the encoder's typed error when a
/// state or transition identity cannot be encoded within `identity` limits.
pub fn retain<S: RetainedTransitionSystem>(
    system: &S,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    poll: impl FnMut() -> bool,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced(
        system,
        &SymmetryGroup::default(),
        None,
        limits,
        identity,
        max_depth,
        poll,
    )
}

/// [`retain`] with the request's selected state identity mode.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn retain_with_fingerprint<S: RetainedTransitionSystem>(
    system: &S,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting_with_accounting(
        system,
        &SymmetryGroup::default(),
        None,
        config,
        poll,
        |_: &S::State, _: usize| Ok(()),
        accounting,
    )
}

/// `state` canonicalised under `group` by `system`'s hook, with the
/// permutation that maps it there: `state` and the identity under the
/// trivial group.
#[implements("FR-259-AC-7")]
fn canonical<S: TransitionSystem>(
    system: &S,
    group: &SymmetryGroup,
    state: S::State,
    identity: IdentityLimits,
) -> Result<(S::State, Permutation), ModelKeyExpansionError> {
    if group.is_trivial() {
        return Ok((state, Permutation::identity()));
    }
    match system.canonical_with_identity(&state, group, identity) {
        Some(result) => result,
        None => Err(ModelKeyExpansionError::Expansion(ExpansionStop {
            allocation_requested: None,
            cause: NOT_OFFERED,
            limit: None,
        })),
    }
}

/// [`retain`] over the quotient by `group` (ADR-021 EI-2, EI-3): every
/// initial state and successor is replaced by its canonical form before it
/// is keyed, so states coalesce by canonical key, and each edge keeps the
/// permutation of its target. A canonicalisation that stops ends the run
/// `Stopped` with its cause, as an expansion stop does; a system that offers
/// no symmetry stops it with `runtime_invariant`. With `ample`, each state
/// is expanded through the successors it chooses (ADR-021 POR-6): the
/// canonical successors are judged against the states discovered so far,
/// and the edges to the rest are never retained.
///
/// # Errors
/// As [`retain`].
pub fn retain_reduced<S: RetainedTransitionSystem>(
    system: &S,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<S>>,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    poll: impl FnMut() -> bool,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting(
        system,
        group,
        ample,
        RetainConfig {
            limits,
            identity,
            max_depth,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
        },
        poll,
        |_: &S::State, _: usize| Ok(()),
    )
}

/// [`retain_reduced`] that calls `admit` with each new state and its key
/// length before the graph stores it; a refusal stops the run with its cause
/// (FR-255 "Charge before the step").
///
/// # Errors
/// As [`retain`].
pub(super) fn retain_reduced_admitting<S: RetainedTransitionSystem>(
    system: &S,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<S>>,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting_with_accounting(system, group, ample, config, poll, admit, None)
}

/// Retain an admitted graph while preserving actual fingerprint and spill events.
#[implements("FR-621-AC-37")]
pub fn retain_reduced_admitting_with_accounting<S: RetainedTransitionSystem>(
    system: &S,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<S>>,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    let identity = config.identity;
    let hooks = RetainHooks::<S, _, _, _, _>::new(
        |_: &S, _: &[S::State], _: usize| {},
        poll,
        |state: &S::State| encode(&system.key(state), identity),
        admit,
    );
    retain_reduced_with_key_with_accounting(system, group, ample, config, 1, hooks, accounting)
}

/// `retain_reduced` with an internal canonical-key provider. The bytes it
/// returns must be the exact FR-101 encoding of the system's typed key.
#[implements(
    "FR-126-AC-26",
    "FR-126-AC-32",
    "FR-126-AC-33",
    "FR-126-AC-34",
    "FR-126-AC-35"
)]
#[cfg(test)]
pub(super) fn retain_reduced_with_key<S, Prefetch, Poll, Key, Admit>(
    system: &S,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<S>>,
    config: RetainConfig,
    workers: usize,
    hooks: RetainHooks<S, Prefetch, Poll, Key, Admit>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Prefetch: for<'a, 'b> FnMut(&'a S, &'b [S::State], usize),
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    retain_reduced_with_key_with_accounting(system, group, ample, config, workers, hooks, None)
}

/// Retain a product while preserving its actual fingerprint input events across errors.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-34")]
pub fn retain_reduced_with_key_with_accounting<S, Prefetch, Poll, Key, Admit>(
    system: &S,
    group: &SymmetryGroup,
    ample: Option<&dyn Ample<S>>,
    config: RetainConfig,
    workers: usize,
    hooks: RetainHooks<S, Prefetch, Poll, Key, Admit>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Prefetch: for<'a, 'b> FnMut(&'a S, &'b [S::State], usize),
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    let RetainHooks {
        mut prefetch,
        mut poll,
        key,
        mut admit,
        ..
    } = hooks;
    let RetainConfig {
        limits,
        identity: identity_limits,
        max_depth,
        fingerprint: fingerprint_options,
        spill_memory_ceiling_bytes,
    } = config;
    let spill_memory_ceiling_bytes = spill_memory_ceiling_bytes.map(|admitted| admitted.0);
    let mut graph = RetainedGraph {
        states: Vec::new(),
        edges: Vec::new(),
        transitions: Vec::new(),
        outgoing: Vec::new(),
        initial: Vec::new(),
        fingerprint_key_inputs: 0,
    };
    let mut transition_ids = BTreeMap::<Vec<u8>, Vec<usize>>::new();
    if let Some(bytes) = spill_memory_ceiling_bytes {
        if let Some(accounting) = accounting.as_deref_mut() {
            crate::analyze::accounting::update(accounting, |record| {
                record.set_spill_memory_ceiling(bytes)
            });
        }
    }
    if let Some(options) = fingerprint_options {
        if let Some(accounting) = accounting.as_deref_mut() {
            crate::analyze::accounting::update(accounting, |record| {
                record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)
            });
        }
    }
    let (mut initial, mut fingerprint_key_inputs) = match canonical_initial_states(
        system,
        group,
        identity_limits,
        fingerprint_options,
        &key,
        &mut accounting,
    )? {
        Ok((initial, count)) => (initial, count),
        Err((cause, count)) => {
            graph.fingerprint_key_inputs = count;
            let outcome = Outcome::Stopped {
                stats: graph.stats(0),
                frontier: Vec::new(),
                cause,
            };
            return Ok(GraphExploration {
                graph,
                outcome,
                fingerprint_key_inputs: count,
            });
        }
    };
    graph.fingerprint_key_inputs = fingerprint_key_inputs;
    order_initial_states(
        &mut initial,
        spill_memory_ceiling_bytes,
        fingerprint_options.is_some(),
    )?;
    let mut scratch = None;
    let mut known = SeenSet::new();
    let mut queue = Frontier::new(spill_memory_ceiling_bytes);
    let result = (|| -> RetainResult<S> {
        let too_many_initial = initial.len() > limits.max_states;
        for (key, identity, state) in initial.iter_mut().take(limits.max_states) {
            let state = state
                .take()
                .expect("each canonical initial state is admitted once");
            if let Err(cause) = admit(&state, key.as_ref().expect("unadmitted key").len()) {
                let outcome = Outcome::Stopped {
                    stats: graph.stats(0),
                    frontier: initial_frontier(initial, &graph),
                    cause,
                };
                return Ok(GraphExploration {
                    graph,
                    outcome,
                    fingerprint_key_inputs,
                });
            }
            let reconstruction = system.reconstruction_with_identity(&state, identity_limits)?;
            let stored_identity = identity.take();
            let stored_key = if stored_identity.is_some() {
                None
            } else {
                key.take()
            };
            let id = graph.insert(state, reconstruction, stored_key, stored_identity, 0, None);
            known.insert(
                graph.identity(id).expect("newly inserted initial state"),
                id.0,
                spill_memory_ceiling_bytes,
                &mut scratch,
            )?;
            graph.initial.push(id);
        }
        if too_many_initial {
            let outcome = Outcome::Bounded {
                stats: graph.stats(0),
                frontier: initial_frontier(initial, &graph),
                limit: Limit::States(limits.max_states),
            };
            return Ok(GraphExploration {
                graph,
                outcome,
                fingerprint_key_inputs,
            });
        }
        drop(initial);
        for id in &graph.initial {
            queue.push_back(id.0, &mut scratch)?;
        }
        let mut transitions = 0;
        let outcome = 'run: loop {
            let Some(source) = queue.pop_front()? else {
                break Outcome::Exhaustive(graph.stats(transitions));
            };
            let source = ProductStateId(source);
            let depth = graph.states[source.0].depth;
            if let Some(horizon) = max_depth.filter(|horizon| depth >= *horizon) {
                break Outcome::BoundReached {
                    stats: graph.stats(transitions),
                    depth: horizon,
                    frontier: graph.frontier(source, &mut queue)?,
                };
            }
            if poll() {
                break Outcome::Cancelled {
                    stats: graph.stats(transitions),
                    frontier: graph.frontier(source, &mut queue)?,
                    cause: CatalogCode::new("cancelled", "caller-cancelled"),
                };
            }
            if workers > 1 && spill_memory_ceiling_bytes.is_none() {
                prefetch_frontier(
                    system,
                    &graph,
                    &mut queue,
                    source,
                    workers,
                    max_depth,
                    &mut prefetch,
                )?;
            }
            let source_state = graph.states[source.0]
                .state
                .take()
                .expect("frontier state payload is released at expansion");
            let expansion = match system.successors(&source_state) {
                Ok(expansion) => expansion,
                Err(stop) => {
                    break Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, &mut queue)?,
                        cause: stop.cause,
                    };
                }
            };
            let mut successors = match canonicalize_successors(
                system,
                group,
                identity_limits,
                fingerprint_options,
                &key,
                expansion.successors,
                &mut fingerprint_key_inputs,
                &mut graph.fingerprint_key_inputs,
                &mut accounting,
            )? {
                Ok(successors) => successors,
                Err(cause) => {
                    break 'run Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, &mut queue)?,
                        cause,
                    };
                }
            };
            match apply_ample_choice(
                ample,
                &source_state,
                &expansion.findings,
                &mut successors,
                &mut known,
            )? {
                Ok(()) => {}
                Err(cause) => {
                    break 'run Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, &mut queue)?,
                        cause,
                    };
                }
            }
            for (order, key, state_identity, transition, state, permutation) in successors {
                if transitions >= limits.max_transitions {
                    break 'run Outcome::Bounded {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, &mut queue)?,
                        limit: Limit::Transitions(limits.max_transitions),
                    };
                }
                transitions += 1;
                let target = if let Some(id) = known.get(&state_identity)? {
                    ProductStateId(id)
                } else {
                    if graph.states.len() >= limits.max_states {
                        let mut frontier = graph.frontier(source, &mut queue)?;
                        frontier.push(StateKey::from_canonical_bytes(key));
                        break 'run Outcome::Bounded {
                            stats: graph.stats(transitions),
                            frontier,
                            limit: Limit::States(limits.max_states),
                        };
                    }
                    if let Err(cause) = admit(&state, key.len()) {
                        break 'run Outcome::Stopped {
                            stats: graph.stats(transitions),
                            frontier: graph.frontier(source, &mut queue)?,
                            cause,
                        };
                    }
                    // A new state always requires an edge from an existing depth,
                    // so depth is bounded by the number of allocated state records.
                    let parent = graph.edges.len();
                    let reconstruction =
                        system.reconstruction_with_identity(&state, identity_limits)?;
                    let (stored_key, stored_identity) = if fingerprint_options.is_some() {
                        (None, Some(state_identity))
                    } else {
                        (Some(key), None)
                    };
                    let id = graph.insert(
                        state,
                        reconstruction,
                        stored_key,
                        stored_identity,
                        depth.saturating_add(1),
                        Some(parent),
                    );
                    known.insert(
                        graph.identity(id).expect("newly inserted successor"),
                        id.0,
                        spill_memory_ceiling_bytes,
                        &mut scratch,
                    )?;
                    queue.push_back(id.0, &mut scratch)?;
                    id
                };
                let transition_id =
                    intern_transition(&mut graph, &mut transition_ids, &transition, &order)?;
                graph.outgoing[source.0].push(graph.edges.len());
                graph.edges.push(RetainedEdge {
                    source,
                    transition: transition_id,
                    target,
                    permutation: (!group.is_trivial()).then_some(permutation),
                    _transition: std::marker::PhantomData,
                });
            }
            graph.states[source.0].findings = expansion.findings;
            graph.states[source.0].expanded = true;
        };
        Ok(GraphExploration {
            graph,
            outcome,
            fingerprint_key_inputs,
        })
    })();
    let cleanup = known
        .close()
        .and(queue.close())
        .and(scratch.as_mut().map_or(Ok(()), Scratch::remove));
    if !matches!(result, Err(RetainError::SpillStorage(_))) {
        cleanup?;
    }
    result
}

type CanonicalSuccessor<S> = (
    Vec<u8>,
    Vec<u8>,
    Vec<u8>,
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    Permutation,
);

type InitialStateRecord<State> = (Option<Vec<u8>>, Option<Vec<u8>>, Option<State>);

// Exact admitted keys already belong to the retained graph. Only a stopped
// result needs an additional owned copy for its frontier evidence.
#[implements("FR-126-AC-34")]
fn initial_frontier<State, T, F, R>(
    initial: Vec<InitialStateRecord<State>>,
    graph: &RetainedGraph<State, T, F, R>,
) -> Vec<StateKey> {
    initial
        .into_iter()
        .enumerate()
        .map(|(ordinal, (key, _, _))| {
            StateKey::from_canonical_bytes(key.unwrap_or_else(|| {
                graph
                    .identity(graph.initial[ordinal])
                    .expect("an exact admitted key")
                    .to_vec()
            }))
        })
        .collect()
}
type CanonicalSuccessorResult<S> =
    Result<Result<Vec<CanonicalSuccessor<S>>, CatalogCode>, RetainError>;
type CanonicalInitialStateResult<S> =
    Result<Result<(Vec<InitialStateRecord<S>>, u64), (CatalogCode, u64)>, RetainError>;

#[allow(
    clippy::too_many_arguments,
    reason = "canonicalization consumes graph policies and accounting hooks independently"
)]
fn canonicalize_successors<S, Key>(
    system: &S,
    group: &SymmetryGroup,
    identity_limits: IdentityLimits,
    fingerprint_options: Option<FingerprintOptions>,
    key: &Key,
    raw: Vec<(
        <S as TransitionSystem>::TransitionId,
        <S as TransitionSystem>::State,
    )>,
    fingerprint_key_inputs: &mut u64,
    graph_fingerprint_key_inputs: &mut u64,
    accounting: &mut Option<&mut Result<ItemAccounting, AccountingError>>,
) -> CanonicalSuccessorResult<S>
where
    S: RetainedTransitionSystem,
    Key: for<'a> Fn(
        &'a <S as TransitionSystem>::State,
    ) -> Result<Vec<u8>, filament_canonical::Error>,
{
    let mut successors = Vec::with_capacity(raw.len());
    for (transition, state) in raw {
        let (state, permutation) = match canonical(system, group, state, identity_limits) {
            Ok(canonical) => canonical,
            Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
            Err(ModelKeyExpansionError::Expansion(stop)) => return Ok(Err(stop.cause)),
        };
        let order = encode(&transition, identity_limits)?;
        let state_key = key(&state)?;
        if let Some(options) = fingerprint_options {
            *fingerprint_key_inputs = fingerprint_key_inputs.saturating_add(1);
            *graph_fingerprint_key_inputs = *fingerprint_key_inputs;
            if let Some(accounting) = accounting.as_deref_mut() {
                crate::analyze::accounting::update(accounting, |record| {
                    record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                });
            }
        }
        let state_identity = fingerprint_options.map_or_else(
            || state_key.clone(),
            |options| fingerprint(options, &state_key),
        );
        successors.push((
            order,
            state_key,
            state_identity,
            transition,
            state,
            permutation,
        ));
    }
    successors.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    Ok(Ok(successors))
}

fn apply_ample_choice<S: RetainedTransitionSystem>(
    ample: Option<&dyn Ample<S>>,
    source_state: &S::State,
    findings: &[S::Finding],
    successors: &mut Vec<CanonicalSuccessor<S>>,
    known: &mut SeenSet,
) -> Result<Result<(), CatalogCode>, SpillStorageError> {
    let Some(ample) = ample else {
        return Ok(Ok(()));
    };
    let mut candidates = Vec::with_capacity(successors.len());
    for (_, _, state_identity, transition, ..) in successors.iter() {
        candidates.push((transition, known.get(state_identity)?.is_none()));
    }
    match ample.choose(source_state, findings, &candidates) {
        Ok(Choice::All) => Ok(Ok(())),
        Ok(Choice::Only(chosen)) => {
            successors.retain(|(_, _, _, transition, ..)| chosen.contains(transition));
            Ok(Ok(()))
        }
        Err(stop) => Ok(Err(stop.cause)),
    }
}

#[implements("FR-126-AC-33", "FR-126-AC-34")]
fn canonical_initial_states<S, Key>(
    system: &S,
    group: &SymmetryGroup,
    identity_limits: IdentityLimits,
    fingerprint_options: Option<FingerprintOptions>,
    key: &Key,
    accounting: &mut Option<&mut Result<ItemAccounting, AccountingError>>,
) -> CanonicalInitialStateResult<S::State>
where
    S: RetainedTransitionSystem,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
{
    let mut initial = Vec::new();
    let mut fingerprint_key_inputs = 0_u64;
    for state in system.initial_iter() {
        let state = state.map_err(|error| RetainError::Initial(error.into()))?;
        let state = match canonical(system, group, state, identity_limits) {
            Ok((state, _)) => state,
            Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
            Err(ModelKeyExpansionError::Expansion(stop)) => {
                return Ok(Err((stop.cause, fingerprint_key_inputs)));
            }
        };
        let state_key = key(&state)?;
        let identity = fingerprint_options.map(|options| fingerprint(options, &state_key));
        if let Some(options) = fingerprint_options {
            fingerprint_key_inputs = fingerprint_key_inputs.saturating_add(1);
            if let Some(accounting) = accounting.as_deref_mut() {
                crate::analyze::accounting::update(accounting, |record| {
                    record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
                });
            }
        }
        initial.push((Some(state_key), identity, Some(state)));
    }
    Ok(Ok((initial, fingerprint_key_inputs)))
}

/// Exact coalescing keeps the first declaration, so an in-place sort of
/// distinct canonical keys is stable without a temporary sort buffer.
/// Fingerprint collisions then keep the first key in canonical order.
#[implements("FR-126-AC-26", "FR-126-AC-34")]
fn order_initial_states<State>(
    initial: &mut Vec<InitialStateRecord<State>>,
    spill_memory_ceiling: Option<u64>,
    fingerprinted: bool,
) -> Result<(), SpillStorageError> {
    deduplicate_initial_states(initial, spill_memory_ceiling, |item| {
        item.0.as_deref().expect("root key")
    })?;
    initial.sort_unstable_by(|a, b| a.0.cmp(&b.0));
    if fingerprinted {
        deduplicate_initial_states(initial, spill_memory_ceiling, |item| {
            item.1.as_deref().expect("root fingerprint")
        })?;
    }
    Ok(())
}

#[implements("FR-126-AC-34", "FR-126-AC-35")]
fn deduplicate_initial_states<State>(
    initial: &mut Vec<InitialStateRecord<State>>,
    spill_memory_ceiling: Option<u64>,
    identity: impl Fn(&InitialStateRecord<State>) -> &[u8],
) -> Result<(), SpillStorageError> {
    let mut scratch = None;
    let mut seen = SeenSet::new();
    let written = (|| {
        let mut distinct = 0;
        for candidate in 0..initial.len() {
            let bytes = identity(&initial[candidate]);
            if seen.get(bytes)?.is_none() {
                seen.insert(bytes, distinct, spill_memory_ceiling, &mut scratch)?;
                initial.swap(distinct, candidate);
                distinct += 1;
            }
        }
        initial.truncate(distinct);
        Ok::<_, SpillStorageError>(())
    })();
    written
        .and(seen.close())
        .and(scratch.as_mut().map_or(Ok(()), Scratch::remove))
}

fn prefetch_frontier<S, Prefetch>(
    system: &S,
    graph: &RetainedGraph<
        <S as TransitionSystem>::State,
        <S as TransitionSystem>::TransitionId,
        <S as TransitionSystem>::Finding,
        <S as RetainedTransitionSystem>::Reconstruction,
    >,
    queue: &mut Frontier,
    source: ProductStateId,
    workers: usize,
    max_depth: Option<usize>,
    prefetch: &mut Prefetch,
) -> Result<(), SpillStorageError>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Prefetch: for<'a, 'b> FnMut(&'a S, &'b [S::State], usize),
{
    let queued = queue.peek_front(workers.saturating_sub(1))?;
    let batch_capacity = workers.min(queued.len().saturating_add(1));
    let mut batch = Vec::with_capacity(batch_capacity);
    batch.push(
        graph.states[source.0]
            .state
            .as_ref()
            .expect("frontier states retain their payload")
            .clone(),
    );
    batch.extend(queued.iter().filter_map(|id| {
        let state = &graph.states[*id];
        (!max_depth.is_some_and(|horizon| state.depth >= horizon)).then(|| {
            state
                .state
                .as_ref()
                .expect("frontier payload exists")
                .clone()
        })
    }));
    prefetch(system, &batch, workers);
    Ok(())
}

fn intern_transition<S, T, F, R>(
    graph: &mut RetainedGraph<S, T, F, R>,
    ids: &mut BTreeMap<Vec<u8>, Vec<usize>>,
    transition: &T,
    key: &[u8],
) -> Result<usize, filament_canonical::Error>
where
    T: Clone + Eq + Encode,
{
    if let Some(candidates) = ids.get(key) {
        if let Some(id) = candidates
            .iter()
            .copied()
            .find(|id| graph.transitions[*id] == *transition)
        {
            return Ok(id);
        }
    }
    let id = graph.transitions.len();
    graph.transitions.push(transition.clone());
    ids.entry(key.to_vec()).or_default().push(id);
    Ok(id)
}

#[cfg(test)]
mod worker_capacity_tests {
    use super::super::fingerprint::FingerprintSeed;
    use super::*;
    use fsl_eval::simulation::Expansion;
    use ix_trace_rs::trace;

    struct OneState;

    #[test]
    #[trace("TC-3245", "FR-126-AC-26", "FR-126-AC-34")]
    fn root_order_keeps_the_first_declaration_and_the_stopped_frontier() {
        for ceiling in [None, Some(Resident::minimum()), Some(1024)] {
            let mut roots: Vec<_> = [3u8, 2, 1, 2, 3]
                .into_iter()
                .enumerate()
                .map(|(index, byte)| (Some(vec![byte]), None, Some(index)))
                .collect();
            order_initial_states(&mut roots, ceiling, false).unwrap();
            assert_eq!(
                roots.iter().map(|item| item.2).collect::<Vec<_>>(),
                [Some(2), Some(1), Some(0)]
            );
            let mut graph = RetainedGraph::<usize, (), (), ()>::store();
            let first = graph.insert(2, (), roots[0].0.take(), None, 0, None);
            graph.initial.push(first);
            let frontier = initial_frontier(roots, &graph);
            assert_eq!(
                frontier
                    .iter()
                    .map(|key| key.as_bytes()[0])
                    .collect::<Vec<_>>(),
                [1, 2, 3]
            );
            // The two different canonical keys with the same fingerprint
            // coalesce only after ordering, independent of declaration order.
            let mut collided = vec![
                (Some(vec![3]), Some(vec![1]), Some(0)),
                (Some(vec![2]), Some(vec![0]), Some(1)),
                (Some(vec![1]), Some(vec![1]), Some(2)),
                (Some(vec![1]), Some(vec![1]), Some(3)),
            ];
            order_initial_states(&mut collided, ceiling, true).unwrap();
            assert_eq!(
                collided.iter().map(|item| item.2).collect::<Vec<_>>(),
                [Some(2), Some(1)]
            );
        }
    }

    impl TransitionSystem for OneState {
        type State = u8;
        type TransitionId = u8;
        type Key = u8;
        type Finding = ();
        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(0))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            _state: &Self::State,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            Ok(Expansion {
                successors: Vec::new(),
                findings: Vec::new(),
            })
        }
    }

    impl RetainedTransitionSystem for OneState {
        type Reconstruction = u8;

        fn reconstruction(&self, state: &u8) -> Result<u8, filament_canonical::Error> {
            Ok(*state)
        }

        fn restore(&self, reconstruction: &u8) -> Result<u8, StateRebuildError> {
            Ok(*reconstruction)
        }

        fn reconstruction_with_identity(
            &self,
            state: &u8,
            identity: IdentityLimits,
        ) -> Result<u8, filament_canonical::Error> {
            encode(state, identity)?;
            Ok(*state)
        }
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-32")]
    #[test]
    fn retained_reconstruction_receives_the_operation_identity_allowance() {
        let run = |input_bytes| {
            retain_reduced_with_key(
                &OneState,
                &SymmetryGroup::default(),
                None,
                RetainConfig {
                    limits: ExplorationLimits::default(),
                    identity: IdentityLimits { input_bytes },
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: None,
                },
                1,
                RetainHooks::<OneState, _, _, _, _>::new(
                    |_: &OneState, _: &[u8], _: usize| {},
                    || false,
                    // Reuse an already minted canonical key: reconstruction still
                    // has to honor this operation's actual allowance.
                    |_: &u8| Ok(vec![b'0']),
                    |_: &u8, _: usize| Ok(()),
                ),
            )
        };
        let denied = match run(0) {
            Err(denied) => denied,
            Ok(_) => panic!("reconstruction must apply the byte allowance"),
        };
        let RetainError::Encoding(filament_canonical::Error::Limit(limit)) = denied else {
            panic!("{denied:?}")
        };
        assert_eq!(limit.required, 1);
        for allowance in [1, 16_777_216, u64::MAX] {
            let complete = run(allowance).expect("the one-byte state fits");
            assert!(matches!(complete.outcome, Outcome::Exhaustive(_)));
            assert_eq!(complete.graph.states()[0].reconstruction, 0);
        }
    }

    #[trace("FR-259-AC-7", "TC-729")]
    #[test]
    fn model_reconstruction_preserves_typed_codec_resources() {
        use fsl_eval::simulation::model::{ModelKeyError, ModelRestoreError};
        for error in [
            EncodingRefusal::Limit(fsl_foundation::diagnostic::LimitExceeded::new(
                fsl_foundation::Setting::IdentityInputBytes,
                1000,
                1001,
            )),
            EncodingRefusal::Allocation { requested: 4096 },
        ] {
            let restored = model_restore_error(ModelRestoreError::Key(ModelKeyError::Encoding(
                error.clone(),
            )));
            let ModelCheckRefusal::Encoding(actual) =
                restored.model_refusal(IdentityLimits { input_bytes: 1000 })
            else {
                panic!("a codec resource refusal must survive reconstruction");
            };
            assert_eq!(actual, error);
        }
    }

    /// A valid maximal worker count is bounded by the available frontier.
    #[trace("TC-1417", "FR-126-AC-20")]
    #[test]
    fn usize_max_workers_on_a_one_state_frontier_exhausts_without_panicking() {
        let exploration = retain_reduced_with_key(
            &OneState,
            &SymmetryGroup::default(),
            None,
            RetainConfig {
                limits: ExplorationLimits::default(),
                identity: IdentityLimits::default(),
                max_depth: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: None,
            },
            usize::MAX,
            RetainHooks::<OneState, _, _, _, _>::new(
                |_: &OneState, _: &[u8], _: usize| {},
                || false,
                |state: &u8| encode(state, IdentityLimits::default()),
                |_: &u8, _: usize| Ok(()),
            ),
        )
        .expect("the one-state graph has encodable identities");

        assert_eq!(exploration.graph.states().len(), 1);
        assert!(matches!(
            exploration.outcome,
            Outcome::Exhaustive(Stats {
                states: 1,
                transitions: 0,
                depth: 0,
            })
        ));
    }

    #[test]
    #[trace("TC-3245", "FR-126-AC-34", "FR-126-AC-35", "FR-621-AC-37")]
    fn spill_admission_charges_the_supplied_bound_and_only_attempted_keys() {
        use fsl_foundation::RequestIndex;
        use fsl_replay_base::outcome::accounting::AccountingSettlement;
        let minimum = Resident::minimum();
        let fingerprint = Some(FingerprintOptions {
            bits: super::super::fingerprint::FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"11".repeat(32)).unwrap(),
        });
        for ceiling in [minimum - 1, minimum, minimum + 1, 1024] {
            let mut accounting =
                ItemAccounting::new(RequestIndex::new(0), AccountingSettlement::Result);
            let spill = admit_spill(Some(ceiling), fingerprint, Some(&mut accounting));
            if ceiling < minimum {
                assert_eq!(spill.unwrap_err(), ceiling);
            } else {
                let result = retain_with_fingerprint(
                    &OneState,
                    RetainConfig {
                        limits: ExplorationLimits::default(),
                        identity: IdentityLimits::default(),
                        max_depth: None,
                        fingerprint,
                        spill_memory_ceiling_bytes: spill.unwrap(),
                    },
                    || false,
                    Some(&mut accounting),
                )
                .unwrap();
                assert_eq!(result.graph.states().len(), 1);
                assert!(matches!(result.outcome, Outcome::Exhaustive(_)));
            }
            let core = accounting.unwrap();
            assert_eq!(core.spill_memory_ceiling_bytes(), Some(ceiling));
            assert_eq!(
                core.fingerprint().unwrap().key_inputs(),
                u64::from(ceiling >= minimum)
            );
        }
    }

    #[test]
    #[trace("TC-3244", "FR-126-AC-33")]
    fn retained_graph_uses_the_selected_fingerprint_as_its_identity() {
        let seed = FingerprintSeed::from_hex(&"11".repeat(32)).expect("valid seed");
        let exploration = retain_reduced_with_key(
            &OneState,
            &SymmetryGroup::default(),
            None,
            RetainConfig {
                limits: ExplorationLimits::default(),
                identity: IdentityLimits::default(),
                max_depth: None,
                fingerprint: Some(FingerprintOptions {
                    bits: super::super::fingerprint::FingerprintBits::Bits64,
                    seed,
                }),
                spill_memory_ceiling_bytes: None,
            },
            1,
            RetainHooks::new(
                |_: &OneState, _: &[u8], _: usize| {},
                || false,
                |state: &u8| encode(state, IdentityLimits::default()),
                |_: &u8, _: usize| Ok(()),
            ),
        )
        .expect("retained graph");

        assert_eq!(
            exploration.graph.states()[0]
                .identity
                .as_deref()
                .map(<[u8]>::len),
            Some(8)
        );
        assert!(exploration.graph.states()[0].key.is_none());
        assert_eq!(exploration.fingerprint_key_inputs, 1);
        assert!(matches!(exploration.outcome, Outcome::Exhaustive(_)));
    }
}

#[cfg(test)]
mod frontier_payload_tests {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;

    use fsl_eval::simulation::{Expansion, TransitionSystem};
    use ix_trace_rs::trace;

    use super::*;

    struct TrackedState {
        terminal: bool,
        drops: Arc<AtomicUsize>,
    }

    impl Clone for TrackedState {
        fn clone(&self) -> Self {
            Self {
                terminal: self.terminal,
                drops: Arc::clone(&self.drops),
            }
        }
    }

    impl Drop for TrackedState {
        fn drop(&mut self) {
            self.drops.fetch_add(1, Ordering::SeqCst);
        }
    }

    struct Chain(Arc<AtomicUsize>);

    impl TransitionSystem for Chain {
        type State = TrackedState;
        type TransitionId = u8;
        type Key = bool;
        type Finding = ();
        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl Iterator<Item = Result<Self::State, Self::InitialError>> + '_ {
            std::iter::once(Ok(TrackedState {
                terminal: false,
                drops: Arc::clone(&self.0),
            }))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            state.terminal
        }

        fn successors(
            &self,
            state: &Self::State,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionStop>
        {
            Ok(Expansion {
                successors: (!state.terminal)
                    .then(|| {
                        (
                            0,
                            TrackedState {
                                terminal: true,
                                drops: Arc::clone(&self.0),
                            },
                        )
                    })
                    .into_iter()
                    .collect(),
                findings: Vec::new(),
            })
        }
    }

    impl RetainedTransitionSystem for Chain {
        type Reconstruction = bool;

        fn reconstruction(&self, state: &Self::State) -> Result<bool, filament_canonical::Error> {
            Ok(state.terminal)
        }

        fn restore(&self, reconstruction: &bool) -> Result<Self::State, StateRebuildError> {
            Ok(TrackedState {
                terminal: *reconstruction,
                drops: Arc::clone(&self.0),
            })
        }
    }

    #[test]
    #[trace("TC-3245", "FR-126-AC-34")]
    fn spill_preserves_retained_discovery_and_transition_order() {
        use super::super::fingerprint::{FingerprintBits, FingerprintSeed};
        let system = Chain(Arc::new(AtomicUsize::new(0)));
        let selected = FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"23".repeat(32)).unwrap(),
        };
        for fingerprint in [None, Some(selected)] {
            let explore = |ceiling| {
                retain_with_fingerprint(
                    &system,
                    RetainConfig {
                        limits: ExplorationLimits::default(),
                        identity: IdentityLimits::default(),
                        max_depth: None,
                        fingerprint,
                        spill_memory_ceiling_bytes: admit_spill(ceiling, fingerprint, None)
                            .unwrap(),
                    },
                    || false,
                    None,
                )
                .unwrap()
            };
            let memory = explore(None);
            let disk = explore(Some(1024));
            assert_eq!(
                memory.outcome,
                Outcome::Exhaustive(Stats {
                    states: 2,
                    transitions: 1,
                    depth: 1
                })
            );
            assert_eq!(disk.outcome, memory.outcome);
            assert_eq!(disk.graph.edges(), memory.graph.edges());
            assert_eq!(disk.graph.transitions(), memory.graph.transitions());
            assert_eq!(disk.graph.initial, memory.graph.initial);
            assert_eq!(disk.fingerprint_key_inputs, memory.fingerprint_key_inputs);
            assert_eq!(disk.graph.states().len(), 2);
            for (index, state) in disk.graph.states().iter().enumerate() {
                let expected = &memory.graph.states()[index];
                assert_eq!(state.reconstruction, index == 1);
                assert_eq!(state.reconstruction, expected.reconstruction);
                assert_eq!(state.parent, expected.parent);
                assert_eq!(state.key, expected.key);
                assert_eq!(state.identity, expected.identity);
            }
        }
    }

    /// Expanded state payloads are released while graph keys and edges remain
    /// available for later graph analysis.
    #[test]
    #[trace("FR-126-AC-32")]
    fn expanded_payloads_are_dropped_before_the_graph_is_released() {
        let drops = Arc::new(AtomicUsize::new(0));
        let system = Chain(Arc::clone(&drops));
        let graph = retain(
            &system,
            ExplorationLimits::default(),
            IdentityLimits::default(),
            None,
            || false,
        )
        .expect("the chain has encodable states");

        assert_eq!(graph.graph.states().len(), 2);
        assert_eq!(graph.graph.edges().len(), 1);
        assert_eq!(drops.load(Ordering::SeqCst), 2);
    }
}

#[cfg(test)]
mod discovery_admission_tests {
    use crate::model_check::graph::{admit_candidate, CandidateAdmission};
    use crate::model_check::spill::SeenSet;
    use ix_trace_rs::trace;

    #[test]
    #[trace("TC-521", "FR-126-AC-26")]
    fn an_over_limit_candidate_is_not_materialized_or_stored() {
        let mut known = SeenSet::new();
        let mut materialized = false;

        let admission = admit_candidate(&mut known, b"crossing-key", 1, 1, false, || {
            materialized = true;
            vec![1, 2, 3]
        })
        .unwrap();

        assert!(matches!(admission, CandidateAdmission::OverLimit));
        assert!(!materialized);
        assert_eq!(known.get(b"crossing-key").unwrap(), None);
    }
}
