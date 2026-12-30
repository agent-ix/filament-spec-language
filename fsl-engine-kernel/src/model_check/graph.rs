// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: canonical breadth-first discovery retaining all explored edges.
//!
//! Under a symmetry group (ADR-021 EI-2, EI-3) every initial state and every
//! successor is canonicalised through the system's `canonical` hook before
//! it is keyed, and each retained edge keeps the permutation its target was
//! canonicalised by: the annotated quotient (AQ-1).

use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use std::collections::BTreeMap;

use super::runtime_contract::{next_store_owner, StoreError, StoreErrorCode};
use filament_canonical::Encode;
use filament_semantic_value::catalog::CatalogCode;
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_eval::simulation::protocol::ProtocolRefusal;
use fsl_eval::simulation::protocol::ProtocolSystem;
use fsl_eval::simulation::StateKey;
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStream, Limit, Outcome, Permutation, Stats,
    SymmetryGroup, TransitionSystem,
};
use fsl_foundation::diagnostic::EncodingRefusal;
use fsl_replay_base::model_check::fingerprint::{fingerprint, FingerprintOptions};
use fsl_replay_base::model_check::refusal::ModelCheckRefusal;
use fsl_replay_base::model_check::spill::{
    Frontier, Resident, Scratch, SeenSet, SpillStorageError,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use ix_trace_rs::implements;

mod roots;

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
    /// The [`ExpansionFailure`] that ends the run when no choice can be made.
    fn choose(
        &self,
        state: &S::State,
        findings: &[S::Finding],
        successors: &[(&S::TransitionId, bool)],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Choice<S::TransitionId>, ExpansionFailure>;
}

/// Opaque state handle scoped to the retained graph that issued it.
pub use super::runtime_contract::StoreProductStateId as ProductStateId;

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

/// Why a state's reconstruction data could not be captured: an identity
/// with no canonical encoding, or the route's stop, carried as it is.
#[derive(Debug, thiserror::Error)]
pub enum ReconstructionError {
    /// The state's identity has no canonical encoding.
    #[error(transparent)]
    Encoding(#[from] filament_canonical::Error),
    /// Capturing the state stopped under the route's bounds.
    #[error("capturing a retained state stopped: {0:?}")]
    Stopped(ExpansionFailure),
}

/// The reductions a retained exploration runs under: the symmetry group it
/// quotients by (ADR-021 EI-2, EI-3) and the partial-order choice it expands
/// each state through, if any (ADR-021 POR-6).
pub struct Reduction<'r, S: TransitionSystem> {
    /// The symmetry group; the trivial group keeps every state.
    pub group: &'r SymmetryGroup,
    /// The ample-set choice; `None` expands every successor.
    pub ample: Option<&'r dyn Ample<S>>,
}

/// A transition system that can retain compact data and restore a state
/// without re-expanding it. Both run under the route's context.
pub trait RetainedTransitionSystem: TransitionSystem {
    /// Per-state reconstruction data retained after the live payload drops.
    type Reconstruction: Clone + std::fmt::Debug;

    /// Capture reconstruction data while the state is live.
    ///
    /// # Errors
    ///
    /// [`ReconstructionError`].
    fn reconstruction(
        &self,
        state: &Self::State,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError>;

    /// Capture reconstruction under the operation's canonical identity allowance.
    ///
    /// # Errors
    ///
    /// [`ReconstructionError`].
    fn reconstruction_with_identity(
        &self,
        state: &Self::State,
        _identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        self.reconstruction(state, ctx)
    }

    /// Restore under the operation's canonical identity allowance.
    ///
    /// # Errors
    ///
    /// [`StateRebuildError`]; a stop is [`StateRebuildError::Expansion`].
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        _identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore(reconstruction, ctx)
    }

    /// Rebuild a state from its captured data without calling `successors`.
    ///
    /// # Errors
    ///
    /// [`StateRebuildError`]; a stop is [`StateRebuildError::Expansion`].
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError>;
}

impl RetainedTransitionSystem for ModelSystem<'_> {
    type Reconstruction = ModelReconstruction;

    #[implements("FR-101-AC-21")]
    fn reconstruction(
        &self,
        state: &ModelSimState,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        self.reconstruction_with_identity(state, IdentityLimits::default(), ctx)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn reconstruction_with_identity(
        &self,
        state: &ModelSimState,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        if let Some(payload) = self
            .packed_state(state, ctx)
            .map_err(ReconstructionError::Stopped)?
        {
            return Ok(ModelReconstruction::Packed(payload));
        }
        Ok(encode(&self.key(state), identity).map(ModelReconstruction::CanonicalKey)?)
    }

    #[implements("FR-101-AC-21")]
    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_with_identity(reconstruction, IdentityLimits::default(), ctx)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        match reconstruction {
            ModelReconstruction::Packed(payload) => self
                .restore_packed_state(payload, ctx)
                .ok_or_else(|| {
                    StateRebuildError::Restore("packed model restore is unavailable".into())
                })?
                .map_err(StateRebuildError::Expansion),
            ModelReconstruction::CanonicalKey(key) => self
                .restore_state_key_for_reconstruction(key, identity, ctx)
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
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(ProtocolSystem::reconstruction(self, state)?)
    }

    fn restore(
        &self,
        reconstruction: &Self::Reconstruction,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_reconstruction(reconstruction, ctx)
            .map_err(model_restore_error)
    }
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn reconstruction_with_identity(
        &self,
        state: &Self::State,
        identity: IdentityLimits,
        _ctx: &EvalContext<'_>,
    ) -> Result<Self::Reconstruction, ReconstructionError> {
        Ok(ProtocolSystem::reconstruction_with_identity(
            self, state, identity,
        )?)
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn restore_with_identity(
        &self,
        reconstruction: &Self::Reconstruction,
        identity: IdentityLimits,
        ctx: &EvalContext<'_>,
    ) -> Result<Self::State, StateRebuildError> {
        self.restore_reconstruction_with_identity(reconstruction, identity, ctx)
            .map_err(model_restore_error)
    }
}

/// `runtime_invariant`/`established-invariant-broken`: a system asked to
/// canonicalise under a group it does not offer symmetry for.
const NOT_OFFERED: CatalogCode =
    CatalogCode::new("runtime_invariant", "established-invariant-broken");

/// Every explored edge, including incoming, back, self and parallel edges.
#[derive(Clone, Debug)]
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
    owner: u64,
    _transition: std::marker::PhantomData<fn() -> T>,
}

impl<T> PartialEq for RetainedEdge<T> {
    fn eq(&self, other: &Self) -> bool {
        self.source.index() == other.source.index()
            && self.transition == other.transition
            && self.target.index() == other.target.index()
            && self.permutation == other.permutation
    }
}

impl<T> Eq for RetainedEdge<T> {}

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
#[derive(Debug)]
pub struct RetainedGraph<S, T, F, R> {
    pub(super) states: Vec<RetainedState<S, F, R>>,
    pub(super) edges: Vec<RetainedEdge<T>>,
    /// Distinct transition identities referenced by retained edges.
    transitions: Vec<T>,
    pub(super) outgoing: Vec<Vec<usize>>,
    initial: Vec<ProductStateId>,
    fingerprint_key_inputs: u64,
    owner: u64,
}

impl<S: Clone, T: Clone, F: Clone, R: Clone> Clone for RetainedGraph<S, T, F, R> {
    fn clone(&self) -> Self {
        let owner = next_store_owner();
        let remap = |id: ProductStateId| ProductStateId::new(owner, id.index());
        let mut clone = Self {
            states: self.states.clone(),
            edges: self.edges.clone(),
            transitions: self.transitions.clone(),
            outgoing: self.outgoing.clone(),
            initial: self.initial.iter().copied().map(remap).collect(),
            fingerprint_key_inputs: self.fingerprint_key_inputs,
            owner,
        };
        for edge in &mut clone.edges {
            edge.source = remap(edge.source);
            edge.target = remap(edge.target);
            edge.owner = owner;
        }
        clone
    }
}

impl<S: PartialEq, T: PartialEq, F: PartialEq, R: PartialEq> PartialEq
    for RetainedGraph<S, T, F, R>
{
    fn eq(&self, other: &Self) -> bool {
        let edges_equal = self.edges.len() == other.edges.len()
            && self.edges.iter().zip(&other.edges).all(|(left, right)| {
                left.source.index() == right.source.index()
                    && left.target.index() == right.target.index()
                    && left.transition == right.transition
                    && left.permutation == right.permutation
            });
        self.states == other.states
            && edges_equal
            && self.transitions == other.transitions
            && self.outgoing == other.outgoing
            && self
                .initial
                .iter()
                .map(|id| id.index())
                .eq(other.initial.iter().map(|id| id.index()))
            && self.fingerprint_key_inputs == other.fingerprint_key_inputs
    }
}

impl<S: Eq, T: Eq, F: Eq, R: Eq> Eq for RetainedGraph<S, T, F, R> {}

impl<S, T, F, R> RetainedGraph<S, T, F, R> {
    /// States in canonical breadth-first discovery order.
    pub fn states(&self) -> &[RetainedState<S, F, R>] {
        &self.states
    }
    /// The bytes used for coalescing: a full key in exact mode or a
    /// fixed-width fingerprint in fingerprint mode.
    pub fn identity(&self, id: ProductStateId) -> Option<&[u8]> {
        let state = self.states.get(self.index_of(id)?)?;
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
        (edge.owner == self.owner).then_some(())?;
        self.index_of(edge.source)?;
        self.index_of(edge.target)?;
        self.transitions.get(edge.transition)
    }
    /// The target permutation, or identity when symmetry is trivial.
    pub fn permutation(&self, edge: &RetainedEdge<T>) -> Option<Permutation> {
        (edge.owner == self.owner).then_some(())?;
        self.index_of(edge.source)?;
        self.index_of(edge.target)?;
        Some(
            edge.permutation
                .clone()
                .unwrap_or_else(Permutation::identity),
        )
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
    /// Look up a handle issued by this graph.
    ///
    /// Handles from another graph are rejected even when their discovery
    /// indices happen to be in range here.
    pub fn state(&self, id: ProductStateId) -> Option<&RetainedState<S, F, R>> {
        self.states.get(self.index_of(id)?)
    }
    /// Retained outgoing edges of a handle, in canonical successor order.
    pub fn outgoing(&self, id: ProductStateId) -> impl Iterator<Item = &RetainedEdge<T>> {
        self.index_of(id)
            .and_then(|index| self.outgoing.get(index))
            .into_iter()
            .flatten()
            .filter_map(|index| self.edges.get(*index))
    }

    /// Retained edge indices out of `id`, in canonical successor order.
    pub(crate) fn outgoing_indices(&self, id: ProductStateId) -> &[usize] {
        self.index_of(id)
            .and_then(|index| self.outgoing.get(index))
            .map_or(&[], Vec::as_slice)
    }

    /// Return this graph's opaque handle for a state at a discovery index.
    ///
    /// The numeric index is accepted only as a lookup position; the returned
    /// handle carries this graph's private owner identity.
    #[must_use]
    pub fn id_at(&self, index: usize) -> Option<ProductStateId> {
        (index < self.states.len()).then(|| ProductStateId::new(self.owner, index))
    }

    /// Resolve a handle to its discovery index only when it belongs to this graph.
    #[must_use]
    pub fn index_of(&self, id: ProductStateId) -> Option<usize> {
        (id.owner() == self.owner && id.index() < self.states.len()).then_some(id.index())
    }

    fn id(&self, index: usize) -> ProductStateId {
        ProductStateId::new(self.owner, index)
    }

    /// Rebuild a node's model state without repeating its expansion.
    #[implements("FR-126-AC-32")]
    pub fn state_at<System>(
        &self,
        system: &System,
        id: ProductStateId,
        ctx: &EvalContext<'_>,
    ) -> Result<S, StateRebuildError>
    where
        System:
            RetainedTransitionSystem<State = S, TransitionId = T, Finding = F, Reconstruction = R>,
        S: Clone,
    {
        let Some(index) = self.index_of(id) else {
            return Err(StateRebuildError::UnknownState);
        };
        let Some(node) = self.states.get(index) else {
            return Err(StateRebuildError::UnknownState);
        };
        if let Some(state) = &node.state {
            return Ok(state.clone());
        }
        system.restore(&node.reconstruction, ctx)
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
            owner: next_store_owner(),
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
    pub fn push_edge(
        &mut self,
        source: ProductStateId,
        target: ProductStateId,
        label: T,
    ) -> Result<(), StoreError> {
        let source_index = self
            .index_of(source)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        self.index_of(target)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let transition = self.transitions.len();
        self.transitions.push(label);
        self.outgoing[source_index].push(self.edges.len());
        self.edges.push(RetainedEdge {
            source,
            transition,
            target,
            permutation: None,
            owner: self.owner,
            _transition: std::marker::PhantomData,
        });
        Ok(())
    }

    /// The payload of a stored state.
    pub fn payload(&self, id: ProductStateId) -> Option<&S> {
        self.state(id)?.state.as_ref()
    }

    /// The payload of a stored state, mutably.
    pub fn payload_mut(&mut self, id: ProductStateId) -> Option<&mut S> {
        let index = self.index_of(id)?;
        self.states.get_mut(index)?.state.as_mut()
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
        let id = self.id(self.states.len());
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
        let mut next = self.index_of(head);
        while let Some(id) = next {
            frontier.push(StateKey::from_canonical_bytes(
                self.identity(self.id(id))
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
    Expansion(ExpansionFailure),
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
        ModelRestoreError::Key(ModelKeyError::Stopped(stop)) => {
            StateRebuildError::Expansion(stop.into())
        }
        ModelRestoreError::Key(ModelKeyError::KernelFailure(failure)) => {
            StateRebuildError::Expansion(fsl_eval::simulation::ExpansionFailure::from_stop(
                failure.0,
            ))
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
    /// The expansion failure behind an [`Outcome::Stopped`], which keeps only
    /// its catalog cause. `None` for a stop that no expansion raised.
    pub stop: Option<ExpansionFailure>,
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
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced(
        system,
        Reduction {
            group: &SymmetryGroup::default(),
            ample: None,
        },
        limits,
        identity,
        max_depth,
        poll,
        ctx,
    )
}

/// [`retain`] with the request's selected state identity mode.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-126-AC-35")]
pub fn retain_with_fingerprint<S: RetainedTransitionSystem>(
    system: &S,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting_with_accounting(
        system,
        Reduction {
            group: &SymmetryGroup::default(),
            ample: None,
        },
        config,
        poll,
        |_: &S::State, _: usize| Ok(()),
        accounting,
        ctx,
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
    ctx: &mut EvalContext<'_>,
) -> Result<(S::State, Permutation), ModelKeyExpansionError> {
    if group.is_trivial() {
        return Ok((state, Permutation::identity()));
    }
    match system.canonical_with_identity(&state, group, identity, ctx) {
        Some(result) => result,
        None => Err(ModelKeyExpansionError::Expansion(ExpansionFailure::fault(
            NOT_OFFERED,
        ))),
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
    reduction: Reduction<'_, S>,
    limits: ExplorationLimits,
    identity: IdentityLimits,
    max_depth: Option<usize>,
    poll: impl FnMut() -> bool,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting(
        system,
        reduction,
        RetainConfig {
            limits,
            identity,
            max_depth,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
        },
        poll,
        |_: &S::State, _: usize| Ok(()),
        ctx,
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
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S::State: Clone,
{
    retain_reduced_admitting_with_accounting(system, reduction, config, poll, admit, None, ctx)
}

/// Retain an admitted graph while preserving actual fingerprint and spill events.
#[implements("FR-621-AC-37")]
pub fn retain_reduced_admitting_with_accounting<S: RetainedTransitionSystem>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    poll: impl FnMut() -> bool,
    admit: impl FnMut(&S::State, usize) -> Result<(), CatalogCode>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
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
    retain_reduced_with_key_with_accounting(system, reduction, config, 1, hooks, accounting, ctx)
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
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    workers: usize,
    hooks: RetainHooks<S, Prefetch, Poll, Key, Admit>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Prefetch: for<'a, 'b> FnMut(&'a S, &'b [S::State], usize),
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    retain_reduced_with_key_with_accounting(system, reduction, config, workers, hooks, None, ctx)
}

/// Retain a product while preserving its actual fingerprint input events across errors.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-34")]
pub fn retain_reduced_with_key_with_accounting<S, Prefetch, Poll, Key, Admit>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    workers: usize,
    hooks: RetainHooks<S, Prefetch, Poll, Key, Admit>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Prefetch: for<'a, 'b> FnMut(&'a S, &'b [S::State], usize),
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    let Reduction { group, ample } = reduction;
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
    let mut graph = RetainedGraph::store();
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
    let mut failure = None;
    let mut seeds = roots::Seeds::new(spill_memory_ceiling_bytes);
    let seeded = seeds.admit(
        system,
        group,
        identity_limits,
        fingerprint_options,
        &key,
        &mut accounting,
        &mut graph,
        limits.max_states,
        &mut admit,
        &mut failure,
        ctx,
    );
    let mut fingerprint_key_inputs = graph.fingerprint_key_inputs;
    let (mut known, mut scratch) = match seeds.finish(seeded)? {
        roots::Seeded::Done(known, scratch) => (known, scratch),
        roots::Seeded::Stopped(outcome) => {
            return Ok(GraphExploration {
                graph,
                outcome,
                stop: failure,
                fingerprint_key_inputs,
            });
        }
    };
    let mut queue = Frontier::new(spill_memory_ceiling_bytes);
    let result = (|| -> RetainResult<S> {
        for id in &graph.initial {
            queue.push_back(id.index(), &mut scratch)?;
        }
        let mut transitions = 0;
        let outcome = 'run: loop {
            let Some(source) = queue.pop_front()? else {
                break Outcome::Exhaustive(graph.stats(transitions));
            };
            let source = graph.id(source);
            let source_index = source.index();
            let depth = graph.states[source_index].depth;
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
            let source_state = graph.states[source_index]
                .state
                .take()
                .expect("frontier state payload is released at expansion");
            let expansion = match system.successors(&source_state, ctx) {
                Ok(expansion) => expansion,
                Err(stop) => {
                    let cause = stop.catalog_code();
                    failure = Some(stop);
                    break Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, &mut queue)?,
                        cause,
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
                ctx,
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
                ctx,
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
                let identity = state_identity.as_deref().unwrap_or(&key);
                let target = if let Some(id) = known.get(identity)? {
                    graph.id(id)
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
                        match system.reconstruction_with_identity(&state, identity_limits, ctx) {
                            Ok(reconstruction) => reconstruction,
                            Err(ReconstructionError::Stopped(stop)) => {
                                let cause = stop.catalog_code();
                                failure = Some(stop);
                                break 'run Outcome::Stopped {
                                    stats: graph.stats(transitions),
                                    frontier: graph.frontier(source, &mut queue)?,
                                    cause,
                                };
                            }
                            Err(ReconstructionError::Encoding(error)) => return Err(error.into()),
                        };
                    let (stored_key, stored_identity) = if fingerprint_options.is_some() {
                        (None, state_identity)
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
                        id.index(),
                        spill_memory_ceiling_bytes,
                        &mut scratch,
                    )?;
                    queue.push_back(id.index(), &mut scratch)?;
                    id
                };
                let transition_id =
                    intern_transition(&mut graph, &mut transition_ids, &transition, &order)?;
                graph.outgoing[source_index].push(graph.edges.len());
                graph.edges.push(RetainedEdge {
                    source,
                    transition: transition_id,
                    target,
                    permutation: (!group.is_trivial()).then_some(permutation),
                    owner: graph.owner,
                    _transition: std::marker::PhantomData,
                });
            }
            graph.states[source_index].findings = expansion.findings;
            graph.states[source_index].expanded = true;
        };
        Ok(GraphExploration {
            graph,
            outcome,
            stop: failure,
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
    Option<Vec<u8>>,
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    Permutation,
);

type CanonicalSuccessorResult<S> =
    Result<Result<Vec<CanonicalSuccessor<S>>, CatalogCode>, RetainError>;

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
    ctx: &mut EvalContext<'_>,
) -> CanonicalSuccessorResult<S>
where
    S: RetainedTransitionSystem,
    Key: for<'a> Fn(
        &'a <S as TransitionSystem>::State,
    ) -> Result<Vec<u8>, filament_canonical::Error>,
{
    let mut successors = Vec::with_capacity(raw.len());
    for (transition, state) in raw {
        let (state, permutation) = match canonical(system, group, state, identity_limits, ctx) {
            Ok(canonical) => canonical,
            Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
            Err(ModelKeyExpansionError::Expansion(stop)) => return Ok(Err(stop.catalog_code())),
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
        let state_identity = fingerprint_options.map(|options| fingerprint(options, &state_key));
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
    ctx: &mut EvalContext<'_>,
) -> Result<Result<(), CatalogCode>, SpillStorageError> {
    let Some(ample) = ample else {
        return Ok(Ok(()));
    };
    let mut candidates = Vec::with_capacity(successors.len());
    for (_, state_key, state_identity, transition, ..) in successors.iter() {
        let identity = state_identity.as_deref().unwrap_or(state_key);
        candidates.push((transition, known.get(identity)?.is_none()));
    }
    match ample.choose(source_state, findings, &candidates, ctx) {
        Ok(Choice::All) => Ok(Ok(())),
        Ok(Choice::Only(chosen)) => {
            successors.retain(|(_, _, _, transition, ..)| chosen.contains(transition));
            Ok(Ok(()))
        }
        Err(stop) => Ok(Err(stop.catalog_code())),
    }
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
        graph.states[source.index()]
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
    use super::*;
    use fsl_eval::simulation::{Expansion, Plain};
    use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
    use ix_trace_rs::trace;

    struct OneState;

    impl TransitionSystem for OneState {
        type State = u8;
        type TransitionId = u8;
        type Key = u8;
        type Finding = ();
        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_
        {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            _state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
        {
            Ok(Expansion {
                successors: Vec::new(),
                findings: Vec::new(),
            })
        }
    }

    impl RetainedTransitionSystem for OneState {
        type Reconstruction = u8;

        fn reconstruction(
            &self,
            state: &u8,
            _ctx: &EvalContext<'_>,
        ) -> Result<u8, ReconstructionError> {
            Ok(*state)
        }

        fn restore(
            &self,
            reconstruction: &u8,
            _ctx: &EvalContext<'_>,
        ) -> Result<u8, StateRebuildError> {
            Ok(*reconstruction)
        }

        fn reconstruction_with_identity(
            &self,
            state: &u8,
            identity: IdentityLimits,
            _ctx: &EvalContext<'_>,
        ) -> Result<u8, ReconstructionError> {
            encode(state, identity)?;
            Ok(*state)
        }
    }

    #[trace("FR-259-AC-6", "FR-259-AC-7", "FR-126-AC-32")]
    #[test]
    fn retained_reconstruction_receives_the_operation_identity_allowance() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let mut run = |input_bytes| {
            retain_reduced_with_key(
                &OneState,
                Reduction {
                    group: &SymmetryGroup::default(),
                    ample: None,
                },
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
                &mut ctx,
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
    fn usize_max_stepsers_on_a_one_state_frontier_exhausts_without_panicking() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let exploration = retain_reduced_with_key(
            &OneState,
            Reduction {
                group: &SymmetryGroup::default(),
                ample: None,
            },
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
            &mut ctx,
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
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let minimum = Resident::minimum();
        let fingerprint = Some(FingerprintOptions {
            bits: FingerprintBits::Bits64,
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
                    &mut ctx,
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
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let seed = FingerprintSeed::from_hex(&"11".repeat(32)).expect("valid seed");
        let exploration = retain_reduced_with_key(
            &OneState,
            Reduction {
                group: &SymmetryGroup::default(),
                ample: None,
            },
            RetainConfig {
                limits: ExplorationLimits::default(),
                identity: IdentityLimits::default(),
                max_depth: None,
                fingerprint: Some(FingerprintOptions {
                    bits: FingerprintBits::Bits64,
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
            &mut ctx,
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

    use fsl_eval::simulation::{Expansion, Plain, TransitionSystem};
    use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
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
        ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_
        {
            Plain(std::iter::once(Ok(TrackedState {
                terminal: false,
                drops: Arc::clone(&self.0),
            })))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            state.terminal
        }

        fn successors(
            &self,
            state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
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

        fn reconstruction(
            &self,
            state: &Self::State,
            _ctx: &EvalContext<'_>,
        ) -> Result<bool, ReconstructionError> {
            Ok(state.terminal)
        }

        fn restore(
            &self,
            reconstruction: &bool,
            _ctx: &EvalContext<'_>,
        ) -> Result<Self::State, StateRebuildError> {
            Ok(TrackedState {
                terminal: *reconstruction,
                drops: Arc::clone(&self.0),
            })
        }
    }

    #[test]
    #[trace("TC-3245", "FR-126-AC-34")]
    fn spill_preserves_retained_discovery_and_transition_order() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let system = Chain(Arc::new(AtomicUsize::new(0)));
        let selected = FingerprintOptions {
            bits: FingerprintBits::Bits64,
            seed: FingerprintSeed::from_hex(&"23".repeat(32)).unwrap(),
        };
        for fingerprint in [None, Some(selected)] {
            let mut explore = |ceiling| {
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
                    &mut ctx,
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
            assert_eq!(
                disk.graph.edges(),
                memory.graph.edges(),
                "edge equality compares canonical contents, not owner tokens"
            );
            assert_eq!(disk.graph.transitions(), memory.graph.transitions());
            assert_eq!(
                disk.graph
                    .initial
                    .iter()
                    .map(|id| id.index())
                    .collect::<Vec<_>>(),
                memory
                    .graph
                    .initial
                    .iter()
                    .map(|id| id.index())
                    .collect::<Vec<_>>(),
                "root equality compares canonical positions, not owner tokens"
            );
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
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let drops = Arc::new(AtomicUsize::new(0));
        let system = Chain(Arc::clone(&drops));
        let graph = retain(
            &system,
            ExplorationLimits::default(),
            IdentityLimits::default(),
            None,
            || false,
            &mut ctx,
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
    use fsl_replay_base::model_check::spill::SeenSet;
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

#[cfg(test)]
mod graph_id_tests {
    use super::RetainedGraph;
    use crate::model_check::fair_walk::tree_path;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8")]
    fn retained_graph_ids_are_opaque_and_reject_a_foreign_graph_owner() {
        let mut left = RetainedGraph::<u8, u8, (), ()>::store();
        let mut right = RetainedGraph::<u8, u8, (), ()>::store();
        let left_id = left.push_state(1, ());
        let right_id = right.push_state(2, ());

        assert_eq!(left.state(left_id).and_then(|state| state.state), Some(1));
        assert_eq!(left.index_of(left_id), Some(0));
        assert!(left.state(right_id).is_none());
        assert!(left.payload(right_id).is_none());
        assert_eq!(left.index_of(right_id), None);
        assert!(left.push_edge(left_id, right_id, 7).is_err());
        assert_eq!(left.edge_count(), 0);
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn cloned_graph_has_a_new_owner_but_compares_by_graph_contents() {
        let mut graph = RetainedGraph::<u8, u8, (), ()>::store();
        let first = graph.push_state(1, ());
        let second = graph.push_state(2, ());
        graph.push_edge(first, second, 7).unwrap();

        let clone = graph.clone();
        assert_eq!(graph, clone);
        assert!(clone.state(first).is_none());
        assert_eq!(clone.edges()[0].source, clone.id_at(0).unwrap());
        assert_eq!(clone.edges()[0].target, clone.id_at(1).unwrap());

        let mut equivalent = RetainedGraph::<u8, u8, (), ()>::store();
        let equivalent_first = equivalent.push_state(1, ());
        let equivalent_second = equivalent.push_state(2, ());
        equivalent
            .push_edge(equivalent_first, equivalent_second, 7)
            .unwrap();
        assert_eq!(graph, equivalent);

        let other = RetainedGraph::<u8, u8, (), ()>::store();
        assert_ne!(graph, other);
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn foreign_edges_and_tree_path_handles_are_rejected() {
        let mut source = RetainedGraph::<u8, u8, (), ()>::store();
        let source_id = source.push_state(1, ());
        let source_target = source.push_state(3, ());
        source.push_edge(source_id, source_target, 7).unwrap();
        let mut target = RetainedGraph::<u8, u8, (), ()>::store();
        let target_id = target.push_state(2, ());
        let target_target = target.push_state(4, ());
        target.push_edge(target_id, target_target, 9).unwrap();
        let mut foreign_edge = target.edges()[0].clone();
        foreign_edge.source = source_id;
        foreign_edge.target = source_target;

        assert_eq!(source.transition(&source.edges()[0]), Some(&7));
        assert!(source.transition(&foreign_edge).is_none());
        assert!(source.permutation(&foreign_edge).is_none());
        assert!(tree_path(&source, target_id).is_none());
        assert!(tree_path(&source, source_id).is_some());
    }
}
