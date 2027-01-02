// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-018 EN-1: canonical breadth-first discovery retaining all explored edges.
//!
//! Under a symmetry group (ADR-021 EI-2, EI-3) every initial state and every
//! successor is canonicalised through the system's `canonical` hook before
//! it is keyed, and each retained edge keeps the permutation its target was
//! canonicalised by: the annotated quotient (AQ-1).

use fsl_eval::simulation::model::{ModelKeyError, ModelKeyExpansionError};
use std::collections::HashMap;

use super::ordered_frontier::{self, OrderedProducer};
use super::runtime_contract::{next_store_owner, StoreError, StoreErrorCode};
use super::store::ExactStateStore;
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
    Resident, Scratch, SeenSet, SeenSetBackend, SpillStorageError,
};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use ix_trace_rs::implements;

mod product;
mod roots;

pub use product::{
    PreparedProductPublication, ProductEdgeReservation, ProductGraph,
    ProductPositionReservation, ProductRootOccurrence, SharedProductPublication,
};

/// C2 identity ownership for graph products that may spill to disk.
pub type GraphIdentityStore = ExactStateStore<Vec<u8>, SeenSetBackend<Vec<u8>>>;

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

/// Producer-issued identity for one exact successor entry in the ordered
/// retained traversal. The occurrence comes from the producer's materialized
/// expansion and the parent is the active C2 frontier item.
#[derive(Clone, Copy, Debug)]
pub struct RetainedSuccessor<'step, T, S> {
    parent: ProductStateId,
    transition: &'step T,
    child: &'step S,
    occurrence: usize,
    choice: Option<u128>,
}

impl<'step, T, S> RetainedSuccessor<'step, T, S> {
    fn issue(
        parent: ProductStateId,
        transition: &'step T,
        child: &'step S,
        occurrence: usize,
        choice: Option<u128>,
    ) -> Self {
        Self {
            parent,
            transition,
            child,
            occurrence,
            choice,
        }
    }

    pub(in crate::model_check) const fn parent(&self) -> ProductStateId {
        self.parent
    }

    /// The exact transition of this occurrence.
    pub const fn transition(&self) -> &'step T {
        self.transition
    }

    /// The original materialized target of this occurrence.
    pub const fn child(&self) -> &'step S {
        self.child
    }

    pub(in crate::model_check) const fn occurrence(&self) -> usize {
        self.occurrence
    }

    pub(in crate::model_check) const fn choice(&self) -> Option<u128> {
        self.choice
    }
}

/// Drive one FIFO breadth-first frontier. A route step expands the next
/// frontier item (or ordered batch), admits its candidates, and returns
/// `false` when its frontier is empty or the run has stopped.
#[implements("FR-126-AC-26")]
pub fn drive_fifo<E>(mut step: impl FnMut() -> Result<bool, E>) -> Result<(), E> {
    while step()? {}
    Ok(())
}

struct RetainedGraphProducer<'store, Roots, Publish, E> {
    store: &'store mut GraphIdentityStore,
    roots: Option<Roots>,
    publish: Publish,
    error: std::marker::PhantomData<fn() -> E>,
}

impl<Roots, Publish, E> OrderedProducer<EvalContext<'_>> for RetainedGraphProducer<'_, Roots, Publish, E>
where
    Roots: for<'eval> FnOnce(&mut GraphIdentityStore, &mut EvalContext<'eval>) -> Result<bool, E>,
    Publish: for<'eval> FnMut(
        &mut GraphIdentityStore,
        ProductStateId,
        &mut EvalContext<'eval>,
    ) -> Result<bool, E>,
    E: From<StoreError>,
{
    type Frontier = GraphIdentityStore;
    type Error = E;

    fn admit_roots(&mut self, eval: &mut EvalContext<'_>) -> Result<bool, Self::Error> {
        let roots = self.roots.take().ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?;
        roots(self.store, eval)
    }

    fn frontier(&mut self) -> &mut Self::Frontier {
        self.store
    }

    fn publish_parent(
        &mut self,
        parent: ProductStateId,
        eval: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Error> {
        (self.publish)(self.store, parent, eval)
    }

    fn store_error(error: StoreError) -> Self::Error {
        error.into()
    }
}

/// Drive a materialized product through C2's existing ordered frontier. Its
/// callbacks publish typed roots and successors with the same store owner.
pub fn explore_materialized<Roots, Publish, E>(
    store: &mut GraphIdentityStore,
    admit_roots: Roots,
    publish: Publish,
    eval: &mut EvalContext<'_>,
) -> Result<(), E>
where
    Roots: for<'a> FnOnce(&mut GraphIdentityStore, &mut EvalContext<'a>) -> Result<bool, E>,
    Publish: for<'a> FnMut(&mut GraphIdentityStore, ProductStateId, &mut EvalContext<'a>) -> Result<bool, E>,
    E: From<StoreError>,
{
    ordered_frontier::explore(&mut RetainedGraphProducer {
        store,
        roots: Some(admit_roots),
        publish,
        error: std::marker::PhantomData,
    }, eval)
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
    /// Original ordered occurrence in the producer expansion; absent on a
    /// graph populated through the unqualified storage adapter.
    pub occurrence: Option<usize>,
    /// Producer-selected choice for this exact occurrence, when present.
    pub choice: Option<u128>,
    owner: u64,
    _transition: std::marker::PhantomData<fn() -> T>,
}

impl<T> PartialEq for RetainedEdge<T> {
    fn eq(&self, other: &Self) -> bool {
        self.source.index() == other.source.index()
            && self.transition == other.transition
            && self.target.index() == other.target.index()
            && self.permutation == other.permutation
            && self.occurrence == other.occurrence
            && self.choice == other.choice
    }
}

impl<T> Eq for RetainedEdge<T> {}

/// A discovered state with its canonical identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct RetainedState<S, F, R> {
    /// Live payload while the node waits for expansion.
    pub state: Option<S>,
    /// Shortest breadth-first depth.
    pub depth: usize,
    /// Findings, only when every successor was processed.
    pub findings: Vec<F>,
    /// Whether all successors were processed; false on a partial expansion.
    pub expanded: bool,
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
    fingerprint_identity: bool,
    typed_identity: bool,
    owner: u64,
    identity_store: Option<GraphIdentityStore>,
}

impl<S: Clone, T: Clone, F: Clone, R: Clone> RetainedGraph<S, T, F, R> {
    /// Clone this graph while issuing fresh store-scoped state identities.
    ///
    /// The identity store may be spill-backed, so copying its retained keys
    /// can fail and is reported instead of being hidden behind `Clone`.
    pub fn try_clone(&self) -> Result<Self, StoreError> {
        let identity_store = self
            .identity_store
            .as_ref()
            .map(|store| store.clone_to_backend(SeenSetBackend::new(None)))
            .transpose()?;
        let owner = identity_store
            .as_ref()
            .map_or_else(next_store_owner, ExactStateStore::owner);
        let remap = |id: ProductStateId| ProductStateId::new(owner, id.index());
        let mut clone = Self {
            states: self.states.clone(),
            edges: self.edges.clone(),
            transitions: self.transitions.clone(),
            outgoing: self.outgoing.clone(),
            initial: self.initial.iter().copied().map(remap).collect(),
            fingerprint_key_inputs: self.fingerprint_key_inputs,
            fingerprint_identity: self.fingerprint_identity,
            typed_identity: self.typed_identity,
            owner,
            identity_store,
        };
        for edge in &mut clone.edges {
            edge.source = remap(edge.source);
            edge.target = remap(edge.target);
            edge.owner = owner;
        }
        Ok(clone)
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
                    && left.occurrence == right.occurrence
                    && left.choice == right.choice
            });
        let identities_equal = self.states.len() == other.states.len()
            && (0..self.states.len()).all(|index| {
                let (Some(left), Some(right)) = (self.id_at(index), other.id_at(index)) else {
                    return false;
                };
                let keys_equal = matches!(
                    (self.identity(left), other.identity(right)),
                    (Ok(a), Ok(b)) if a == b
                );
                let predecessors_equal =
                    match (self.identity_store.as_ref(), other.identity_store.as_ref()) {
                        (None, None) => true,
                        (Some(_), Some(_)) => {
                            match (self.first_predecessor(left), other.first_predecessor(right)) {
                                (Ok(None), Ok(None)) => true,
                                (Ok(Some(a)), Ok(Some(b))) => {
                                    a.parent.index() == b.parent.index()
                                        && a.occurrence == b.occurrence
                                        && a.choice == b.choice
                                }
                                _ => false,
                            }
                        }
                        _ => false,
                    };
                keys_equal && predecessors_equal
            });
        self.states == other.states
            && edges_equal
            && identities_equal
            && self.transitions == other.transitions
            && self.outgoing == other.outgoing
            && self
                .initial
                .iter()
                .map(|id| id.index())
                .eq(other.initial.iter().map(|id| id.index()))
            && self.fingerprint_key_inputs == other.fingerprint_key_inputs
            && self.fingerprint_identity == other.fingerprint_identity
            && self.typed_identity == other.typed_identity
    }
}

impl<S: Eq, T: Eq, F: Eq, R: Eq> Eq for RetainedGraph<S, T, F, R> {}

impl<S, T, F, R> RetainedGraph<S, T, F, R> {
    fn reserve_materialized_position(&mut self, root: bool) -> Result<(), StoreError> {
        self.states.try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<RetainedState<S, F, R>>()))?;
        self.outgoing.try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<Vec<usize>>()))?;
        if root {
            self.initial.try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<ProductStateId>()))?;
        }
        Ok(())
    }

    /// States in canonical breadth-first discovery order.
    pub fn states(&self) -> &[RetainedState<S, F, R>] {
        &self.states
    }

    /// Finalize retained spill storage after callers finish reading the graph.
    ///
    /// A spilled graph keeps its exact-key backend open for post-search identity
    /// and witness reads. Call this when the graph is no longer queried so close
    /// and scratch-removal failures remain visible to the owner.
    pub fn close_storage(&mut self) -> Result<(), StoreError> {
        if let Some(store) = &mut self.identity_store {
            store.close()?;
        }
        Ok(())
    }
    /// The bytes used for coalescing: a full key in exact mode or a
    /// fixed-width fingerprint in fingerprint mode.
    pub fn identity(&self, id: ProductStateId) -> Result<Option<Vec<u8>>, StoreError> {
        if self.typed_identity {
            return Ok(None);
        }
        let Some(index) = self.index_of(id) else {
            return Ok(None);
        };
        let Some(store) = &self.identity_store else {
            return Ok(None);
        };
        let mut bytes = Vec::new();
        store.with_key(self.id(index), &mut |chunk: &[u8]| {
            bytes.try_reserve(chunk.len()).map_err(|_| {
                super::store::ExactKeyAccessError::Allocation {
                    requested_bytes: chunk.len(),
                }
            })?;
            bytes.extend_from_slice(chunk);
            Ok(())
        })?;
        Ok(Some(bytes))
    }

    /// Full canonical state-key bytes, absent for fingerprint-only identity.
    pub fn canonical_key(&self, id: ProductStateId) -> Result<Option<Vec<u8>>, StoreError> {
        if self.fingerprint_identity {
            return Ok(None);
        }
        self.identity(id)
    }

    /// The first producer-issued predecessor, absent for initial states.
    pub fn first_parent(&self, id: ProductStateId) -> Result<Option<ProductStateId>, StoreError> {
        self.first_predecessor(id)
            .map(|step| step.map(|step| step.parent))
    }

    /// The immutable C2 predecessor record, including exact occurrence data.
    pub fn first_predecessor(
        &self,
        id: ProductStateId,
    ) -> Result<Option<super::runtime_contract::RetainedPredecessorStep>, StoreError> {
        if self.index_of(id).is_none() {
            return Ok(None);
        }
        self.identity_store
            .as_ref()
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?
            .retained_predecessor(id)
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
        Self::empty(next_store_owner())
    }

    fn empty(owner: u64) -> Self {
        Self {
            states: Vec::new(),
            edges: Vec::new(),
            transitions: Vec::new(),
            outgoing: Vec::new(),
            initial: Vec::new(),
            fingerprint_key_inputs: 0,
            fingerprint_identity: false,
            typed_identity: false,
            owner,
            identity_store: None,
        }
    }

    /// Number of stored states.
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    fn adopt_store_owner(&mut self, owner: u64) {
        self.owner = owner;
        for id in &mut self.initial {
            *id = ProductStateId::new(owner, id.index());
        }
        for edge in &mut self.edges {
            edge.source = ProductStateId::new(owner, edge.source.index());
            edge.target = ProductStateId::new(owner, edge.target.index());
            edge.owner = owner;
        }
    }

    fn attach_identity_store(&mut self, store: GraphIdentityStore) {
        self.adopt_store_owner(store.owner());
        self.identity_store = Some(store);
    }

    /// Number of stored edges.
    pub fn edge_count(&self) -> usize {
        self.edges.len()
    }

    /// Store `state` as the next handle, expanded by its producer.
    pub fn push_state(&mut self, state: S, reconstruction: R) -> ProductStateId {
        self.insert(state, reconstruction, 0)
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
            occurrence: None,
            choice: None,
            owner: self.owner,
            _transition: std::marker::PhantomData,
        });
        Ok(())
    }

    pub(super) fn push_edge_reserved(
        &mut self,
        source: ProductStateId,
        target: ProductStateId,
        label: T,
    ) {
        let source_index = self
            .index_of(source)
            .expect("reserved product edge source belongs to its graph");
        assert!(self.index_of(target).is_some());
        let transition = self.transitions.len();
        self.transitions.push(label);
        self.outgoing[source_index].push(self.edges.len());
        self.edges.push(RetainedEdge {
            source,
            transition,
            target,
            permutation: None,
            occurrence: None,
            choice: None,
            owner: self.owner,
            _transition: std::marker::PhantomData,
        });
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
    fn insert(&mut self, state: S, reconstruction: R, depth: usize) -> ProductStateId {
        let id = self.id(self.states.len());
        self.insert_at(id, state, reconstruction, depth);
        id
    }

    fn insert_at(&mut self, id: ProductStateId, state: S, reconstruction: R, depth: usize) {
        assert_eq!(id.owner(), self.owner);
        assert_eq!(id.index(), self.states.len());
        self.states.push(RetainedState {
            state: Some(state),
            depth,
            findings: Vec::new(),
            expanded: false,
            reconstruction,
        });
        self.outgoing.push(Vec::new());
    }

    pub(super) fn insert_product_at(
        &mut self,
        id: ProductStateId,
        state: S,
        reconstruction: R,
        depth: usize,
        root: bool,
    ) {
        self.insert_at(id, state, reconstruction, depth);
        if root {
            self.initial.push(id);
        }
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
        queue: &GraphIdentityStore,
        typed_label: Option<&dyn Fn(&R) -> StateKey>,
    ) -> Result<Vec<StateKey>, SpillStorageError> {
        let mut frontier = Vec::new();
        let mut next = self.index_of(head);
        while let Some(id) = next {
            let label = if let Some(label) = typed_label {
                label(&self.states[id].reconstruction)
            } else {
                let mut identity = Vec::new();
                queue
                    .with_key(self.id(id), &mut |chunk: &[u8]| {
                        identity.try_reserve(chunk.len()).map_err(|_| {
                            super::store::ExactKeyAccessError::Allocation {
                                requested_bytes: chunk.len(),
                            }
                        })?;
                        identity.extend_from_slice(chunk);
                        Ok(())
                    })
                    .map_err(identity_store_failure)?;
                StateKey::from_canonical_bytes(identity)
            };
            frontier.push(label);
            next = queue
                // The shared driver leaves the active head queued until its
                // publication completes. The snapshot already inserted that
                // head, so continue at the next queue ordinal.
                .queued_at(frontier.len())
                .map_err(identity_store_failure)?
                .map(ProductStateId::index);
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
#[derive(Debug, Eq, PartialEq)]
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

impl<S: Clone, T: Clone, F: Clone, R: Clone> GraphExploration<S, T, F, R> {
    /// Clone the retained graph and its result metadata with a fresh graph
    /// owner. Spill-backed identity reads can fail and remain typed.
    pub fn try_clone(&self) -> Result<Self, StoreError> {
        Ok(Self {
            graph: self.graph.try_clone()?,
            outcome: self.outcome.clone(),
            stop: self.stop.clone(),
            fingerprint_key_inputs: self.fingerprint_key_inputs,
        })
    }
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

impl From<StoreError> for RetainError {
    fn from(error: StoreError) -> Self {
        Self::SpillStorage(identity_store_failure(error))
    }
}

enum RetainedPreparationError {
    Admission(CatalogCode),
    Cancelled,
    Key(filament_canonical::Error),
    Reconstruction(ReconstructionError),
    Storage(StoreError),
}

struct PreparedRetainedPayload<R>(R);

impl<R> super::store::PreparedProductCommit for PreparedRetainedPayload<R> {
    type Output = R;

    fn commit(self, _id: ProductStateId) -> R {
        self.0
    }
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

fn identity_store_failure(error: StoreError) -> SpillStorageError {
    if let Some(storage) = error.storage {
        return SpillStorageError {
            store: storage.store,
            operation: storage.operation,
            category: storage.category,
            segment: storage.segment,
            requested_bytes: storage.requested_bytes,
        };
    }
    let (operation, category) = match error.code {
        StoreErrorCode::Allocation => ("reserve", "allocation"),
        StoreErrorCode::Read => ("read", "io"),
        StoreErrorCode::Write => ("write", "io"),
        StoreErrorCode::Bound => ("admit", "state_limit"),
        StoreErrorCode::IdOverflow => ("publish", "id_overflow"),
        StoreErrorCode::KeyMismatch => ("verify", "key_mismatch"),
        StoreErrorCode::UnknownId => ("verify", "unknown_id"),
        StoreErrorCode::Cancelled => ("cancel", "cancelled"),
    };
    SpillStorageError {
        store: "exact-state-store",
        operation,
        category,
        segment: None,
        requested_bytes: error
            .requested_bytes
            .and_then(|bytes| u64::try_from(bytes).ok()),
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
pub struct RetainHooks<S, Poll, Key, Admit>
where
    S: TransitionSystem,
{
    poll: Poll,
    key: Key,
    /// Called with a new state and its key length before the graph stores it;
    /// a refusal stops the run with its cause.
    admit: Admit,
    _system: std::marker::PhantomData<fn(&S)>,
}

/// An exact product identity retained in the typed state/reconstruction pair.
/// The label for a partial frontier is a model key, separate from membership.
pub trait RetainedTypedIdentity<S: RetainedTransitionSystem> {
    /// Prepare an opt-in digest on the canonical candidate before publication.
    fn prepare_inexact(
        &self,
        state: &mut S::State,
        options: FingerprintOptions,
    ) -> Result<(), filament_canonical::Error>;

    /// Select candidate identities in the shared C2 index.
    fn fingerprint(&self, state: &S::State) -> u64;

    /// Compare the complete normalized product identity on each hit.
    fn matches(&self, state: &S::State, retained: &S::Reconstruction) -> bool;

    /// The model identity reported at a partial frontier position.
    fn frontier_model(&self, retained: &S::Reconstruction) -> StateKey;

    /// The original producer root ordinal shared by its product branches.
    fn root_source(&self, state: &S::State) -> usize;

    /// The original model occurrence shared by its ordered product branches.
    fn step_occurrence(&self, state: &S::State) -> usize;
}

impl<S, Poll, Key, Admit> RetainHooks<S, Poll, Key, Admit>
where
    S: TransitionSystem,
{
    /// Assemble cancellation, keying, and admission callbacks.
    pub fn new(poll: Poll, key: Key, admit: Admit) -> Self {
        Self {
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
    let hooks = RetainHooks::<S, _, _, _>::new(
        poll,
        |state: &S::State| encode(&system.key(state), identity),
        admit,
    );
    retain_reduced_with_key_with_accounting(system, reduction, config, hooks, accounting, ctx)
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
pub(super) fn retain_reduced_with_key<S, Poll, Key, Admit>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    hooks: RetainHooks<S, Poll, Key, Admit>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    retain_reduced_with_key_with_accounting(system, reduction, config, hooks, None, ctx)
}

/// Retain a product while preserving its actual fingerprint input events across errors.
#[implements("FR-621-AC-37")]
#[implements("FR-126-AC-34")]
pub fn retain_reduced_with_key_with_accounting<S, Poll, Key, Admit>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    hooks: RetainHooks<S, Poll, Key, Admit>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    retain_reduced_with_key_with_seen_set(
        system,
        reduction,
        config,
        hooks,
        accounting,
        SeenSet::new(),
        None,
        ctx,
    )
}

/// Retain a typed product through the same reduced materialized traversal.
/// The key callback is used for model ordering, never for TL membership.
#[implements("FR-1097-AC-8", "FR-1097-AC-11")]
pub fn retain_materialized_product<S, Poll, Key, Admit>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    hooks: RetainHooks<S, Poll, Key, Admit>,
    typed: &dyn RetainedTypedIdentity<S>,
    accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    retain_reduced_with_key_with_seen_set(
        system, reduction, config, hooks, accounting, SeenSet::new(), Some(typed), ctx,
    )
}

#[allow(clippy::too_many_arguments, reason = "the frontier, retention policy and caller hooks are independent")]
fn retain_reduced_with_key_with_seen_set<S, Poll, Key, Admit>(
    system: &S,
    reduction: Reduction<'_, S>,
    config: RetainConfig,
    hooks: RetainHooks<S, Poll, Key, Admit>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    initial_seen: SeenSet,
    typed: Option<&dyn RetainedTypedIdentity<S>>,
    ctx: &mut EvalContext<'_>,
) -> RetainResult<S>
where
    S: RetainedTransitionSystem,
    S::State: Clone,
    Poll: FnMut() -> bool,
    Key: for<'a> Fn(&'a S::State) -> Result<Vec<u8>, filament_canonical::Error>,
    Admit: FnMut(&S::State, usize) -> Result<(), CatalogCode>,
{
    let Reduction { group, ample } = reduction;
    let RetainHooks {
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
    graph.fingerprint_identity = fingerprint_options.is_some();
    let mut transition_ids = HashMap::<Vec<u8>, Vec<usize>>::new();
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
    let (mut known, mut scratch, seed_outcome) = if let Some(typed) = typed {
        let mut store = GraphIdentityStore::with_backend(
            limits.max_states,
            SeenSetBackend::from_seen(initial_seen, None, spill_memory_ceiling_bytes),
        );
        graph.typed_identity = true;
        graph.adopt_store_owner(store.owner());
        store.start_queue(spill_memory_ceiling_bytes);
        let seeded = roots::admit_typed(
            system, group, identity_limits, &key, typed, fingerprint_options, &mut accounting,
            &mut graph, &mut store, limits.max_states, &mut admit, &mut failure, ctx,
        );
        match seeded {
            Ok(outcome) => (store, None, outcome),
            Err(original) => {
                let cleanup = store.close();
                if !matches!(original, RetainError::SpillStorage(_)) {
                    cleanup?;
                }
                return Err(original);
            }
        }
    } else {
        let mut seeds = roots::Seeds::with_seen_set(spill_memory_ceiling_bytes, initial_seen);
        let seeded = seeds.admit(
            system, group, identity_limits, fingerprint_options, &key, &mut accounting,
            &mut graph, limits.max_states, &mut admit, &mut failure, ctx,
        );
        let (seen, mut scratch, outcome) = match seeds.finish(seeded)? {
            roots::Seeded::Done(seen, scratch) => (seen, scratch, None),
            roots::Seeded::Stopped(outcome, seen, scratch) => (seen, scratch, Some(outcome)),
        };
        let mut store = GraphIdentityStore::with_backend(
            limits.max_states,
            SeenSetBackend::from_seen(seen, scratch.take(), spill_memory_ceiling_bytes),
        );
        store.adopt_root_prefix(graph.initial.len()).map_err(identity_store_failure)?;
        (store, scratch, outcome)
    };
    let mut fingerprint_key_inputs = graph.fingerprint_key_inputs;
    if let Some(outcome) = seed_outcome {
        graph.attach_identity_store(known);
        return Ok(GraphExploration { graph, outcome, stop: failure, fingerprint_key_inputs });
    }
    let typed_label = typed.map(|typed| {
        move |retained: &S::Reconstruction| typed.frontier_model(retained)
    });
    let typed_label = typed_label.as_ref().map(|label| label as &dyn Fn(&S::Reconstruction) -> StateKey);
    if typed.is_none() {
        graph.adopt_store_owner(known.owner());
        known.start_queue(spill_memory_ceiling_bytes);
    }
    let result = (|| -> RetainResult<S> {
        if typed.is_none() {
            for id in &graph.initial {
                known.enqueue(*id).map_err(identity_store_failure)?;
            }
        }
        let mut transitions = 0;
        let mut stopped = None;
        let publish = |frontier: &mut GraphIdentityStore,
                       source: ProductStateId,
                       ctx: &mut EvalContext<'_>|
         -> Result<bool, RetainError> {
            let source_index = source.index();
            let depth = graph.states[source_index].depth;
            if let Some(horizon) = max_depth.filter(|horizon| depth >= *horizon) {
                stopped = Some(Outcome::BoundReached {
                    stats: graph.stats(transitions),
                    depth: horizon,
                    frontier: graph.frontier(source, frontier, typed_label)?,
                });
                return Ok(false);
            }
            if poll() {
                stopped = Some(Outcome::Cancelled {
                    stats: graph.stats(transitions),
                    frontier: graph.frontier(source, frontier, typed_label)?,
                    cause: CatalogCode::new("cancelled", "caller-cancelled"),
                });
                return Ok(false);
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
                    stopped = Some(Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, frontier, typed_label)?,
                        cause,
                    });
                    return Ok(false);
                }
            };
            let mut successors = match canonicalize_successors(
                system,
                group,
                identity_limits,
                fingerprint_options,
                typed,
                &key,
                expansion.successors,
                &mut fingerprint_key_inputs,
                &mut graph.fingerprint_key_inputs,
                &mut accounting,
                ctx,
            )? {
                Ok(successors) => successors,
                Err(cause) => {
                    stopped = Some(Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, frontier, typed_label)?,
                        cause,
                    });
                    return Ok(false);
                }
            };
            match apply_ample_choice(
                ample,
                &source_state,
                &expansion.findings,
                &mut successors,
                frontier,
                &graph,
                typed,
                ctx,
            )? {
                Ok(()) => {}
                Err(cause) => {
                    stopped = Some(Outcome::Stopped {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, frontier, typed_label)?,
                        cause,
                    });
                    return Ok(false);
                }
            }
            for (order, state_key, state_identity, transition, state, permutation, occurrence) in
                successors
            {
                let occurrence = typed.map_or(occurrence, |typed| typed.step_occurrence(&state));
                let retained_step =
                    RetainedSuccessor::issue(source, &transition, &state, occurrence, None);
                let transition_for_edge = retained_step.transition().clone();
                let retained_occurrence = retained_step.occurrence();
                let retained_choice = retained_step.choice();
                if transitions >= limits.max_transitions {
                    stopped = Some(Outcome::Bounded {
                        stats: graph.stats(transitions),
                        frontier: graph.frontier(source, frontier, typed_label)?,
                        limit: Limit::Transitions(limits.max_transitions),
                    });
                    return Ok(false);
                }
                transitions += 1;
                let identity = state_identity.as_deref().unwrap_or(&state_key);
                graph.edges.try_reserve(1).map_err(|_| {
                    identity_store_failure(StoreError::allocation(std::mem::size_of::<
                        RetainedEdge<S::TransitionId>,
                    >()))
                })?;
                graph.outgoing[source_index].try_reserve(1).map_err(|_| {
                    identity_store_failure(StoreError::allocation(std::mem::size_of::<usize>()))
                })?;
                let prepared_transition = prepare_transition(
                    &mut graph,
                    &mut transition_ids,
                    &transition_for_edge,
                    order,
                )
                .map_err(identity_store_failure)?;
                let discovery = {
                    let cancel = ctx.bounds().cancel().clone();
                    let graph = std::cell::RefCell::new(&mut graph);
                    let mut prepare = |child: &S::State, key_size: usize|
                        -> Result<S::Reconstruction, RetainedPreparationError> {
                        admit(child, key_size).map_err(RetainedPreparationError::Admission)?;
                        let reconstruction = system
                            .reconstruction_with_identity(child, identity_limits, ctx)
                            .map_err(RetainedPreparationError::Reconstruction)?;
                        graph.borrow_mut().reserve_materialized_position(false)
                            .map_err(RetainedPreparationError::Storage)?;
                        Ok(reconstruction)
                    };
                    match typed {
                        Some(typed) => {
                            use super::store::{ExactStoreError, RetainedDiscovery, RetainedDiscoveryError, TypedDiscovery};
                            frontier.discover_materialized_step_prepared_by_fingerprint(
                                &retained_step,
                                typed.fingerprint(&state),
                                |id| {
                                    let graph = graph.borrow();
                                    let retained = graph.state(id).ok_or_else(|| {
                                        RetainedPreparationError::Storage(StoreError::new(StoreErrorCode::UnknownId))
                                    })?;
                                    Ok(typed.matches(&state, &retained.reconstruction))
                                },
                                |_| Ok(PreparedRetainedPayload(None)),
                                |_, child| prepare(child, 0).map(Some).map(PreparedRetainedPayload)
                                    .map_err(ExactStoreError::Projection),
                                || {
                                    if cancel.poll() && cancel.cause().is_some() {
                                        Err(ExactStoreError::Projection(RetainedPreparationError::Cancelled))
                                    } else {
                                        Ok(())
                                    }
                                },
                            ).map_err(|error| match error {
                                ExactStoreError::Store(error) => RetainedDiscoveryError::Store(error),
                                ExactStoreError::Projection(error) =>
                                    RetainedDiscoveryError::Preparation(error),
                            }).and_then(|discovery| match discovery {
                                TypedDiscovery::Existing(id) => Ok(RetainedDiscovery::Existing(id)),
                                TypedDiscovery::New(id, Some(payload)) => Ok(RetainedDiscovery::New(id, payload)),
                                TypedDiscovery::New(_, None) => Err(RetainedDiscoveryError::Store(StoreError::new(StoreErrorCode::KeyMismatch))),
                            })
                        }
                        None => frontier.discover_retained(&retained_step, identity, |_, child| {
                            let raw = key(child).map_err(RetainedPreparationError::Key)?;
                            let reconstruction = prepare(child, raw.len())?;
                            let retained = match fingerprint_options {
                                Some(options) => fingerprint(options, &raw),
                                None => raw,
                            };
                            Ok((retained, reconstruction))
                        }),
                    }
                };
                let discovery = match discovery {
                    Ok(discovery) => discovery,
                    Err(super::store::RetainedDiscoveryError::Store(error))
                        if error.code == StoreErrorCode::Bound =>
                    {
                        let mut open = graph.frontier(source, frontier, typed_label)?;
                        open.push(StateKey::from_canonical_bytes(state_key));
                        stopped = Some(Outcome::Bounded {
                            stats: graph.stats(transitions),
                            frontier: open,
                            limit: Limit::States(limits.max_states),
                        });
                        return Ok(false);
                    }
                    Err(super::store::RetainedDiscoveryError::Store(error)) => {
                        return Err(identity_store_failure(error).into());
                    }
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Key(error),
                    )) => return Err(error.into()),
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Storage(error),
                    )) => return Err(identity_store_failure(error).into()),
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Cancelled,
                    )) => {
                        stopped = Some(Outcome::Cancelled {
                            stats: graph.stats(transitions),
                            frontier: graph.frontier(source, frontier, typed_label)?,
                            cause: CatalogCode::new("cancelled", "caller-cancelled"),
                        });
                        return Ok(false);
                    }
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Admission(cause),
                    )) => {
                        stopped = Some(Outcome::Stopped {
                            stats: graph.stats(transitions),
                            frontier: graph.frontier(source, frontier, typed_label)?,
                            cause,
                        });
                        return Ok(false);
                    }
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Reconstruction(ReconstructionError::Encoding(
                            error,
                        )),
                    )) => return Err(error.into()),
                    Err(super::store::RetainedDiscoveryError::Preparation(
                        RetainedPreparationError::Reconstruction(ReconstructionError::Stopped(
                            stop,
                        )),
                    )) => {
                        let cause = stop.catalog_code();
                        failure = Some(stop);
                        stopped = Some(Outcome::Stopped {
                            stats: graph.stats(transitions),
                            frontier: graph.frontier(source, frontier, typed_label)?,
                            cause,
                        });
                        return Ok(false);
                    }
                };
                let target = match discovery {
                    super::store::RetainedDiscovery::Existing(id) => id,
                    super::store::RetainedDiscovery::New(id, reconstruction) => {
                        graph.insert_at(id, state, reconstruction, depth.saturating_add(1));
                        id
                    }
                };
                let transition_id =
                    commit_transition(&mut graph, &mut transition_ids, prepared_transition);
                graph.outgoing[source_index].push(graph.edges.len());
                graph.edges.push(RetainedEdge {
                    source,
                    transition: transition_id,
                    target,
                    permutation: (!group.is_trivial()).then_some(permutation),
                    occurrence: Some(retained_occurrence),
                    choice: retained_choice,
                    owner: graph.owner,
                    _transition: std::marker::PhantomData,
                });
            }
            graph.states[source_index].findings = expansion.findings;
            graph.states[source_index].expanded = true;
            Ok(true)
        };
        explore_materialized(&mut known, |_, _| Ok(true), publish, ctx)?;
        let outcome = stopped.unwrap_or_else(|| Outcome::Exhaustive(graph.stats(transitions)));
        known.finish_queue().map_err(identity_store_failure)?;
        Ok(GraphExploration {
            graph,
            outcome,
            stop: failure,
            fingerprint_key_inputs,
        })
    })();
    match result {
        Ok(mut exploration) => {
            exploration.graph.attach_identity_store(known);
            scratch.as_mut().map_or(Ok(()), Scratch::remove)?;
            Ok(exploration)
        }
        Err(error) => {
            let cleanup = known
                .close()
                .map_err(identity_store_failure)
                .and(scratch.as_mut().map_or(Ok(()), Scratch::remove));
            if !matches!(error, RetainError::SpillStorage(_)) {
                cleanup?;
            }
            Err(error)
        }
    }
}

type CanonicalSuccessor<S> = (
    Vec<u8>,
    Vec<u8>,
    Option<Vec<u8>>,
    <S as TransitionSystem>::TransitionId,
    <S as TransitionSystem>::State,
    Permutation,
    usize,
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
    typed: Option<&dyn RetainedTypedIdentity<S>>,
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
    for (occurrence, (transition, state)) in raw.into_iter().enumerate() {
        let (mut state, permutation) = match canonical(system, group, state, identity_limits, ctx) {
            Ok(canonical) => canonical,
            Err(ModelKeyExpansionError::Key(error)) => return Err(RetainError::Key(error)),
            Err(ModelKeyExpansionError::Expansion(stop)) => return Ok(Err(stop.catalog_code())),
        };
        let order = encode(&transition, identity_limits)?;
        let state_key = key(&state)?;
        let state_identity = if let Some(options) = fingerprint_options {
            let identity = if let Some(typed) = typed {
                typed.prepare_inexact(&mut state, options)?;
                None
            } else {
                Some(fingerprint(options, &state_key))
            };
            record_fingerprint_input(fingerprint_key_inputs, accounting, options);
            *graph_fingerprint_key_inputs = *fingerprint_key_inputs;
            identity
        } else {
            None
        };
        successors.push((
            order,
            state_key,
            state_identity,
            transition,
            state,
            permutation,
            occurrence,
        ));
    }
    successors.sort_by(|a, b| a.0.cmp(&b.0).then_with(|| a.1.cmp(&b.1)));
    Ok(Ok(successors))
}

fn record_fingerprint_input(
    total: &mut u64,
    accounting: &mut Option<&mut Result<ItemAccounting, AccountingError>>,
    options: FingerprintOptions,
) {
    *total = total.saturating_add(1);
    if let Some(accounting) = accounting.as_deref_mut() {
        crate::analyze::accounting::update(accounting, |record| {
            record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 1)
        });
    }
}

fn apply_ample_choice<S: RetainedTransitionSystem>(
    ample: Option<&dyn Ample<S>>,
    source_state: &S::State,
    findings: &[S::Finding],
    successors: &mut Vec<CanonicalSuccessor<S>>,
    known: &GraphIdentityStore,
    graph: &RetainedGraph<S::State, S::TransitionId, S::Finding, S::Reconstruction>,
    typed: Option<&dyn RetainedTypedIdentity<S>>,
    ctx: &mut EvalContext<'_>,
) -> Result<Result<(), CatalogCode>, SpillStorageError> {
    let Some(ample) = ample else {
        return Ok(Ok(()));
    };
    let mut candidates = Vec::with_capacity(successors.len());
    for (_, state_key, state_identity, transition, state, ..) in successors.iter() {
        let previous = if let Some(typed) = typed {
            known.lookup_by_fingerprint(typed.fingerprint(state), |id| {
                graph.state(id).is_some_and(|retained| typed.matches(state, &retained.reconstruction))
            })
        } else {
            let identity = state_identity.as_deref().unwrap_or(state_key);
            known.lookup_bytes(identity)
        }.map_err(identity_store_failure)?;
        candidates.push((
            transition,
            previous.is_none(),
        ));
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

enum PreparedTransition<T> {
    Existing(usize),
    New {
        id: usize,
        key: Vec<u8>,
        transition: T,
        new_bucket: Option<Vec<usize>>,
    },
}

fn prepare_transition<S, T, F, R>(
    graph: &mut RetainedGraph<S, T, F, R>,
    ids: &mut HashMap<Vec<u8>, Vec<usize>>,
    transition: &T,
    key: Vec<u8>,
) -> Result<PreparedTransition<T>, StoreError>
where
    T: Clone + Eq + Encode,
{
    if let Some(candidates) = ids.get_mut(&key) {
        if let Some(id) = candidates
            .iter()
            .copied()
            .find(|id| graph.transitions[*id] == *transition)
        {
            return Ok(PreparedTransition::Existing(id));
        }
        candidates
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<usize>()))?;
        graph
            .transitions
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<T>()))?;
        let id = graph.transitions.len();
        return Ok(PreparedTransition::New {
            id,
            key,
            transition: transition.clone(),
            new_bucket: None,
        });
    }
    ids.try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<(Vec<u8>, Vec<usize>)>()))?;
    graph
        .transitions
        .try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<T>()))?;
    let mut new_bucket = Vec::new();
    new_bucket
        .try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<usize>()))?;
    let id = graph.transitions.len();
    Ok(PreparedTransition::New {
        id,
        key,
        transition: transition.clone(),
        new_bucket: Some(new_bucket),
    })
}

fn commit_transition<S, T, F, R>(
    graph: &mut RetainedGraph<S, T, F, R>,
    ids: &mut HashMap<Vec<u8>, Vec<usize>>,
    prepared: PreparedTransition<T>,
) -> usize {
    match prepared {
        PreparedTransition::Existing(id) => id,
        PreparedTransition::New {
            id,
            key,
            transition,
            mut new_bucket,
        } => {
            graph.transitions.push(transition);
            if let Some(bucket) = &mut new_bucket {
                bucket.push(id);
                let previous = ids.insert(key, std::mem::take(bucket));
                debug_assert!(previous.is_none());
            } else if let Some(bucket) = ids.get_mut(&key) {
                bucket.push(id);
            } else {
                unreachable!("prepared transition bucket disappeared before commit");
            }
            id
        }
    }
}

#[cfg(test)]
mod retained_graph_tests {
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
                RetainHooks::<OneState, _, _, _>::new(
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

    #[test]
    fn one_state_frontier_exhausts_without_panicking() {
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
            RetainHooks::<OneState, _, _, _>::new(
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
            RetainHooks::new(
                || false,
                |state: &u8| encode(state, IdentityLimits::default()),
                |_: &u8, _: usize| Ok(()),
            ),
            &mut ctx,
        )
        .expect("retained graph");

        assert_eq!(
            exploration
                .graph
                .identity(exploration.graph.id_at(0).expect("retained root"))
                .expect("retained identity")
                .map(|identity| identity.len()),
            Some(8)
        );
        assert_eq!(exploration.fingerprint_key_inputs, 1);
        assert!(matches!(exploration.outcome, Outcome::Exhaustive(_)));
    }
}

#[cfg(test)]
mod retained_occurrence_tests {
    use super::*;
    use fsl_eval::simulation::{Expansion, Plain};
    use ix_trace_rs::trace;

    struct EqualTransitions;

    impl TransitionSystem for EqualTransitions {
        type State = u8;
        type TransitionId = u8;
        type Key = u8;
        type Finding = ();
        type InitialError = std::convert::Infallible;

        fn initial_iter(&self) -> impl InitialStream<Self::State, Self::InitialError> + '_ {
            Plain(std::iter::once(Ok(0)))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            state: &Self::State,
            _: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
        {
            Ok(Expansion {
                successors: if *state == 0 {
                    vec![(7, 2), (7, 1)]
                } else {
                    Vec::new()
                },
                findings: Vec::new(),
            })
        }
    }

    impl RetainedTransitionSystem for EqualTransitions {
        type Reconstruction = u8;

        fn reconstruction(
            &self,
            state: &Self::State,
            _: &EvalContext<'_>,
        ) -> Result<Self::Reconstruction, ReconstructionError> {
            Ok(*state)
        }

        fn restore(
            &self,
            reconstruction: &Self::Reconstruction,
            _: &EvalContext<'_>,
        ) -> Result<Self::State, StateRebuildError> {
            Ok(*reconstruction)
        }
    }

    #[test]
    #[trace("FR-126-AC-33", "FR-126-AC-34")]
    fn first_predecessor_and_published_edge_keep_the_exact_equal_label_occurrence() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let graph = retain(
            &EqualTransitions,
            ExplorationLimits::default(),
            IdentityLimits::default(),
            None,
            || false,
            &mut ctx,
        )
        .expect("equal-label successors retain in order");
        assert_eq!(graph.graph.edges().len(), 2);
        for edge in graph.graph.edges() {
            let predecessor = graph
                .graph
                .first_predecessor(edge.target)
                .expect("predecessor read")
                .expect("non-root target has a predecessor");
            assert_eq!(predecessor.parent, edge.source);
            assert_eq!(Some(predecessor.occurrence), edge.occurrence);
            assert_eq!(predecessor.choice, edge.choice);
        }
        assert_eq!(
            graph
                .graph
                .edges()
                .iter()
                .map(|edge| edge.occurrence)
                .collect::<Vec<_>>(),
            [Some(1), Some(0)]
        );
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

    struct Diamond;

    impl TransitionSystem for Diamond {
        type State = u8;
        type TransitionId = u8;
        type Key = u8;
        type Finding = ();
        type InitialError = std::convert::Infallible;

        fn initial_iter(
            &self,
        ) -> impl fsl_eval::simulation::InitialStream<Self::State, Self::InitialError> + '_
        {
            Plain([0_u8, 1].into_iter().map(Ok))
        }

        fn key(&self, state: &Self::State) -> Self::Key {
            *state
        }

        fn successors(
            &self,
            state: &Self::State,
            _ctx: &mut EvalContext<'_>,
        ) -> Result<Expansion<Self::TransitionId, Self::State, Self::Finding>, ExpansionFailure>
        {
            let successors = match state {
                0 => vec![(4, 2), (4, 2), (5, 1)],
                1 => vec![(6, 2), (7, 0)],
                2 => vec![(8, 0), (9, 2)],
                _ => Vec::new(),
            };
            Ok(Expansion {
                successors,
                findings: Vec::new(),
            })
        }
    }

    impl RetainedTransitionSystem for Diamond {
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
        ) -> Result<Self::State, StateRebuildError> {
            Ok(*reconstruction)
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
                let id = disk.graph.id_at(index).expect("retained graph state");
                let expected_id = memory.graph.id_at(index).expect("retained graph state");
                assert_eq!(
                    disk.graph
                        .first_parent(id)
                        .expect("first predecessor")
                        .map(ProductStateId::index),
                    memory
                        .graph
                        .first_parent(expected_id)
                        .expect("first predecessor")
                        .map(ProductStateId::index)
                );
                assert_eq!(
                    disk.graph.identity(id).expect("identity"),
                    memory.graph.identity(expected_id).expect("identity")
                );
            }
        }
    }

    #[cfg(feature = "test-support")]
    #[test]
    #[trace("FR-126-AC-34", "FR-126-AC-35")]
    fn successful_spill_search_surfaces_queue_close_and_remove_failures() {
        let bounds = crate::test_route::bounds();
        for operation in ["close", "remove"] {
            let mut ctx = crate::test_route::root(&bounds);
            let system = Chain(Arc::new(AtomicUsize::new(0)));
            fsl_replay_base::model_check::spill::inject_failure_once("frontier", operation);
            let Err(error) = retain_with_fingerprint(
                &system,
                RetainConfig {
                    limits: ExplorationLimits::default(),
                    identity: IdentityLimits::default(),
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: Some(AdmittedSpill(1024)),
                },
                || false,
                None,
                &mut ctx,
            ) else {
                panic!("successful exploration must report queue finalization failures");
            };
            let RetainError::SpillStorage(error) = error else {
                panic!("expected structured spill failure");
            };
            assert_eq!(error.store, "frontier");
            assert_eq!(error.operation, operation);
        }
    }

    #[cfg(feature = "test-support")]
    #[test]
    #[trace("FR-126-AC-34", "FR-126-AC-35")]
    fn retained_graph_storage_close_preserves_backend_close_and_remove_causes() {
        let bounds = crate::test_route::bounds();
        for (store, operation) in [("seen-set", "close"), ("frontier", "remove")] {
            let mut ctx = crate::test_route::root(&bounds);
            let system = Chain(Arc::new(AtomicUsize::new(0)));
            let mut exploration = retain_with_fingerprint(
                &system,
                RetainConfig {
                    limits: ExplorationLimits::default(),
                    identity: IdentityLimits::default(),
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: Some(AdmittedSpill(1024)),
                },
                || false,
                None,
                &mut ctx,
            )
            .unwrap();
            fsl_replay_base::model_check::spill::inject_failure_once(store, operation);
            let error = exploration.graph.close_storage().unwrap_err();
            let storage = error.storage.expect("structured spill failure");
            assert_eq!(storage.store, store);
            assert_eq!(storage.operation, operation);
            exploration.graph.close_storage().unwrap();
        }
    }

    #[cfg(feature = "test-support")]
    #[test]
    #[trace("FR-126-AC-34", "FR-126-AC-35")]
    fn retained_graph_canonical_key_read_preserves_injected_spill_cause() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let system = Chain(Arc::new(AtomicUsize::new(0)));
        let mut exploration = retain_with_fingerprint(
            &system,
            RetainConfig {
                limits: ExplorationLimits::default(),
                identity: IdentityLimits::default(),
                max_depth: None,
                fingerprint: None,
                spill_memory_ceiling_bytes: Some(AdmittedSpill(1024)),
            },
            || false,
            None,
            &mut ctx,
        )
        .unwrap();
        let id = exploration.graph.id_at(0).unwrap();
        fsl_replay_base::model_check::spill::inject_failure_once("seen-set", "read");
        let error = exploration.graph.canonical_key(id).unwrap_err();
        assert!(error.storage.is_some_and(|storage| {
            storage.store == "seen-set"
                && storage.operation == "read"
                && storage.category == "other"
                && storage.segment.is_some()
                && storage.requested_bytes.is_none()
        }));
        exploration.graph.close_storage().unwrap();
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
    fn retained_graph_order_matches_sparse_dense_collision_and_spill_backends() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);
        let system = Chain(Arc::new(AtomicUsize::new(0)));

        let run = |seen: SeenSet, ceiling, ctx: &mut EvalContext<'_>| {
            retain_reduced_with_key_with_seen_set(
                &system,
                Reduction {
                    group: &SymmetryGroup::default(),
                    ample: None,
                },
                RetainConfig {
                    limits: ExplorationLimits::default(),
                    identity: IdentityLimits::default(),
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: admit_spill(ceiling, None, None).unwrap(),
                },
                RetainHooks::<Chain, _, _, _>::new(
                    || false,
                    |state: &TrackedState| encode(&state.terminal, IdentityLimits::default()),
                    |_: &TrackedState, _: usize| Ok(()),
                ),
                None,
                seen,
                None,
                ctx,
            )
            .unwrap()
        };
        let signature = |exploration: &GraphExploration<TrackedState, u8, (), bool>| {
            let graph = &exploration.graph;
            let keys = (0..graph.states().len())
                .map(|index| {
                    let id = graph.id_at(index).unwrap();
                    graph.identity(id).unwrap().unwrap()
                })
                .collect::<Vec<_>>();
            let predecessors = (0..graph.states().len())
                .map(|index| {
                    let id = graph.id_at(index).unwrap();
                    graph
                        .first_predecessor(id)
                        .unwrap()
                        .map(|step| (step.parent.index(), step.occurrence, step.choice))
                })
                .collect::<Vec<_>>();
            let edges = graph
                .edges()
                .iter()
                .map(|edge| {
                    (
                        edge.source.index(),
                        edge.transition,
                        edge.target.index(),
                        edge.occurrence,
                        edge.choice,
                        graph.permutation(edge),
                    )
                })
                .collect::<Vec<_>>();
            let roots = graph
                .initial()
                .iter()
                .map(|id| id.index())
                .collect::<Vec<_>>();
            (
                exploration.outcome.clone(),
                keys,
                predecessors,
                graph.transitions().to_vec(),
                roots,
                edges,
            )
        };

        let sparse = run(SeenSet::new(), None, &mut ctx);
        let dense = run(SeenSet::with_dense_index(64).unwrap(), None, &mut ctx);
        let collision = run(SeenSet::with_dense_index(1).unwrap(), None, &mut ctx);
        let equal_fingerprint = run(SeenSet::with_test_fingerprint(7), None, &mut ctx);
        let spilled = run(SeenSet::new(), Some(1024), &mut ctx);
        let expected = signature(&sparse);
        assert_eq!(signature(&dense), expected);
        assert_eq!(signature(&collision), expected);
        assert_eq!(signature(&equal_fingerprint), expected);
        assert_eq!(signature(&spilled), expected);
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-34", "FR-126-AC-35")]
    fn finite_graph_matrix_preserves_duplicate_hits_first_predecessor_and_edge_order() {
        let bounds = crate::test_route::bounds();
        let mut ctx = crate::test_route::root(&bounds);

        let run = |seen: SeenSet, ceiling, ctx: &mut EvalContext<'_>| {
            retain_reduced_with_key_with_seen_set(
                &Diamond,
                Reduction {
                    group: &SymmetryGroup::default(),
                    ample: None,
                },
                RetainConfig {
                    limits: ExplorationLimits::default(),
                    identity: IdentityLimits::default(),
                    max_depth: None,
                    fingerprint: None,
                    spill_memory_ceiling_bytes: admit_spill(ceiling, None, None).unwrap(),
                },
                RetainHooks::<Diamond, _, _, _>::new(
                    || false,
                    |state: &u8| encode(state, IdentityLimits::default()),
                    |_: &u8, _: usize| Ok(()),
                ),
                None,
                seen,
                None,
                ctx,
            )
            .unwrap()
        };
        let signature = |exploration: &GraphExploration<u8, u8, (), u8>| {
            let graph = &exploration.graph;
            let keys = (0..graph.states().len())
                .map(|index| {
                    graph
                        .identity(graph.id_at(index).unwrap())
                        .unwrap()
                        .unwrap()
                })
                .collect::<Vec<_>>();
            let predecessors = (0..graph.states().len())
                .map(|index| {
                    graph
                        .first_predecessor(graph.id_at(index).unwrap())
                        .unwrap()
                        .map(|step| (step.parent.index(), step.occurrence, step.choice))
                })
                .collect::<Vec<_>>();
            let edges = graph
                .edges()
                .iter()
                .map(|edge| {
                    (
                        edge.source.index(),
                        graph.transition(edge).copied(),
                        edge.target.index(),
                        edge.occurrence,
                        edge.choice,
                        graph.permutation(edge),
                    )
                })
                .collect::<Vec<_>>();
            let roots = graph
                .initial()
                .iter()
                .map(|id| id.index())
                .collect::<Vec<_>>();
            (
                exploration.outcome.clone(),
                keys,
                predecessors,
                graph.transitions().to_vec(),
                roots,
                edges,
            )
        };

        let sparse = run(SeenSet::new(), None, &mut ctx);
        let dense = run(SeenSet::with_dense_index(64).unwrap(), None, &mut ctx);
        let collision = run(SeenSet::with_dense_index(1).unwrap(), None, &mut ctx);
        let equal_fingerprint = run(SeenSet::with_test_fingerprint(7), None, &mut ctx);
        let spilled = run(SeenSet::new(), Some(1024), &mut ctx);
        let expected = signature(&sparse);
        assert_eq!(signature(&dense), expected);
        assert_eq!(signature(&collision), expected);
        assert_eq!(signature(&equal_fingerprint), expected);
        assert_eq!(signature(&spilled), expected);
        assert_eq!(sparse.graph.states().len(), 3);
        assert_eq!(sparse.graph.edges().len(), 7);
        let child = sparse.graph.id_at(2).unwrap();
        let predecessor = sparse.graph.first_predecessor(child).unwrap().unwrap();
        assert_eq!(predecessor.parent.index(), 0);
        assert_eq!(predecessor.occurrence, 0);
        assert_eq!(
            sparse
                .graph
                .edges()
                .iter()
                .take(2)
                .map(|edge| (edge.source.index(), edge.target.index(), edge.occurrence))
                .collect::<Vec<_>>(),
            [(0, 2, Some(0)), (0, 2, Some(1))]
        );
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
        let edge = &graph.graph.edges()[0];
        let predecessor = graph
            .graph
            .first_predecessor(edge.target)
            .expect("C2 predecessor read")
            .expect("successor keeps its first predecessor");
        assert_eq!(predecessor.parent, edge.source);
        assert_eq!(Some(predecessor.occurrence), edge.occurrence);
        assert_eq!(predecessor.choice, edge.choice);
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

        let clone = graph.try_clone().unwrap();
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
