// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact, discovery-ordered state retention for EN-1 consumers.

use std::borrow::Borrow;
use std::convert::Infallible;
use std::fs::File;
use std::sync::Arc;

pub use fsl_eval_kernel::exact_key_index::{
    exact_key_view_fingerprint, exact_key_views_equal, ExactKeyAccessError, ExactKeyBackend,
    ExactKeyFingerprint, ExactKeyIndex, ExactKeyIndexError, ExactKeyIndexInsertError,
    ExactKeyProbeError, ExactKeyStorageFailure, ExactKeyView, MemoryBackend, TypedExactKeyBackend,
};
use fsl_eval_kernel::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;

use super::graph::RetainedSuccessor;
use super::runtime_contract::{
    next_store_owner, CandidateDiscovery, CheckedStepDiscovery, Insertion, Predecessor,
    PredecessorDetails, PredecessorRecord, PredecessorView, RetainedPredecessorStep, RootOrdinal,
    StateStore, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_replay_base::model_check::spill::{
    Frontier, PreparedFrontierPush, Scratch, SpillStorageError,
};

#[derive(Debug)]
struct StoreQueue {
    frontier: Frontier,
    scratch: Option<Scratch>,
}

/// Result of typed C2 discovery. The payload is staged by the caller and is
/// published only after the shared exact index and predecessor commit.
#[derive(Debug)]
pub enum TypedDiscovery<T> {
    /// The full external identity matched this already-retained C2 state.
    Existing(StoreProductStateId),
    /// A new state was indexed; `T` is the caller's staged payload token.
    New(StoreProductStateId, T),
}

/// Result of typed source-root admission, including its source ordinal.
#[derive(Debug)]
pub enum TypedRootDiscovery<T> {
    /// The full external identity matched this already-retained C2 state.
    Existing(StoreProductStateId),
    /// A new root was indexed with this source ordinal and staged payload.
    New(StoreProductStateId, RootOrdinal, T),
}

/// A product-owned sidecar staged before C2 publication.
///
/// Implementations reserve every resource they need while being constructed;
/// `commit` must be infallible so C2 can publish the same ID to the typed
/// index, predecessor history, FIFO and product graph as one operation.
pub trait PreparedProductCommit {
    /// Value returned to the product caller after the shared ID is committed.
    type Output;

    /// Commit this already-staged sidecar under the C2-issued identity.
    fn commit(self, id: StoreProductStateId) -> Self::Output;
}

impl StoreQueue {
    fn prepare(&mut self, index: usize) -> Result<PreparedFrontierPush, StoreError> {
        self.frontier
            .prepare_push_back(index, &mut self.scratch)
            .map_err(spill_store_error)
    }

    fn commit(&mut self, prepared: PreparedFrontierPush) {
        self.frontier.commit_push_back(prepared);
    }

    fn push(&mut self, index: usize) -> Result<(), StoreError> {
        let prepared = self.prepare(index)?;
        self.commit(prepared);
        Ok(())
    }

    fn pop(&mut self) -> Result<Option<usize>, StoreError> {
        self.frontier.pop_front().map_err(spill_store_error)
    }

    fn peek(&self, ordinal: usize) -> Result<Option<usize>, StoreError> {
        self.frontier.peek_at(ordinal).map_err(spill_store_error)
    }

    fn close(&mut self) -> Result<(), StoreError> {
        let frontier = self.frontier.close().map_err(spill_store_error);
        let scratch = self.scratch.as_mut().map_or(Ok(()), |scratch| {
            scratch.remove().map_err(spill_store_error)
        });
        frontier.and(scratch)
    }
}

/// A discovery-store failure or a caller-owned borrowed-projection failure.
#[derive(Debug, Eq, PartialEq)]
pub enum ExactStoreError<E> {
    /// The store could not complete exact lookup or publication.
    Store(StoreError),
    /// The caller could not compare the borrowed projection to a retained key.
    Projection(E),
}

/// Result of staged retained-successor discovery.
pub(in crate::model_check) enum RetainedDiscovery<T> {
    /// The candidate matched a previously published exact key.
    Existing(StoreProductStateId),
    /// The candidate was published with its caller-prepared payload.
    New(StoreProductStateId, T),
}

/// Failure while preparing or publishing one retained successor.
pub(in crate::model_check) enum RetainedDiscoveryError<E> {
    /// The store rejected or could not publish the candidate.
    Store(StoreError),
    /// Caller preparation failed before the store's visible prefix changed.
    Preparation(E),
}

impl<E> From<StoreError> for ExactStoreError<E> {
    fn from(error: StoreError) -> Self {
        Self::Store(error)
    }
}

impl<E> From<ExactKeyIndexInsertError<E>> for ExactStoreError<E> {
    fn from(error: ExactKeyIndexInsertError<E>) -> Self {
        match error {
            ExactKeyIndexInsertError::Projection(error) => Self::Projection(error),
            ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation { requested_bytes }) => {
                Self::Store(StoreError::allocation(requested_bytes))
            }
            ExactKeyIndexInsertError::Index(ExactKeyIndexError::InvalidDomain) => {
                Self::Store(StoreError::new(StoreErrorCode::KeyMismatch))
            }
        }
    }
}

fn into_exact_store_error(error: ExactStoreError<Infallible>) -> StoreError {
    match error {
        ExactStoreError::Store(error) => error,
        ExactStoreError::Projection(never) => match never {},
    }
}

fn into_store_error(error: ExactKeyIndexInsertError<Infallible>) -> StoreError {
    match error {
        ExactKeyIndexInsertError::Projection(never) => match never {},
        ExactKeyIndexInsertError::Index(ExactKeyIndexError::Allocation { requested_bytes }) => {
            StoreError::allocation(requested_bytes)
        }
        ExactKeyIndexInsertError::Index(ExactKeyIndexError::InvalidDomain) => {
            StoreError::new(StoreErrorCode::KeyMismatch)
        }
    }
}

/// Exact state store with stable discovery-order identifiers.
///
/// Keys and first predecessors are retained once in parallel compact arrays.
/// The index stores only hashes and handles; exact borrowed key equality
/// resolves every collision. The configured maximum is a physical state
/// capacity bound. No state or predecessor is published until all required
/// storage growth has succeeded.
#[derive(Debug)]
pub struct ExactStateStore<K, B = MemoryBackend<K>> {
    backend: B,
    key: std::marker::PhantomData<fn() -> K>,
    predecessors: Vec<PredecessorRecord>,
    predecessor_details: Vec<(usize, PredecessorDetails)>,
    max_states: usize,
    owner: u64,
    next_root_ordinal: u64,
    relation: Option<fsl_eval::simulation::runtime_contract::BorrowedRelationKey>,
    queue: Option<StoreQueue>,
}

impl<K, B: ExactKeyBackend<K>> ExactStateStore<K, B> {
    /// Create a store over one statically selected exact-key backend.
    #[must_use]
    pub fn with_backend(max_states: usize, backend: B) -> Self {
        Self {
            backend,
            key: std::marker::PhantomData,
            predecessors: Vec::new(),
            predecessor_details: Vec::new(),
            max_states,
            owner: next_store_owner(),
            next_root_ordinal: 0,
            relation: None,
            queue: None,
        }
    }

    /// Create a store over one exact-key backend bound to a borrowed producer
    /// relation. The backend may be memory or spill-backed.
    #[must_use]
    pub fn for_relation_with_backend(
        max_states: usize,
        backend: B,
        relation: fsl_eval::simulation::runtime_contract::BorrowedRelationKey,
    ) -> Self {
        let mut store = Self::with_backend(max_states, backend);
        store.relation = Some(relation);
        store
    }

    /// Number of retained states, independent of backend representation.
    #[must_use]
    pub fn backend_len(&self) -> usize {
        self.backend.len()
    }

    /// Maximum number of distinct states accepted by this store.
    #[must_use]
    pub const fn max_states(&self) -> usize {
        self.max_states
    }

    /// Stable discovery position after checking that this store owns the ID.
    pub fn discovery_ordinal(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        self.validate_backend_id(id)
    }

    /// Current capacity of the primary membership index for any backend.
    #[must_use]
    pub fn index_capacity(&self) -> usize {
        self.backend.index_capacity()
    }

    /// Bytes held by the backend and C2 predecessor arrays.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        self.predecessors
            .capacity()
            .saturating_mul(std::mem::size_of::<PredecessorRecord>())
            .saturating_add(
                self.predecessor_details
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(usize, PredecessorDetails)>()),
            )
            .saturating_add(self.backend.retained_capacity_bytes())
    }

    /// Allocated bytes per retained state, including spare capacity.
    #[must_use]
    pub fn retained_capacity_bytes_per_state(&self) -> Option<usize> {
        (self.backend.len() != 0).then(|| self.retained_capacity_bytes() / self.backend.len())
    }

    /// Inline predecessor bytes for each allocated position.
    pub const fn predecessor_record_bytes(&self) -> usize {
        std::mem::size_of::<PredecessorRecord>()
    }

    /// Issue the owner-scoped ID at one published discovery position.
    pub fn id_at(&self, index: usize) -> Result<StoreProductStateId, StoreError> {
        if index >= self.backend.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(StoreProductStateId::new(self.owner, index))
    }

    /// Visit the immutable predecessor published with this owner-issued ID.
    pub fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_backend_id(id)?;
        let record = self
            .predecessors
            .get(index)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let details = self.details_for(index);
        Ok(visit(&PredecessorView {
            owner: self.owner,
            record,
            details,
        }))
    }

    /// Owner token used by graph handles backed by this exact store.
    pub(in crate::model_check) const fn owner(&self) -> u64 {
        self.owner
    }

    /// Adopt the already-published root prefix held by a transferred backend.
    /// This does not rebuild or copy the membership index.
    pub(in crate::model_check) fn adopt_root_prefix(
        &mut self,
        root_count: usize,
    ) -> Result<(), StoreError> {
        if self.backend.len() != root_count || root_count > self.max_states {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let root_count =
            u64::try_from(root_count).map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
        self.predecessors
            .try_reserve(
                usize::try_from(root_count)
                    .map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?,
            )
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        for ordinal in 0..root_count {
            self.predecessors
                .push(PredecessorRecord::Root(RootOrdinal(ordinal)));
        }
        self.next_root_ordinal = root_count;
        Ok(())
    }

    /// Return one compact retained-step predecessor from the same owner.
    pub(in crate::model_check) fn retained_predecessor(
        &self,
        id: StoreProductStateId,
    ) -> Result<Option<RetainedPredecessorStep>, StoreError> {
        let index = self.validate_backend_id(id)?;
        let record = self
            .predecessors
            .get(index)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let PredecessorRecord::RetainedStep {
            parent,
            occurrence,
            choice,
        } = record
        else {
            return Ok(None);
        };
        Ok(Some(RetainedPredecessorStep {
            parent: StoreProductStateId::new(self.owner, *parent),
            occurrence: *occurrence,
            choice: *choice,
        }))
    }

    /// Copy this graph store into another backend and issue fresh owner IDs.
    pub(in crate::model_check) fn clone_to_backend<C>(
        &self,
        backend: C,
    ) -> Result<ExactStateStore<Vec<u8>, C>, StoreError>
    where
        K: ExactKeyView,
        C: ExactKeyBackend<Vec<u8>>,
    {
        let mut clone = ExactStateStore::with_backend(self.max_states, backend);
        clone.next_root_ordinal = self.next_root_ordinal;
        clone.relation = self.relation;
        for index in 0..self.backend.len() {
            let mut bytes = Vec::new();
            self.with_key(StoreProductStateId::new(self.owner, index), |chunk| {
                bytes
                    .try_reserve(chunk.len())
                    .map_err(|_| ExactKeyAccessError::Allocation {
                        requested_bytes: chunk.len(),
                    })?;
                bytes.extend_from_slice(chunk);
                Ok(())
            })?;
            clone
                .backend
                .insert(bytes, index)
                .map_err(exact_key_error_to_store)?;
        }
        clone
            .predecessors
            .try_reserve(self.predecessors.len())
            .map_err(|_| {
                StoreError::allocation(
                    self.predecessors
                        .len()
                        .saturating_mul(std::mem::size_of::<PredecessorRecord>()),
                )
            })?;
        clone.predecessors.extend(self.predecessors.iter().cloned());
        clone
            .predecessor_details
            .try_reserve(self.predecessor_details.len())
            .map_err(|_| {
                StoreError::allocation(
                    self.predecessor_details
                        .len()
                        .saturating_mul(std::mem::size_of::<(usize, PredecessorDetails)>()),
                )
            })?;
        clone
            .predecessor_details
            .extend(self.predecessor_details.iter().cloned());
        if let Some(queue) = &self.queue {
            clone.start_queue(None);
            let mut ordinal = 0_usize;
            while let Some(index) = queue.peek(ordinal)? {
                clone.enqueue(StoreProductStateId::new(clone.owner, index))?;
                ordinal = ordinal
                    .checked_add(1)
                    .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
            }
        }
        Ok(clone)
    }

    /// Close backend-owned files or other transient resources.
    pub fn close(&mut self) -> Result<(), StoreError> {
        let backend = self.backend.close().map_err(exact_key_error_to_store);
        let queue = self.finish_queue();
        backend.and(queue)
    }

    /// Finalize the exploration queue while retaining the exact-key backend
    /// for graph inspection after a successful search.
    pub fn finish_queue(&mut self) -> Result<(), StoreError> {
        if let Some(queue) = &mut self.queue {
            queue.close()?;
        }
        self.queue = None;
        Ok(())
    }

    /// Finish the product frontier and make space for guard-only discovery
    /// in the same exact owner. The caller enforces the sweep's distinct-key
    /// bound before admission and supplies a separate key domain.
    #[implements("FR-196-AC-21", "FR-203-AC-14")]
    pub fn begin_guard_sweep(&mut self, additional: usize) -> Result<(), StoreError> {
        if self.queued_at(0)?.is_some() {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.finish_queue()?;
        self.max_states = self.backend.len().saturating_add(additional);
        Ok(())
    }

    /// Give the C2 store ownership of its FIFO publication queue.
    pub fn start_queue(&mut self, memory_ceiling_bytes: Option<u64>) {
        self.queue = Some(StoreQueue {
            frontier: Frontier::new(memory_ceiling_bytes),
            scratch: None,
        });
    }

    /// Enqueue one already-published C2 state, used for the ordered root prefix.
    pub fn enqueue(&mut self, id: StoreProductStateId) -> Result<(), StoreError> {
        let index = self.validate_backend_id(id)?;
        self.queue
            .as_mut()
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?
            .push(index)
    }

    /// Remove the next state in discovery FIFO order.
    pub fn dequeue(&mut self) -> Result<Option<StoreProductStateId>, StoreError> {
        self.queue
            .as_mut()
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?
            .pop()
            .map(|index| index.map(|index| StoreProductStateId::new(self.owner, index)))
    }

    /// Read a queued state by ordinal without changing FIFO order.
    pub fn queued_at(&self, ordinal: usize) -> Result<Option<StoreProductStateId>, StoreError> {
        self.queue
            .as_ref()
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?
            .peek(ordinal)
            .map(|index| index.map(|index| StoreProductStateId::new(self.owner, index)))
    }

    /// Read an ordered prefix of queued state IDs without consuming it.
    pub fn queued_front(&self, max_items: usize) -> Result<Vec<StoreProductStateId>, StoreError> {
        let mut ids = Vec::new();
        for ordinal in 0..max_items {
            let Some(id) = self.queued_at(ordinal)? else {
                break;
            };
            ids.try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<StoreProductStateId>()))?;
            ids.push(id);
        }
        Ok(ids)
    }

    /// Visit a retained key's logical bytes through its backend loan.
    pub fn with_key<V>(&self, id: StoreProductStateId, mut visitor: V) -> Result<(), StoreError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        B: ExactKeyBackend<K>,
    {
        let index = self.validate_backend_id(id)?;
        self.backend
            .visit_key(index, &mut visitor)
            .map_err(exact_key_error_to_store)
    }

    /// Return a persistent view into the existing spill segment when this
    /// backend already stores the key on disk. No key bytes are copied.
    pub fn retained_file_range(
        &self,
        id: StoreProductStateId,
    ) -> Result<Option<(Arc<File>, u64, usize)>, StoreError>
    where
        B: ExactKeyBackend<K>,
    {
        let index = self.validate_backend_id(id)?;
        self.backend
            .retained_file_range(index)
            .map_err(exact_key_error_to_store)
    }

    /// Look up a complete borrowed byte key without materializing a retained copy.
    pub fn lookup_bytes<Q: ExactKeyView + ?Sized>(
        &self,
        key: &Q,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        self.backend
            .lookup(key)
            .map(|index| index.map(|index| StoreProductStateId::new(self.owner, index)))
            .map_err(exact_key_error_to_store)
    }

    /// Probe typed entries in the shared memory or spill index and lend
    /// candidate IDs to the caller's complete borrowed identity comparison.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn lookup_by<E>(
        &self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
    ) -> Result<Option<StoreProductStateId>, ExactStoreError<E>> {
        self.backend
            .lookup_by(fingerprint, |index| {
                let id = self.id_at(index).map_err(ExactStoreError::Store)?;
                equals_retained(id).map_err(ExactStoreError::Projection)
            })
            .map(|index| index.map(|index| StoreProductStateId::new(self.owner, index)))
            .map_err(|error| match error {
                ExactKeyProbeError::Access(error) => {
                    ExactStoreError::Store(exact_key_error_to_store(error))
                }
                ExactKeyProbeError::Comparison(error) => error,
            })
    }

    /// Discover a typed successor from a successful C3 visit. The parent
    /// comparator authenticates the exact retained position before successor
    /// admission, and the backend retains the original occurrence and choice.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn discover_checked_step_by<T, E>(
        &mut self,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        parent_matches: impl FnOnce(
            StoreProductStateId,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, E>,
        fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        retain: impl FnOnce() -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        let parent_index = self.checked_parent_index(parent, parent_row, step)?;
        if !parent_matches(parent, parent_row).map_err(ExactStoreError::Projection)? {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: parent_index,
                action: None,
            },
            details: Some(PredecessorDetails {
                occurrence: step.occurrence(),
                choice: step.choice(),
                origin_delta: None,
                permutation: None,
            }),
        };
        self.discover_fingerprint(fingerprint, equals_retained, predecessor, retain)
    }

    /// Discover a typed synthetic successor while keeping its C2 predecessor
    /// and publishing no model occurrence.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn discover_synthetic_step_by<T, E>(
        &mut self,
        parent: StoreProductStateId,
        fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        retain: impl FnOnce() -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: self.validate_backend_id(parent)?,
                action: None,
            },
            details: None,
        };
        self.discover_fingerprint(fingerprint, equals_retained, predecessor, retain)
    }

    fn discover_fingerprint<T, E>(
        &mut self,
        fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        predecessor: Predecessor,
        retain: impl FnOnce() -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        if let Some(id) = self.lookup_by(fingerprint, equals_retained)? {
            return Ok(CheckedStepDiscovery::Existing(id));
        }
        let index = self.backend.len();
        if index >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let queue_push = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let (key, payload) = retain()?;
        self.backend
            .insert_by_fingerprint(key, fingerprint, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((index, details));
        }
        if let (Some(queue), Some(prepared)) = (&mut self.queue, queue_push) {
            queue.commit(prepared);
        }
        Ok(CheckedStepDiscovery::New(
            StoreProductStateId::new(self.owner, index),
            payload,
        ))
    }

    /// Discover a projected successor from a producer-issued checked step.
    ///
    /// The borrowed candidate can be a streamed composite identity. The two
    /// fallible projection checks establish that its parent and child model
    /// components name the rows in the checked step; the backend then compares
    /// the complete candidate identity before the retention closure runs.
    /// Queue capacity is staged before publishing the key and first
    /// predecessor, so a failed preparation leaves the visible prefix intact.
    pub fn discover_checked_step<ParentKey, CandidateKey, E, T>(
        &mut self,
        parent: StoreProductStateId,
        parent_key: &ParentKey,
        candidate: &CandidateKey,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        parent_names_row: impl FnOnce(
            &ParentKey,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, E>,
        candidate_names_row: impl FnOnce(
            &CandidateKey,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, E>,
        retain: impl FnOnce(&Self, StoreProductStateId) -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, ExactStoreError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
        ParentKey: ExactKeyView + ?Sized,
        CandidateKey: ExactKeyView + ?Sized,
    {
        let parent_index = self.checked_parent_index(parent, parent_row, step)?;
        let parent_index_from_key = self
            .backend
            .lookup(parent_key)
            .map_err(exact_key_error_to_store)?
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if parent_index_from_key != parent_index
            || !parent_names_row(parent_key, parent_row).map_err(ExactStoreError::Projection)?
            || !candidate_names_row(candidate, step.post_state())
                .map_err(ExactStoreError::Projection)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        self.publish_checked_step(parent, step, candidate, retain)
            .map_err(ExactStoreError::Store)
    }

    /// Publish a key assembled by the C1 publisher from the authenticated
    /// post row's arena identity and its complete logical remainder.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn discover_checked_row<Q: ExactKeyView + ?Sized, T>(
        &mut self,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        candidate: &Q,
        retain: impl FnOnce(&Self, StoreProductStateId) -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, StoreError>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        self.checked_parent_index(parent, parent_row, step)?;
        self.publish_checked_step(parent, step, candidate, retain)
    }

    fn checked_parent_index(
        &self,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
    ) -> Result<usize, StoreError> {
        let parent_index = self.validate_backend_id(parent)?;
        let relation = self
            .relation
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if !step.is_successor_of(
            relation,
            parent_row,
            fsl_eval::simulation::NativeParentOrdinal(parent_index as u128),
        ) {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(parent_index)
    }

    fn publish_checked_step<Q: ExactKeyView + ?Sized, T>(
        &mut self,
        parent: StoreProductStateId,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        candidate: &Q,
        retain: impl FnOnce(&Self, StoreProductStateId) -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, StoreError>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        if let Some(index) = self
            .backend
            .lookup(candidate)
            .map_err(exact_key_error_to_store)?
        {
            return Ok(CheckedStepDiscovery::Existing(StoreProductStateId::new(
                self.owner, index,
            )));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let candidate_fingerprint =
            exact_key_view_fingerprint(candidate).map_err(exact_key_error_to_store)?;
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: parent.index(),
                action: None,
            },
            details: Some(PredecessorDetails {
                occurrence: step.occurrence(),
                choice: step.choice(),
                origin_delta: None,
                permutation: None,
            }),
        };
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let index = self.backend.len();
        let queue_push = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let (retained, prepared) = retain(self, parent)?;
        if ExactKeyFingerprint::exact_key_fingerprint(&retained) != candidate_fingerprint
            || !exact_key_views_equal(&retained, candidate).map_err(exact_key_error_to_store)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.backend
            .insert(retained, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((index, details));
        }
        let id = StoreProductStateId::new(self.owner, index);
        if let (Some(queue), Some(prepared_queue)) = (&mut self.queue, queue_push) {
            queue.commit(prepared_queue);
        }
        Ok(CheckedStepDiscovery::New(id, prepared))
    }

    /// Discover an ordered successor over any exact borrowed key projection.
    ///
    /// This is the general C2 path for producers whose successful expansion
    /// yields owned transition records rather than [`StepRef`]. The parent ID
    /// is checked against this store, exact projected lookup runs before key
    /// construction, and a miss publishes its first predecessor and optional
    /// FIFO entry with the key as one logical operation.
    pub fn discover_successor_by<Q, T>(
        &mut self,
        parent: StoreProductStateId,
        action: Option<usize>,
        query: &Q,
        retain: impl FnOnce() -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, StoreError>
    where
        K: ExactKeyView + ExactKeyFingerprint,
        Q: ExactKeyView + ExactKeyFingerprint + ?Sized,
    {
        let parent_index = self.validate_backend_id(parent)?;
        let query_fingerprint =
            exact_key_view_fingerprint(query).map_err(exact_key_error_to_store)?;
        if ExactKeyFingerprint::exact_key_fingerprint(query) != query_fingerprint {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        if let Some(index) = self
            .backend
            .lookup(query)
            .map_err(exact_key_error_to_store)?
        {
            return Ok(CheckedStepDiscovery::Existing(StoreProductStateId::new(
                self.owner, index,
            )));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let (key, prepared) = retain()?;
        if ExactKeyFingerprint::exact_key_fingerprint(&key) != query_fingerprint {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        if !exact_key_views_equal(&key, query).map_err(exact_key_error_to_store)? {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: parent_index,
                action,
            },
            details: None,
        };
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        let index = self.backend.len();
        let queue_push = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        self.backend
            .insert(key, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        let id = StoreProductStateId::new(self.owner, index);
        if let (Some(queue), Some(prepared_queue)) = (&mut self.queue, queue_push) {
            queue.commit(prepared_queue);
        }
        Ok(CheckedStepDiscovery::New(id, prepared))
    }

    /// Discover an initial exact byte key in stream order.
    pub fn discover_root_bytes<Q: ExactKeyView + ?Sized>(
        &mut self,
        key: &Q,
        retain: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        let next_root = self
            .next_root_ordinal
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        if let Some(index) = self.backend.lookup(key).map_err(exact_key_error_to_store)? {
            self.next_root_ordinal = next_root;
            return Ok(Insertion::Existing(StoreProductStateId::new(
                self.owner, index,
            )));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let key_fingerprint = exact_key_view_fingerprint(key).map_err(exact_key_error_to_store)?;
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        let id = StoreProductStateId::new(self.owner, self.backend.len());
        let queue_push = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(id.index()))
            .transpose()?;
        let retained = retain()?;
        if ExactKeyFingerprint::exact_key_fingerprint(&retained) != key_fingerprint
            || !exact_key_views_equal(&retained, key).map_err(exact_key_error_to_store)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.backend
            .insert(retained, id.index())
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .push(PredecessorRecord::Root(RootOrdinal(self.next_root_ordinal)));
        self.next_root_ordinal = next_root;
        if let (Some(queue), Some(prepared_queue)) = (&mut self.queue, queue_push) {
            queue.commit(prepared_queue);
        }
        Ok(Insertion::New(id))
    }

    /// Publish one exact byte key and its first predecessor on a miss.
    /// Lookup precedes retained-key construction; backend errors leave the
    /// store's logical prefix unchanged.
    pub fn discover_bytes<Q: ExactKeyView + ?Sized>(
        &mut self,
        key: &Q,
        retain: impl FnOnce(&Self) -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        if let Some(index) = self.backend.lookup(key).map_err(exact_key_error_to_store)? {
            return Ok(Insertion::Existing(StoreProductStateId::new(
                self.owner, index,
            )));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .backend
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let (retained, predecessor) = retain(self)?;
        if predecessor.owner() != self.owner
            || matches!(predecessor.record(), PredecessorRecord::Root(_))
        {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        match predecessor.record() {
            PredecessorRecord::Step { parent, .. }
            | PredecessorRecord::GeneralStep { parent, .. }
            | PredecessorRecord::RetainedStep { parent, .. }
                if *parent >= self.backend.len() =>
            {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            _ => {}
        }
        if ExactKeyFingerprint::exact_key_fingerprint(&retained)
            != exact_key_view_fingerprint(key).map_err(exact_key_error_to_store)?
            || !exact_key_views_equal(&retained, key).map_err(exact_key_error_to_store)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let id = StoreProductStateId::new(self.owner, next_len - 1);
        self.backend
            .insert(retained, id.index())
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        if self.backend.len() != next_len {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        Ok(Insertion::New(id))
    }

    /// Discover a generic retained successor issued by the ordered producer.
    /// The opaque step binds the same parent, transition, child bytes,
    /// occurrence and optional choice that the caller later publishes as an
    /// edge. A hit keeps the existing first predecessor.
    pub(in crate::model_check) fn discover_retained<T, S, Q: ExactKeyView + ?Sized, P, E>(
        &mut self,
        step: &RetainedSuccessor<'_, T, S>,
        candidate: &Q,
        prepare: impl FnOnce(&Self, &S) -> Result<(K, P), E>,
    ) -> Result<RetainedDiscovery<P>, RetainedDiscoveryError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        if step.parent().owner() != self.owner || step.parent().index() >= self.backend.len() {
            return Err(RetainedDiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        if let Some(index) = self
            .backend
            .lookup(candidate)
            .map_err(exact_key_error_to_store)
            .map_err(RetainedDiscoveryError::Store)?
        {
            return Ok(RetainedDiscovery::Existing(StoreProductStateId::new(
                self.owner, index,
            )));
        }
        if self.backend.len() >= self.max_states {
            return Err(RetainedDiscoveryError::Store(StoreError::new(
                StoreErrorCode::Bound,
            )));
        }
        let next_len = self.backend.len().checked_add(1).ok_or_else(|| {
            RetainedDiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow))
        })?;
        let (retained, prepared) =
            prepare(self, step.child()).map_err(RetainedDiscoveryError::Preparation)?;
        if ExactKeyFingerprint::exact_key_fingerprint(&retained)
            != exact_key_view_fingerprint(candidate)
                .map_err(exact_key_error_to_store)
                .map_err(RetainedDiscoveryError::Store)?
            || !exact_key_views_equal(&retained, candidate)
                .map_err(exact_key_error_to_store)
                .map_err(RetainedDiscoveryError::Store)?
        {
            return Err(RetainedDiscoveryError::Store(StoreError::new(
                StoreErrorCode::KeyMismatch,
            )));
        }
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)
            .map_err(RetainedDiscoveryError::Store)?;
        self.predecessors.try_reserve(1).map_err(|_| {
            RetainedDiscoveryError::Store(StoreError::allocation(std::mem::size_of::<
                PredecessorRecord,
            >()))
        })?;
        let id = StoreProductStateId::new(self.owner, next_len - 1);
        let queue_push = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(id.index()))
            .transpose()
            .map_err(RetainedDiscoveryError::Store)?;
        self.backend
            .insert(retained, id.index())
            .map_err(exact_key_error_to_store)
            .map_err(RetainedDiscoveryError::Store)?;
        self.predecessors.push(PredecessorRecord::RetainedStep {
            parent: step.parent().index(),
            occurrence: step.occurrence(),
            choice: step.choice(),
        });
        if let (Some(queue), Some(prepared)) = (&mut self.queue, queue_push) {
            queue.commit(prepared);
        }
        Ok(RetainedDiscovery::New(id, prepared))
    }

    fn validate_backend_id(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        if id.owner() != self.owner || id.index() >= self.backend.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(id.index())
    }

    fn details_for(&self, index: usize) -> Option<&PredecessorDetails> {
        self.predecessor_details
            .binary_search_by_key(&index, |(held, _)| *held)
            .ok()
            .and_then(|position| self.predecessor_details.get(position))
            .map(|(_, details)| details)
    }
}

impl<K, B> ExactStateStore<K, B>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
{
    /// Probe a typed fingerprint and let the caller compare the complete
    /// retained identity. Fingerprints only select candidates.
    pub fn lookup_by_fingerprint(
        &self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> bool,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        self.backend
            .lookup_by_fingerprint(fingerprint, &mut |index| {
                equals_retained(StoreProductStateId::new(self.owner, index))
            })
            .map(|index| index.map(|index| StoreProductStateId::new(self.owner, index)))
            .map_err(exact_key_error_to_store)
    }

    /// Discover one source root. Its ordinal advances for each source root,
    /// including exact hits. `retain` runs only after an exact miss and must
    /// return a rollback-safe staged payload.
    pub fn discover_root_by_fingerprint<T>(
        &mut self,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> bool,
        retain: impl FnOnce(StoreProductStateId, RootOrdinal) -> Result<T, StoreError>,
    ) -> Result<TypedRootDiscovery<T>, StoreError> {
        let ordinal = self.begin_root_batch()?;
        self.discover_root_branch_by_fingerprint(ordinal, fingerprint, equals_retained, retain)
    }

    /// Begin one source-root batch. Every product branch admitted from the
    /// source root must use the returned ordinal, including branches that
    /// deduplicate to an existing product identity.
    pub fn begin_root_batch(&mut self) -> Result<RootOrdinal, StoreError> {
        let ordinal = RootOrdinal(self.next_root_ordinal);
        self.next_root_ordinal = self
            .next_root_ordinal
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        Ok(ordinal)
    }

    /// Admit one typed product branch for a previously reserved source-root
    /// ordinal. Repeated calls with the same ordinal represent distinct
    /// product branches from one producer root, not additional source roots.
    pub fn discover_root_branch_by_fingerprint<T>(
        &mut self,
        ordinal: RootOrdinal,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> bool,
        retain: impl FnOnce(StoreProductStateId, RootOrdinal) -> Result<T, StoreError>,
    ) -> Result<TypedRootDiscovery<T>, StoreError> {
        if let Some(id) = self.lookup_by_fingerprint(fingerprint, &mut equals_retained)? {
            return Ok(TypedRootDiscovery::Existing(id));
        }
        let index = self.backend.typed_len();
        if index >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let id = StoreProductStateId::new(self.owner, index);
        self.backend
            .reserve_typed_insert(fingerprint)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        let queued = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let staged = retain(id, ordinal)?;
        TypedExactKeyBackend::insert_by_fingerprint(&mut self.backend, fingerprint, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(PredecessorRecord::Root(ordinal));
        if let (Some(queue), Some(prepared)) = (&mut self.queue, queued) {
            queue.commit(prepared);
        }
        Ok(TypedRootDiscovery::New(id, ordinal, staged))
    }

    /// Discover one root branch and commit its pre-reserved product sidecar
    /// under the same C2-issued ID. The source-root ordinal is supplied by a
    /// single preceding `begin_root_batch` call and can be shared by every
    /// branch emitted from that source root.
    pub fn discover_root_branch_prepared_by_fingerprint<P, E>(
        &mut self,
        ordinal: RootOrdinal,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        on_existing: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        retain: impl FnOnce(StoreProductStateId, RootOrdinal) -> Result<P, ExactStoreError<E>>,
        mut before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
    ) -> Result<TypedRootDiscovery<P::Output>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
        P: PreparedProductCommit,
    {
        if let Some(id) = self.lookup_by(fingerprint, &mut equals_retained)? {
            let prepared = on_existing(id)?;
            before_commit()?;
            prepared.commit(id);
            return Ok(TypedRootDiscovery::Existing(id));
        }
        let index = self.backend.typed_len();
        if index >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        let id = StoreProductStateId::new(self.owner, index);
        self.backend
            .reserve_typed_insert(fingerprint)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        let queued = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let prepared = retain(id, ordinal)?;
        before_commit()?;
        TypedExactKeyBackend::insert_by_fingerprint(&mut self.backend, fingerprint, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(PredecessorRecord::Root(ordinal));
        if let (Some(queue), Some(prepared_queue)) = (&mut self.queue, queued) {
            queue.commit(prepared_queue);
        }
        let output = prepared.commit(id);
        Ok(TypedRootDiscovery::New(id, ordinal, output))
    }

    /// Discover one checked successor. C2 authenticates the pinned parent and
    /// StepRef before lookup, and retains its canonical occurrence/choice in
    /// the first predecessor. The staged payload is committed by the caller
    /// only after this method returns `New`.
    pub fn discover_step_by_fingerprint<T>(
        &mut self,
        fingerprint: u64,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        mut equals_retained: impl FnMut(StoreProductStateId) -> bool,
        retain: impl FnOnce(StoreProductStateId) -> Result<T, StoreError>,
    ) -> Result<TypedDiscovery<T>, StoreError> {
        let parent_index = self.checked_parent_index(parent, parent_row, step)?;
        if let Some(id) = self.lookup_by_fingerprint(fingerprint, &mut equals_retained)? {
            return Ok(TypedDiscovery::Existing(id));
        }
        let index = self.backend.typed_len();
        if index >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let id = StoreProductStateId::new(self.owner, index);
        self.backend
            .reserve_typed_insert(fingerprint)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        self.predecessor_details.try_reserve(1).map_err(|_| {
            StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
        })?;
        let queued = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let staged = retain(id)?;
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: parent_index,
                action: None,
            },
            details: Some(PredecessorDetails {
                occurrence: step.occurrence(),
                choice: step.choice(),
                origin_delta: None,
                permutation: None,
            }),
        };
        TypedExactKeyBackend::insert_by_fingerprint(&mut self.backend, fingerprint, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((index, details));
        }
        if let (Some(queue), Some(prepared)) = (&mut self.queue, queued) {
            queue.commit(prepared);
        }
        Ok(TypedDiscovery::New(id, staged))
    }

    /// Discover one checked typed successor and commit its product-owned
    /// sidecar only after C2 has reserved publication capacity. Existing
    /// identities still run `on_existing`, allowing callers to stage every
    /// requested ordered edge occurrence without retaining another state.
    pub fn discover_step_prepared_by_fingerprint<P, E>(
        &mut self,
        fingerprint: u64,
        parent: StoreProductStateId,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        on_existing: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        retain: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
    ) -> Result<TypedDiscovery<P::Output>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
        P: PreparedProductCommit,
    {
        let parent_index = self.checked_parent_index(parent, parent_row, step)?;
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent: parent_index,
                action: None,
            },
            details: Some(PredecessorDetails {
                occurrence: step.occurrence(),
                choice: step.choice(),
                origin_delta: None,
                permutation: None,
            }),
        };
        self.discover_prepared_successor(
            predecessor, fingerprint, equals_retained, on_existing, retain, before_commit,
        )
    }

    /// Publish a materialized successor issued by the retained traversal.
    /// Complete equality and staged product data stay with the caller.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11")]
    pub fn discover_materialized_step_prepared_by_fingerprint<T, S, P, E>(
        &mut self,
        step: &RetainedSuccessor<'_, T, S>,
        fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        on_existing: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        retain: impl FnOnce(StoreProductStateId, &S) -> Result<P, ExactStoreError<E>>,
        before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
    ) -> Result<TypedDiscovery<P::Output>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
        P: PreparedProductCommit,
    {
        let parent = self.validate_backend_id(step.parent())?;
        if self.queued_at(0)? != Some(step.parent()) {
            return Err(StoreError::new(StoreErrorCode::UnknownId).into());
        }
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::RetainedStep {
                parent,
                occurrence: step.occurrence(),
                choice: step.choice(),
            },
            details: None,
        };
        self.discover_prepared_successor(
            predecessor, fingerprint, equals_retained, on_existing,
            |id| retain(id, step.child()), before_commit,
        )
    }

    /// Discover a typed synthetic successor whose C1 row is already retained
    /// by its parent. The product callback commits under the same C2-issued
    /// ID as predecessor history and FIFO publication.
    pub fn discover_synthetic_step_prepared_by_fingerprint<P, E>(
        &mut self,
        parent: StoreProductStateId,
        fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        on_existing: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        retain: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
    ) -> Result<TypedDiscovery<P::Output>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
        P: PreparedProductCommit,
    {
        let parent_index = self.validate_backend_id(parent)?;
        let predecessor = Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step { parent: parent_index, action: None },
            details: None,
        };
        self.discover_prepared_successor(
            predecessor, fingerprint, equals_retained, on_existing, retain, before_commit,
        )
    }

    fn discover_prepared_successor<P, E>(
        &mut self,
        predecessor: Predecessor,
        fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        on_existing: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        retain: impl FnOnce(StoreProductStateId) -> Result<P, ExactStoreError<E>>,
        mut before_commit: impl FnMut() -> Result<(), ExactStoreError<E>>,
    ) -> Result<TypedDiscovery<P::Output>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
        P: PreparedProductCommit,
    {
        if let Some(id) = self.lookup_by(fingerprint, &mut equals_retained)? {
            let prepared = on_existing(id)?;
            before_commit()?;
            prepared.commit(id);
            return Ok(TypedDiscovery::Existing(id));
        }
        let index = self.backend.typed_len();
        if index >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        let id = StoreProductStateId::new(self.owner, index);
        self.backend
            .reserve_typed_insert(fingerprint)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let queued = self
            .queue
            .as_mut()
            .map(|queue| queue.prepare(index))
            .transpose()?;
        let prepared = retain(id)?;
        before_commit()?;
        TypedExactKeyBackend::insert_by_fingerprint(&mut self.backend, fingerprint, index)
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((index, details));
        }
        if let (Some(queue), Some(prepared_queue)) = (&mut self.queue, queued) {
            queue.commit(prepared_queue);
        }
        let output = prepared.commit(id);
        Ok(TypedDiscovery::New(id, output))
    }
}

fn exact_key_error_to_store(error: ExactKeyAccessError) -> StoreError {
    match error {
        ExactKeyAccessError::Allocation { requested_bytes } => {
            StoreError::allocation(requested_bytes)
        }
        ExactKeyAccessError::Read => StoreError::new(StoreErrorCode::Read),
        ExactKeyAccessError::Write => StoreError::new(StoreErrorCode::Write),
        ExactKeyAccessError::UnknownHandle => StoreError::new(StoreErrorCode::UnknownId),
        ExactKeyAccessError::KeyMismatch => StoreError::new(StoreErrorCode::KeyMismatch),
        ExactKeyAccessError::Storage(failure) => StoreError::storage(failure),
    }
}

fn spill_store_error(error: SpillStorageError) -> StoreError {
    StoreError::storage(ExactKeyStorageFailure {
        store: error.store,
        operation: error.operation,
        category: error.category,
        segment: error.segment,
        requested_bytes: error.requested_bytes,
    })
}

impl<K> ExactStateStore<K, MemoryBackend<K>> {
    /// Create an empty store with a maximum number of distinct states.
    #[must_use]
    pub fn new(max_states: usize) -> Self {
        Self {
            backend: MemoryBackend::new(),
            key: std::marker::PhantomData,
            predecessors: Vec::new(),
            predecessor_details: Vec::new(),
            max_states,
            owner: next_store_owner(),
            next_root_ordinal: 0,
            relation: None,
            queue: None,
        }
    }

    /// Bind this new store to one prepared relation. An equal model prepared
    /// separately cannot publish step predecessors into this history.
    pub fn for_relation(
        max_states: usize,
        relation: fsl_eval::simulation::runtime_contract::BorrowedRelationKey,
    ) -> Self {
        let mut store = Self::new(max_states);
        store.relation = Some(relation);
        store
    }

    /// Create a store whose exact membership index uses an admitted finite
    /// slot domain. Slot selection derives from the canonical key fingerprint.
    pub fn with_dense_domain(max_states: usize, domain_size: usize) -> Result<Self, StoreError> {
        let mut store = Self::new(max_states);
        store.backend = MemoryBackend::dense(domain_size).map_err(|error| match error {
            ExactKeyAccessError::Allocation { requested_bytes } => {
                StoreError::allocation(requested_bytes)
            }
            ExactKeyAccessError::Read
            | ExactKeyAccessError::Write
            | ExactKeyAccessError::UnknownHandle
            | ExactKeyAccessError::KeyMismatch => StoreError::new(StoreErrorCode::KeyMismatch),
            ExactKeyAccessError::Storage(failure) => StoreError::storage(failure),
        })?;
        Ok(store)
    }

    /// Bind a deliberately bounded exact membership domain to one producer
    /// relation. Useful when the selected backend must exercise collisions.
    pub fn for_relation_with_dense_domain(
        max_states: usize,
        domain_size: usize,
        relation: fsl_eval::simulation::runtime_contract::BorrowedRelationKey,
    ) -> Result<Self, StoreError> {
        let mut store = Self::with_dense_domain(max_states, domain_size)?;
        store.relation = Some(relation);
        Ok(store)
    }

    /// Number of states in discovery order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.backend.len()
    }

    /// Whether the store contains no states.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.backend.len() == 0
    }

    /// Estimate the core arrays needed to retain `max_states` exact entries.
    /// Key payload allocations are excluded; callers with owned heap-backed
    /// keys add their bounded payload size to this preflight.
    #[must_use]
    pub fn planned_retained_capacity_bytes(max_states: usize) -> Option<usize> {
        let entries = if max_states == 0 {
            0
        } else {
            max_states.max(4).checked_next_power_of_two()?
        };
        let index = StateKeyIndex::<std::collections::hash_map::RandomState>::default();
        let index_capacity = index.planned_capacity_for(max_states).ok()?;
        let index_bytes =
            StateKeyIndex::<std::collections::hash_map::RandomState>::resident_bytes_for_capacity(
                index_capacity,
            )
            .ok()?;
        let keys_bytes = entries.checked_mul(std::mem::size_of::<K>())?;
        let predecessors_bytes = entries.checked_mul(std::mem::size_of::<PredecessorRecord>())?;
        let details_bytes =
            entries.checked_mul(std::mem::size_of::<(usize, PredecessorDetails)>())?;
        keys_bytes
            .checked_add(predecessors_bytes)?
            .checked_add(details_bytes)?
            .checked_add(index_bytes)
    }

    /// Add a caller-owned, per-entry payload to the planned store capacity.
    /// Payload reservation follows the store's entry-capacity buckets, so a
    /// consumer's lease changes only when the retained arrays grow.
    #[must_use]
    pub fn planned_retained_capacity_bytes_with_payload(
        max_states: usize,
        payload_bytes_per_entry: usize,
    ) -> Option<usize> {
        let capacity = if max_states == 0 {
            0
        } else {
            max_states.max(4).checked_next_power_of_two()?
        };
        Self::planned_retained_capacity_bytes(max_states)?
            .checked_add(capacity.checked_mul(payload_bytes_per_entry)?)
    }

    /// Discover a successful checked model step. The borrowed parent must be
    /// the producer's actual parent loan and its key must match this store.
    /// The complete successor row is compared before retention runs.
    pub fn discover_step(
        &mut self,
        parent: StoreProductStateId,
        parent_key: &[u8],
        candidate_key: &[u8],
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        build_key: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<[u8]> + Eq + ExactKeyFingerprint,
    {
        let index = self.validate_id(parent)?;
        let relation = self
            .relation
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        if self
            .backend
            .key_at(index)
            .is_none_or(|key| key.borrow() != parent_key)
            || !step.is_successor_of(
                relation,
                parent_row,
                fsl_eval::simulation::NativeParentOrdinal(index as u128),
            )
        {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        self.discover(candidate_key, |store| {
            let key = build_key()?;
            let predecessor =
                store.step_predecessor(parent, step.occurrence(), step.choice(), None, None)?;
            Ok((key, predecessor))
        })
    }

    fn id(&self, index: usize) -> StoreProductStateId {
        StoreProductStateId::new(self.owner, index)
    }

    fn validate_id(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        if id.owner() != self.owner || id.index() >= self.backend.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(id.index())
    }

    /// Discover a borrowed candidate, materializing its retained key only
    /// when exact membership says it is new.
    pub fn discover<Q>(
        &mut self,
        candidate: &Q,
        retain: impl FnOnce(&Self) -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<Q> + Eq + ExactKeyFingerprint,
        Q: Eq + ExactKeyFingerprint + ?Sized,
    {
        self.discover_with(
            candidate,
            |stored, query| Ok(stored.borrow() == query),
            retain,
        )
        .map_err(into_exact_store_error)
    }

    /// Find a state by hashing a borrowed projection and comparing it with
    /// retained keys through the caller-owned complete-identity predicate.
    /// The projection stays borrowed; it is never materialized for lookup.
    #[implements("FR-1097-AC-8")]
    pub fn lookup_projected<Q: ExactKeyFingerprint + ?Sized, E>(
        &self,
        query: &Q,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Option<StoreProductStateId>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        Ok(self
            .backend
            .lookup_by(query, |stored, query| matches(stored, query))
            .map_err(ExactStoreError::Projection)?
            .map(|index| self.id(index)))
    }

    /// Discover from a borrowed projection. The exact comparator runs before
    /// `retain`; retained storage and the index entry are published only on a
    /// miss, using the same query hash that selected the probe sequence.
    #[implements("FR-1097-AC-8")]
    pub fn discover_by<Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        matches: impl FnMut(&K, &Q) -> Result<bool, E>,
        retain: impl FnOnce() -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        self.discover_with(query, matches, |_| retain())
    }

    fn discover_with<Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
        retain: impl FnOnce(&Self) -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        if let Some(index) = self
            .backend
            .lookup_by(query, |stored, query| matches(stored, query))
            .map_err(ExactStoreError::Projection)?
        {
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        self.backend
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let (key, predecessor) = retain(self)?;
        self.validate_predecessor(&predecessor)?;
        if matches!(predecessor.record(), PredecessorRecord::Root(_)) {
            return Err(StoreError::new(StoreErrorCode::UnknownId).into());
        }
        if key.exact_key_fingerprint() != query.exact_key_fingerprint() {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        if !matches(&key, query).map_err(ExactStoreError::Projection)? {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        self.insert_new_by(query, key, predecessor, matches)
    }

    /// Discover a root in this store's canonical initial stream.
    pub fn discover_root<Q>(
        &mut self,
        candidate: &Q,
        build_key: impl FnOnce() -> Result<K, StoreError>,
    ) -> Result<Insertion, StoreError>
    where
        K: Borrow<Q> + Eq + ExactKeyFingerprint + ExactKeyView,
        Q: Eq + ExactKeyFingerprint + ?Sized,
    {
        let next_ordinal = self
            .next_root_ordinal
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        if let Some(index) = self
            .backend
            .lookup_by(candidate, |stored, query| {
                Ok::<_, Infallible>(stored.borrow() == query)
            })
            .map_err(|never: Infallible| match never {})?
        {
            self.next_root_ordinal = next_ordinal;
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let key = build_key()?;
        if key.borrow() != candidate
            || ExactKeyFingerprint::exact_key_fingerprint(&key) != candidate.exact_key_fingerprint()
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let predecessor = self.root_predecessor();
        let insertion = self.insert_new(key, predecessor)?;
        self.next_root_ordinal = next_ordinal;
        Ok(insertion)
    }

    fn validate_predecessor(&self, predecessor: &Predecessor) -> Result<(), StoreError> {
        if predecessor.owner() != self.owner {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        if let PredecessorRecord::Root(ordinal) = predecessor.record() {
            if ordinal.0 != self.next_root_ordinal {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            self.next_root_ordinal
                .checked_add(1)
                .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        }
        if let PredecessorRecord::Step { parent, .. }
        | PredecessorRecord::GeneralStep { parent, .. }
        | PredecessorRecord::RetainedStep { parent, .. } = predecessor.record()
        {
            if *parent >= self.backend.len() {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
        }
        Ok(())
    }

    fn advance_root(&mut self, record: &PredecessorRecord) {
        if matches!(record, PredecessorRecord::Root(_)) {
            self.next_root_ordinal = self
                .next_root_ordinal
                .checked_add(1)
                .expect("root ordinal is checked during predecessor validation");
        }
    }

    /// Construct a root predecessor owned by this store.
    fn root_predecessor(&self) -> Predecessor {
        Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Root(RootOrdinal(self.next_root_ordinal)),
            details: None,
        }
    }

    /// Construct a compact predecessor for a published parent in this store.
    ///
    /// Kept crate-private until QSL-5108 supplies checked action-occurrence,
    /// origin-custody, and permutation capabilities from the producer.
    pub(super) fn step_predecessor(
        &self,
        parent: StoreProductStateId,
        occurrence: fsl_eval::simulation::runtime_contract::ActionOccurrence,
        choice: fsl_eval::simulation::model::native_ir::NativeRank,
        origin_delta: Option<
            std::sync::Arc<fsl_eval::simulation::model::NativeCandidateOriginDelta>,
        >,
        permutation: Option<fsl_eval::simulation::Permutation>,
    ) -> Result<Predecessor, StoreError> {
        let parent = self.validate_id(parent)?;
        if matches!(
            choice,
            fsl_eval::simulation::model::native_ir::NativeRank::Absent
        ) && origin_delta.is_none()
            && permutation.is_none()
        {
            if let Some(occurrence) = occurrence.retain_general() {
                return Ok(Predecessor {
                    owner: self.owner,
                    record: PredecessorRecord::GeneralStep { parent, occurrence },
                    details: None,
                });
            }
        }
        Ok(Predecessor {
            owner: self.owner,
            record: PredecessorRecord::Step {
                parent,
                action: None,
            },
            details: Some(PredecessorDetails {
                occurrence,
                choice,
                origin_delta,
                permutation,
            }),
        })
    }

    fn insert_new(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError>
    where
        K: Eq + ExactKeyFingerprint + ExactKeyView,
    {
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .backend
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = self.id(self.backend.len());
        self.backend
            .reserve_insert(1)
            .map_err(|error| match error {
                ExactKeyAccessError::Allocation { requested_bytes } => {
                    StoreError::allocation(requested_bytes)
                }
                ExactKeyAccessError::Storage(failure) => StoreError::storage(failure),
                _ => StoreError::new(StoreErrorCode::KeyMismatch),
            })?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        self.backend
            .insert(key, id.index())
            .map_err(|error| match error {
                ExactKeyAccessError::Allocation { requested_bytes } => {
                    StoreError::allocation(requested_bytes)
                }
                ExactKeyAccessError::Storage(failure) => StoreError::storage(failure),
                _ => StoreError::new(StoreErrorCode::KeyMismatch),
            })?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.backend.len(), next_len);
        Ok(Insertion::New(id))
    }

    fn insert_new_by<Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        key: K,
        predecessor: Predecessor,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Insertion, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        let next_len = self
            .backend
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = self.id(self.backend.len());
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        if key.exact_key_fingerprint() != query.exact_key_fingerprint() {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        let inserted = self
            .backend
            .insert_by(query, key, id.index(), |stored, query| {
                matches(stored, query)
            })?;
        if !inserted {
            let existing = self
                .backend
                .lookup_by(query, |stored, query| matches(stored, query))
                .map_err(ExactStoreError::Projection)?
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            return Ok(Insertion::Existing(self.id(existing)));
        }
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.backend.len(), next_len);
        Ok(Insertion::New(id))
    }
}

#[implements("FR-1097-AC-8")]
impl<K, B> StateStore<K> for ExactStateStore<K, B>
where
    K: Eq + ExactKeyFingerprint + ExactKeyView,
    B: ExactKeyBackend<K>,
{
    fn lookup<Q>(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError>
    where
        Q: ExactKeyFingerprint + ExactKeyView + ?Sized,
    {
        self.lookup_bytes(key)
    }

    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError> {
        if predecessor.owner() != self.owner {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let next_root = match predecessor.record() {
            PredecessorRecord::Root(ordinal) => {
                if ordinal.0 != self.next_root_ordinal {
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                }
                Some(
                    self.next_root_ordinal
                        .checked_add(1)
                        .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?,
                )
            }
            PredecessorRecord::Step { parent, .. }
            | PredecessorRecord::GeneralStep { parent, .. }
            | PredecessorRecord::RetainedStep { parent, .. }
                if *parent >= self.backend.len() =>
            {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            _ => None,
        };
        if let Some(id) = self.lookup_bytes(&key)? {
            if let Some(next_root) = next_root {
                self.next_root_ordinal = next_root;
            }
            return Ok(Insertion::Existing(id));
        }
        if self.backend.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .backend
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        self.backend
            .reserve_insert(1)
            .map_err(exact_key_error_to_store)?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let id = StoreProductStateId::new(self.owner, self.backend.len());
        self.backend
            .insert(key, id.index())
            .map_err(exact_key_error_to_store)?;
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.backend.len(), next_len);
        if let Some(next_root) = next_root {
            self.next_root_ordinal = next_root;
        }
        Ok(Insertion::New(id))
    }

    fn visit_key(
        &self,
        id: StoreProductStateId,
        visit: impl FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    ) -> Result<(), StoreError> {
        self.with_key(id, visit)
    }

    fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_backend_id(id)?;
        let record = self
            .predecessors
            .get(index)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let details = self.details_for(index);
        Ok(visit(&PredecessorView {
            owner: self.owner,
            record,
            details,
        }))
    }

    fn visit(
        &self,
        mut visit: impl FnMut(StoreProductStateId, &PredecessorView<'_>) -> Result<(), StoreError>,
    ) -> Result<(), StoreError> {
        for index in 0..self.backend.len() {
            let predecessor = self
                .predecessors
                .get(index)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            visit(
                StoreProductStateId::new(self.owner, index),
                &PredecessorView {
                    owner: self.owner,
                    record: predecessor,
                    details: self.details_for(index),
                },
            )?;
        }
        Ok(())
    }
}

impl<K, B: ExactKeyBackend<K>> fsl_eval_kernel::model_check::ordered_frontier::DiscoveryFrontier
    for ExactStateStore<K, B>
{
    type Id = StoreProductStateId;
    type Error = StoreError;

    fn next_parent(&mut self) -> Result<Option<Self::Id>, Self::Error> {
        self.queued_at(0)
    }

    fn finish_parent(&mut self, parent: Self::Id) -> Result<(), Self::Error> {
        if self.queued_at(0)? != Some(parent) {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        self.dequeue().map(|_| ())
    }
}

#[implements("FR-1097-AC-8")]
impl<K, B, Q> CandidateDiscovery<K, Q> for ExactStateStore<K, B>
where
    K: Eq + ExactKeyFingerprint + ExactKeyView,
    B: ExactKeyBackend<K>,
    Q: ExactKeyFingerprint + ExactKeyView + ?Sized,
{
    fn discover(
        &mut self,
        key: &Q,
        retain: impl FnOnce() -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError> {
        self.discover_bytes(key, |_| retain())
    }

    fn lookup_projection(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError> {
        self.lookup_bytes(key)
    }

    fn discover_checked_step<ParentKey, T>(
        &mut self,
        parent: StoreProductStateId,
        parent_key: &ParentKey,
        candidate: &Q,
        parent_row: fsl_eval_kernel::row_view::RowRef<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        parent_names_row: impl FnOnce(
            &ParentKey,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, StoreError>,
        candidate_names_row: impl FnOnce(
            &Q,
            fsl_eval_kernel::row_view::RowRef<'_>,
        ) -> Result<bool, StoreError>,
        retain: impl FnOnce(&Self, StoreProductStateId) -> Result<(K, T), StoreError>,
    ) -> Result<CheckedStepDiscovery<T>, StoreError>
    where
        K: ExactKeyFingerprint + ExactKeyView,
        ParentKey: ExactKeyView + ?Sized,
    {
        ExactStateStore::discover_checked_step(
            self,
            parent,
            parent_key,
            candidate,
            parent_row,
            step,
            parent_names_row,
            candidate_names_row,
            retain,
        )
        .map_err(|error| match error {
            ExactStoreError::Store(error) | ExactStoreError::Projection(error) => error,
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::model_check::spill::SeenSetBackend;
    use ix_trace_rs::trace;
    use std::hash::Hash;

    #[test]
    fn typed_roots_advance_ordinals_on_exact_hits_and_keep_store_history() {
        let mut store = ExactStateStore::with_backend(4, MemoryBackend::<Vec<u8>>::new());
        let TypedRootDiscovery::New(first, RootOrdinal(0), ()) = store
            .discover_root_by_fingerprint(7, |_| false, |_, _| Ok(()))
            .unwrap()
        else {
            panic!("first typed root must be new");
        };
        assert_eq!(first.index(), 0);
        assert_eq!(store.len(), 1);
        assert_eq!(
            store
                .with_predecessor(first, |view| view.root_ordinal())
                .unwrap(),
            Some(RootOrdinal(0))
        );

        assert!(matches!(
            store
                .discover_root_by_fingerprint(
                    7,
                    |id| id == first,
                    |_, _| -> Result<(), StoreError> {
                        panic!("exact hit must not retain")
                    },
                )
                .unwrap(),
            TypedRootDiscovery::Existing(id) if id == first
        ));

        let TypedRootDiscovery::New(second, RootOrdinal(2), ()) = store
            .discover_root_by_fingerprint(8, |_| false, |_, _| Ok(()))
            .unwrap()
        else {
            panic!("distinct typed root must be new");
        };
        assert_eq!(second.index(), 1);
        assert_eq!(store.len(), 2);
        assert_eq!(
            store
                .with_predecessor(second, |view| view.root_ordinal())
                .unwrap(),
            Some(RootOrdinal(2))
        );
    }

    #[test]
    fn typed_root_batch_shares_source_ordinal_and_commits_prepared_payloads() {
        use std::sync::atomic::{AtomicUsize, Ordering};

        struct CommitProbe(Arc<AtomicUsize>);

        impl PreparedProductCommit for CommitProbe {
            type Output = usize;

            fn commit(self, _id: StoreProductStateId) -> Self::Output {
                self.0.fetch_add(1, Ordering::SeqCst)
            }
        }

        let commits = Arc::new(AtomicUsize::new(0));
        let mut store = ExactStateStore::with_backend(4, MemoryBackend::<Vec<u8>>::new());
        let source_ordinal = store.begin_root_batch().unwrap();
        let TypedRootDiscovery::New(first, first_ordinal, first_commit) = store
            .discover_root_branch_prepared_by_fingerprint(
                source_ordinal,
                101,
                |_| Ok(false),
                |_| -> Result<CommitProbe, ExactStoreError<Infallible>> {
                    panic!("first root branch is new")
                },
                |_, ordinal| {
                    assert_eq!(ordinal, source_ordinal);
                    Ok(CommitProbe(Arc::clone(&commits)))
                },
                || Ok(()),
            )
            .unwrap()
        else {
            panic!("first branch must be new");
        };
        assert_eq!(first_ordinal, source_ordinal);
        assert_eq!(first_commit, 0);

        let TypedRootDiscovery::New(second, second_ordinal, second_commit) = store
            .discover_root_branch_prepared_by_fingerprint(
                source_ordinal,
                202,
                |_| Ok(false),
                |_| -> Result<CommitProbe, ExactStoreError<Infallible>> {
                    panic!("second root branch is new")
                },
                |_, ordinal| {
                    assert_eq!(ordinal, source_ordinal);
                    Ok(CommitProbe(Arc::clone(&commits)))
                },
                || Ok(()),
            )
            .unwrap()
        else {
            panic!("second branch must be new");
        };
        assert_eq!(second_ordinal, source_ordinal);
        assert_eq!(second_commit, 1);
        assert_eq!(first.index(), 0);
        assert_eq!(second.index(), 1);
        assert_eq!(commits.load(Ordering::SeqCst), 2);
        for id in [first, second] {
            assert_eq!(
                store
                    .with_predecessor(id, |view| view.root_ordinal())
                    .unwrap(),
                Some(source_ordinal)
            );
        }
    }

    struct FingerprintedKey {
        bytes: Vec<u8>,
        fingerprint: u64,
    }

    impl ExactKeyFingerprint for FingerprintedKey {
        fn exact_key_fingerprint(&self) -> u64 {
            self.fingerprint
        }
    }

    impl ExactKeyView for FingerprintedKey {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            self.bytes.visit_chunks(visitor)
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            self.bytes.exact_len()
        }
    }

    impl AsRef<[u8]> for FingerprintedKey {
        fn as_ref(&self) -> &[u8] {
            &self.bytes
        }
    }

    struct FingerprintedProbe<'a> {
        bytes: &'a [u8],
        fingerprint: u64,
    }

    impl ExactKeyFingerprint for FingerprintedProbe<'_> {
        fn exact_key_fingerprint(&self) -> u64 {
            self.fingerprint
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn typed_membership_compares_colliding_payloads_in_memory_and_spill() {
        const LAST_STATE: usize = 48;
        const COLLIDING_BYTES: &[u8] = b"opaque metadata";
        const CAPACITY: usize = LAST_STATE + 2;

        fn exercise<B: ExactKeyBackend<FingerprintedKey>>(
            mut store: ExactStateStore<FingerprintedKey, B>,
            expect_growth: bool,
        ) {
            store.start_queue(None);
            let Insertion::New(root) = store
                .discover_root_bytes(b"root", || {
                    Ok(FingerprintedKey {
                        bytes: b"root".to_vec(),
                        fingerprint: ExactKeyFingerprint::exact_key_fingerprint(b"root"),
                    })
                })
                .unwrap()
            else {
                panic!("initial state must publish");
            };
            let fingerprint = ExactKeyFingerprint::exact_key_fingerprint(COLLIDING_BYTES);
            let mut held = vec![None];
            let initial_capacity = store.index_capacity();
            let mut byte_row = None;
            for state in 1..=LAST_STATE {
                let CheckedStepDiscovery::New(id, value) = store
                    .discover_synthetic_step_by(
                        root,
                        fingerprint,
                        |id| {
                            let stored = held[id.index()].expect("typed probe lent a byte row");
                            Ok::<_, Infallible>(stored == state)
                        },
                        || {
                            Ok((
                                FingerprintedKey {
                                    bytes: COLLIDING_BYTES.to_vec(),
                                    fingerprint,
                                },
                                state,
                            ))
                        },
                    )
                    .unwrap()
                else {
                    panic!("different property states sharing a fingerprint must publish");
                };
                assert_eq!(id.index(), held.len());
                held.push(Some(value));
                if state == 1 {
                    assert_eq!(store.lookup_bytes(COLLIDING_BYTES).unwrap(), None);
                    let Insertion::New(id) = store
                        .discover_root_bytes(COLLIDING_BYTES, || {
                            Ok(FingerprintedKey {
                                bytes: COLLIDING_BYTES.to_vec(),
                                fingerprint,
                            })
                        })
                        .unwrap()
                    else {
                        panic!("typed metadata must not mask a new byte-domain row");
                    };
                    assert_eq!(id.index(), held.len());
                    held.push(None);
                    byte_row = Some(id);
                }
            }
            if expect_growth {
                assert!(store.index_capacity() > initial_capacity);
            }
            assert_eq!(store.lookup_bytes(b"root").unwrap(), Some(root));
            assert_eq!(store.lookup_bytes(COLLIDING_BYTES).unwrap(), byte_row);
            let last = store.id_at(CAPACITY - 1).unwrap();
            let repeated = store
                .discover_synthetic_step_by(
                    root,
                    fingerprint,
                    |id| {
                        let stored = held[id.index()].expect("typed probe lent a byte row");
                        Ok::<_, Infallible>(stored == LAST_STATE)
                    },
                    || -> Result<(FingerprintedKey, usize), StoreError> {
                        panic!("exact hits must skip retention even at capacity");
                    },
                )
                .unwrap();
            assert!(matches!(repeated, CheckedStepDiscovery::Existing(id) if id == last));
            assert_eq!(store.queued_at(CAPACITY - 1).unwrap(), Some(last));
            assert_eq!(
                store.with_predecessor(last, |p| p.parent()).unwrap(),
                Some(root)
            );
            let failed = store.discover_synthetic_step_by(
                root,
                fingerprint,
                |_| Err("failed equality"),
                || -> Result<(FingerprintedKey, ()), StoreError> {
                    panic!("comparison failure must skip retention");
                },
            );
            assert!(matches!(
                failed,
                Err(ExactStoreError::Projection("failed equality"))
            ));
            let denied = store.discover_synthetic_step_by(
                root,
                fingerprint,
                |_| Ok::<_, Infallible>(false),
                || -> Result<(FingerprintedKey, ()), StoreError> {
                    panic!("a distinct state over the bound must skip retention");
                },
            );
            assert!(
                matches!(denied, Err(ExactStoreError::Store(error)) if error.code == StoreErrorCode::Bound)
            );
            assert_eq!(store.backend_len(), held.len());
            assert_eq!(store.queued_at(CAPACITY).unwrap(), None);
            store.close().unwrap();
        }

        exercise(ExactStateStore::new(CAPACITY), true);
        exercise(
            ExactStateStore::with_dense_domain(CAPACITY, 1).unwrap(),
            false,
        );
        for ceiling in [None, Some(0)] {
            exercise(
                ExactStateStore::with_backend(CAPACITY, SeenSetBackend::new(ceiling)),
                true,
            );
        }
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn dense_lookup_filters_primary_fingerprint_and_checks_full_collisions() {
        let mut index = ExactKeyIndex::dense(1).unwrap();
        let mut keys = Vec::<FingerprintedKey>::new();
        let primary = FingerprintedProbe {
            bytes: b"primary",
            fingerprint: 11,
        };
        assert!(index
            .try_insert_by(
                &primary,
                0,
                |handle| keys.get(handle),
                |_, _| { Ok::<_, Infallible>(false) }
            )
            .unwrap());
        keys.push(FingerprintedKey {
            bytes: primary.bytes.to_vec(),
            fingerprint: primary.fingerprint,
        });

        let overflow = FingerprintedProbe {
            bytes: b"overflow",
            fingerprint: 22,
        };
        assert!(index
            .try_insert_by(
                &overflow,
                1,
                |handle| keys.get(handle),
                |stored, query| { Ok::<_, Infallible>(stored.bytes.as_slice() == query.bytes) }
            )
            .unwrap());
        keys.push(FingerprintedKey {
            bytes: overflow.bytes.to_vec(),
            fingerprint: overflow.fingerprint,
        });

        let mut comparisons = 0;
        assert_eq!(
            index
                .get_by(
                    &overflow,
                    |handle| keys.get(handle),
                    |_, _| {
                        comparisons += 1;
                        Ok::<_, Infallible>(true)
                    }
                )
                .unwrap(),
            Some(1),
            "a same-slot primary with another fingerprint cannot mask the overflow hit"
        );
        assert_eq!(comparisons, 1, "the unrelated primary is not projected");

        let collision = FingerprintedProbe {
            bytes: b"collision",
            fingerprint: 22,
        };
        assert!(index
            .try_insert_by(
                &collision,
                2,
                |handle| keys.get(handle),
                |stored, query| { Ok::<_, Infallible>(stored.bytes.as_slice() == query.bytes) }
            )
            .unwrap());
        keys.push(FingerprintedKey {
            bytes: collision.bytes.to_vec(),
            fingerprint: collision.fingerprint,
        });
        assert_eq!(
            index
                .get_by(
                    &collision,
                    |handle| keys.get(handle),
                    |stored, query| { Ok::<_, Infallible>(stored.bytes.as_slice() == query.bytes) }
                )
                .unwrap(),
            Some(2),
            "equal fingerprints still require complete equality across the collision bucket"
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_lookup_keeps_first_predecessor_and_discovery_order() {
        let mut store = ExactStateStore::new(2);
        let Insertion::New(alpha) = store
            .discover_root(&b"alpha"[..], || Ok(b"alpha".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let Insertion::New(beta) = store
            .discover_root(&b"beta"[..], || Ok(b"beta".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(store.lookup(&b"alpha"[..]).unwrap(), Some(alpha));
        assert_eq!(
            store
                .discover_root(&b"alpha"[..], || Ok(b"alpha".to_vec()))
                .unwrap(),
            Insertion::Existing(alpha)
        );
        assert_eq!(
            store
                .discover_root(&b"gamma"[..], || Ok(b"gamma".to_vec()))
                .unwrap_err()
                .code,
            StoreErrorCode::Bound
        );

        let mut visited = Vec::new();
        store
            .visit(|id, predecessor| {
                let Some(ordinal) = predecessor.root_ordinal() else {
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                };
                let mut key = Vec::new();
                StateStore::visit_key(&store, id, |chunk| {
                    key.extend_from_slice(chunk);
                    Ok(())
                })?;
                visited.push((id, key, ordinal.0));
                Ok(())
            })
            .unwrap();
        assert_eq!(
            visited,
            vec![(alpha, b"alpha".to_vec(), 0), (beta, b"beta".to_vec(), 1)]
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn generic_backend_store_publishes_only_misses_and_lends_retained_bytes() {
        let mut store = ExactStateStore::with_backend(2, MemoryBackend::<Vec<u8>>::new());
        let Insertion::New(root) = store
            .discover_root_bytes(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!("root should be newly retained")
        };
        let Insertion::New(child) = store
            .discover_bytes(&b"child"[..], |store| {
                let predecessor = store.step_predecessor(
                    root,
                    fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                        fsl_eval::simulation::model::native_ir::NativeRowOrdinal(0),
                    ),
                    fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                    None,
                    None,
                )?;
                Ok((b"child".to_vec(), predecessor))
            })
            .unwrap()
        else {
            panic!("child should be newly retained")
        };
        let mut retained = false;
        assert_eq!(
            store
                .discover_bytes(&b"child"[..], |_| {
                    retained = true;
                    Err(StoreError::new(StoreErrorCode::Bound))
                })
                .unwrap(),
            Insertion::Existing(child)
        );
        assert!(!retained, "exact hit must avoid retained-key construction");
        let mut retained_bytes = Vec::new();
        store
            .with_key(child, &mut |chunk: &[u8]| {
                retained_bytes.extend_from_slice(chunk);
                Ok(())
            })
            .unwrap();
        assert_eq!(retained_bytes, b"child");
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn foreign_product_id_is_rejected_by_discovery_ordinal() {
        let mut owner = ExactStateStore::<Vec<u8>>::new(2);
        let Insertion::New(owned) = owner
            .discover_root_bytes(&b"owner-root"[..], || Ok(b"owner-root".to_vec()))
            .unwrap()
        else {
            panic!("first owner root is new")
        };
        let mut foreign_store = ExactStateStore::<Vec<u8>>::new(2);
        let Insertion::New(foreign) = foreign_store
            .discover_root_bytes(&b"foreign-root"[..], || Ok(b"foreign-root".to_vec()))
            .unwrap()
        else {
            panic!("foreign store root is new")
        };

        assert_eq!(owner.discovery_ordinal(owned).unwrap(), 0);
        assert_eq!(
            owner.discovery_ordinal(foreign).unwrap_err().code,
            StoreErrorCode::UnknownId
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_composite_successors_use_store_identity_queue_and_first_parent() {
        let mut store = ExactStateStore::new(8);
        let root = store
            .discover_root(b"model-root".as_slice(), || Ok(b"model-root".to_vec()))
            .expect("root publishes");
        let Insertion::New(root) = root else {
            panic!("the first root is new");
        };
        store.start_queue(None);
        store.enqueue(root).expect("root enters the shared FIFO");

        let first_query = b"model-child|monitor=0|distance=2";
        let first = store
            .discover_successor_by(root, Some(17), first_query.as_slice(), || {
                Ok((first_query.to_vec(), "first"))
            })
            .expect("the first composite successor publishes");
        let CheckedStepDiscovery::New(child, retained) = first else {
            panic!("the first composite successor is new");
        };
        assert_eq!(retained, "first");
        assert_eq!(
            store
                .with_predecessor(child, |predecessor| predecessor.parent())
                .unwrap(),
            Some(root)
        );
        assert_eq!(
            store
                .with_predecessor(child, |predecessor| predecessor.action_index())
                .unwrap(),
            Some(17)
        );

        let distinct_residual = b"model-child|monitor=1|distance=2";
        let distinct = store
            .discover_successor_by(root, None, distinct_residual.as_slice(), || {
                Ok((distinct_residual.to_vec(), "other residual"))
            })
            .expect("a distinct monitor residual remains a distinct state");
        assert!(
            matches!(distinct, CheckedStepDiscovery::New(_, value) if value == "other residual")
        );

        let duplicate = store
            .discover_successor_by(
                root,
                Some(99),
                first_query.as_slice(),
                || -> Result<(Vec<u8>, &'static str), StoreError> {
                    panic!("an exact hit must not retain a duplicate composite key")
                },
            )
            .expect("an exact composite hit is accepted");
        assert!(matches!(duplicate, CheckedStepDiscovery::Existing(id) if id == child));
        assert_eq!(
            store
                .with_predecessor(child, |predecessor| predecessor.parent())
                .unwrap(),
            Some(root)
        );
        assert_eq!(
            store
                .with_predecessor(child, |predecessor| predecessor.action_index())
                .unwrap(),
            Some(17)
        );
        assert_eq!(store.queued_at(0).unwrap(), Some(root));
        assert_eq!(store.queued_at(1).unwrap(), Some(child));
        assert_eq!(store.queued_at(2).unwrap().unwrap().index(), 2);
    }

    #[derive(Clone, Debug, Eq, PartialEq)]
    struct CollidingKey(u8);

    impl Hash for CollidingKey {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            0_u8.hash(state);
        }
    }

    impl ExactKeyFingerprint for CollidingKey {
        fn exact_key_fingerprint(&self) -> u64 {
            0
        }
    }

    impl ExactKeyView for CollidingKey {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            visitor(std::slice::from_ref(&self.0))
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            Ok(1)
        }

        fn exact_key_fingerprint(&self) -> Result<u64, ExactKeyAccessError> {
            Ok(0)
        }
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn equal_hashes_do_not_merge_distinct_keys() {
        let mut store = ExactStateStore::new(3);
        let first = CollidingKey(1);
        let second = CollidingKey(2);
        let Insertion::New(first_id) = store.discover_root(&first, || Ok(first.clone())).unwrap()
        else {
            panic!()
        };
        let Insertion::New(second_id) =
            store.discover_root(&second, || Ok(second.clone())).unwrap()
        else {
            panic!()
        };
        assert_eq!(store.lookup(&CollidingKey(1)).unwrap(), Some(first_id));
        assert_eq!(store.lookup(&CollidingKey(2)).unwrap(), Some(second_id));
        assert_eq!(store.lookup(&CollidingKey(3)).unwrap(), None);
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn handles_are_store_scoped_and_discover_builds_only_for_new_keys() {
        let mut left = ExactStateStore::<Vec<u8>>::new(4);
        let mut right = ExactStateStore::<Vec<u8>>::new(4);
        let Insertion::New(left_root) = left
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let Insertion::New(right_root) = right
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        assert_ne!(left_root, right_root);
        assert_eq!(
            left.with_key(right_root, |_: &[u8]| Ok(()))
                .unwrap_err()
                .code,
            StoreErrorCode::UnknownId
        );

        let mut built = false;
        assert_eq!(
            left.discover(&b"root"[..], |_| {
                built = true;
                Err(StoreError::new(StoreErrorCode::Bound))
            })
            .unwrap(),
            Insertion::Existing(left_root)
        );
        assert!(!built);
        assert_eq!(
            left.discover(&b"probe"[..], |store| {
                let predecessor = store.step_predecessor(
                    left_root,
                    fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                        fsl_eval::simulation::model::native_ir::NativeRowOrdinal(1),
                    ),
                    fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                    None,
                    None,
                )?;
                Ok((b"root".to_vec(), predecessor))
            })
            .unwrap_err()
            .code,
            StoreErrorCode::KeyMismatch
        );
        let Insertion::New(child) = left
            .discover(&b"child"[..], |store| {
                let predecessor = store.step_predecessor(
                    left_root,
                    fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                        fsl_eval::simulation::model::native_ir::NativeRowOrdinal(0),
                    ),
                    fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                    None,
                    None,
                )?;
                Ok((b"child".to_vec(), predecessor))
            })
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(left.len(), 2);
        assert!(left
            .with_predecessor(child, |predecessor| predecessor
                .step()
                .is_some_and(|step| step.parent == left_root))
            .unwrap());
        assert_eq!(
            left.discover(&b"bad"[..], |_| Ok((
                b"bad".to_vec(),
                right.root_predecessor()
            )))
            .unwrap_err()
            .code,
            StoreErrorCode::UnknownId
        );
    }

    #[derive(Debug)]
    struct BorrowedKey<'a>(&'a [u8]);

    impl Hash for BorrowedKey<'_> {
        fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
            0xfeed_u64.hash(state);
        }
    }

    impl ExactKeyFingerprint for BorrowedKey<'_> {
        fn exact_key_fingerprint(&self) -> u64 {
            ExactKeyFingerprint::exact_key_fingerprint(&self.0)
        }
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_projection_uses_canonical_fingerprint_before_retention() {
        let mut store = ExactStateStore::<Vec<u8>>::new(3);
        let Insertion::New(root) = store
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let probe = BorrowedKey(b"root");
        let mut retained = false;
        assert_eq!(
            store
                .discover_by(
                    &probe,
                    |stored, query| Ok::<_, Infallible>(stored.as_slice() == query.0),
                    || {
                        retained = true;
                        Err(StoreError::new(StoreErrorCode::Bound))
                    },
                )
                .unwrap(),
            Insertion::Existing(root)
        );
        assert!(!retained);
        assert_eq!(
            store.lookup(&b"root"[..]).unwrap(),
            Some(root),
            "an equal borrowed projection with a different std Hash feed must resolve in the ordinary index"
        );

        let probe = BorrowedKey(b"child");
        let predecessor = store
            .step_predecessor(
                root,
                fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                    fsl_eval::simulation::NativeRowOrdinal(0),
                ),
                fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                None,
                None,
            )
            .unwrap();
        let Insertion::New(child) = store
            .discover_by(
                &probe,
                |stored, query| Ok::<_, Infallible>(stored.as_slice() == query.0),
                || Ok((b"child".to_vec(), predecessor)),
            )
            .unwrap()
        else {
            panic!()
        };
        assert_eq!(
            store.lookup_projected(&probe, |stored, query| Ok::<_, Infallible>(
                stored.as_slice() == query.0
            )),
            Ok(Some(child))
        );
        assert_eq!(
            store.lookup(&b"child"[..]).unwrap(),
            Some(child),
            "a projected insertion remains visible through ordinary retained-key lookup"
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn borrowed_projection_errors_propagate_without_retention() {
        let mut store = ExactStateStore::<Vec<u8>>::new(2);
        let Insertion::New(root) = store
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let mut retained = false;
        let result = store.discover_by(
            &b"root"[..],
            |_, _| Err("projection failed"),
            || {
                retained = true;
                Err(StoreError::new(StoreErrorCode::Bound))
            },
        );
        assert!(matches!(
            result,
            Err(ExactStoreError::Projection("projection failed"))
        ));
        assert!(!retained);
        assert_eq!(store.lookup(&b"root"[..]).unwrap(), Some(root));
    }

    #[derive(Debug, Eq, PartialEq)]
    struct MismatchedFingerprintKey(Vec<u8>);

    impl Borrow<[u8]> for MismatchedFingerprintKey {
        fn borrow(&self) -> &[u8] {
            &self.0
        }
    }

    impl ExactKeyFingerprint for MismatchedFingerprintKey {
        fn exact_key_fingerprint(&self) -> u64 {
            ExactKeyFingerprint::exact_key_fingerprint(&self.0) ^ 1
        }
    }

    impl ExactKeyView for MismatchedFingerprintKey {
        fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            self.0.visit_chunks(visitor)
        }

        fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
            self.0.exact_len()
        }
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn root_with_noncanonical_fingerprint_is_rejected_before_publication() {
        let mut store = ExactStateStore::<MismatchedFingerprintKey>::new(2);
        assert_eq!(
            store
                .discover_root(&b"root"[..], || {
                    Ok(MismatchedFingerprintKey(b"root".to_vec()))
                })
                .unwrap_err()
                .code,
            StoreErrorCode::KeyMismatch
        );
        assert!(store.is_empty());
        assert_eq!(store.lookup(&b"root"[..]).unwrap(), None);
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-126-AC-35")]
    fn c2_store_preserves_structured_spill_read_provenance() {
        let mut store = ExactStateStore::with_backend(
            4,
            fsl_replay_base::model_check::spill::SeenSetBackend::<Vec<u8>>::new(Some(0)),
        );
        let Insertion::New(root) = store
            .discover_root_bytes(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        fsl_replay_base::model_check::spill::inject_failure_once("seen-set", "read");
        let error = store.lookup_bytes(&b"root"[..]).unwrap_err();
        assert_eq!(error.code, StoreErrorCode::Read);
        let storage = error.storage.expect("structured backend failure");
        assert_eq!(storage.store, "seen-set");
        assert_eq!(storage.operation, "read");
        assert_eq!(store.backend_len(), 1);
        fsl_replay_base::model_check::spill::inject_failure_once("seen-set", "read");
        assert!(store.with_key(root, |_| Ok(())).is_err());
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn c2_contract_visits_keys_and_discovers_through_spill_backend() {
        let mut store = ExactStateStore::with_backend(
            4,
            fsl_replay_base::model_check::spill::SeenSetBackend::<Vec<u8>>::new(Some(0)),
        );
        let root_predecessor = Predecessor {
            owner: store.owner,
            record: PredecessorRecord::Root(RootOrdinal(0)),
            details: None,
        };
        let Insertion::New(root) =
            StateStore::insert(&mut store, b"root".to_vec(), root_predecessor).unwrap()
        else {
            panic!("root insert is new");
        };
        let predecessor = Predecessor {
            owner: store.owner,
            record: PredecessorRecord::RetainedStep {
                parent: root.index(),
                occurrence: 0,
                choice: None,
            },
            details: None,
        };
        let Insertion::New(child) = CandidateDiscovery::discover(&mut store, &b"child"[..], || {
            Ok((b"child".to_vec(), predecessor))
        })
        .unwrap() else {
            panic!("child insert is new");
        };

        assert_eq!(
            CandidateDiscovery::lookup_projection(&store, &b"child"[..]).unwrap(),
            Some(child)
        );
        let mut bytes = Vec::new();
        StateStore::visit_key(&store, child, |chunk| {
            bytes
                .try_reserve(chunk.len())
                .map_err(|_| ExactKeyAccessError::Allocation {
                    requested_bytes: chunk.len(),
                })?;
            bytes.extend_from_slice(chunk);
            Ok(())
        })
        .unwrap();
        assert_eq!(bytes, b"child");

        let mut visits = Vec::new();
        StateStore::visit(&store, |id, predecessor| {
            visits.push((id.index(), predecessor.root_ordinal(), predecessor.parent()));
            Ok(())
        })
        .unwrap();
        assert_eq!(visits[0], (0, Some(RootOrdinal(0)), None));
        assert_eq!(visits[1], (1, None, Some(root)));
        store.close().unwrap();
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn planned_payload_bytes_follow_store_capacity_growth() {
        let first =
            ExactStateStore::<Vec<u8>>::planned_retained_capacity_bytes_with_payload(1, 8).unwrap();
        let second =
            ExactStateStore::<Vec<u8>>::planned_retained_capacity_bytes_with_payload(2, 8).unwrap();
        let third =
            ExactStateStore::<Vec<u8>>::planned_retained_capacity_bytes_with_payload(3, 8).unwrap();

        assert_eq!(
            first, second,
            "no retained capacity grew for the second entry"
        );
        assert!(
            third > second,
            "the index capacity grows for the third entry"
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn dense_projection_collisions_remain_exact_and_owner_scoped() {
        let mut store = ExactStateStore::<Vec<u8>>::with_dense_domain(4, 1).unwrap();
        let Insertion::New(root) = store
            .discover_root(&b"root"[..], || Ok(b"root".to_vec()))
            .unwrap()
        else {
            panic!()
        };
        let first = b"first";
        let predecessor = store
            .step_predecessor(
                root,
                fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                    fsl_eval::simulation::NativeRowOrdinal(0),
                ),
                fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                None,
                None,
            )
            .unwrap();
        let Insertion::New(first_id) = store
            .discover_by(
                &first[..],
                |stored, query| Ok::<_, Infallible>(stored.as_slice() == query),
                || Ok((first.to_vec(), predecessor)),
            )
            .unwrap()
        else {
            panic!()
        };
        let second = b"second";
        let predecessor = store
            .step_predecessor(
                root,
                fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                    fsl_eval::simulation::NativeRowOrdinal(1),
                ),
                fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                None,
                None,
            )
            .unwrap();
        let Insertion::New(second_id) = store
            .discover_by(
                &second[..],
                |stored, query| Ok::<_, Infallible>(stored.as_slice() == query),
                || Ok((second.to_vec(), predecessor)),
            )
            .unwrap()
        else {
            panic!()
        };
        assert_ne!(first_id, second_id);
        assert_eq!(
            store.lookup_projected(&first[..], |stored, query| Ok::<_, Infallible>(
                stored.as_slice() == query
            )),
            Ok(Some(first_id))
        );
        assert_eq!(
            store.lookup_projected(&second[..], |stored, query| Ok::<_, Infallible>(
                stored.as_slice() == query
            )),
            Ok(Some(second_id))
        );
        let mut retained = false;
        assert_eq!(
            store
                .discover_by(
                    &first[..],
                    |stored, query| Ok::<_, Infallible>(stored.as_slice() == query),
                    || {
                        retained = true;
                        Err(StoreError::new(StoreErrorCode::Bound))
                    },
                )
                .unwrap(),
            Insertion::Existing(first_id),
            "repeated semantic key must resolve to its original dense handle"
        );
        assert!(!retained, "dense duplicate must not retain again");
        assert_eq!(store.lookup(&b"root"[..]).unwrap(), Some(root));
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn dense_and_sparse_stores_preserve_the_same_ordered_graph() {
        fn insert_graph(dense: bool) -> Vec<(Vec<u8>, Option<u64>, Option<usize>)> {
            let mut store = if dense {
                ExactStateStore::<Vec<u8>>::with_dense_domain(8, 4).unwrap()
            } else {
                ExactStateStore::<Vec<u8>>::new(8)
            };
            let Insertion::New(root_a) = store
                .discover_root(&b"a"[..], || Ok(b"a".to_vec()))
                .unwrap()
            else {
                panic!()
            };
            let Insertion::New(root_b) = store
                .discover_root(&b"b"[..], || Ok(b"b".to_vec()))
                .unwrap()
            else {
                panic!()
            };
            for (key, parent, ordinal) in
                [(b"c".as_slice(), root_a, 0), (b"d".as_slice(), root_b, 1)]
            {
                let predecessor = store
                    .step_predecessor(
                        parent,
                        fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                            fsl_eval::simulation::NativeRowOrdinal(ordinal),
                        ),
                        fsl_eval::simulation::model::native_ir::NativeRank::Absent,
                        None,
                        None,
                    )
                    .unwrap();
                let retain = || Ok((key.to_vec(), predecessor));
                let inserted = store
                    .discover_by(
                        &key,
                        |stored, query| Ok::<_, Infallible>(stored.as_slice() == *query),
                        retain,
                    )
                    .unwrap();
                assert!(matches!(inserted, Insertion::New(_)));
            }
            let mut rows = Vec::new();
            store
                .visit(|id, predecessor| {
                    let mut key = Vec::new();
                    StateStore::visit_key(&store, id, |chunk| {
                        key.extend_from_slice(chunk);
                        Ok(())
                    })?;
                    let root = predecessor.root_ordinal().map(|ordinal| ordinal.0);
                    let parent = predecessor
                        .step()
                        .map(|step| store.discovery_ordinal(step.parent).unwrap());
                    rows.push((key, root, parent));
                    Ok(())
                })
                .unwrap();
            rows
        }

        assert_eq!(insert_graph(false), insert_graph(true));
    }

    #[test]
    #[ignore = "explicit QSL-5117 retained-store measurement"]
    fn report_exact_store_residency_at_checkpoint_sizes() {
        fn proc_kib(field: &str) -> Option<usize> {
            std::fs::read_to_string("/proc/self/status")
                .ok()?
                .lines()
                .find_map(|line| {
                    let (name, rest) = line.split_once(':')?;
                    (name == field)
                        .then(|| rest.split_whitespace().next()?.parse().ok())
                        .flatten()
                })
        }

        let mut store = ExactStateStore::<[u8; 16]>::new(524_289);
        let mut previous_rss: Option<(u64, usize)> = proc_kib("VmRSS").map(|rss| (0, rss));
        eprintln!(
            "index_entry_bytes={} index_slot_entry_bytes={}",
            ExactKeyIndex::index_entry_size_bytes(),
            ExactKeyIndex::slot_entry_size_bytes(),
        );
        for index in 0_u64..524_289 {
            let mut key = [0_u8; 16];
            key[..8].copy_from_slice(&index.to_le_bytes());
            let insertion = if index == 0 {
                store.discover_root(&key, || Ok(key)).unwrap()
            } else {
                let parent = store.id(usize::try_from(index - 1).unwrap());
                store
                    .discover(&key, |store| {
                        let predecessor = store.step_predecessor(
                            parent,
                            fsl_eval::simulation::runtime_contract::ActionOccurrence::store_fixture(
                                fsl_eval::simulation::model::native_ir::NativeRowOrdinal(
                                    u128::from(index),
                                ),
                            ),
                            fsl_eval::simulation::model::native_ir::NativeRank::Present(
                                u128::from(index),
                            ),
                            None,
                            None,
                        )?;
                        Ok((key, predecessor))
                    })
                    .unwrap()
            };
            assert!(matches!(insertion, Insertion::New(_)));
            let count = index + 1;
            if matches!(count, 32_768 | 65_536 | 100_000 | 524_288 | 524_289) {
                let rss_kib = proc_kib("VmRSS");
                let marginal_rss_bytes_per_state = rss_kib
                    .zip(previous_rss)
                    .filter(|(_, (previous_count, _))| count > *previous_count)
                    .map(|(rss, (previous_count, previous_rss))| {
                        (rss.saturating_sub(previous_rss)).saturating_mul(1024)
                            / usize::try_from(count - previous_count).unwrap_or(usize::MAX)
                    });
                eprintln!(
                    "states={count} retained_capacity_bytes={} retained_capacity_bytes_per_state={} vm_rss_kib={rss_kib:?} vm_hwm_kib={:?} marginal_rss_bytes_per_new_state={marginal_rss_bytes_per_state:?} index_capacity={}",
                    store.retained_capacity_bytes(),
                    store.retained_capacity_bytes_per_state().unwrap(),
                    proc_kib("VmHWM"),
                    store.index_capacity(),
                );
                if let Some(rss_kib) = rss_kib {
                    previous_rss = Some((count, rss_kib));
                }
            }
        }
    }
}
