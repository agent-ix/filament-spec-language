// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact, discovery-ordered state retention for EN-1 consumers.

use std::borrow::Borrow;
use std::collections::HashMap;
use std::convert::Infallible;
use std::hash::Hash;

use fsl_eval_kernel::state_key_index::StateKeyIndex;
use ix_trace_rs::implements;

use super::runtime_contract::{
    next_store_owner, CandidateDiscovery, Insertion, Predecessor, PredecessorDetails,
    PredecessorRecord, PredecessorView, RootOrdinal, StateStore, StoreError, StoreErrorCode,
    StoreProductStateId,
};

/// Canonical semantic fingerprint used by every exact-store backend.
///
/// Implementations for stored keys and borrowed projections of the same
/// semantic key must return the same value. This is an index accelerator;
/// complete equality/comparison remains authoritative. Implementations must
/// not use Rust's generic `Hash` feed, which can differ across borrowed and
/// retained representations.
pub trait ExactKeyFingerprint {
    /// Return the stable fingerprint shared by equal stored and borrowed keys.
    fn exact_key_fingerprint(&self) -> u64;
}

impl<T: ExactKeyFingerprint + ?Sized> ExactKeyFingerprint for &T {
    fn exact_key_fingerprint(&self) -> u64 {
        (**self).exact_key_fingerprint()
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

impl<E> From<StoreError> for ExactStoreError<E> {
    fn from(error: StoreError) -> Self {
        Self::Store(error)
    }
}

fn into_store_error(error: ExactStoreError<Infallible>) -> StoreError {
    match error {
        ExactStoreError::Store(error) => error,
        ExactStoreError::Projection(never) => match never {},
    }
}

fn bytes_fingerprint(bytes: &[u8]) -> u64 {
    let mut fingerprint = 0xcbf2_9ce4_8422_2325_u64;
    for byte in bytes {
        fingerprint ^= u64::from(*byte);
        fingerprint = fingerprint.wrapping_mul(0x1000_0000_01b3);
    }
    fingerprint
        ^ u64::try_from(bytes.len())
            .unwrap_or(u64::MAX)
            .rotate_left(32)
}

impl ExactKeyFingerprint for [u8] {
    fn exact_key_fingerprint(&self) -> u64 {
        bytes_fingerprint(self)
    }
}

impl ExactKeyFingerprint for Vec<u8> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_slice().exact_key_fingerprint()
    }
}

impl ExactKeyFingerprint for Box<[u8]> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_ref().exact_key_fingerprint()
    }
}

impl<const N: usize> ExactKeyFingerprint for [u8; N] {
    fn exact_key_fingerprint(&self) -> u64 {
        self.as_slice().exact_key_fingerprint()
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Fingerprint(u64);

impl Hash for Fingerprint {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        self.0.hash(state);
    }
}

/// Collision-safe exact membership index shared by model and product stores.
///
/// Sparse mode indexes canonical semantic fingerprints. Dense mode is
/// selected only when the caller has an admitted finite slot domain; slots
/// derive from that same fingerprint and collisions remain distinct in a
/// fallible exact-fingerprint collision buckets. A fingerprint is an accelerator only: complete
/// borrowed comparison decides identity in either mode.
#[derive(Debug)]
pub struct ExactKeyIndex {
    backend: ExactKeyIndexBackend,
}

#[derive(Debug)]
enum ExactKeyIndexBackend {
    Sparse(StateKeyIndex),
    Dense {
        slots: Vec<usize>,
        overflow: HashMap<Fingerprint, Vec<usize>>,
    },
}

impl Default for ExactKeyIndex {
    fn default() -> Self {
        Self {
            backend: ExactKeyIndexBackend::Sparse(StateKeyIndex::default()),
        }
    }
}

impl ExactKeyIndex {
    /// Create an exact sparse index with fallible hash-table growth.
    #[must_use]
    pub fn sparse() -> Self {
        Self::default()
    }

    /// Create an exact dense index for an explicitly admitted finite domain.
    pub fn dense(domain_size: usize) -> Result<Self, StoreError> {
        let mut slots = Vec::new();
        slots.try_reserve_exact(domain_size).map_err(|_| {
            StoreError::allocation(domain_size.saturating_mul(std::mem::size_of::<usize>()))
        })?;
        slots.resize(domain_size, 0);
        Ok(Self {
            backend: ExactKeyIndexBackend::Dense {
                slots,
                overflow: HashMap::new(),
            },
        })
    }

    /// Whether this index uses an explicitly admitted finite slot domain.
    #[must_use]
    pub const fn is_dense(&self) -> bool {
        matches!(self.backend, ExactKeyIndexBackend::Dense { .. })
    }

    /// Bytes held by allocated index arrays, including unused capacity.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.resident_capacity_bytes(),
            ExactKeyIndexBackend::Dense { slots, overflow } => slots
                .capacity()
                .saturating_mul(std::mem::size_of::<usize>())
                .saturating_add(
                    overflow
                        .capacity()
                        .saturating_mul(std::mem::size_of::<(Fingerprint, Vec<usize>)>()),
                )
                .saturating_add(overflow.values().fold(0_usize, |bytes, bucket| {
                    bytes.saturating_add(
                        bucket
                            .capacity()
                            .saturating_mul(std::mem::size_of::<usize>()),
                    )
                })),
        }
    }

    /// Current slot capacity of the selected exact-membership backend.
    #[must_use]
    pub fn capacity(&self) -> usize {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => index.capacity(),
            ExactKeyIndexBackend::Dense { slots, .. } => slots.len(),
        }
    }

    /// Look up a generic borrowed projection using exact caller comparison.
    pub fn get_by<'a, K: ExactKeyFingerprint + 'a, Q: ExactKeyFingerprint + ?Sized, E>(
        &self,
        query: &Q,
        key_at: impl Fn(usize) -> Option<&'a K>,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Option<usize>, E> {
        match &self.backend {
            ExactKeyIndexBackend::Sparse(index) => {
                let fingerprint = Fingerprint(query.exact_key_fingerprint());
                let mut projection_error = None;
                let found = index.get_by(&fingerprint, |handle, _| {
                    let Some(stored) = key_at(handle) else {
                        return false;
                    };
                    match matches(stored, query) {
                        Ok(equal) => equal,
                        Err(error) => {
                            projection_error = Some(error);
                            true
                        }
                    }
                });
                match projection_error {
                    Some(error) => Err(error),
                    None => Ok(found),
                }
            }
            ExactKeyIndexBackend::Dense { slots, overflow } => {
                let query_fingerprint = query.exact_key_fingerprint();
                let Some(slot) = dense_slot(query_fingerprint, slots.len()) else {
                    return Ok(None);
                };
                let slot_entry = slots.get(slot).copied().filter(|handle| *handle != 0);
                let fingerprint = Fingerprint(query_fingerprint);
                if let Some(index) = slot_entry.map(|handle| handle - 1) {
                    if let Some(stored) = key_at(index) {
                        if stored.exact_key_fingerprint() == query_fingerprint
                            && matches(stored, query)?
                        {
                            return Ok(Some(index));
                        }
                    }
                }
                let overflow_handles = overflow
                    .get(&fingerprint)
                    .into_iter()
                    .flat_map(|bucket| bucket.iter().copied());
                for index in overflow_handles {
                    if let Some(stored) = key_at(index) {
                        if stored.exact_key_fingerprint() == query_fingerprint
                            && matches(stored, query)?
                        {
                            return Ok(Some(index));
                        }
                    }
                }
                Ok(None)
            }
        }
    }

    /// Insert a borrowed query and its stable external handle.
    pub fn try_insert_by<'a, K: ExactKeyFingerprint + 'a, Q: ExactKeyFingerprint + ?Sized, E>(
        &mut self,
        query: &Q,
        handle: usize,
        key_at: impl Fn(usize) -> Option<&'a K>,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<bool, ExactStoreError<E>> {
        if self
            .get_by(query, &key_at, |stored, query| matches(stored, query))
            .map_err(ExactStoreError::Projection)?
            .is_some()
        {
            return Ok(false);
        }
        match &mut self.backend {
            ExactKeyIndexBackend::Sparse(index) => {
                let mut projection_error = None;
                let inserted = index.try_insert_by(
                    &Fingerprint(query.exact_key_fingerprint()),
                    handle,
                    |candidate, _| {
                        let Some(stored) = key_at(candidate) else {
                            return false;
                        };
                        match matches(stored, query) {
                            Ok(equal) => equal,
                            Err(error) => {
                                projection_error = Some(error);
                                true
                            }
                        }
                    },
                );
                if let Some(error) = projection_error {
                    return Err(ExactStoreError::Projection(error));
                }
                inserted.map_err(|_| {
                    let requested_bytes = index
                        .planned_capacity_for(1)
                        .ok()
                        .and_then(|capacity| {
                            StateKeyIndex::<std::collections::hash_map::RandomState>::
                                    resident_bytes_for_capacity(capacity)
                                    .ok()
                        })
                        .unwrap_or_else(|| std::mem::size_of::<usize>());
                    ExactStoreError::Store(StoreError::allocation(requested_bytes))
                })
            }
            ExactKeyIndexBackend::Dense { slots, overflow } => {
                let slot =
                    dense_slot(query.exact_key_fingerprint(), slots.len()).ok_or_else(|| {
                        ExactStoreError::Store(StoreError::new(StoreErrorCode::KeyMismatch))
                    })?;
                let entry = slots.get_mut(slot).ok_or_else(|| {
                    ExactStoreError::Store(StoreError::new(StoreErrorCode::KeyMismatch))
                })?;
                if *entry == 0 {
                    *entry = handle.checked_add(1).ok_or_else(|| {
                        ExactStoreError::Store(StoreError::new(StoreErrorCode::IdOverflow))
                    })?;
                    Ok(true)
                } else {
                    let fingerprint = Fingerprint(query.exact_key_fingerprint());
                    if let Some(bucket) = overflow.get_mut(&fingerprint) {
                        bucket.try_reserve(1).map_err(|_| {
                            ExactStoreError::Store(StoreError::allocation(
                                bucket
                                    .len()
                                    .saturating_add(1)
                                    .saturating_mul(std::mem::size_of::<usize>()),
                            ))
                        })?;
                        bucket.push(handle);
                    } else {
                        overflow.try_reserve(1).map_err(|_| {
                            ExactStoreError::Store(StoreError::allocation(
                                overflow.len().saturating_add(1).saturating_mul(
                                    std::mem::size_of::<(Fingerprint, Vec<usize>)>(),
                                ),
                            ))
                        })?;
                        let mut bucket = Vec::new();
                        bucket.try_reserve_exact(1).map_err(|_| {
                            ExactStoreError::Store(StoreError::allocation(
                                std::mem::size_of::<usize>(),
                            ))
                        })?;
                        bucket.push(handle);
                        overflow.insert(fingerprint, bucket);
                    }
                    Ok(true)
                }
            }
        }
    }
}

fn dense_slot(fingerprint: u64, domain_size: usize) -> Option<usize> {
    (domain_size != 0)
        .then(|| usize::try_from(fingerprint % u64::try_from(domain_size).ok()?).ok())
        .flatten()
}

/// In-memory exact state store with stable discovery-order identifiers.
///
/// Keys and first predecessors are retained once in parallel compact arrays.
/// The index stores only hashes and handles; exact borrowed key equality
/// resolves every collision. The configured maximum is a physical state
/// capacity bound. No state or predecessor is published until all required
/// storage growth has succeeded.
#[derive(Debug)]
pub struct ExactStateStore<K> {
    keys: Vec<K>,
    predecessors: Vec<PredecessorRecord>,
    predecessor_details: Vec<(usize, PredecessorDetails)>,
    index: ExactKeyIndex,
    max_states: usize,
    owner: u64,
    next_root_ordinal: u64,
    relation: Option<fsl_eval::simulation::runtime_contract::BorrowedRelationKey>,
}

impl<K> ExactStateStore<K> {
    /// Create an empty store with a maximum number of distinct states.
    #[must_use]
    pub fn new(max_states: usize) -> Self {
        Self {
            keys: Vec::new(),
            predecessors: Vec::new(),
            predecessor_details: Vec::new(),
            index: ExactKeyIndex::default(),
            max_states,
            owner: next_store_owner(),
            next_root_ordinal: 0,
            relation: None,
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
        store.index = ExactKeyIndex::dense(domain_size)?;
        Ok(store)
    }

    /// Number of states in discovery order.
    #[must_use]
    pub fn len(&self) -> usize {
        self.keys.len()
    }

    /// Whether the store contains no states.
    #[must_use]
    pub fn is_empty(&self) -> bool {
        self.keys.is_empty()
    }

    /// Maximum number of distinct states accepted by this store.
    #[must_use]
    pub const fn max_states(&self) -> usize {
        self.max_states
    }

    /// Bytes held by the store's allocated arrays, excluding allocations
    /// owned by key payloads and allocator metadata.
    #[must_use]
    pub fn retained_capacity_bytes(&self) -> usize {
        self.keys
            .capacity()
            .saturating_mul(std::mem::size_of::<K>())
            .saturating_add(
                self.predecessors
                    .capacity()
                    .saturating_mul(std::mem::size_of::<PredecessorRecord>()),
            )
            .saturating_add(
                self.predecessor_details
                    .capacity()
                    .saturating_mul(std::mem::size_of::<(usize, PredecessorDetails)>()),
            )
            .saturating_add(self.index.retained_capacity_bytes())
    }

    /// Allocated bytes per retained state, including spare capacity.
    #[must_use]
    pub fn retained_capacity_bytes_per_state(&self) -> Option<usize> {
        (!self.keys.is_empty()).then(|| self.retained_capacity_bytes() / self.keys.len())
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

    /// Inline predecessor bytes for each allocated position. Exceptional
    /// provenance and noncompact occurrences are measured in the sidecar.
    pub const fn predecessor_record_bytes(&self) -> usize {
        std::mem::size_of::<PredecessorRecord>()
    }

    /// Stable discovery position after checking that this store owns the ID.
    pub fn discovery_ordinal(&self, id: StoreProductStateId) -> Result<usize, StoreError> {
        self.validate_id(id)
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
        if self.keys[index].borrow() != parent_key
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
        if id.owner() != self.owner || id.index() >= self.keys.len() {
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
        .map_err(into_store_error)
    }

    /// Find a state by hashing a borrowed projection and comparing it with
    /// retained keys through the caller-owned complete-identity predicate.
    /// The projection stays borrowed; it is never materialized for lookup.
    #[implements("FR-1097-AC-8")]
    pub fn lookup_by<Q: ExactKeyFingerprint + ?Sized, E>(
        &self,
        query: &Q,
        mut matches: impl FnMut(&K, &Q) -> Result<bool, E>,
    ) -> Result<Option<StoreProductStateId>, ExactStoreError<E>>
    where
        K: ExactKeyFingerprint,
    {
        Ok(self
            .index
            .get_by(
                query,
                |index| self.keys.get(index),
                |stored, query| matches(stored, query),
            )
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
            .index
            .get_by(
                query,
                |index| self.keys.get(index),
                |stored, query| matches(stored, query),
            )
            .map_err(ExactStoreError::Projection)?
        {
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        self.keys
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
        K: Borrow<Q> + Eq + ExactKeyFingerprint,
        Q: Eq + ExactKeyFingerprint + ?Sized,
    {
        let next_ordinal = self
            .next_root_ordinal
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        if let Some(index) = self
            .index
            .get_by(
                candidate,
                |index| self.keys.get(index),
                |stored, query| Ok::<_, Infallible>(stored.borrow() == query),
            )
            .map_err(|never: Infallible| match never {})?
        {
            self.next_root_ordinal = next_ordinal;
            return Ok(Insertion::Existing(self.id(index)));
        }
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let key = build_key()?;
        if key.borrow() != candidate
            || key.exact_key_fingerprint() != candidate.exact_key_fingerprint()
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
        if let PredecessorRecord::Step { parent } | PredecessorRecord::GeneralStep { parent, .. } =
            predecessor.record()
        {
            if *parent >= self.keys.len() {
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

    fn details_for(&self, index: usize) -> Option<&PredecessorDetails> {
        self.predecessor_details
            .binary_search_by_key(&index, |(held, _)| *held)
            .ok()
            .and_then(|position| self.predecessor_details.get(position))
            .map(|(_, details)| details)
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
            record: PredecessorRecord::Step { parent },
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
        K: Eq + ExactKeyFingerprint,
    {
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound));
        }
        let next_len = self
            .keys
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = self.id(self.keys.len());
        self.keys
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<K>()))?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let keys = &self.keys;
        let inserted = self
            .index
            .try_insert_by(
                &key,
                id.index(),
                |index| keys.get(index),
                |stored, query| Ok::<_, Infallible>(stored == query),
            )
            .map_err(into_store_error)?;
        if !inserted {
            let existing = self
                .index
                .get_by(
                    &key,
                    |index| keys.get(index),
                    |stored, query| Ok::<_, Infallible>(stored == query),
                )
                .map_err(|never: Infallible| match never {})?
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            return Ok(Insertion::Existing(self.id(existing)));
        }
        self.keys.push(key);
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.keys.len(), next_len);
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
        if self.keys.len() >= self.max_states {
            return Err(StoreError::new(StoreErrorCode::Bound).into());
        }
        let next_len = self
            .keys
            .len()
            .checked_add(1)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let id = self.id(self.keys.len());
        self.keys
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<K>()))?;
        self.predecessors
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<PredecessorRecord>()))?;
        if predecessor.details.is_some() {
            self.predecessor_details.try_reserve(1).map_err(|_| {
                StoreError::allocation(std::mem::size_of::<(usize, PredecessorDetails)>())
            })?;
        }
        let keys = &self.keys;
        if key.exact_key_fingerprint() != query.exact_key_fingerprint() {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch).into());
        }
        let inserted = self.index.try_insert_by(
            query,
            id.index(),
            |index| keys.get(index),
            |stored, query| matches(stored, query),
        )?;
        if !inserted {
            let existing = self
                .index
                .get_by(
                    query,
                    |index| keys.get(index),
                    |stored, query| matches(stored, query),
                )
                .map_err(ExactStoreError::Projection)?
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            return Ok(Insertion::Existing(self.id(existing)));
        }
        self.keys.push(key);
        self.predecessors.push(predecessor.record);
        if let Some(details) = predecessor.details {
            self.predecessor_details.push((id.index(), details));
        }
        debug_assert_eq!(self.keys.len(), next_len);
        Ok(Insertion::New(id))
    }
}

#[implements("FR-1097-AC-8")]
impl<K: Eq + ExactKeyFingerprint> StateStore<K> for ExactStateStore<K> {
    fn lookup<Q>(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError>
    where
        K: Borrow<Q>,
        Q: Eq + ExactKeyFingerprint + ?Sized,
    {
        Ok(self
            .index
            .get_by(
                key,
                |index| self.keys.get(index),
                |stored, query| Ok::<_, Infallible>(stored.borrow() == query),
            )
            .map_err(|never: Infallible| match never {})?
            .map(|index| self.id(index)))
    }

    fn insert(&mut self, key: K, predecessor: Predecessor) -> Result<Insertion, StoreError> {
        self.validate_predecessor(&predecessor)?;
        if let Some(id) = self
            .index
            .get_by(
                &key,
                |index| self.keys.get(index),
                |stored, query| Ok::<_, Infallible>(stored == query),
            )
            .map_err(|never: Infallible| match never {})?
            .map(|index| self.id(index))
        {
            self.advance_root(predecessor.record());
            return Ok(Insertion::Existing(id));
        }
        let record = predecessor.record().clone();
        let insertion = self.insert_new(key, predecessor)?;
        self.advance_root(&record);
        Ok(insertion)
    }

    fn with_key<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&K) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_id(id)?;
        self.keys
            .get(index)
            .map(visit)
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError> {
        let index = self.validate_id(id)?;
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
        mut visit: impl FnMut(StoreProductStateId, &K, &PredecessorView<'_>) -> Result<(), StoreError>,
    ) -> Result<(), StoreError> {
        for index in 0..self.keys.len() {
            let key = self
                .keys
                .get(index)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            let predecessor = self
                .predecessors
                .get(index)
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            visit(
                self.id(index),
                key,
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

#[implements("FR-1097-AC-8")]
impl<K, Q> CandidateDiscovery<K, Q> for ExactStateStore<K>
where
    K: Borrow<Q> + Eq + ExactKeyFingerprint,
    Q: Eq + ExactKeyFingerprint + ?Sized,
{
    fn discover(
        &mut self,
        key: &Q,
        retain: impl FnOnce() -> Result<(K, Predecessor), StoreError>,
    ) -> Result<Insertion, StoreError> {
        self.discover_with(
            key,
            |stored, query| Ok::<_, Infallible>(stored.borrow() == query),
            |_| retain(),
        )
        .map_err(into_store_error)
    }

    fn lookup_projection(&self, key: &Q) -> Result<Option<StoreProductStateId>, StoreError> {
        self.lookup_by(key, |stored, query| {
            Ok::<_, Infallible>(stored.borrow() == query)
        })
        .map_err(into_store_error)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    struct FingerprintedKey {
        bytes: Vec<u8>,
        fingerprint: u64,
    }

    impl ExactKeyFingerprint for FingerprintedKey {
        fn exact_key_fingerprint(&self) -> u64 {
            self.fingerprint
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
            .visit(|id, key, predecessor| {
                let Some(ordinal) = predecessor.root_ordinal() else {
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                };
                visited.push((id, key.clone(), ordinal.0));
                Ok(())
            })
            .unwrap();
        assert_eq!(
            visited,
            vec![(alpha, b"alpha".to_vec(), 0), (beta, b"beta".to_vec(), 1)]
        );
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
            u64::from(self.0)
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
            left.with_key(right_root, |_| ()).unwrap_err().code,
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
            self.0.exact_key_fingerprint()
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
            store.lookup_by(&probe, |stored, query| Ok::<_, Infallible>(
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
            self.0.exact_key_fingerprint() ^ 1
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
            store.lookup_by(&first[..], |stored, query| Ok::<_, Infallible>(
                stored.as_slice() == query
            )),
            Ok(Some(first_id))
        );
        assert_eq!(
            store.lookup_by(&second[..], |stored, query| Ok::<_, Infallible>(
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
                .visit(|_, key, predecessor| {
                    let root = predecessor.root_ordinal().map(|ordinal| ordinal.0);
                    let parent = predecessor
                        .step()
                        .map(|step| store.discovery_ordinal(step.parent).unwrap());
                    rows.push((key.clone(), root, parent));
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
            StateKeyIndex::<std::collections::hash_map::RandomState>::index_entry_size_bytes(),
            StateKeyIndex::<std::collections::hash_map::RandomState>::slot_entry_size_bytes(),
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
                    store.index.capacity(),
                );
                if let Some(rss_kib) = rss_kib {
                    previous_rss = Some((count, rss_kib));
                }
            }
        }
    }
}
