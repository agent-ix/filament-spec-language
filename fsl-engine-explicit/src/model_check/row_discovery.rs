// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, RootOrdinal, StoreError, StoreErrorCode, StoreProductStateId,
};
pub use fsl_engine_kernel::model_check::store::PreparedProductCommit;
use fsl_engine_kernel::model_check::store::{
    ExactKeyBackend, ExactStateStore, MemoryBackend, TypedDiscovery, TypedExactKeyBackend,
    TypedRootDiscovery,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, PackedLayout, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{
    BorrowedRelationKey, ObservationContext, PreparedOriginReservation, RetainedOriginPublisher,
    RetainedRowOrigins, StepRef,
};
use fsl_eval_kernel::model_check::ordered_frontier::DiscoveryFrontier;
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, ModelRowReservation, ModelRowSlot,
    ModelRowSourceWitness, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};
use fsl_foundation::native_execution_limits::NativeExecutionBudget;
use fsl_replay_base::model_check::fingerprint::FingerprintOptions;
use ix_trace_rs::implements;
use std::collections::HashMap;
use std::sync::{Arc, Mutex, RwLock};

mod admission;
pub use admission::{
    CheckedProductPublisher, CompositeDiscoveryStore, CompositeRowKey, PreparedRootBatch,
    PreparedStepPublisher, ProductRootPublisher,
};
use admission::{FingerprintMembership, OrdinaryProbe};

/// Failure from row ownership, exact discovery, producer custody, or a miss hook.
#[derive(Debug)]
pub enum DiscoveryError<E> {
    /// C2 store or C1 row ownership failed.
    Store(StoreError),
    /// C1 row ownership or retention failed.
    Row(ModelRowError),
    /// The producer could not retain the emitted step's reference origins.
    Projection(RowKeyExpansionError),
    /// The caller's typed miss hook failed before publication.
    Callback(E),
    /// The next distinct row would exceed the item's retained-state allowance.
    RetainedBytes { limit: u64 },
    /// Publication was cancelled after staging and before the commit point.
    Cancelled(fsl_foundation::stop_record::StopRecord),
}

/// One layout-bound owner for product rows. Row equality remains the C1
/// layout's semantic comparison, including resolution through each arena's
/// own canonical payload segments.
pub struct ProductRows {
    layout: triomphe::Arc<PackedLayout>,
    arenas: Mutex<Vec<Arc<RwLock<ModelRowArena>>>>,
    row_arenas: Mutex<HashMap<ModelRowId, Arc<RwLock<ModelRowArena>>>>,
    segment_arenas: Mutex<HashMap<u64, Arc<RwLock<ModelRowArena>>>>,
}

/// Origin custody prepared for one C2 miss. A relation without graph-origin
/// binding keeps the authenticated token directly; a graph-bound relation
/// reserves its publisher ordinal until the C2 commit point.
pub(super) enum PreparedOrigins<'a> {
    Bound(PreparedOriginReservation<'a>),
    Unbound(RetainedRowOrigins),
}

impl PreparedOrigins<'_> {
    fn commit(self) -> RetainedRowOrigins {
        match self {
            Self::Bound(reservation) => reservation.commit(),
            Self::Unbound(origins) => origins,
        }
    }
}

#[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
fn prepare_root_origins<'a>(
    publisher: &'a mut Option<RetainedOriginPublisher>,
    root: &AdmittedRoot<'_>,
    source: ModelRowSourceWitness<'_>,
) -> Result<PreparedOrigins<'a>, StoreError> {
    match publisher {
        Some(publisher) => publisher
            .prepare_root(root, source)
            .map(PreparedOrigins::Bound)
            .map_err(|_| StoreError::new(StoreErrorCode::UnknownId)),
        None => Ok(PreparedOrigins::Unbound(root.retain_origins())),
    }
}

#[implements("FR-1097-AC-7", "FR-1097-AC-9", "FR-1097-AC-10")]
fn prepare_step_origins<'a>(
    publisher: &'a mut Option<RetainedOriginPublisher>,
    step: StepRef<'_>,
    source: ModelRowSourceWitness<'_>,
    failure: &mut Option<RowKeyExpansionError>,
) -> Result<PreparedOrigins<'a>, StoreError> {
    let broken = || StoreError::new(StoreErrorCode::UnknownId);
    match publisher {
        Some(publisher) => publisher
            .prepare_step(step, source)
            .map(PreparedOrigins::Bound)
            .map_err(|error| {
                *failure = Some(error.into());
                broken()
            }),
        None => step
            .retain_origins()
            .map(PreparedOrigins::Unbound)
            .map_err(|error| {
                *failure = Some(error.into());
                broken()
            }),
    }
}

#[implements("FR-1097-AC-7", "FR-1097-AC-10")]
fn prepare_alias_origins<'a>(
    publisher: &'a mut Option<RetainedOriginPublisher>,
    parent: &ObservationContext<'_>,
    retained: &RetainedRowOrigins,
) -> Result<PreparedOrigins<'a>, StoreError> {
    match publisher {
        Some(publisher) => publisher
            .prepare_alias(parent)
            .map(PreparedOrigins::Bound)
            .map_err(|_| StoreError::new(StoreErrorCode::UnknownId)),
        None => Ok(PreparedOrigins::Unbound(retained.clone())),
    }
}

pub(super) fn reserve_c1_sidecars(
    c2_len: usize,
    id: StoreProductStateId,
    row_ids: &mut Vec<ModelRowId>,
    origins: &mut Vec<RetainedRowOrigins>,
) -> Result<(), StoreError> {
    if c2_len != row_ids.len() || row_ids.len() != origins.len() || id.index() != row_ids.len() {
        return Err(StoreError::new(StoreErrorCode::KeyMismatch));
    }
    row_ids
        .try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
    origins
        .try_reserve(1)
        .map_err(|_| StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>()))?;
    Ok(())
}

pub(super) fn commit_c1_sidecars(
    id: StoreProductStateId,
    row_id: ModelRowId,
    prepared: PreparedOrigins<'_>,
    row_ids: &mut Vec<ModelRowId>,
    origins: &mut Vec<RetainedRowOrigins>,
) {
    debug_assert_eq!(id.index(), row_ids.len());
    debug_assert_eq!(row_ids.len(), origins.len());
    row_ids.push(row_id);
    origins.push(prepared.commit());
}

/// Couples C1 origin/row custody with the caller's already-prepared product
/// sidecar. C2 invokes this only at its infallible commit point.
pub(super) struct PreparedC1ProductCommit<'a, P> {
    product: P,
    new_row: Option<(ModelRowId, PreparedOrigins<'a>)>,
}

pub(super) enum CommittedC1Product<'a, T> {
    Existing(T),
    New {
        row_id: ModelRowId,
        origins: PreparedOrigins<'a>,
        output: T,
    },
}

impl<'a, P> PreparedC1ProductCommit<'a, P> {
    pub(super) fn existing(product: P) -> Self {
        Self {
            product,
            new_row: None,
        }
    }

    pub(super) fn new(product: P, row_id: ModelRowId, prepared: PreparedOrigins<'a>) -> Self {
        Self {
            product,
            new_row: Some((row_id, prepared)),
        }
    }
}

impl<'a, P: PreparedProductCommit> PreparedProductCommit for PreparedC1ProductCommit<'a, P> {
    type Output = CommittedC1Product<'a, P::Output>;

    fn commit(self, id: StoreProductStateId) -> Self::Output {
        if let Some((row_id, prepared)) = self.new_row {
            CommittedC1Product::New {
                row_id,
                origins: prepared,
                output: self.product.commit(id),
            }
        } else {
            CommittedC1Product::Existing(self.product.commit(id))
        }
    }
}

impl ProductRows {
    /// Create an owner bound to the producer's immutable packed layout.
    pub fn new(layout: triomphe::Arc<PackedLayout>) -> Self {
        Self {
            layout,
            arenas: Mutex::new(Vec::new()),
            row_arenas: Mutex::new(HashMap::new()),
            segment_arenas: Mutex::new(HashMap::new()),
        }
    }

    fn arena_for_row(&self, id: ModelRowId) -> Result<Arc<RwLock<ModelRowArena>>, ModelRowError> {
        self.row_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .get(&id)
            .cloned()
            .ok_or(ModelRowError::UnknownRow)
    }

    /// Probe exact C1 equality with the existing arena indexes.
    #[implements("FR-1097-AC-7")]
    fn lookup(&self, row: RowRef<'_>) -> Result<Option<ModelRowId>, ModelRowError> {
        Ok(self.lookup_source(row)?.map(|source| source.id()))
    }

    #[implements("FR-1097-AC-7")]
    fn lookup_source<'row>(
        &self,
        row: RowRef<'row>,
    ) -> Result<Option<ModelRowSourceWitness<'row>>, ModelRowError> {
        if row.schema() != self.layout.row_schema() {
            return Err(ModelRowError::WrongSchema);
        }
        row.check_publication()?;
        let arenas = self.arenas.lock().map_err(|_| ModelRowError::UnknownRow)?;
        for arena in arenas.iter() {
            let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
            if let Some(source) = owner.find_source(row)? {
                return Ok(Some(source));
            }
        }
        Ok(None)
    }

    /// Lend a prospective row ID for exact admission. The publisher stages
    /// the row during admission and returns it for commit after publication.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    fn reserve_admitted<'row, T, E>(
        &self,
        row: RowRef<'row>,
        publish: impl for<'arena> FnOnce(
            ModelRowSlot<'arena, 'row>,
        ) -> Result<(ModelRowReservation<'arena>, T), E>,
    ) -> Result<Result<T, E>, ModelRowError> {
        if row.schema() != self.layout.row_schema() {
            return Err(ModelRowError::WrongSchema);
        }
        let mut arenas = self.arenas.lock().map_err(|_| ModelRowError::UnknownRow)?;
        for arena in arenas.iter() {
            if let Ok(mut owner) = arena.try_write() {
                return self.publish_reserved(arena, &mut owner, row, publish);
            }
        }
        arenas
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        let arena = Arc::new(RwLock::new(ModelRowArena::try_new()?));
        let result = {
            let mut owner = arena.write().map_err(|_| ModelRowError::UnknownRow)?;
            self.publish_reserved(&arena, &mut owner, row, publish)?
        };
        if result.is_ok() {
            arenas.push(arena);
        }
        Ok(result)
    }

    #[implements("FR-1097-AC-8", "FR-203-AC-14")]
    fn publish_reserved<'row, T, E>(
        &self,
        arena: &Arc<RwLock<ModelRowArena>>,
        owner: &mut ModelRowArena,
        row: RowRef<'row>,
        publish: impl for<'arena> FnOnce(
            ModelRowSlot<'arena, 'row>,
        ) -> Result<(ModelRowReservation<'arena>, T), E>,
    ) -> Result<Result<T, E>, ModelRowError> {
        let mut rows = self
            .row_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?;
        let mut segments = self
            .segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?;
        rows.try_reserve(1).map_err(|_| ModelRowError::Allocation)?;
        segments
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        let (reservation, result) = match publish(owner.reserve_row_slot(row)?) {
            Ok(published) => published,
            Err(error) => return Ok(Err(error)),
        };
        let id = reservation.commit();
        rows.insert(id, Arc::clone(arena));
        segments.insert(id.owner_id(), Arc::clone(arena));
        Ok(Ok(result))
    }

    #[implements("FR-1097-AC-7", "FR-1097-AC-8")]
    fn intern_admitted(&self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        self.reserve_admitted(row, |slot| {
            let id = slot.id();
            Ok((slot.stage()?, id))
        })?
    }

    fn intern_append(&self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        match self.lookup(row)? {
            Some(id) => Ok(id),
            None => self.intern_admitted(row),
        }
    }

    fn with_row<R>(
        &self,
        id: ModelRowId,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        let arena = self.arena_for_row(id)?;
        let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
        owner.row(id).map(visit)
    }

    fn with_pinned_row<R>(
        &self,
        id: ModelRowId,
        visit: impl FnOnce(&ModelRowArena, RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        let arena = self.arena_for_row(id)?;
        let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
        let row = owner.row(id)?;
        Ok(visit(&owner, row))
    }

    /// Check a producer loan against the row already attached to this ID.
    fn matches_row(&self, id: &ModelRowId, row: RowRef<'_>) -> Result<bool, ModelRowError> {
        self.with_row(*id, |retained| {
            self.layout.equivalent_rows(retained, &self.layout, row)
        })?
        .map_err(|_| ModelRowError::WrongSchema)
    }
}

impl CanonicalSegments for ProductRows {
    fn with_segment<R>(
        &self,
        location: SegmentSlice,
        visit: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError> {
        let arena = self
            .segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .get(&location.segment().owner())
            .cloned()
            .ok_or(ModelRowError::WrongOwner)?;
        let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
        owner.with_segment(location, visit)
    }

    fn intern_value(&mut self, value: ValueRef<'_>) -> Result<SegmentSlice, ModelRowError> {
        let arenas = self
            .arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .clone();
        for arena in arenas {
            if let Ok(mut owner) = arena.try_write() {
                self.segment_arenas
                    .lock()
                    .map_err(|_| ModelRowError::UnknownRow)?
                    .try_reserve(1)
                    .map_err(|_| ModelRowError::Allocation)?;
                let location = owner.intern_value(value)?;
                let owner_id = owner.owner_id();
                drop(owner);
                self.segment_arenas
                    .lock()
                    .map_err(|_| ModelRowError::UnknownRow)?
                    .insert(owner_id, Arc::clone(&arena));
                return Ok(location);
            }
        }
        let mut owner = ModelRowArena::try_new()?;
        self.segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        self.arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        let location = owner.intern_value(value)?;
        let owner_id = owner.owner_id();
        let arena = Arc::new(RwLock::new(owner));
        self.segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .insert(owner_id, arena);
        // Registration is complete before the arena becomes visible to row
        // insertion, so no retained value can be orphaned by a later reserve.
        let arena = self
            .segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .get(&owner_id)
            .cloned()
            .ok_or(ModelRowError::WrongOwner)?;
        self.arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .push(arena);
        Ok(location)
    }
}

impl SchemaRows for ProductRows {
    fn schema(&self) -> RowSchema {
        self.layout.row_schema()
    }

    fn intern_row(&mut self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        if row.schema() != self.schema() {
            return Err(ModelRowError::WrongSchema);
        }
        self.intern_append(row)
    }

    fn with_row_view<R>(
        &self,
        id: &ModelRowId,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        self.with_row(*id, visit)
    }

    fn equivalent(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        self.with_row(*left, |left| {
            other.with_row(*right, |right| {
                self.layout.equivalent_rows(left, &other.layout, right)
            })
        })??
        .map_err(|_| ModelRowError::WrongSchema)
    }
}

/// Share one C2 discovery/FIFO owner with C1 row custody. Ordinary positions
/// use the complete C1 row identity; composite consumers may add typed state.
pub struct ProductDiscoveryStore<
    'relation,
    'system,
    'model,
    B = MemoryBackend<Vec<u8>>,
    K = Vec<u8>,
> {
    store: ExactStateStore<K, B>,
    rows: ProductRows,
    row_ids: Vec<ModelRowId>,
    origins: Vec<RetainedRowOrigins>,
    allowance: Option<RetainedAllowance>,
    relation: BorrowedRelationKey,
    producer: &'relation BorrowedRelation<'system, 'model>,
    origin_publisher: Option<RetainedOriginPublisher>,
    fingerprint: Option<FingerprintMembership>,
    native_budget: Option<&'relation NativeExecutionBudget>,
}

impl<'relation, 'system, 'model> ProductDiscoveryStore<'relation, 'system, 'model> {
    /// Bind row and discovery ownership to the same prepared relation.
    pub fn new(producer: &'relation BorrowedRelation<'system, 'model>, max_states: usize) -> Self {
        Self::with_backend(producer, max_states, MemoryBackend::new(), None)
    }
}

impl<'relation, 'system, 'model, B: ExactKeyBackend<K>, K>
    ProductDiscoveryStore<'relation, 'system, 'model, B, K>
{
    /// Bind the prepared row producer to one shared C2 storage backend.
    pub fn with_backend(
        producer: &'relation BorrowedRelation<'system, 'model>,
        max_states: usize,
        backend: B,
        spill_memory_ceiling_bytes: Option<u64>,
    ) -> Self {
        let relation = producer.discovery_key();
        let origin_publisher = producer.graph_origin_publisher();
        let mut store = ExactStateStore::for_relation_with_backend(max_states, backend, relation);
        store.start_queue(spill_memory_ceiling_bytes);
        Self {
            store,
            rows: ProductRows::new(producer.packed_layout().clone()),
            row_ids: Vec::new(),
            origins: Vec::new(),
            allowance: None,
            relation,
            producer,
            origin_publisher,
            fingerprint: None,
            native_budget: None,
        }
    }

    /// Reserve one producer-root ordinal for a zero-to-many root branch batch.
    /// Every branch from the same authenticated `AdmittedRoot` must publish
    /// with this ordinal so C2 predecessor history retains the source root,
    /// rather than the number of product branches emitted from it.
    pub fn begin_root_batch(&mut self) -> Result<RootOrdinal, StoreError>
    where
        B: TypedExactKeyBackend<K>,
    {
        self.store.begin_root_batch()
    }

    /// Apply the per-item logical retained-state allowance to this empty store.
    pub(crate) fn with_retained_limit(mut self, limit: u64) -> Self {
        self.allowance = Some(RetainedAllowance { limit, used: 0 });
        self
    }
}

impl<'relation, 'system, 'model, B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>>
    ProductDiscoveryStore<'relation, 'system, 'model, B>
{
    /// Select explicit approximate identity before ordinary root admission.
    #[implements("FR-126-AC-33")]
    pub(crate) fn with_fingerprint(mut self, options: Option<FingerprintOptions>) -> Self {
        self.fingerprint = options.map(FingerprintMembership::new);
        self
    }

    /// Bind the request's native admission ledger to root and fingerprint probes.
    pub(crate) fn with_native_budget(mut self, budget: &'relation NativeExecutionBudget) -> Self {
        self.native_budget = Some(budget);
        self
    }

    /// Count completed fingerprint inputs, including hits and admission refusals.
    pub(crate) fn fingerprint_key_inputs(&self) -> u64 {
        self.fingerprint
            .as_ref()
            .map_or(0, FingerprintMembership::inputs)
    }

    /// Discover a root and prepare typed caller data only on an exact miss.
    /// The callback runs before C2 publication; its payload is returned only
    /// when the root is newly published, so the caller can commit sidecars.
    #[implements("FR-126-AC-33", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn discover_root<T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        self.check_root(&root).map_err(DiscoveryError::Store)?;
        let row = root.row();
        if row.schema() != self.rows.layout.row_schema() {
            return Err(DiscoveryError::Row(ModelRowError::WrongSchema));
        }
        let probe = OrdinaryProbe::lookup(
            &mut self.fingerprint,
            &self.rows,
            &self.store,
            self.producer,
            row,
            self.native_budget,
            ctx,
        )?;
        let mut callback_error = None;
        let mut retained_limit = None;
        let mut charge = 0;
        let mut row_error = None;
        let mut cancelled = None;

        let discovered = if let Some(fingerprint) = probe.hit_fingerprint() {
            // A retained candidate must hit C2 without allocating sidecars.
            let row_ids = &self.row_ids;
            let digests = &self.fingerprint;
            let store = &mut self.store;
            store.discover_root_by_fingerprint(
                fingerprint,
                |id| probe.matches(id, row_ids, digests),
                |_, _ordinal| Err(StoreError::new(StoreErrorCode::KeyMismatch)),
            )
        } else {
            ensure_slot(&self.store)?;
            let rows = &self.rows;
            let row_ids = &mut self.row_ids;
            let origins = &mut self.origins;
            let allowance = &mut self.allowance;
            let digests = &mut self.fingerprint;
            let store = &mut self.store;
            let origin_publisher = &mut self.origin_publisher;
            let c2_len = store.backend_len();
            let result = rows.reserve_admitted(row, |slot| {
                let provisional_row_id = slot.id();
                let fingerprint = probe.vacant_fingerprint(provisional_row_id);
                let discovered = store.discover_root_by_fingerprint(
                    fingerprint,
                    |_| false,
                    |id, _ordinal| {
                        reserve_c1_sidecars(c2_len, id, row_ids, origins)?;
                        charge = probe.reserve_retention(
                            digests,
                            row,
                            allowance,
                            &mut retained_limit,
                        )?;
                        let root_origins =
                            prepare_root_origins(origin_publisher, &root, slot.source_witness())?;
                        let payload = match retain(root, ctx) {
                            Ok(payload) => payload,
                            Err(error) => {
                                callback_error = Some(error);
                                return Err(StoreError::new(StoreErrorCode::UnknownId));
                            }
                        };
                        let reservation = slot.stage().map_err(|error| {
                            row_error = Some(error);
                            StoreError::new(StoreErrorCode::UnknownId)
                        })?;
                        if let Err(stop) = ctx.poll() {
                            cancelled = Some(*stop);
                            return Err(StoreError::new(StoreErrorCode::UnknownId));
                        }
                        Ok((reservation, (provisional_row_id, root_origins, payload)))
                    },
                )?;
                match discovered {
                    TypedRootDiscovery::New(id, ordinal, (reservation, result)) => {
                        Ok((reservation, TypedRootDiscovery::New(id, ordinal, result)))
                    }
                    TypedRootDiscovery::Existing(_) => {
                        Err(StoreError::new(StoreErrorCode::KeyMismatch))
                    }
                }
            });
            match result {
                Ok(inner) => inner,
                Err(error) => {
                    row_error = Some(error);
                    Err(StoreError::new(StoreErrorCode::UnknownId))
                }
            }
        };
        if let Some(error) = callback_error {
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(stop) = cancelled {
            return Err(DiscoveryError::Cancelled(stop));
        }
        if let Some(limit) = retained_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match discovered.map_err(DiscoveryError::Store)? {
            TypedRootDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            TypedRootDiscovery::New(id, _ordinal, (row_id, row_origins, payload)) => {
                commit_c1_sidecars(
                    id,
                    row_id,
                    row_origins,
                    &mut self.row_ids,
                    &mut self.origins,
                );
                probe.commit(&mut self.fingerprint);
                if let Some(allowance) = &mut self.allowance {
                    allowance.used = allowance.used.saturating_add(charge);
                }
                Ok(CheckedStepDiscovery::New(id, payload))
            }
        }
    }
}

impl<'relation, 'system, 'model, B: ExactKeyBackend<K>, K>
    ProductDiscoveryStore<'relation, 'system, 'model, B, K>
{
    fn check_root(&self, root: &AdmittedRoot<'_>) -> Result<(), StoreError> {
        if root.discovery_key() != self.relation {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        Ok(())
    }

    /// Lend one retained parent row, its producer context and a publisher
    /// scoped to that exact parent. The three loans expire together.
    pub fn with_parent<T, E>(
        &mut self,
        parent: StoreProductStateId,
        visit: impl for<'p> FnOnce(
            RowRef<'p>,
            ObservationContext<'p>,
            &mut ParentPublisher<'p, 'relation, 'system, 'model, B, K>,
        ) -> Result<T, E>,
    ) -> Result<T, DiscoveryError<E>> {
        let ordinal = self
            .store
            .discovery_ordinal(parent)
            .map_err(DiscoveryError::Store)?;
        let row_id = self.row_id(parent).map_err(DiscoveryError::Store)?;
        let origins = self
            .origins
            .get(ordinal)
            .cloned()
            .ok_or_else(|| DiscoveryError::Store(StoreError::new(StoreErrorCode::UnknownId)))?;
        let ProductDiscoveryStore {
            store,
            rows,
            row_ids,
            origins: retained_origins,
            allowance,
            relation: relation_key,
            producer: relation,
            origin_publisher,
            fingerprint,
            native_budget,
        } = self;
        let result = rows
            .with_pinned_row(row_id, |arena, parent_row| {
                let parent_ordinal = fsl_eval::simulation::NativeParentOrdinal(ordinal as u128);
                let context = if let Some(origin_publisher) = origin_publisher.as_ref() {
                    relation.context_with_bound_origins(
                        parent_ordinal,
                        arena,
                        row_id,
                        &origins,
                        origin_publisher,
                    )
                } else {
                    relation.context_with_origins(parent_ordinal, parent_row, &origins)
                }
                .map_err(DiscoveryError::Projection)?;
                let mut publisher = ParentPublisher {
                    store,
                    rows,
                    row_ids,
                    origins: retained_origins,
                    allowance,
                    relation: *relation_key,
                    producer: relation,
                    origin_publisher,
                    fingerprint,
                    native_budget: *native_budget,
                    parent,
                    parent_row,
                    parent_context: context,
                };
                visit(parent_row, context, &mut publisher).map_err(DiscoveryError::Callback)
            })
            .map_err(DiscoveryError::Row)?;
        result
    }

    /// Resolve a C2 product ID to its owner-scoped C1 row handle.
    pub fn row_id(&self, id: StoreProductStateId) -> Result<ModelRowId, StoreError> {
        let ordinal = self.store.discovery_ordinal(id)?;
        self.row_ids
            .get(ordinal)
            .copied()
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    /// Lend the C1 row attached to an actual C2 discovery for witness output.
    #[implements("FR-1097-AC-8")]
    pub(crate) fn with_retained_row<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, StoreError> {
        self.rows
            .with_row(self.row_id(id)?, visit)
            .map_err(row_store_error)
    }

    /// Borrow the C2 store that owns the same selected discovery history.
    pub fn store(&self) -> &ExactStateStore<K, B> {
        &self.store
    }

    /// Admit guard-only discoveries into the same owner after the product
    /// frontier has drained, under the caller's existing sweep bound.
    #[implements("FR-196-AC-21", "FR-203-AC-14")]
    pub fn begin_guard_sweep(&mut self, additional: usize) -> Result<(), StoreError> {
        self.store.begin_guard_sweep(additional)
    }

    /// Finish storage for the same graph and frontier after settlement.
    pub fn close(&mut self) -> Result<(), StoreError> {
        self.store.close()
    }
}

impl<B: ExactKeyBackend<K>, K> DiscoveryFrontier for ProductDiscoveryStore<'_, '_, '_, B, K> {
    type Id = StoreProductStateId;
    type Error = StoreError;

    fn next_parent(&mut self) -> Result<Option<Self::Id>, Self::Error> {
        self.store.next_parent()
    }

    fn finish_parent(&mut self, parent: Self::Id) -> Result<(), Self::Error> {
        self.store.finish_parent(parent)
    }
}

/// Publication capability bound to one pinned parent row and C3 visit.
pub struct ParentPublisher<'p, 'r, 's, 'm, B = MemoryBackend<Vec<u8>>, K = Vec<u8>> {
    store: &'p mut ExactStateStore<K, B>,
    rows: &'p ProductRows,
    row_ids: &'p mut Vec<ModelRowId>,
    origins: &'p mut Vec<RetainedRowOrigins>,
    allowance: &'p mut Option<RetainedAllowance>,
    origin_publisher: &'p mut Option<RetainedOriginPublisher>,
    fingerprint: &'p mut Option<FingerprintMembership>,
    native_budget: Option<&'p NativeExecutionBudget>,
    relation: BorrowedRelationKey,
    producer: &'r BorrowedRelation<'s, 'm>,
    parent: StoreProductStateId,
    parent_row: RowRef<'p>,
    parent_context: ObservationContext<'p>,
}

impl<'p, 'r, 's, 'm, B, K> ParentPublisher<'p, 'r, 's, 'm, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
{
    /// Lend one authenticated step to a reusable typed-product publisher.
    /// The publisher can independently probe/admit each zero-to-many C5
    /// target emitted by this step while preserving the exact parent visit.
    pub fn with_prepared_step<T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(
            &mut PreparedStepPublisher<'_, '_, 'p, 'r, 's, 'm, B, K>,
            &mut EvalContext<'_>,
        ) -> Result<T, DiscoveryError<E>>,
    ) -> Result<T, DiscoveryError<E>> {
        if self.producer.discovery_key() != self.relation
            || !step.is_successor_of_context(&self.parent_context)
        {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let row = step.post_state();
        if row.schema() != self.rows.layout.row_schema() {
            return Err(DiscoveryError::Row(ModelRowError::WrongSchema));
        }
        let physical = self.rows.lookup_source(row).map_err(DiscoveryError::Row)?;
        let mut publisher = PreparedStepPublisher {
            parent: self,
            step,
            physical,
        };
        visit(&mut publisher, ctx)
    }
}

impl<'p, 'r, 's, 'm, B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>>
    ParentPublisher<'p, 'r, 's, 'm, B>
{
    /// Publish one successful step issued by the scoped parent visit.
    #[implements("FR-126-AC-33", "FR-1097-AC-8", "FR-203-AC-14")]
    pub fn discover_checked_step<T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        on_miss: impl FnOnce(StepRef<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        if self.producer.discovery_key() != self.relation {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        if !step.is_successor_of_context(&self.parent_context) {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let candidate_row = step.clone().post_state();
        if candidate_row.schema() != self.rows.layout.row_schema() {
            return Err(DiscoveryError::Row(ModelRowError::WrongSchema));
        }
        let probe = OrdinaryProbe::lookup(
            self.fingerprint,
            self.rows,
            self.store,
            self.producer,
            candidate_row,
            self.native_budget,
            ctx,
        )?;
        let mut callback_error = None;
        let mut origin_error = None;
        let mut retention_limit = None;
        let mut charge = 0;
        let mut row_error = None;
        let mut cancelled = None;
        let parent = self.parent;
        let parent_row = self.parent_row;

        let discovered = if let Some(fingerprint) = probe.hit_fingerprint() {
            let row_ids = &self.row_ids;
            let digests = &self.fingerprint;
            self.store.discover_step_by_fingerprint(
                fingerprint,
                parent,
                parent_row,
                step,
                |id| probe.matches(id, row_ids, digests),
                |_| Err(StoreError::new(StoreErrorCode::KeyMismatch)),
            )
        } else {
            ensure_slot(self.store)?;
            let rows = &self.rows;
            let row_ids = &mut self.row_ids;
            let retained_origins = &mut self.origins;
            let allowance = &mut self.allowance;
            let digests = &mut self.fingerprint;
            let store = &mut self.store;
            let origin_publisher = &mut self.origin_publisher;
            let c2_len = store.backend_len();
            let callback_step = step.clone();
            let origin_step = step.clone();
            let result = rows.reserve_admitted(candidate_row, |slot| {
                let provisional_row_id = slot.id();
                let fingerprint = probe.vacant_fingerprint(provisional_row_id);
                let discovered = store.discover_step_by_fingerprint(
                    fingerprint,
                    parent,
                    parent_row,
                    step,
                    |_| false,
                    |id| {
                        reserve_c1_sidecars(c2_len, id, row_ids, retained_origins)?;
                        charge = probe.reserve_retention(
                            digests,
                            candidate_row,
                            allowance,
                            &mut retention_limit,
                        )?;
                        let origins = prepare_step_origins(
                            origin_publisher,
                            origin_step,
                            slot.source_witness(),
                            &mut origin_error,
                        )?;
                        let payload = match on_miss(callback_step, ctx) {
                            Ok(payload) => payload,
                            Err(error) => {
                                callback_error = Some(error);
                                return Err(StoreError::new(StoreErrorCode::UnknownId));
                            }
                        };
                        let reservation = slot.stage().map_err(|error| {
                            row_error = Some(error);
                            StoreError::new(StoreErrorCode::UnknownId)
                        })?;
                        if let Err(stop) = ctx.poll() {
                            cancelled = Some(*stop);
                            return Err(StoreError::new(StoreErrorCode::UnknownId));
                        }
                        Ok((reservation, (provisional_row_id, origins, payload)))
                    },
                )?;
                match discovered {
                    TypedDiscovery::New(id, (reservation, result)) => {
                        Ok((reservation, TypedDiscovery::New(id, result)))
                    }
                    TypedDiscovery::Existing(_) => {
                        Err(StoreError::new(StoreErrorCode::KeyMismatch))
                    }
                }
            });
            match result {
                Ok(inner) => inner,
                Err(error) => {
                    row_error = Some(error);
                    Err(StoreError::new(StoreErrorCode::UnknownId))
                }
            }
        };
        if let Some(error) = callback_error {
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = origin_error {
            return Err(DiscoveryError::Projection(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(stop) = cancelled {
            return Err(DiscoveryError::Cancelled(stop));
        }
        if let Some(limit) = retention_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match discovered.map_err(DiscoveryError::Store)? {
            TypedDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            TypedDiscovery::New(id, (row_id, origins, payload)) => {
                commit_c1_sidecars(id, row_id, origins, &mut self.row_ids, &mut self.origins);
                probe.commit(self.fingerprint);
                if let Some(allowance) = self.allowance {
                    allowance.used = allowance.used.saturating_add(charge);
                }
                Ok(CheckedStepDiscovery::New(id, payload))
            }
        }
    }
}

struct RetainedAllowance {
    limit: u64,
    used: u64,
}

/// Stable index accelerator for the complete ordinary identity: one C1 row.
/// ProductRows lookup and the retained C1 handle remain authoritative.
fn row_id_fingerprint(row_id: ModelRowId) -> u64 {
    let mut value = row_id.owner_id() ^ row_id.offset().rotate_left(32);
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

/// Check only bytes newly retained by C1; no serialized key is stored.
fn check_row_retention(
    allowance: &Option<RetainedAllowance>,
    row: RowRef<'_>,
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    let row_bytes = row
        .retention_bytes()
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
    check_retained_charge(
        allowance,
        row_bytes
            .checked_add(super::check::EN1_STATE_OVERHEAD_BYTES)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?,
        denied,
    )
}

/// Charge a new C2 position that reuses an already retained C1 row.
fn check_position_retention(
    allowance: &Option<RetainedAllowance>,
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    check_retained_charge(allowance, super::check::EN1_STATE_OVERHEAD_BYTES, denied)
}

fn check_retained_charge(
    allowance: &Option<RetainedAllowance>,
    charge: u64,
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    let Some(allowance) = allowance else {
        return Ok(0);
    };
    if charge <= allowance.limit.saturating_sub(allowance.used) {
        Ok(charge)
    } else {
        *denied = Some(allowance.limit);
        Err(StoreError::new(StoreErrorCode::Bound))
    }
}

fn row_store_error(error: ModelRowError) -> StoreError {
    match error {
        ModelRowError::Allocation => StoreError::allocation(0),
        ModelRowError::OffsetOverflow => StoreError::new(StoreErrorCode::IdOverflow),
        _ => StoreError::new(StoreErrorCode::UnknownId),
    }
}

#[implements("FR-203-AC-14")]
fn ensure_slot<K, B: ExactKeyBackend<K>, E>(
    store: &ExactStateStore<K, B>,
) -> Result<(), DiscoveryError<E>> {
    if store.backend_len() >= store.max_states() {
        return Err(DiscoveryError::Store(StoreError::new(
            StoreErrorCode::Bound,
        )));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::counter::{self, CounterStarts as _};
    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
    };
    use fsl_eval::simulation::{test_route::with_ctx, ExpansionFailure, TransitionSystem};
    use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
    use ix_trace_rs::trace;

    struct PublishDuplicates<'publisher, 'p, 'r, 's, 'm> {
        publisher: &'publisher mut ParentPublisher<'p, 'r, 's, 'm>,
        misses: usize,
        published: Vec<StoreProductStateId>,
        observed: u64,
    }

    struct RejectWrongVisit<'publisher, 'p, 'r, 's, 'm> {
        publisher: &'publisher mut ParentPublisher<'p, 'r, 's, 'm>,
        rejected: usize,
        miss_calls: usize,
    }

    impl SuccessorSink for RejectWrongVisit<'_, '_, '_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                _ => return Ok(()),
            };
            let misses = &mut self.miss_calls;
            let result = self.publisher.discover_checked_step(step, ctx, |_, _| {
                *misses += 1;
                Ok::<_, ()>(())
            });
            assert!(matches!(result, Err(DiscoveryError::Store(_))));
            self.rejected += 1;
            Ok(())
        }
    }

    impl SuccessorSink for PublishDuplicates<'_, '_, '_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let step = match event {
                ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
                _ => return Ok(()),
            };
            let misses = &mut self.misses;
            let mut publish = |step: StepRef<'_>| {
                self.publisher
                    .discover_checked_step(step, ctx, |_, _| {
                        *misses += 1;
                        Ok::<_, ()>(())
                    })
                    .expect("producer step is admitted by its matching parent")
            };
            let first = publish(step.clone());
            let duplicate = publish(step);
            self.observed += 1;
            let id = match first {
                CheckedStepDiscovery::New(id, ()) => {
                    self.published.push(id);
                    id
                }
                CheckedStepDiscovery::Existing(id) => id,
            };
            assert!(matches!(duplicate, CheckedStepDiscovery::Existing(found) if found == id));
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-9")]
    fn explicit_row_discovery_deduplicates_real_root_and_step_loans() {
        row_discovery_deduplicates(None);
    }

    #[test]
    #[trace("FR-126-AC-33")]
    fn fingerprint_row_discovery_counts_authenticated_roots_and_steps() {
        let seed = FingerprintSeed::from_hex(&"dd".repeat(32)).expect("valid fingerprint seed");
        for bits in [FingerprintBits::Bits64, FingerprintBits::Bits128] {
            row_discovery_deduplicates(Some(FingerprintOptions { bits, seed }));
        }
    }

    fn row_discovery_deduplicates(fingerprint: Option<FingerprintOptions>) {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0), ("b", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a", "b"]);
        let system = with_ctx(|ctx| {
            ModelSystem::new(subject.simulation, ctx).expect("counter system admits")
        });

        with_ctx(|ctx| {
            let root_state = system
                .try_initial(ctx)
                .expect("initial states enumerate")
                .into_iter()
                .next()
                .expect("one initial state");
            let relation = system
                .borrowed_relation(&root_state, "Safe", ctx)
                .expect("borrowed relation prepares")
                .expect("counter rows are admissible");
            let mut store = ProductDiscoveryStore {
                store: ExactStateStore::for_relation_with_dense_domain(
                    8,
                    1,
                    relation.discovery_key(),
                )
                .expect("collision test store allocates"),
                rows: ProductRows::new(relation.packed_layout().clone()),
                row_ids: Vec::new(),
                origins: Vec::new(),
                allowance: None,
                relation: relation.discovery_key(),
                producer: &relation,
                origin_publisher: relation.graph_origin_publisher(),
                fingerprint: None,
                native_budget: None,
            }
            .with_fingerprint(fingerprint);
            let mut root_misses = 0;
            let root_id = relation
                .with_admitted_root(&root_state, ctx, |root, ctx| {
                    let discovery = store
                        .discover_root(root, ctx, |_, _| {
                            root_misses += 1;
                            Ok::<_, ()>(())
                        })
                        .expect("admitted root publishes");
                    let CheckedStepDiscovery::New(id, ()) = discovery else {
                        panic!("first root is a miss")
                    };
                    Ok::<_, RowKeyExpansionError>(id)
                })
                .expect("first root loan completes");
            assert_eq!(root_misses, 1);
            let root_origins = store.origins[0].clone();
            let mut step_misses = 0;
            let mut step_ids = Vec::new();
            let mut step_inputs = 0;
            store
                .with_parent(root_id, |row, context, publisher| {
                    let other_visit = relation
                        .context_with_origins(
                            fsl_eval::simulation::NativeParentOrdinal(0),
                            row,
                            &root_origins,
                        )
                        .expect("same retained row can be reopened for another visit");
                    let mut reject_wrong_visit = RejectWrongVisit {
                        publisher,
                        rejected: 0,
                        miss_calls: 0,
                    };
                    relation.expand(
                        row,
                        &other_visit,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut reject_wrong_visit,
                    )?;
                    assert!(reject_wrong_visit.rejected > 0);
                    assert_eq!(reject_wrong_visit.miss_calls, 0);
                    let publisher = reject_wrong_visit.publisher;

                    let mut sink = PublishDuplicates {
                        publisher,
                        misses: 0,
                        published: Vec::new(),
                        observed: 0,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    step_misses = sink.misses;
                    step_inputs = 2 * sink.observed;
                    step_ids.extend(sink.published);
                    Ok::<_, ExpansionFailure>(())
                })
                .expect("retained parent reopens after root loan ends");
            assert!(step_misses >= 2);
            assert!(step_ids.len() >= 2);
            for (left, right) in step_ids.iter().enumerate() {
                assert!(!step_ids[..left].contains(right), "new step IDs are unique");
            }
            let duplicate = relation
                .with_admitted_root(&root_state, ctx, |root, ctx| {
                    let discovery = store
                        .discover_root(root, ctx, |_, _| {
                            root_misses += 1;
                            Ok::<_, ()>(())
                        })
                        .expect("duplicate root lookup succeeds");
                    Ok::<_, RowKeyExpansionError>(discovery)
                })
                .expect("duplicate root loan completes");
            assert!(matches!(
                duplicate,
                CheckedStepDiscovery::Existing(found) if found == root_id
            ));
            assert_eq!(root_misses, 1, "duplicate root skips its miss hook");
            assert_eq!(
                store.fingerprint_key_inputs(),
                fingerprint.map_or(0, |_| 2 + step_inputs),
                "only authenticated roots and steps contribute fingerprint inputs",
            );
            let root_row_id = store.row_id(root_id).expect("root row mapping");
            assert_eq!(store.store().id_at(0).expect("first discovery id"), root_id);
            for (ordinal, step_id) in step_ids.iter().copied().enumerate() {
                assert_eq!(
                    store.store().id_at(ordinal + 1).expect("step discovery ID"),
                    step_id
                );
                let row_id = store.row_id(step_id).expect("step row mapping");
                assert_ne!(root_row_id, row_id, "step rows differ from the root");
                let selected_parent = store
                    .store()
                    .with_predecessor(step_id, |predecessor| predecessor.parent())
                    .expect("selected predecessor history");
                assert_eq!(selected_parent, Some(root_id));
            }
        });
    }
}
