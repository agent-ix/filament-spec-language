// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, DiscoveryFrontier, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{
    ExactKeyBackend, ExactKeyView, ExactStateStore, ExactStoreError, MemoryBackend,
};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, CanonicalKeyProjection, PackedLayout, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{
    BorrowedRelationKey, ObservationContext, RetainedRowOrigins, StepRef,
};
use fsl_eval_kernel::exact_key_index::{exact_key_views_equal, ExactKeyFingerprint};
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};
use fsl_foundation::native_execution_limits::{NativeExecutionLimit, NativeExecutionLimitsV1};
use fsl_foundation::stop_record::StopRecord;
use ix_trace_rs::implements;
use std::collections::HashMap;
use std::sync::{Arc, Mutex, RwLock};

mod admission;
pub use admission::{CheckedProductPublisher, CompositeDiscoveryStore, CompositeRowKey};

/// Failure from row projection, exact discovery, or a caller's miss hook.
#[derive(Debug)]
pub enum DiscoveryError<E> {
    /// C2 store or C1 row ownership failed.
    Store(StoreError),
    /// C1 row ownership or retention failed.
    Row(ModelRowError),
    /// The producer could not expand the borrowed row into its canonical key.
    Projection(RowKeyExpansionError),
    /// The caller's typed miss hook failed before publication.
    Callback(E),
    /// The next distinct row would exceed the item's retained-state allowance.
    RetainedBytes { limit: u64 },
    /// One native resident resource cannot admit the next allocation or loan.
    Resident(Box<StopRecord>),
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
        if row.schema() != self.layout.row_schema() {
            return Err(ModelRowError::WrongSchema);
        }
        row.check_publication()?;
        let arenas = self.arenas.lock().map_err(|_| ModelRowError::UnknownRow)?;
        for arena in arenas.iter() {
            let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
            if let Some(id) = owner.find(row)? {
                return Ok(Some(id));
            }
        }
        Ok(None)
    }

    /// Stage one admitted miss without registering its row. The owner
    /// commits the C1 reservation only after the callback publishes C2.
    #[implements("FR-1097-AC-7", "FR-1097-AC-8", "FR-203-AC-14")]
    fn reserve_admitted<T, E>(
        &self,
        row: RowRef<'_>,
        publish: impl FnOnce(ModelRowId) -> Result<T, E>,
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

    fn publish_reserved<T, E>(
        &self,
        arena: &Arc<RwLock<ModelRowArena>>,
        owner: &mut ModelRowArena,
        row: RowRef<'_>,
        publish: impl FnOnce(ModelRowId) -> Result<T, E>,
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
        let reservation = owner.reserve_row(row)?;
        let result = publish(reservation.id());
        if result.is_ok() {
            let id = reservation.commit();
            rows.insert(id, Arc::clone(arena));
            segments.insert(id.owner_id(), Arc::clone(arena));
        }
        Ok(result)
    }

    fn intern_admitted(&self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        self.reserve_admitted(row, Ok::<_, std::convert::Infallible>)
            .map(|result| result.unwrap_or_else(|never| match never {}))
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

/// Store complete position keys in C2 and retain an authoritative C1 row ID
/// for each admitted position. Distinct positions may share a C1 row.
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
    native_execution: Option<NativeExecutionLimitsV1>,
    relation: BorrowedRelationKey,
    producer: &'relation BorrowedRelation<'system, 'model>,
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
        let mut store = ExactStateStore::for_relation_with_backend(max_states, backend, relation);
        store.start_queue(spill_memory_ceiling_bytes);
        Self {
            store,
            rows: ProductRows::new(producer.packed_layout().clone()),
            row_ids: Vec::new(),
            origins: Vec::new(),
            allowance: None,
            native_execution: None,
            relation,
            producer,
        }
    }

    /// Apply the per-item logical retained-state allowance to this empty store.
    pub(crate) fn with_retained_limit(mut self, limit: u64) -> Self {
        self.allowance = Some(RetainedAllowance { limit, used: 0 });
        self
    }

    pub(crate) fn with_native_execution_limits(mut self, limits: NativeExecutionLimitsV1) -> Self {
        self.native_execution = Some(limits);
        self
    }

    pub(crate) fn native_execution_limits(&self) -> Option<NativeExecutionLimitsV1> {
        self.native_execution
    }
}

impl<B: ExactKeyBackend<Vec<u8>>> ProductDiscoveryStore<'_, '_, '_, B> {
    /// Discover a root and prepare typed caller data only on an exact miss.
    /// The callback runs before C2 publication; its payload is returned only
    /// when the root is newly published, so the caller can commit sidecars.
    pub fn discover_root<T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        self.check_root(&root).map_err(DiscoveryError::Store)?;
        let key = self
            .producer
            .project_canonical_key(root.row(), ctx)
            .map_err(DiscoveryError::Projection)?;
        self.publish_root(root, &key, ctx, |loan, ctx| {
            let data = retain(loan, ctx).map_err(DiscoveryError::Callback)?;
            let owned = key.try_to_vec().map_err(DiscoveryError::Projection)?;
            Ok((owned, data))
        })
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

    fn publish_root<Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        key: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<(K, T), DiscoveryError<E>>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        let row = root.row();
        let mut root = Some(root);
        let mut retained = None;
        let mut payload = None;
        let mut origins = None;
        let mut callback_error = None;
        let mut row_error = None;
        let mut retained_limit = None;
        let mut charge = 0;
        let result = self.store.discover_root_bytes(key, || {
            if let Err(error) = admit_staged(self.native_execution, row, key) {
                callback_error = Some(error);
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            charge = check_retention(&self.allowance, row, key, &mut retained_limit)?;
            let loan = root
                .take()
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            let root_origins = loan.retain_origins();
            let (retained_key, data) = match retain(loan, ctx) {
                Ok(data) => data,
                Err(error) => {
                    callback_error = Some(error);
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                }
            };
            verify_retained_key(&retained_key, key)?;
            self.row_ids
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
            self.origins
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>()))?;
            let row_id = match self.rows.intern_append(row) {
                Ok(row_id) => row_id,
                Err(error) => {
                    row_error = Some(error);
                    return Err(row_store_error(error));
                }
            };
            retained = Some(row_id);
            origins = Some(root_origins);
            payload = Some(data);
            Ok(retained_key)
        });
        if let Some(error) = callback_error {
            return Err(error);
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(limit) = retained_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        let result = result.map_err(DiscoveryError::Store)?;
        if let fsl_engine_kernel::model_check::runtime_contract::Insertion::New(id) = result {
            self.record_row(id, retained, origins)
                .map_err(DiscoveryError::Store)?;
            if let Some(allowance) = &mut self.allowance {
                allowance.used += charge;
            }
            let payload = payload
                .ok_or_else(|| DiscoveryError::Store(StoreError::new(StoreErrorCode::UnknownId)))?;
            return Ok(CheckedStepDiscovery::New(id, payload));
        }
        let id = match result {
            fsl_engine_kernel::model_check::runtime_contract::Insertion::Existing(id) => id,
            fsl_engine_kernel::model_check::runtime_contract::Insertion::New(_) => unreachable!(),
        };
        Ok(CheckedStepDiscovery::Existing(id))
    }

    /// Lend one retained parent row, its producer context and a publisher
    /// scoped to that exact parent. The three loans expire together.
    #[implements("FR-1070-AC-14")]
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
            native_execution,
            relation: relation_key,
            producer: relation,
        } = self;
        let result = rows
            .with_pinned_row(row_id, |_, parent_row| {
                if let Some(limits) = *native_execution {
                    let bytes = parent_row.retention_bytes().ok_or_else(|| {
                        DiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow))
                    })?;
                    limits
                        .admit(NativeExecutionLimit::CandidateTileBytes, bytes as u128)
                        .map_err(DiscoveryError::Resident)?;
                    limits
                        .admit(NativeExecutionLimit::ParentTaskDescriptors, 1)
                        .map_err(DiscoveryError::Resident)?;
                }
                let context = relation
                    .context_with_origins(
                        fsl_eval::simulation::NativeParentOrdinal(ordinal as u128),
                        parent_row,
                        &origins,
                    )
                    .map_err(DiscoveryError::Projection)?;
                let mut publisher = ParentPublisher {
                    store,
                    rows,
                    row_ids,
                    origins: retained_origins,
                    allowance,
                    native_execution: *native_execution,
                    relation: *relation_key,
                    producer: relation,
                    parent,
                    parent_row,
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

    fn record_row(
        &mut self,
        id: StoreProductStateId,
        retained: Option<ModelRowId>,
        origins: Option<RetainedRowOrigins>,
    ) -> Result<(), StoreError> {
        let ordinal = self.store.discovery_ordinal(id)?;
        if ordinal != self.row_ids.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let row_id = retained.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let origins = origins.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        self.row_ids.push(row_id);
        self.origins.push(origins);
        Ok(())
    }
}

impl<B: ExactKeyBackend<K>, K> DiscoveryFrontier for ProductDiscoveryStore<'_, '_, '_, B, K> {
    fn next_parent(&mut self) -> Result<Option<StoreProductStateId>, StoreError> {
        self.store.next_parent()
    }

    fn finish_parent(&mut self, parent: StoreProductStateId) -> Result<(), StoreError> {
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
    native_execution: Option<NativeExecutionLimitsV1>,
    relation: BorrowedRelationKey,
    producer: &'r BorrowedRelation<'s, 'm>,
    parent: StoreProductStateId,
    parent_row: RowRef<'p>,
}

impl<'p, 'r, 's, 'm, B: ExactKeyBackend<Vec<u8>>> ParentPublisher<'p, 'r, 's, 'm, B> {
    /// Publish one successful step issued by the scoped parent visit.
    pub fn discover_checked_step<T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        on_miss: impl FnOnce(StepRef<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        let parent_key = self
            .producer
            .project_canonical_key(self.parent_row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let candidate_key = self
            .producer
            .project_canonical_key(step.post_state(), ctx)
            .map_err(DiscoveryError::Projection)?;
        let discovered = self.publish_checked_step(
            step,
            ctx,
            &parent_key,
            &candidate_key,
            &candidate_key,
            |step, ctx| {
                let data = on_miss(step, ctx).map_err(DiscoveryError::Callback)?;
                let key = candidate_key
                    .try_to_vec()
                    .map_err(DiscoveryError::Projection)?;
                Ok((key, data))
            },
        )?;
        Ok(match discovered {
            CheckedStepDiscovery::Existing(id) => CheckedStepDiscovery::Existing(id),
            CheckedStepDiscovery::New(id, (_, data)) => CheckedStepDiscovery::New(id, data),
        })
    }
}

impl<B: ExactKeyBackend<K>, K> ParentPublisher<'_, '_, '_, '_, B, K> {
    #[allow(
        clippy::too_many_arguments,
        reason = "The parent, candidate, and physical projection have distinct checks."
    )]
    fn publish_checked_step<P: ExactKeyView + ?Sized, Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        parent_key: &P,
        candidate_key: &Q,
        physical_key: &CanonicalKeyProjection,
        on_miss: impl FnOnce(StepRef<'_>, &mut EvalContext<'_>) -> Result<(K, T), DiscoveryError<E>>,
    ) -> Result<CheckedStepDiscovery<(ModelRowId, T)>, DiscoveryError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        let candidate_row = step.post_state();
        let callback_step = step.clone();
        let origin_step = step.clone();
        if !physical_key.belongs_to(self.relation) {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let mut retained = None;
        let mut retained_origins = None;
        let mut callback_error = None;
        let mut row_error = None;
        let mut origin_error = None;
        let mut retained_limit = None;
        let mut charge = 0;
        let result = self.store.discover_checked_step(
            self.parent,
            parent_key,
            candidate_key,
            self.parent_row,
            step,
            |_, row| {
                Ok::<_, std::convert::Infallible>(std::ptr::eq(
                    row.bytes(),
                    self.parent_row.bytes(),
                ))
            },
            |_, row| {
                Ok::<_, std::convert::Infallible>(std::ptr::eq(row.bytes(), candidate_row.bytes()))
            },
            |_, _| {
                if let Err(error) = admit_staged(self.native_execution, candidate_row, candidate_key) {
                    callback_error = Some(error);
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                }
                charge = check_retention(
                    self.allowance,
                    candidate_row,
                    candidate_key,
                    &mut retained_limit,
                )?;
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                self.origins.try_reserve(1).map_err(|_| {
                    StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>())
                })?;
                let (key, payload) = match on_miss(callback_step, ctx) {
                    Ok(payload) => payload,
                    Err(error) => {
                        callback_error = Some(error);
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
                verify_retained_key(&key, candidate_key)?;
                let candidate_origins = match origin_step.retain_origins() {
                    Ok(origins) => origins,
                    Err(error) => {
                        origin_error = Some(RowKeyExpansionError::from(error));
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
                let row_id = match self.rows.intern_append(candidate_row) {
                    Ok(row_id) => row_id,
                    Err(error) => {
                        row_error = Some(error);
                        return Err(row_store_error(error));
                    }
                };
                retained = Some(row_id);
                retained_origins = Some(candidate_origins);
                Ok((key, (row_id, payload)))
            },
        );
        if let Some(error) = callback_error {
            return Err(error);
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(error) = origin_error {
            return Err(DiscoveryError::Projection(error));
        }
        if let Some(limit) = retained_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        let result = result.map_err(|error| match error {
            ExactStoreError::Projection(never) => match never {},
            ExactStoreError::Store(error) => DiscoveryError::Store(error),
        })?;
        match result {
            CheckedStepDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            CheckedStepDiscovery::New(id, (row_id, payload)) => {
                if retained != Some(row_id) {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::UnknownId,
                    )));
                }
                self.record_row(id, row_id, retained_origins)?;
                if let Some(allowance) = self.allowance {
                    allowance.used += charge;
                }
                Ok(CheckedStepDiscovery::New(id, (row_id, payload)))
            }
        }
    }

    fn record_row<E>(
        &mut self,
        id: StoreProductStateId,
        row_id: ModelRowId,
        origins: Option<RetainedRowOrigins>,
    ) -> Result<(), DiscoveryError<E>> {
        let ordinal = self
            .store
            .discovery_ordinal(id)
            .map_err(DiscoveryError::Store)?;
        if ordinal != self.row_ids.len() {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let origins = origins
            .ok_or_else(|| DiscoveryError::Store(StoreError::new(StoreErrorCode::UnknownId)))?;
        self.row_ids.push(row_id);
        self.origins.push(origins);
        Ok(())
    }
}

struct RetainedAllowance {
    limit: u64,
    used: u64,
}

/// Check the existing projection and row size before the owner retains either.
#[implements("FR-1070-AC-14", "FR-255-AC-83")]
fn admit_staged<E>(
    limits: Option<NativeExecutionLimitsV1>,
    row: RowRef<'_>,
    key: &(impl ExactKeyView + ?Sized),
) -> Result<(), DiscoveryError<E>> {
    let Some(limits) = limits else { return Ok(()) };
    limits
        .admit(NativeExecutionLimit::StagedOutputSlots, 1)
        .map_err(DiscoveryError::Resident)?;
    let row_bytes = row.retention_bytes().ok_or_else(|| {
        DiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow))
    })?;
    let key_bytes = key
        .exact_len()
        .map_err(|_| DiscoveryError::Store(StoreError::new(StoreErrorCode::Read)))?;
    limits
        .admit(NativeExecutionLimit::StagedOutputBytes, row_bytes as u128 + u128::from(key_bytes))
        .map_err(DiscoveryError::Resident)
}

fn check_retention(
    allowance: &Option<RetainedAllowance>,
    row: RowRef<'_>,
    key: &(impl ExactKeyView + ?Sized),
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    if allowance.is_none() {
        return Ok(0);
    }
    let row_bytes = row
        .retention_bytes()
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
    check_retention_bytes(allowance, row_bytes, key, denied)
}

fn check_retention_bytes(
    allowance: &Option<RetainedAllowance>,
    row_bytes: u64,
    key: &(impl ExactKeyView + ?Sized),
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    let Some(allowance) = allowance else {
        return Ok(0);
    };
    let key_bytes = key
        .exact_len()
        .map_err(|_| StoreError::new(StoreErrorCode::Read))?;
    let charge = row_bytes
        .checked_add(key_bytes)
        .and_then(|bytes| bytes.checked_add(super::check::EN1_STATE_OVERHEAD_BYTES));
    match charge.filter(|charge| *charge <= allowance.limit - allowance.used) {
        Some(charge) => Ok(charge),
        None => {
            *denied = Some(allowance.limit);
            Err(StoreError::new(StoreErrorCode::Bound))
        }
    }
}

fn verify_retained_key(
    key: &impl ExactKeyView,
    query: &(impl ExactKeyView + ?Sized),
) -> Result<(), StoreError> {
    if exact_key_views_equal(key, query).map_err(|_| StoreError::new(StoreErrorCode::Read))? {
        Ok(())
    } else {
        Err(StoreError::new(StoreErrorCode::KeyMismatch))
    }
}

fn row_store_error(error: ModelRowError) -> StoreError {
    match error {
        ModelRowError::Allocation => StoreError::allocation(0),
        ModelRowError::OffsetOverflow => StoreError::new(StoreErrorCode::IdOverflow),
        _ => StoreError::new(StoreErrorCode::UnknownId),
    }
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
    use ix_trace_rs::trace;

    struct PublishDuplicates<'publisher, 'p, 'r, 's, 'm> {
        publisher: &'publisher mut ParentPublisher<'p, 'r, 's, 'm>,
        misses: usize,
        published: Vec<StoreProductStateId>,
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
                native_execution: None,
                relation: relation.discovery_key(),
                producer: &relation,
            };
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
            let mut step_misses = 0;
            let mut step_ids = Vec::new();
            store
                .with_parent(root_id, |row, context, publisher| {
                    let mut sink = PublishDuplicates {
                        publisher,
                        misses: 0,
                        published: Vec::new(),
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    step_misses = sink.misses;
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
            let root_row_id = store.row_id(root_id).expect("root row mapping");
            assert_eq!(store.store().id_at(0).expect("first discovery id"), root_id);
            let mut first_key_len = 0;
            store
                .store()
                .with_key(step_ids[0], |key| {
                    first_key_len = key.len();
                    Ok(())
                })
                .expect("first colliding key retained");
            for (ordinal, step_id) in step_ids.iter().copied().enumerate() {
                assert_eq!(
                    store.store().id_at(ordinal + 1).expect("step discovery ID"),
                    step_id
                );
                let row_id = store.row_id(step_id).expect("step row mapping");
                assert_ne!(root_row_id, row_id, "step rows differ from the root");
                let mut key_len = 0;
                store
                    .store()
                    .with_key(step_id, |key| {
                        key_len = key.len();
                        Ok(())
                    })
                    .expect("step key retained");
                assert_eq!(key_len, first_key_len, "collision keys are equal length");
                let selected_parent = store
                    .store()
                    .with_predecessor(step_id, |predecessor| predecessor.parent())
                    .expect("selected predecessor history");
                assert_eq!(selected_parent, Some(root_id));
            }
        });
    }
}
