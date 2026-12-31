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
    AdmittedRoot, BorrowedRelation, PackedLayout, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{
    BorrowedRelationKey, ObservationContext, RetainedRowOrigins, StepRef,
};
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};
use std::collections::HashMap;
use std::sync::{Arc, Mutex, RwLock};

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

    fn register_row(
        &self,
        id: ModelRowId,
        arena: Arc<RwLock<ModelRowArena>>,
    ) -> Result<(), ModelRowError> {
        let segment_owner = id_owner_hint(&arena)?;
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
        rows.insert(id, Arc::clone(&arena));
        segments.insert(segment_owner, arena);
        Ok(())
    }

    fn reserve_registration(&self) -> Result<(), ModelRowError> {
        self.row_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        self.segment_arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)
    }

    fn intern_append(&self, row: RowRef<'_>) -> Result<ModelRowId, ModelRowError> {
        let arenas = self
            .arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .clone();
        for arena in &arenas {
            if let Ok(owner) = arena.try_read() {
                if let Some(id) = owner.find(row)? {
                    drop(owner);
                    self.register_row(id, Arc::clone(arena))?;
                    return Ok(id);
                }
            }
        }
        for arena in arenas {
            if let Ok(mut owner) = arena.try_write() {
                self.reserve_registration()?;
                let id = owner.intern(row)?;
                drop(owner);
                self.register_row(id, Arc::clone(&arena))?;
                return Ok(id);
            }
        }

        let mut owner = ModelRowArena::try_new()?;
        self.reserve_registration()?;
        self.arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .try_reserve(1)
            .map_err(|_| ModelRowError::Allocation)?;
        let id = owner.intern(row)?;
        let arena = Arc::new(RwLock::new(owner));
        self.register_row(id, arena)?;
        let arena = self.arena_for_row(id)?;
        self.arenas
            .lock()
            .map_err(|_| ModelRowError::UnknownRow)?
            .push(arena);
        Ok(id)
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

fn id_owner_hint(arena: &Arc<RwLock<ModelRowArena>>) -> Result<u64, ModelRowError> {
    let owner = arena.read().map_err(|_| ModelRowError::UnknownRow)?;
    Ok(owner.owner_id())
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

/// Store producer-derived canonical row keys and retain authoritative row IDs
/// only when the shared C2 exact index reports a miss.
pub struct ProductDiscoveryStore<'relation, 'system, 'model, B = MemoryBackend<Vec<u8>>> {
    store: ExactStateStore<Vec<u8>, B>,
    rows: ProductRows,
    row_ids: Vec<ModelRowId>,
    origins: Vec<RetainedRowOrigins>,
    allowance: Option<RetainedAllowance>,
    relation: BorrowedRelationKey,
    producer: &'relation BorrowedRelation<'system, 'model>,
}

impl<'relation, 'system, 'model> ProductDiscoveryStore<'relation, 'system, 'model> {
    /// Bind row and discovery ownership to the same prepared relation.
    pub fn new(producer: &'relation BorrowedRelation<'system, 'model>, max_states: usize) -> Self {
        Self::with_backend(producer, max_states, MemoryBackend::new(), None)
    }
}

impl<'relation, 'system, 'model, B: ExactKeyBackend<Vec<u8>>>
    ProductDiscoveryStore<'relation, 'system, 'model, B>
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
            relation,
            producer,
        }
    }

    /// Apply the per-item logical retained-state allowance to this empty store.
    pub(crate) fn with_retained_limit(mut self, limit: u64) -> Self {
        self.allowance = Some(RetainedAllowance { limit, used: 0 });
        self
    }

    /// Discover a root and prepare typed caller data only on an exact miss.
    /// The callback runs before C2 publication; its payload is returned only
    /// when the root is newly published, so the caller can commit sidecars.
    pub fn discover_root<T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        if root.discovery_key() != self.relation {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let row = root.row();
        let key = self
            .producer
            .project_canonical_key(row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let mut root = Some(root);
        let mut retained = None;
        let mut payload = None;
        let mut origins = None;
        let mut callback_error = None;
        let mut row_error = None;
        let mut projection_error = None;
        let mut retained_limit = None;
        let mut charge = 0;
        let result = self.store.discover_root_bytes(&key, || {
            charge = check_retention(&self.allowance, row, &key, &mut retained_limit)?;
            let loan = root
                .take()
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            let root_origins = loan.retain_origins();
            let data = match retain(loan, ctx) {
                Ok(data) => data,
                Err(error) => {
                    callback_error = Some(error);
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                }
            };
            self.row_ids
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
            self.origins
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>()))?;
            let retained_key = match key.try_to_vec() {
                Ok(retained_key) => retained_key,
                Err(error) => {
                    projection_error = Some(error);
                    return Err(StoreError::new(StoreErrorCode::UnknownId));
                }
            };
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
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(error) = projection_error {
            return Err(DiscoveryError::Projection(error));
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
    pub fn with_parent<T, E>(
        &mut self,
        parent: StoreProductStateId,
        visit: impl for<'p> FnOnce(
            RowRef<'p>,
            ObservationContext<'p>,
            &mut ParentPublisher<'p, 'relation, 'system, 'model, B>,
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
        } = self;
        let result = rows
            .with_pinned_row(row_id, |_, parent_row| {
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

    /// Borrow the C2 store that owns the same selected discovery history.
    pub fn store(&self) -> &ExactStateStore<Vec<u8>, B> {
        &self.store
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

impl<B: ExactKeyBackend<Vec<u8>>> DiscoveryFrontier for ProductDiscoveryStore<'_, '_, '_, B> {
    fn next_parent(&mut self) -> Result<Option<StoreProductStateId>, StoreError> {
        self.store.next_parent()
    }

    fn finish_parent(&mut self, parent: StoreProductStateId) -> Result<(), StoreError> {
        self.store.finish_parent(parent)
    }
}

/// Publication capability bound to one pinned parent row and C3 visit.
pub struct ParentPublisher<'p, 'r, 's, 'm, B = MemoryBackend<Vec<u8>>> {
    store: &'p mut ExactStateStore<Vec<u8>, B>,
    rows: &'p ProductRows,
    row_ids: &'p mut Vec<ModelRowId>,
    origins: &'p mut Vec<RetainedRowOrigins>,
    allowance: &'p mut Option<RetainedAllowance>,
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
        let candidate_row = step.post_state();
        let callback_step = step.clone();
        let origin_step = step.clone();
        let parent_key = self
            .producer
            .project_canonical_key(self.parent_row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let candidate_key = self
            .producer
            .project_canonical_key(candidate_row, ctx)
            .map_err(DiscoveryError::Projection)?;
        if !parent_key.belongs_to(self.relation) || !candidate_key.belongs_to(self.relation) {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let mut retained = None;
        let mut retained_origins = None;
        let mut callback_error = None;
        let mut row_error = None;
        let mut projection_error = None;
        let mut origin_error = None;
        let mut retained_limit = None;
        let mut charge = 0;
        let result = self.store.discover_checked_step(
            self.parent,
            &parent_key,
            &candidate_key,
            self.parent_row,
            step,
            |_, row| {
                Ok::<_, std::convert::Infallible>(std::ptr::eq(
                    row.bytes(),
                    self.parent_row.bytes(),
                ))
            },
            |projection, row| {
                Ok::<_, std::convert::Infallible>(
                    projection.belongs_to(self.relation)
                        && std::ptr::eq(row.bytes(), candidate_row.bytes()),
                )
            },
            |_, _| {
                charge = check_retention(
                    self.allowance,
                    candidate_row,
                    &candidate_key,
                    &mut retained_limit,
                )?;
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                self.origins.try_reserve(1).map_err(|_| {
                    StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>())
                })?;
                let payload = match on_miss(callback_step, ctx) {
                    Ok(payload) => payload,
                    Err(error) => {
                        callback_error = Some(error);
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
                let key = match candidate_key.try_to_vec() {
                    Ok(key) => key,
                    Err(error) => {
                        projection_error = Some(error);
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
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
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        if let Some(error) = projection_error {
            return Err(DiscoveryError::Projection(error));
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
                Ok(CheckedStepDiscovery::New(id, payload))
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
fn check_retention(
    allowance: &Option<RetainedAllowance>,
    row: RowRef<'_>,
    key: &impl ExactKeyView,
    denied: &mut Option<u64>,
) -> Result<u64, StoreError> {
    let Some(allowance) = allowance else {
        return Ok(0);
    };
    let row_bytes = row
        .retention_bytes()
        .and_then(|bytes| u64::try_from(bytes).ok())
        .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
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
