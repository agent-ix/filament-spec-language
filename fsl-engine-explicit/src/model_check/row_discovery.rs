// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    CandidateDiscovery, CheckedStepDiscovery, Insertion, PredecessorView, StoreError,
    StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{AdmittedRoot, BorrowedRelation, PackedLayout};
use fsl_eval::simulation::runtime_contract::{BorrowedRelationKey, StepRef};
use fsl_eval_kernel::exact_key_index::{exact_key_views_equal, ExactKeyAccessError};
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};

/// One layout-bound owner for product rows. Row equality remains the C1
/// layout's semantic comparison, including resolution through each arena's
/// own canonical payload segments.
pub struct ProductRows {
    layout: triomphe::Arc<PackedLayout>,
    arena: ModelRowArena,
}

impl ProductRows {
    /// Create an owner bound to the producer's immutable packed layout.
    pub fn new(layout: triomphe::Arc<PackedLayout>) -> Self {
        Self {
            layout,
            arena: ModelRowArena::new(),
        }
    }

    /// Check a producer loan against the row already attached to this ID.
    fn matches_row(&self, id: &ModelRowId, row: RowRef<'_>) -> Result<bool, ModelRowError> {
        let retained = self.arena.row(*id)?;
        self.layout
            .equivalent_rows(retained, &self.layout, row)
            .map_err(|_| ModelRowError::WrongSchema)
    }
}

impl CanonicalSegments for ProductRows {
    fn with_segment<R>(
        &self,
        location: SegmentSlice,
        visit: impl FnOnce(&[u8]) -> R,
    ) -> Result<R, ModelRowError> {
        self.arena.with_segment(location, visit)
    }

    fn intern_value(&mut self, value: ValueRef<'_>) -> Result<SegmentSlice, ModelRowError> {
        self.arena.intern_value(value)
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
        self.arena.intern(row)
    }

    fn with_row_view<R>(
        &self,
        id: &ModelRowId,
        visit: impl FnOnce(RowRef<'_>) -> R,
    ) -> Result<R, ModelRowError> {
        self.arena.row(*id).map(visit)
    }

    fn equivalent(
        &self,
        left: &ModelRowId,
        other: &Self,
        right: &ModelRowId,
    ) -> Result<bool, ModelRowError> {
        let left = self.arena.row(*left)?;
        let right = other.arena.row(*right)?;
        self.layout
            .equivalent_rows(left, &other.layout, right)
            .map_err(|_| ModelRowError::WrongSchema)
    }
}

/// Store producer-derived canonical row keys and retain authoritative row IDs
/// only when the shared C2 exact index reports a miss.
pub struct ProductDiscoveryStore<'relation, 'system, 'model> {
    store: ExactStateStore<Vec<u8>>,
    rows: ProductRows,
    row_ids: Vec<ModelRowId>,
    relation: BorrowedRelationKey,
    producer: &'relation BorrowedRelation<'system, 'model>,
}

impl<'relation, 'system, 'model> ProductDiscoveryStore<'relation, 'system, 'model> {
    /// Bind row and discovery ownership to the same prepared relation.
    pub fn new(
        layout: triomphe::Arc<PackedLayout>,
        producer: &'relation BorrowedRelation<'system, 'model>,
        max_states: usize,
    ) -> Self {
        let relation = producer.discovery_key();
        Self {
            store: ExactStateStore::for_relation(max_states, relation),
            rows: ProductRows::new(layout),
            row_ids: Vec::new(),
            relation,
            producer,
        }
    }

    /// Discover a root whose key is written from the same producer-owned loan
    /// as its row. The row is interned only on a C2 miss.
    pub fn discover_root(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Insertion, StoreError> {
        self.discover_root_with(root, ctx, |_, _| Ok(()))
            .map(|(insertion, _)| insertion)
    }

    /// Discover a root and prepare typed caller data only on an exact miss.
    /// The callback runs before C2 publication; its payload is returned only
    /// when the root is newly published, so the caller can commit sidecars.
    pub fn discover_root_with<T>(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<T, StoreError>,
    ) -> Result<(Insertion, Option<(StoreProductStateId, T)>), StoreError> {
        if root.discovery_key() != self.relation {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let row = root.row();
        let key = self
            .producer
            .canonical_key_bytes(row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let mut root = Some(root);
        let mut retained = None;
        let mut payload = None;
        let result = self.store.discover_root_bytes(&key, || {
            let data = retain(
                root.take()
                    .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?,
                ctx,
            )?;
            self.row_ids
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
            let row_id = self.rows.intern_row(row).map_err(row_store_error)?;
            retained = Some(row_id);
            payload = Some(data);
            Ok(key.clone())
        })?;
        if let Insertion::New(id) = result {
            self.record_row(id, retained)?;
            let payload = payload.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            return Ok((result, Some((id, payload))));
        }
        Ok((result, None))
    }

    /// Discover a successful producer step. The parent loan must match the
    /// stored C1 row and C2 key; the candidate key is written from the same
    /// indivisible step loan that supplies the retained candidate row.
    pub fn discover_checked_step(
        &mut self,
        parent: StoreProductStateId,
        step: StepRef<'_>,
        parent_row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<CheckedStepDiscovery<StoreProductStateId>, StoreError> {
        self.discover_checked_step_with(parent, step, parent_row, ctx, |_, _, _| Ok(()))
            .map(|result| match result {
                CheckedStepDiscovery::Existing(id) => CheckedStepDiscovery::Existing(id),
                CheckedStepDiscovery::New(id, (published, ())) => {
                    debug_assert_eq!(id, published);
                    CheckedStepDiscovery::New(id, published)
                }
            })
    }

    /// Discover a producer step and prepare typed caller data only on an
    /// exact miss. The callback sees the checked parent, original step, and
    /// newly interned C1 row before C2 publishes the first predecessor.
    pub fn discover_checked_step_with<T>(
        &mut self,
        parent: StoreProductStateId,
        step: StepRef<'_>,
        parent_row: RowRef<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(StoreProductStateId, StepRef<'_>, ModelRowId) -> Result<T, StoreError>,
    ) -> Result<CheckedStepDiscovery<(StoreProductStateId, T)>, StoreError> {
        let parent_row_id = self.row_id(parent)?;
        if !self
            .rows
            .matches_row(&parent_row_id, parent_row)
            .map_err(row_store_error)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let parent_key = self
            .producer
            .canonical_key_bytes(parent_row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let candidate_row = step.post_state();
        let candidate_key = self
            .producer
            .canonical_key_bytes(candidate_row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let mut retained = None;
        let result = CandidateDiscovery::<Vec<u8>, [u8]>::discover_checked_step(
            &mut self.store,
            parent,
            &parent_key,
            candidate_key.as_slice(),
            parent_row,
            step,
            |projection, row| {
                Ok(std::ptr::eq(row.bytes(), parent_row.bytes())
                    && exact_key_views_equal(projection, parent_key.as_slice())
                        .map_err(exact_key_store_error)?)
            },
            |projection, row| {
                Ok(std::ptr::eq(row.bytes(), candidate_row.bytes())
                    && exact_key_views_equal(projection, candidate_key.as_slice())
                        .map_err(exact_key_store_error)?)
            },
            |_, checked_parent| {
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                let row_id = self
                    .rows
                    .intern_row(candidate_row)
                    .map_err(row_store_error)?;
                let payload = retain(checked_parent, step, row_id)?;
                retained = Some(row_id);
                Ok((candidate_key.clone(), (row_id, payload)))
            },
        )?;
        match result {
            CheckedStepDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            CheckedStepDiscovery::New(id, (row_id, payload)) => {
                debug_assert_eq!(retained, Some(row_id));
                self.record_row(id, retained)?;
                Ok(CheckedStepDiscovery::New(id, (id, payload)))
            }
        }
    }

    /// Resolve a C2 product ID to its owner-scoped C1 row handle.
    pub fn row_id(&self, id: StoreProductStateId) -> Result<ModelRowId, StoreError> {
        let ordinal = self.store.discovery_ordinal(id)?;
        self.row_ids
            .get(ordinal)
            .copied()
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    /// Borrow the row owner for exact cross-owner checks.
    pub fn rows(&self) -> &ProductRows {
        &self.rows
    }

    /// Resolve one FIFO ordinal to its owner-scoped product ID.
    pub fn queued_at(&self, ordinal: usize) -> Result<Option<StoreProductStateId>, StoreError> {
        self.store.queued_at(ordinal)
    }

    /// Resolve one discovery ordinal to its owner-scoped product ID.
    pub fn id_at(&self, ordinal: usize) -> Result<StoreProductStateId, StoreError> {
        self.store.id_at(ordinal)
    }

    /// Visit the C2 predecessor and selected history attached to one product.
    pub fn with_predecessor<R>(
        &self,
        id: StoreProductStateId,
        visit: impl FnOnce(&PredecessorView<'_>) -> R,
    ) -> Result<R, StoreError> {
        self.store.with_predecessor(id, visit)
    }

    /// Return the exact C2 store ID for a producer row after canonical writing.
    pub fn lookup_row(
        &self,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        let key = self
            .producer
            .canonical_key_bytes(row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        CandidateDiscovery::<Vec<u8>, [u8]>::lookup_projection(&self.store, &key)
    }

    fn record_row(
        &mut self,
        id: StoreProductStateId,
        retained: Option<ModelRowId>,
    ) -> Result<(), StoreError> {
        let ordinal = self.store.discovery_ordinal(id)?;
        if ordinal != self.row_ids.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let row_id = retained.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        self.row_ids.push(row_id);
        Ok(())
    }
}

fn row_store_error(error: ModelRowError) -> StoreError {
    match error {
        ModelRowError::Allocation => StoreError::allocation(0),
        ModelRowError::OffsetOverflow => StoreError::new(StoreErrorCode::IdOverflow),
        _ => StoreError::new(StoreErrorCode::UnknownId),
    }
}

fn exact_key_store_error(error: ExactKeyAccessError) -> StoreError {
    match error {
        ExactKeyAccessError::Allocation { requested_bytes } => {
            StoreError::allocation(requested_bytes)
        }
        ExactKeyAccessError::Storage(failure) => StoreError::storage(failure),
        _ => StoreError::new(StoreErrorCode::KeyMismatch),
    }
}
