// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, Predecessor, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{BorrowedRelation, NativeKeyProjection, PackedLayout};
use fsl_engine_kernel::model_check::store::ExactKeyView;
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};

/// One layout-bound owner for product rows. Row equality remains the C1
/// layout's semantic comparison, including resolution through each arena's
/// own canonical payload segments.
pub struct ProductRows {
    layout: PackedLayout,
    arena: ModelRowArena,
}

impl ProductRows {
    /// Create an owner bound to one immutable packed layout.
    pub fn new(layout: PackedLayout) -> Self {
        Self {
            layout,
            arena: ModelRowArena::new(),
        }
    }

    /// Borrow the canonical projection of an already-retained row through its
    /// originating relation and evaluation context.
    pub fn retained_key_matches(
        &self,
        relation: &BorrowedRelation<'_, '_>,
        id: &ModelRowId,
        query: &NativeKeyProjection,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<bool, fsl_eval::simulation::model::RowKeyExpansionError>, ModelRowError>
    {
        relation.retained_key_matches(self, id, query, ctx)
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

/// Store the producer's canonical projected bytes once per distinct product,
/// while retaining its authoritative row ID only on a C2 exact miss.
pub struct ProductDiscoveryStore {
    store: ExactStateStore<Vec<u8>>,
    rows: ProductRows,
    row_ids: Vec<ModelRowId>,
}

impl ProductDiscoveryStore {
    /// Bind a row owner and C2 store to the same state limit.
    pub fn new(layout: PackedLayout, max_states: usize) -> Self {
        Self {
            store: ExactStateStore::new(max_states),
            rows: ProductRows::new(layout),
            row_ids: Vec::new(),
        }
    }

    /// Discover one projection. `retain_row` runs only after the shared C2
    /// index confirms a miss; the store ID and row ID are published together.
    pub fn discover_projection(
        &mut self,
        projection: &NativeKeyProjection,
        predecessor: Predecessor,
        row: RowRef<'_>,
    ) -> Result<Insertion, StoreError> {
        self.row_ids
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
        let mut retained = None;
        let result = self.store.discover_bytes(projection, |_| {
            let row_id = self.rows.intern_row(row).map_err(row_store_error)?;
            let length = usize::try_from(
                projection
                    .exact_len()
                    .map_err(|_| StoreError::new(StoreErrorCode::UnknownId))?,
            )
            .map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
            let mut key = Vec::new();
            key.try_reserve_exact(length)
                .map_err(|_| StoreError::allocation(length))?;
            projection
                .visit_chunks(&mut |chunk| {
                    key.extend_from_slice(chunk);
                    Ok(())
                })
                .map_err(|_| StoreError::new(StoreErrorCode::UnknownId))?;
            retained = Some(row_id);
            Ok((key, predecessor))
        })?;
        if let Insertion::New(id) = result {
            let row_id = retained.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
            let expected = usize::try_from(id.index())
                .map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
            if expected != self.row_ids.len() {
                return Err(StoreError::new(StoreErrorCode::UnknownId));
            }
            self.row_ids.push(row_id);
        }
        Ok(result)
    }

    /// Discover one initial projection in root order. The row is interned
    /// only when the canonical key is absent from the C2 index.
    pub fn discover_root_projection(
        &mut self,
        projection: &NativeKeyProjection,
        row: RowRef<'_>,
    ) -> Result<Insertion, StoreError> {
        self.row_ids
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
        let mut retained = None;
        let result = self.store.discover_root_bytes(projection, || {
            let row_id = self.rows.intern_row(row).map_err(row_store_error)?;
            retained = Some(row_id);
            retained_projection(projection).map(|key| key)
        })?;
        if let Insertion::New(id) = result {
            self.record_row(id, retained)?;
        }
        Ok(result)
    }

    /// Resolve the C2 product ID to its owner-scoped C1 row handle.
    pub fn row_id(&self, id: StoreProductStateId) -> Result<ModelRowId, StoreError> {
        let index =
            usize::try_from(id.index()).map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
        self.row_ids
            .get(index)
            .copied()
            .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))
    }

    /// Borrow the row owner for exact cross-owner checks and projection writes.
    pub fn rows(&self) -> &ProductRows {
        &self.rows
    }

    /// Return the exact C2 store ID already associated with this projection.
    pub fn lookup_projection(
        &self,
        projection: &NativeKeyProjection,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        self.store.lookup_projection(projection)
    }

    fn record_row(
        &mut self,
        id: StoreProductStateId,
        retained: Option<ModelRowId>,
    ) -> Result<(), StoreError> {
        let row_id = retained.ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
        let expected = usize::try_from(id.index())
            .map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
        if expected != self.row_ids.len() {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        self.row_ids.push(row_id);
        Ok(())
    }
}

fn retained_projection(projection: &NativeKeyProjection) -> Result<Vec<u8>, StoreError> {
    let length = usize::try_from(
        projection
            .exact_len()
            .map_err(|_| StoreError::new(StoreErrorCode::UnknownId))?,
    )
    .map_err(|_| StoreError::new(StoreErrorCode::IdOverflow))?;
    let mut key = Vec::new();
    key.try_reserve_exact(length)
        .map_err(|_| StoreError::allocation(length))?;
    projection
        .visit_chunks(&mut |chunk| {
            key.extend_from_slice(chunk);
            Ok(())
        })
        .map_err(|_| StoreError::new(StoreErrorCode::UnknownId))?;
    Ok(key)
}

fn row_store_error(error: ModelRowError) -> StoreError {
    match error {
        ModelRowError::Allocation => StoreError::allocation(0),
        ModelRowError::OffsetOverflow => StoreError::new(StoreErrorCode::IdOverflow),
        _ => StoreError::new(StoreErrorCode::UnknownId),
    }
}
