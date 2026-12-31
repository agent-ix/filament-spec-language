// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    CandidateDiscovery, Insertion, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{AdmittedRoot, BorrowedRelation, PackedLayout};
use fsl_eval::simulation::runtime_contract::{BorrowedRelationKey, StepRef};
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};

/// One layout-bound owner for product rows. Row equality remains the C1
/// layout's semantic comparison, including resolution through each arena's
/// own canonical payload segments.
pub struct ProductRows<'layout> {
    layout: &'layout PackedLayout,
    arena: ModelRowArena,
}

impl<'layout> ProductRows<'layout> {
    /// Create an owner bound to the producer's immutable packed layout.
    pub fn new(layout: &'layout PackedLayout) -> Self {
        Self {
            layout,
            arena: ModelRowArena::new(),
        }
    }

    /// Check a producer loan against the row already attached to this ID.
    fn matches_row(&self, id: &ModelRowId, row: RowRef<'_>) -> Result<bool, ModelRowError> {
        let retained = self.arena.row(*id)?;
        self.layout
            .equivalent_rows(retained, self.layout, row)
            .map_err(|_| ModelRowError::WrongSchema)
    }
}

impl CanonicalSegments for ProductRows<'_> {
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

impl SchemaRows for ProductRows<'_> {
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
            .equivalent_rows(left, other.layout, right)
            .map_err(|_| ModelRowError::WrongSchema)
    }
}

/// Store producer-derived canonical row keys and retain authoritative row IDs
/// only when the shared C2 exact index reports a miss.
pub struct ProductDiscoveryStore<'layout> {
    store: ExactStateStore<Vec<u8>>,
    rows: ProductRows<'layout>,
    row_ids: Vec<ModelRowId>,
    relation: BorrowedRelationKey,
}

impl<'layout> ProductDiscoveryStore<'layout> {
    /// Bind row and discovery ownership to the same prepared relation.
    pub fn new(
        layout: &'layout PackedLayout,
        max_states: usize,
        relation: BorrowedRelationKey,
    ) -> Self {
        Self {
            store: ExactStateStore::for_relation(max_states, relation),
            rows: ProductRows::new(layout),
            row_ids: Vec::new(),
            relation,
        }
    }

    /// Discover a root whose key is written from the same producer-owned loan
    /// as its row. The row is interned only on a C2 miss.
    pub fn discover_root(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Insertion, StoreError> {
        if relation.discovery_key() != self.relation || root.discovery_key() != self.relation {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let row = root.row();
        let key = relation
            .canonical_key_bytes(row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let mut retained = None;
        let result = self.store.discover_root_bytes(&key, || {
            self.row_ids
                .try_reserve(1)
                .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
            let row_id = self.rows.intern_row(row).map_err(row_store_error)?;
            retained = Some(row_id);
            Ok(key.clone())
        })?;
        if let Insertion::New(id) = result {
            self.record_row(id, retained)?;
        }
        Ok(result)
    }

    /// Discover a successful producer step. The parent loan must match the
    /// stored C1 row and C2 key; the candidate key is written from the same
    /// indivisible step loan that supplies the retained candidate row.
    pub fn discover_step(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        parent: StoreProductStateId,
        parent_row: RowRef<'_>,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Insertion, StoreError> {
        if relation.discovery_key() != self.relation {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let parent_row_id = self.row_id(parent)?;
        if !self
            .rows
            .matches_row(&parent_row_id, parent_row)
            .map_err(row_store_error)?
        {
            return Err(StoreError::new(StoreErrorCode::KeyMismatch));
        }
        let parent_key = relation
            .canonical_key_bytes(parent_row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let candidate_row = step.post_state();
        let candidate_key = relation
            .canonical_key_bytes(candidate_row, ctx)
            .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
        let mut retained = None;
        let result = self.store.discover_step(
            parent,
            &parent_key,
            &candidate_key,
            parent_row,
            step,
            || {
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                let row_id = self
                    .rows
                    .intern_row(candidate_row)
                    .map_err(row_store_error)?;
                retained = Some(row_id);
                Ok(candidate_key.clone())
            },
        )?;
        if let Insertion::New(id) = result {
            self.record_row(id, retained)?;
        }
        Ok(result)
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
    pub fn rows(&self) -> &ProductRows<'layout> {
        &self.rows
    }

    /// Return the exact C2 store ID for a producer row after canonical writing.
    pub fn lookup_row(
        &self,
        relation: &BorrowedRelation<'_, '_>,
        row: RowRef<'_>,
        ctx: &EvalContext<'_>,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        if relation.discovery_key() != self.relation {
            return Err(StoreError::new(StoreErrorCode::UnknownId));
        }
        let key = relation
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
