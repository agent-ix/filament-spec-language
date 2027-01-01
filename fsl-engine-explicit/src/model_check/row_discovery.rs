// SPDX-License-Identifier: AGPL-3.0-or-later
//! C1 row ownership at the C2 exact discovery boundary.

use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{ExactStateStore, ExactStoreError};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, PackedLayout, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{BorrowedRelationKey, StepRef};
use fsl_eval_kernel::exact_key_index::{exact_key_views_equal, ExactKeyAccessError};
use fsl_eval_kernel::model_rows::{
    CanonicalSegments, ModelRowArena, ModelRowError, ModelRowId, SchemaRows,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema, SegmentSlice, ValueRef};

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
}

#[derive(Debug)]
enum StepProjectionError {
    Store(StoreError),
}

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
    pub fn new(producer: &'relation BorrowedRelation<'system, 'model>, max_states: usize) -> Self {
        let relation = producer.discovery_key();
        Self {
            store: ExactStateStore::for_relation(max_states, relation),
            rows: ProductRows::new(producer.packed_layout().clone()),
            row_ids: Vec::new(),
            relation,
            producer,
        }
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
            .canonical_key_bytes(row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let mut root = Some(root);
        let mut retained = None;
        let mut payload = None;
        let mut callback_error = None;
        let mut row_error = None;
        let result = self.store.discover_root_bytes(&key, || {
            let loan = root
                .take()
                .ok_or_else(|| StoreError::new(StoreErrorCode::UnknownId))?;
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
            let row_id = match self.rows.intern_row(row) {
                Ok(row_id) => row_id,
                Err(error) => {
                    row_error = Some(error);
                    return Err(row_store_error(error));
                }
            };
            retained = Some(row_id);
            payload = Some(data);
            Ok(key.clone())
        });
        if let Some(error) = callback_error {
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        let result = result.map_err(DiscoveryError::Store)?;
        if let fsl_engine_kernel::model_check::runtime_contract::Insertion::New(id) = result {
            self.record_row(id, retained)
                .map_err(DiscoveryError::Store)?;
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

    /// Discover a successful producer step. The parent loan must match the
    /// stored C1 row and C2 key; the candidate key is written from the same
    /// indivisible step loan that supplies the retained candidate row.
    pub fn discover_checked_step<T, E>(
        &mut self,
        parent: StoreProductStateId,
        parent_row: RowRef<'_>,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(StepRef<'_>, &mut EvalContext<'_>) -> Result<T, E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        let parent_row_id = self.row_id(parent).map_err(DiscoveryError::Store)?;
        if !self
            .rows
            .matches_row(&parent_row_id, parent_row)
            .map_err(DiscoveryError::Row)?
        {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::KeyMismatch,
            )));
        }
        let parent_key = self
            .producer
            .canonical_key_bytes(parent_row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let candidate_row = step.post_state();
        let candidate_key = self
            .producer
            .canonical_key_bytes(candidate_row, ctx)
            .map_err(DiscoveryError::Projection)?;
        let mut retained = None;
        let mut callback_error = None;
        let mut row_error = None;
        let result = self.store.discover_checked_step(
            parent,
            &parent_key,
            candidate_key.as_slice(),
            parent_row,
            step,
            |projection, row| {
                Ok(std::ptr::eq(row.bytes(), parent_row.bytes())
                    && exact_key_views_equal(projection, parent_key.as_slice())
                        .map_err(exact_key_store_error)
                        .map_err(StepProjectionError::Store)?)
            },
            |projection, row| {
                Ok(std::ptr::eq(row.bytes(), candidate_row.bytes())
                    && exact_key_views_equal(projection, candidate_key.as_slice())
                        .map_err(exact_key_store_error)
                        .map_err(StepProjectionError::Store)?)
            },
            |_, _| {
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                let payload = match retain(step, ctx) {
                    Ok(payload) => payload,
                    Err(error) => {
                        callback_error = Some(error);
                        return Err(StoreError::new(StoreErrorCode::UnknownId));
                    }
                };
                let row_id = match self.rows.intern_row(candidate_row) {
                    Ok(row_id) => row_id,
                    Err(error) => {
                        row_error = Some(error);
                        return Err(row_store_error(error));
                    }
                };
                retained = Some(row_id);
                Ok((candidate_key.clone(), (row_id, payload)))
            },
        );
        if let Some(error) = callback_error {
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(error) = row_error {
            return Err(DiscoveryError::Row(error));
        }
        let result = result.map_err(|error| match error {
            ExactStoreError::Projection(StepProjectionError::Store(error))
            | ExactStoreError::Store(error) => DiscoveryError::Store(error),
        })?;
        match result {
            CheckedStepDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            CheckedStepDiscovery::New(id, (row_id, payload)) => {
                debug_assert_eq!(retained, Some(row_id));
                self.record_row(id, retained)
                    .map_err(DiscoveryError::Store)?;
                Ok(CheckedStepDiscovery::New(id, payload))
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

    /// Borrow the C2 store that owns the same selected discovery history.
    pub fn store(&self) -> &ExactStateStore<Vec<u8>> {
        &self.store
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

    struct PublishDuplicates<'store, 'row, 'r, 's, 'm> {
        store: &'store mut ProductDiscoveryStore<'r, 's, 'm>,
        parent: StoreProductStateId,
        parent_row: RowRef<'row>,
        misses: usize,
        published: Option<StoreProductStateId>,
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
            let store = &mut *self.store;
            let parent = self.parent;
            let parent_row = self.parent_row;
            let misses = &mut self.misses;
            let mut publish = |step: StepRef<'_>| {
                store
                    .discover_checked_step(parent, parent_row, step, ctx, |_, _| {
                        *misses += 1;
                        Ok::<_, ()>(())
                    })
                    .expect("producer step is admitted by its matching parent")
            };
            let first = publish(step.clone());
            let duplicate = publish(step);
            let id = match first {
                CheckedStepDiscovery::New(id, ()) => {
                    assert!(self.published.replace(id).is_none());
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
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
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
            let mut store = ProductDiscoveryStore::new(&relation, 8);
            let mut root_misses = 0;
            let (root_id, step_misses, step_id) = relation
                .with_admitted_root(&root_state, ctx, |root, ctx| {
                    let row = root.row();
                    let discovery = store
                        .discover_root(root, ctx, |_, _| {
                            root_misses += 1;
                            Ok::<_, ()>(())
                        })
                        .expect("admitted root publishes");
                    let CheckedStepDiscovery::New(id, ()) = discovery else {
                        panic!("first root is a miss")
                    };
                    let context =
                        relation.context(fsl_eval::simulation::NativeParentOrdinal(0), row)?;
                    let mut sink = PublishDuplicates {
                        store: &mut store,
                        parent: id,
                        parent_row: row,
                        misses: 0,
                        published: None,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    Ok::<_, RowKeyExpansionError>((id, sink.misses, sink.published))
                })
                .expect("first root loan completes");
            assert_eq!(root_misses, 1);
            assert_eq!(step_misses, 1);
            let step_id = step_id.expect("one successful counter step was published");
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
            let step_row_id = store.row_id(step_id).expect("step row mapping");
            assert_ne!(
                root_row_id, step_row_id,
                "distinct counter values have distinct rows"
            );
            assert_eq!(store.store().id_at(0).expect("first discovery id"), root_id);
            assert_eq!(
                store.store().id_at(1).expect("second discovery id"),
                step_id
            );
            let selected_parent = store
                .store()
                .with_predecessor(step_id, |predecessor| predecessor.parent())
                .expect("selected predecessor history");
            assert_eq!(selected_parent, Some(root_id));
        });
    }
}
