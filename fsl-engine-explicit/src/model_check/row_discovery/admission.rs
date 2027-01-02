// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit a full C2 identity before retaining its authoritative C1 row.

use super::*;
use filament_exact::Stop;
use fsl_engine_kernel::model_check::runtime_contract::Insertion;
use fsl_engine_kernel::model_check::store::{
    exact_key_view_fingerprint, exact_key_views_equal, ExactKeyAccessError, ExactKeyFingerprint,
    ExactKeyView, ExactStoreError,
};
use fsl_eval::simulation::ExpansionFailure;
use fsl_foundation::native_execution_limits::ResidentUsage;
use fsl_replay_base::model_check::fingerprint::{FingerprintOptions, FingerprintWriter};
use std::cell::RefCell;

pub(super) struct FingerprintMembership {
    options: FingerprintOptions,
    inputs: u64,
    digests: Vec<StateDigest>,
}

/// An ordinary invariant's model-only identity, before C1 row retention.
#[derive(Clone, Copy)]
pub(super) enum OrdinaryProbe {
    Exact(Option<ModelRowId>),
    Fingerprint { digest: StateDigest, hit: bool },
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub(super) struct StateDigest([u8; 16]);

impl StateDigest {
    fn index_fingerprint(self) -> u64 {
        u64::from_le_bytes(self.0.as_chunks::<8>().0[0])
    }
}

impl FingerprintMembership {
    pub(super) fn new(options: FingerprintOptions) -> Self {
        Self {
            options,
            inputs: 0,
            digests: Vec::new(),
        }
    }

    pub(super) fn inputs(&self) -> u64 {
        self.inputs
    }

    fn matches(&self, id: StoreProductStateId, digest: StateDigest) -> bool {
        self.digests.get(id.index()).copied() == Some(digest)
    }
}

impl OrdinaryProbe {
    #[implements("FR-126-AC-33", "FR-1097-AC-8")]
    pub(super) fn lookup<B, E>(
        fingerprint: &mut Option<FingerprintMembership>,
        rows: &ProductRows,
        store: &ExactStateStore<Vec<u8>, B>,
        producer: &BorrowedRelation<'_, '_>,
        row: RowRef<'_>,
        budget: Option<&NativeExecutionBudget>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Self, DiscoveryError<E>>
    where
        B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>,
    {
        let Some(fingerprint) = fingerprint else {
            return rows
                .lookup(row)
                .map(Self::Exact)
                .map_err(DiscoveryError::Row);
        };
        row.check_publication()
            .map_err(|error| DiscoveryError::Row(error.into()))?;
        let mut writer = FingerprintWriter::new(fingerprint.options);
        if let Some(budget) = budget {
            let mut lease = budget.reserve(ResidentUsage::default()).map_err(|stop| {
                DiscoveryError::Projection(ExpansionFailure::Stopped(*stop).into())
            })?;
            producer
                .write_funded_canonical_key(row, ctx, &mut lease, &mut writer)
                .map_err(DiscoveryError::Projection)?;
        } else {
            producer
                .write_canonical_key(row, ctx, &mut writer)
                .map_err(DiscoveryError::Projection)?;
        }
        let digest = StateDigest(writer.finish());
        fingerprint.inputs = fingerprint
            .inputs
            .checked_add(1)
            .ok_or_else(|| DiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow)))?;
        // Probe before any C1 reservation, including a hit on a different
        // physical row that has the same full configured digest.
        let hit = store
            .lookup_by_fingerprint(digest.index_fingerprint(), |id| {
                fingerprint.matches(id, digest)
            })
            .map_err(DiscoveryError::Store)?
            .is_some();
        Ok(Self::Fingerprint { digest, hit })
    }

    pub(super) fn hit_fingerprint(self) -> Option<u64> {
        match self {
            Self::Exact(row_id) => row_id.map(row_id_fingerprint),
            Self::Fingerprint { digest, hit } => hit.then(|| digest.index_fingerprint()),
        }
    }

    pub(super) fn matches(
        self,
        id: StoreProductStateId,
        rows: &[ModelRowId],
        fingerprint: &Option<FingerprintMembership>,
    ) -> bool {
        match self {
            Self::Exact(Some(row)) => rows.get(id.index()).copied() == Some(row),
            Self::Exact(None) => false,
            Self::Fingerprint { digest, .. } => fingerprint
                .as_ref()
                .is_some_and(|state| state.matches(id, digest)),
        }
    }

    pub(super) fn vacant_fingerprint(self, row: ModelRowId) -> u64 {
        match self {
            Self::Exact(_) => row_id_fingerprint(row),
            Self::Fingerprint { digest, .. } => digest.index_fingerprint(),
        }
    }

    pub(super) fn reserve_retention(
        self,
        fingerprint: &mut Option<FingerprintMembership>,
        row: RowRef<'_>,
        allowance: &Option<RetainedAllowance>,
        denied: &mut Option<u64>,
    ) -> Result<u64, StoreError> {
        let charge = check_row_retention(allowance, row, denied)?;
        if matches!(self, Self::Exact(_)) {
            return Ok(charge);
        }
        let bytes = std::mem::size_of::<StateDigest>();
        let charge = charge
            .checked_add(bytes as u64)
            .ok_or_else(|| StoreError::new(StoreErrorCode::IdOverflow))?;
        let charge = check_retained_charge(allowance, charge, denied)?;
        fingerprint
            .as_mut()
            .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?
            .digests
            .try_reserve(1)
            .map_err(|_| StoreError::allocation(bytes))?;
        Ok(charge)
    }

    pub(super) fn commit(self, fingerprint: &mut Option<FingerprintMembership>) {
        if let (Self::Fingerprint { digest, .. }, Some(fingerprint)) = (self, fingerprint) {
            fingerprint.digests.push(digest);
        }
    }
}

fn product_fingerprint(row_id: ModelRowId, remainder_fingerprint: u64) -> u64 {
    let row = super::row_id_fingerprint(row_id);
    let mut value = row ^ remainder_fingerprint.rotate_left(23);
    value ^= value >> 30;
    value = value.wrapping_mul(0xbf58_476d_1ce4_e5b9);
    value ^= value >> 27;
    value = value.wrapping_mul(0x94d0_49bb_1331_11eb);
    value ^ (value >> 31)
}

/// A private membership representation pairing an issued C1 row with the
/// consumer's full logical remainder. Its bytes are local to discovery.
pub struct CompositeRowKey<R> {
    row_id_bytes: [u8; 16],
    remainder: R,
}

impl<R> CompositeRowKey<R> {
    #[implements("FR-1097-AC-8")]
    fn new(row: ModelRowId, remainder: R) -> Self {
        let mut row_id_bytes = [0; 16];
        row_id_bytes[..8].copy_from_slice(&row.owner_id().to_le_bytes());
        row_id_bytes[8..].copy_from_slice(&row.offset().to_le_bytes());
        Self {
            row_id_bytes,
            remainder,
        }
    }
}

impl AsRef<[u8]> for CompositeRowKey<[u8; 0]> {
    #[implements("FR-1097-AC-8")]
    fn as_ref(&self) -> &[u8] {
        &self.row_id_bytes
    }
}

impl<R: ExactKeyView> ExactKeyView for CompositeRowKey<R> {
    #[implements("FR-1097-AC-8")]
    fn visit_chunks<V>(&self, visit: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        visit(&self.row_id_bytes)?;
        self.remainder.visit_chunks(visit)
    }

    #[implements("FR-1097-AC-8")]
    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        self.remainder
            .exact_len()?
            .checked_add(self.row_id_bytes.len() as u64)
            .ok_or(ExactKeyAccessError::Read)
    }
}

impl<R: ExactKeyView> ExactKeyFingerprint for CompositeRowKey<R> {
    fn exact_key_fingerprint(&self) -> u64 {
        exact_key_view_fingerprint(self).unwrap_or(u64::MAX)
    }
}

/// The original C2 owner with full composite membership.
pub type CompositeDiscoveryStore<'r, 's, 'm, R = Vec<u8>> =
    ProductDiscoveryStore<'r, 's, 'm, MemoryBackend<CompositeRowKey<R>>, CompositeRowKey<R>>;

impl<'r, 's, 'm, B, K> ProductDiscoveryStore<'r, 's, 'm, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: ExactKeyFingerprint,
{
    /// Lend one original root loan and a reusable publisher for its complete
    /// zero-to-many typed product batch. The batch allocates its C2 root
    /// ordinal before invoking `visit`, including when no branch is emitted.
    pub fn with_product_root<'root, T, E>(
        &mut self,
        root: AdmittedRoot<'root>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(
            &mut ProductRootPublisher<'_, 'root, 'r, 's, 'm, B, K>,
            &mut EvalContext<'_>,
        ) -> Result<T, DiscoveryError<E>>,
    ) -> Result<T, DiscoveryError<E>> {
        self.with_root_batch(root, ctx, |_root, publisher, ctx| visit(publisher, ctx))
    }

    /// Run one zero-to-many root publication batch under a shared C2 source
    /// ordinal. The producer root remains borrowed for the whole batch, while
    /// each exact miss stages C1 and product data before C2 publishes its ID.
    pub fn with_root_batch<'root, T, E>(
        &mut self,
        root: AdmittedRoot<'root>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(
            &AdmittedRoot<'root>,
            &mut PreparedRootBatch<'_, 'root, 'r, 's, 'm, B, K>,
            &mut EvalContext<'_>,
        ) -> Result<T, DiscoveryError<E>>,
    ) -> Result<T, DiscoveryError<E>> {
        self.check_root(&root).map_err(DiscoveryError::Store)?;
        if root.row().schema() != self.rows.layout.row_schema() {
            return Err(DiscoveryError::Row(ModelRowError::WrongSchema));
        }
        let ordinal = self
            .store
            .begin_root_batch()
            .map_err(DiscoveryError::Store)?;
        let ProductDiscoveryStore {
            store,
            rows,
            row_ids,
            origins,
            allowance,
            relation,
            producer,
            origin_publisher,
            ..
        } = self;
        let mut publisher = PreparedRootBatch {
            root: &root,
            store,
            rows,
            row_ids,
            origins,
            allowance,
            relation: *relation,
            producer,
            origin_publisher,
            ordinal,
        };
        visit(&root, &mut publisher, ctx)
    }
}

impl<'a, 'root, 'r, 's, 'm, B, K> PreparedRootBatch<'a, 'root, 'r, 's, 'm, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: ExactKeyFingerprint,
{
    /// The exact original root loan shared by this batch.
    pub fn root(&self) -> &AdmittedRoot<'root> {
        self.root
    }

    /// Source-root ordinal shared by each branch in this scoped batch.
    pub fn ordinal(&self) -> RootOrdinal {
        self.ordinal
    }

    /// Publish one typed root branch. Exact hits call `on_existing`; exact
    /// misses reserve C1 and the caller's product sidecar before C2 makes the
    /// new ID visible. `PreparedProductCommit::commit` is infallible and runs
    /// under the C2 publication call.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_prepared<P, E, M>(
        &mut self,
        remainder_fingerprint: u64,
        root_transition_metadata: M,
        mut equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId, RootOrdinal, M) -> Result<P, E>,
        on_miss: impl FnOnce(
            StoreProductStateId,
            ModelRowId,
            RootOrdinal,
            &AdmittedRoot<'_>,
            M,
            &mut EvalContext<'_>,
        ) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        let root = self.root;
        if root.discovery_key() != self.relation || self.producer.discovery_key() != self.relation {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let row = root.row();
        let physical = self.rows.lookup_source(row).map_err(DiscoveryError::Row)?;
        let mut retention_limit = None;
        let mut charge = 0;
        let bounds = ctx.bounds().clone();
        let mut cancellation: Option<Stop> = None;
        let metadata = RefCell::new(Some(root_transition_metadata));
        let result = if let Some(source) = physical {
            let row_id = source.id();
            if self.store.backend_len() != self.row_ids.len()
                || self.row_ids.len() != self.origins.len()
            {
                return Err(DiscoveryError::Store(StoreError::new(
                    StoreErrorCode::KeyMismatch,
                )));
            }
            let row_ids = RefCell::new(&mut *self.row_ids);
            let origins = RefCell::new(&mut *self.origins);
            let origin_publisher = &mut *self.origin_publisher;
            let c2_len = self.store.backend_len();
            let result = self.store.discover_root_branch_prepared_by_fingerprint(
                self.ordinal,
                product_fingerprint(row_id, remainder_fingerprint),
                |id| {
                    if row_ids.borrow().get(id.index()).copied() != Some(row_id) {
                        Ok(false)
                    } else {
                        equals_retained(id)
                    }
                },
                |id| {
                    on_existing(
                        id,
                        row_id,
                        self.ordinal,
                        metadata
                            .borrow_mut()
                            .take()
                            .expect("one root branch callback"),
                    )
                    .map(PreparedC1ProductCommit::existing)
                    .map_err(ExactStoreError::Projection)
                },
                |id, ordinal| {
                    charge = check_position_retention(self.allowance, &mut retention_limit)?;
                    reserve_c1_sidecars(
                        c2_len,
                        id,
                        &mut row_ids.borrow_mut(),
                        &mut origins.borrow_mut(),
                    )
                    .map_err(ExactStoreError::Store)?;
                    let staged_origins = prepare_root_origins(origin_publisher, root, source)
                        .map_err(ExactStoreError::Store)?;
                    let product = on_miss(
                        id,
                        row_id,
                        ordinal,
                        root,
                        metadata
                            .borrow_mut()
                            .take()
                            .expect("one root branch callback"),
                        ctx,
                    )
                    .map_err(ExactStoreError::Projection)?;
                    Ok(PreparedC1ProductCommit::new(
                        product,
                        row_id,
                        staged_origins,
                    ))
                },
                || match bounds.poll() {
                    Ok(()) => Ok(()),
                    Err(stop) => {
                        cancellation = Some(stop);
                        Err(ExactStoreError::Store(StoreError::new(
                            StoreErrorCode::Cancelled,
                        )))
                    }
                },
            );
            drop(row_ids);
            drop(origins);
            result
        } else {
            ensure_slot(self.store)?;
            let rows = self.rows;
            let store = &mut *self.store;
            let row_ids = RefCell::new(&mut *self.row_ids);
            let origins = RefCell::new(&mut *self.origins);
            let allowance = &*self.allowance;
            let ordinal = self.ordinal;
            let origin_publisher = &mut *self.origin_publisher;
            let c2_len = store.backend_len();
            let mut row_failure = None;
            let mut callback_failure = None;
            let row_result = rows.reserve_admitted(row, |slot| {
                let mut reservation = None;
                if c2_len != row_ids.borrow().len()
                    || row_ids.borrow().len() != origins.borrow().len()
                {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                }
                let row_id = slot.id();
                let result = store.discover_root_branch_prepared_by_fingerprint(
                    ordinal,
                    product_fingerprint(row_id, remainder_fingerprint),
                    |id| {
                        if row_ids.borrow().get(id.index()).copied() != Some(row_id) {
                            Ok(false)
                        } else {
                            equals_retained(id)
                        }
                    },
                    |id| {
                        on_existing(
                            id,
                            row_id,
                            ordinal,
                            metadata
                                .borrow_mut()
                                .take()
                                .expect("one root branch callback"),
                        )
                        .map(PreparedC1ProductCommit::existing)
                        .map_err(ExactStoreError::Projection)
                    },
                    |id, branch_ordinal| {
                        charge = check_row_retention(allowance, row, &mut retention_limit)?;
                        reserve_c1_sidecars(
                            c2_len,
                            id,
                            &mut row_ids.borrow_mut(),
                            &mut origins.borrow_mut(),
                        )
                        .map_err(ExactStoreError::Store)?;
                        let staged_origins =
                            prepare_root_origins(origin_publisher, root, slot.source_witness())
                                .map_err(ExactStoreError::Store)?;
                        let prepared = on_miss(
                            id,
                            row_id,
                            branch_ordinal,
                            root,
                            metadata
                                .borrow_mut()
                                .take()
                                .expect("one root branch callback"),
                            ctx,
                        )
                        .map_err(ExactStoreError::Projection)?;
                        reservation = Some(slot.stage().map_err(|error| {
                            row_failure = Some(error);
                            ExactStoreError::Store(StoreError::new(StoreErrorCode::UnknownId))
                        })?);
                        Ok(PreparedC1ProductCommit::new(
                            prepared,
                            row_id,
                            staged_origins,
                        ))
                    },
                    || match bounds.poll() {
                        Ok(()) => Ok(()),
                        Err(stop) => {
                            cancellation = Some(stop);
                            Err(ExactStoreError::Store(StoreError::new(
                                StoreErrorCode::Cancelled,
                            )))
                        }
                    },
                );
                match result {
                    Ok(TypedRootDiscovery::New(id, branch_ordinal, committed)) => {
                        let staged = reservation.take().ok_or_else(|| {
                            DiscoveryError::Store(StoreError::new(StoreErrorCode::UnknownId))
                        })?;
                        Ok((staged, (id, branch_ordinal, committed)))
                    }
                    Ok(TypedRootDiscovery::Existing(_)) => Err(DiscoveryError::Store(
                        StoreError::new(StoreErrorCode::KeyMismatch),
                    )),
                    Err(ExactStoreError::Store(error)) => Err(DiscoveryError::Store(error)),
                    Err(ExactStoreError::Projection(error)) => {
                        callback_failure = Some(error);
                        Err(DiscoveryError::Store(StoreError::new(
                            StoreErrorCode::UnknownId,
                        )))
                    }
                }
            });
            drop(row_ids);
            drop(origins);
            if let Some(stop) = cancellation {
                return Err(DiscoveryError::Cancelled(
                    *crate::model_check::exec::record(ctx, stop)
                        .expect("a poll refusal is a canonical stop"),
                ));
            }
            if let Some(error) = row_failure {
                return Err(DiscoveryError::Row(error));
            }
            if let Some(error) = callback_failure {
                return Err(DiscoveryError::Callback(error));
            }
            if let Some(limit) = retention_limit {
                return Err(DiscoveryError::RetainedBytes { limit });
            }
            let admitted = row_result.map_err(DiscoveryError::Row)?;
            let (id, branch_ordinal, committed) = admitted?;
            let CommittedC1Product::New {
                row_id,
                origins,
                output,
            } = committed
            else {
                return Err(DiscoveryError::Store(StoreError::new(
                    StoreErrorCode::KeyMismatch,
                )));
            };
            commit_c1_sidecars(id, row_id, origins, &mut self.row_ids, &mut self.origins);
            if let Some(allowance) = self.allowance {
                allowance.used = allowance.used.saturating_add(charge);
            }
            debug_assert_eq!(branch_ordinal, self.ordinal);
            return Ok(CheckedStepDiscovery::New(id, output));
        };
        if let Some(stop) = cancellation {
            return Err(DiscoveryError::Cancelled(
                *crate::model_check::exec::record(ctx, stop)
                    .expect("a poll refusal is a canonical stop"),
            ));
        }
        if let Some(limit) = retention_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match result {
            Ok(TypedRootDiscovery::Existing(id)) => Ok(CheckedStepDiscovery::Existing(id)),
            Ok(TypedRootDiscovery::New(id, branch_ordinal, committed)) => {
                let CommittedC1Product::New {
                    row_id,
                    origins,
                    output,
                } = committed
                else {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                };
                commit_c1_sidecars(id, row_id, origins, &mut self.row_ids, &mut self.origins);
                if let Some(allowance) = self.allowance {
                    allowance.used = allowance.used.saturating_add(charge);
                }
                debug_assert_eq!(branch_ordinal, self.ordinal);
                Ok(CheckedStepDiscovery::New(id, output))
            }
            Err(ExactStoreError::Store(error)) => Err(DiscoveryError::Store(error)),
            Err(ExactStoreError::Projection(error)) => Err(DiscoveryError::Callback(error)),
        }
    }

    /// Publish one typed root branch through this original-root batch.
    /// The root ordinal is shared by every call on this publisher.
    pub fn discover_branch<P, E, M>(
        &mut self,
        remainder_fingerprint: u64,
        root_transition_metadata: M,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId, RootOrdinal, M) -> Result<P, E>,
        on_miss: impl FnOnce(
            StoreProductStateId,
            ModelRowId,
            RootOrdinal,
            &AdmittedRoot<'_>,
            M,
            &mut EvalContext<'_>,
        ) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        self.discover_prepared(
            remainder_fingerprint,
            root_transition_metadata,
            equals_retained,
            ctx,
            on_existing,
            on_miss,
        )
    }
}

/// Scoped root publisher for every C5 branch emitted by one admitted root.
pub type ProductRootPublisher<'a, 'root, 'r, 's, 'm, B, K> =
    PreparedRootBatch<'a, 'root, 'r, 's, 'm, B, K>;

impl<'p, 'r, 's, 'm, B, K> ParentPublisher<'p, 'r, 's, 'm, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: ExactKeyFingerprint,
{
    /// Publish a synthetic typed target over the retained parent row.
    /// Exact equality and both prepared callbacks are handled by the shared
    /// C2 typed index; the miss callback runs only after C2 reserves capacity.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_prepared_alias<P, E>(
        &mut self,
        fingerprint: impl FnOnce(ModelRowId) -> u64,
        mut equals_retained: impl FnMut(StoreProductStateId, ModelRowId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId) -> Result<P, E>,
        on_miss: impl FnOnce(StoreProductStateId, ModelRowId, &mut EvalContext<'_>) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        if self.producer.discovery_key() != self.relation {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let ordinal = self
            .store
            .discovery_ordinal(self.parent)
            .map_err(DiscoveryError::Store)?;
        if self.store.backend_len() != self.row_ids.len()
            || self.row_ids.len() != self.origins.len()
        {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::KeyMismatch,
            )));
        }
        let row_id = *self.row_ids.get(ordinal).ok_or_else(key_mismatch)?;
        let mut retained_limit = None;
        let mut charge = 0;
        let parent = self.parent;
        let bounds = ctx.bounds().clone();
        let mut cancellation: Option<Stop> = None;
        let row_ids = RefCell::new(&mut *self.row_ids);
        let origins = RefCell::new(&mut *self.origins);
        let origin_publisher = &mut *self.origin_publisher;
        let c2_len = self.store.backend_len();
        let allowance = &self.allowance;
        let store = &mut *self.store;
        let result = store
            .discover_synthetic_step_prepared_by_fingerprint(
                parent,
                product_fingerprint(row_id, fingerprint(row_id)),
                |id| {
                    if row_ids.borrow().get(id.index()).copied() != Some(row_id) {
                        Ok(false)
                    } else {
                        equals_retained(id, row_id)
                    }
                },
                |id| {
                    on_existing(id, row_id)
                        .map(PreparedC1ProductCommit::existing)
                        .map_err(ExactStoreError::Projection)
                },
                |id| {
                    charge = check_position_retention(allowance, &mut retained_limit)?;
                    reserve_c1_sidecars(
                        c2_len,
                        id,
                        &mut row_ids.borrow_mut(),
                        &mut origins.borrow_mut(),
                    )
                    .map_err(ExactStoreError::Store)?;
                    let bound = origins.borrow();
                    let origins = bound.get(ordinal).ok_or_else(|| {
                        ExactStoreError::Store(StoreError::new(StoreErrorCode::UnknownId))
                    })?;
                    let origins =
                        prepare_alias_origins(origin_publisher, &self.parent_context, origins)
                            .map_err(ExactStoreError::Store)?;
                    let product = on_miss(id, row_id, ctx).map_err(ExactStoreError::Projection)?;
                    Ok(PreparedC1ProductCommit::new(product, row_id, origins))
                },
                || match bounds.poll() {
                    Ok(()) => Ok(()),
                    Err(stop) => {
                        cancellation = Some(stop);
                        Err(ExactStoreError::Store(StoreError::new(
                            StoreErrorCode::Cancelled,
                        )))
                    }
                },
            )
            .map_err(|error| match error {
                ExactStoreError::Store(error) => DiscoveryError::Store(error),
                ExactStoreError::Projection(error) => DiscoveryError::Callback(error),
            });
        drop(row_ids);
        drop(origins);
        if let Some(stop) = cancellation {
            return Err(DiscoveryError::Cancelled(
                *crate::model_check::exec::record(ctx, stop)
                    .expect("a poll refusal is a canonical stop"),
            ));
        }
        if let Some(limit) = retained_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match result? {
            TypedDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            TypedDiscovery::New(id, committed) => {
                let CommittedC1Product::New {
                    row_id,
                    origins,
                    output,
                } = committed
                else {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                };
                commit_c1_sidecars(id, row_id, origins, self.row_ids, self.origins);
                if let Some(allowance) = self.allowance {
                    allowance.used = allowance.used.saturating_add(charge);
                }
                Ok(CheckedStepDiscovery::New(id, output))
            }
        }
    }
}

impl<'r, 's, 'm, R: ExactKeyView> CompositeDiscoveryStore<'r, 's, 'm, R> {
    /// Bind composite positions to one prepared C3 relation and row owner.
    pub fn new_composite(relation: &'r BorrowedRelation<'s, 'm>, max_states: usize) -> Self {
        Self::with_backend(relation, max_states, MemoryBackend::new(), None)
    }
}

impl<R: ExactKeyView + ExactKeyFingerprint, B: ExactKeyBackend<CompositeRowKey<R>>>
    ProductDiscoveryStore<'_, '_, '_, B, CompositeRowKey<R>>
{
    /// Publish an admitted root with its complete consumer remainder.
    /// The row identity is derived internally from the original root loan.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_product_root<Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        remainder: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<(R, T), E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        self.check_root(&root).map_err(DiscoveryError::Store)?;
        let row = root.row();
        let physical = self.rows.lookup_source(row).map_err(DiscoveryError::Row)?;
        let mut custody = None;
        let mut failure = None;
        let result = if let Some(source) = physical {
            let row_id = source.id();
            let query = CompositeRowKey::new(row_id, remainder);
            self.store
                .discover_root_bytes(&query, || {
                    let prepare = || {
                        let charge = prepare_sidecars(
                            &self.allowance,
                            None,
                            remainder,
                            &mut self.row_ids,
                            &mut self.origins,
                        )?;
                        let origins =
                            prepare_root_origins(&mut self.origin_publisher, &root, source)
                                .map_err(DiscoveryError::Store)?;
                        let (key, payload) = retain(root, ctx).map_err(DiscoveryError::Callback)?;
                        verify_remainder(&key, remainder)?;
                        custody = Some((row_id, origins, charge, payload));
                        Ok(CompositeRowKey::new(row_id, key))
                    };
                    prepare().map_err(|error| capture(&mut failure, error))
                })
                .map_err(DiscoveryError::Store)
        } else {
            ensure_slot(&self.store)?;
            let charge = prepare_sidecars(
                &self.allowance,
                Some(row),
                remainder,
                &mut self.row_ids,
                &mut self.origins,
            )?;
            self.rows
                .reserve_admitted(row, |slot| {
                    let row_id = slot.id();
                    let query = CompositeRowKey::new(row_id, remainder);
                    let mut reservation = None;
                    let result = self
                        .store
                        .discover_root_bytes(&query, || {
                            let prepare = || {
                                let origins = prepare_root_origins(
                                    &mut self.origin_publisher,
                                    &root,
                                    slot.source_witness(),
                                )
                                .map_err(DiscoveryError::Store)?;
                                let (key, payload) =
                                    retain(root, ctx).map_err(DiscoveryError::Callback)?;
                                verify_remainder(&key, remainder)?;
                                reservation = Some(slot.stage().map_err(DiscoveryError::Row)?);
                                custody = Some((row_id, origins, charge, payload));
                                Ok(CompositeRowKey::new(row_id, key))
                            };
                            prepare().map_err(|error| capture(&mut failure, error))
                        })
                        .map_err(DiscoveryError::Store)?;
                    let Insertion::New(_) = result else {
                        return Err(key_mismatch());
                    };
                    Ok((reservation.ok_or_else(key_mismatch)?, result))
                })
                .map_err(DiscoveryError::Row)?
        };
        if let Some(error) = failure {
            return Err(error);
        }
        match result? {
            Insertion::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            Insertion::New(id) => {
                let (row, origins, charge, payload) = custody.ok_or_else(key_mismatch)?;
                commit_c1_sidecars(id, row, origins, &mut self.row_ids, &mut self.origins);
                charge_retention(&mut self.allowance, charge);
                Ok(CheckedStepDiscovery::New(id, payload))
            }
        }
    }
}

impl<
        'p,
        'r,
        's,
        'm,
        R: ExactKeyView + ExactKeyFingerprint,
        B: ExactKeyBackend<CompositeRowKey<R>>,
    > ParentPublisher<'p, 'r, 's, 'm, B, CompositeRowKey<R>>
{
    /// Admit a new logical remainder on the parent's C1 row and its exact
    /// per-discovery origin custody.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_alias<Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        remainder: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(&mut EvalContext<'_>) -> Result<(R, T), E>,
    ) -> Result<CheckedStepDiscovery<(ModelRowId, T)>, DiscoveryError<E>> {
        let ordinal = self
            .store
            .discovery_ordinal(self.parent)
            .map_err(DiscoveryError::Store)?;
        let row = *self.row_ids.get(ordinal).ok_or_else(key_mismatch)?;
        let query = CompositeRowKey::new(row, remainder);
        let mut failure = None;
        let mut charge = 0;
        let result = self
            .store
            .discover_successor_by(self.parent, None, &query, || {
                let prepare = || {
                    charge = prepare_sidecars(
                        &self.allowance,
                        None,
                        remainder,
                        self.row_ids,
                        self.origins,
                    )?;
                    let origins = self.origins.get(ordinal).ok_or_else(key_mismatch)?;
                    let (key, payload) = retain(ctx).map_err(DiscoveryError::Callback)?;
                    verify_remainder(&key, remainder)?;
                    let origins = prepare_alias_origins(
                        &mut self.origin_publisher,
                        &self.parent_context,
                        origins,
                    )
                    .map_err(DiscoveryError::Store)?;
                    Ok((CompositeRowKey::new(row, key), (origins, payload)))
                };
                prepare().map_err(|error| capture(&mut failure, error))
            });
        if let Some(error) = failure {
            return Err(error);
        }
        match result.map_err(DiscoveryError::Store)? {
            CheckedStepDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            CheckedStepDiscovery::New(id, (origins, payload)) => {
                commit_c1_sidecars(id, row, origins, self.row_ids, self.origins);
                charge_retention(&mut self.allowance, charge);
                Ok(CheckedStepDiscovery::New(id, (row, payload)))
            }
        }
    }

    /// Lend the authenticated step and a publisher for zero or many logical
    /// successors. Physical and composite checks use the same retained owner.
    #[implements("FR-1097-AC-8", "FR-1097-AC-9", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn with_product_step<T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(
            CheckedProductPublisher<'_, '_, 'p, 'r, 's, 'm, B, R>,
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
        let physical = self
            .rows
            .lookup_source(step.post_state())
            .map_err(DiscoveryError::Row)?;
        visit(
            CheckedProductPublisher {
                parent: self,
                step,
                physical,
            },
            ctx,
        )
    }
}

impl<B, K> ParentPublisher<'_, '_, '_, '_, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: ExactKeyFingerprint,
{
    /// Admit one C5 target of the original producer-issued step. The publisher
    /// supplies the C1 identity to the target's fingerprint and exact comparison.
    /// The existing and miss callbacks stage per-occurrence product commits.
    /// An exact hit commits its edge under the retained ID without adding a state.
    ///
    /// # Errors
    /// Returns a typed error from step validation, admission, or a callback.
    #[implements("FR-1097-AC-8", "FR-1097-AC-9", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_product_step<P, E>(
        &mut self,
        step: StepRef<'_>,
        remainder_fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId) -> Result<P, E>,
        on_miss: impl FnOnce(
            StoreProductStateId,
            ModelRowId,
            StepRef<'_>,
            &mut EvalContext<'_>,
        ) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        self.with_prepared_step(step, ctx, |publisher, ctx| {
            publisher.discover_prepared(
                remainder_fingerprint,
                equals_retained,
                ctx,
                on_existing,
                on_miss,
            )
        })
    }
}

/// Publication authority scoped to one producer-issued StepRef.
pub struct CheckedProductPublisher<'a, 'step, 'p, 'r, 's, 'm, B, R> {
    parent: &'a mut ParentPublisher<'p, 'r, 's, 'm, B, CompositeRowKey<R>>,
    step: StepRef<'step>,
    physical: Option<ModelRowSourceWitness<'step>>,
}

/// Reusable C2 publisher for every typed product target emitted by one
/// authenticated physical step. It owns no alternate store or key bytes.
pub struct PreparedStepPublisher<'a, 'step, 'p, 'r, 's, 'm, B, K> {
    pub(super) parent: &'a mut ParentPublisher<'p, 'r, 's, 'm, B, K>,
    pub(super) step: StepRef<'step>,
    pub(super) physical: Option<ModelRowSourceWitness<'step>>,
}

/// Scoped publisher for every product branch emitted by one source root.
/// Its ordinal is allocated once and shared by all branch publications.
pub struct PreparedRootBatch<'a, 'root, 'r, 's, 'm, B, K> {
    root: &'a AdmittedRoot<'root>,
    store: &'a mut ExactStateStore<K, B>,
    rows: &'a ProductRows,
    row_ids: &'a mut Vec<ModelRowId>,
    origins: &'a mut Vec<RetainedRowOrigins>,
    allowance: &'a mut Option<RetainedAllowance>,
    relation: BorrowedRelationKey,
    producer: &'r BorrowedRelation<'s, 'm>,
    origin_publisher: &'a mut Option<RetainedOriginPublisher>,
    ordinal: RootOrdinal,
}

impl<R: ExactKeyView + ExactKeyFingerprint, B: ExactKeyBackend<CompositeRowKey<R>>>
    CheckedProductPublisher<'_, '_, '_, '_, '_, '_, B, R>
{
    /// Borrow the authenticated original step, including any producer metadata.
    pub fn step(&self) -> StepRef<'_> {
        self.step
    }

    /// Look up the step's exact C1 identity with this complete remainder.
    #[implements("FR-1097-AC-8", "FR-203-AC-14")]
    pub fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        remainder: &Q,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        self.physical
            .map(|source| {
                self.parent
                    .store
                    .lookup_bytes(&CompositeRowKey::new(source.id(), remainder))
            })
            .transpose()
            .map(Option::flatten)
    }

    /// Admit the step's original C1 row and supplied full logical remainder.
    /// The caller supplies the remainder only; it cannot name a different row.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_bytes<Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        remainder: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(&mut EvalContext<'_>) -> Result<(R, T), E>,
    ) -> Result<CheckedStepDiscovery<(ModelRowId, T)>, DiscoveryError<E>> {
        let step = self.step;
        let row = step.post_state();
        let parent_id = self.parent.parent;
        let parent_row = self.parent.parent_row;
        let mut charge = 0;
        let mut failure = None;
        let retain_position = |source: ModelRowSourceWitness<'_>| {
            let row_id = source.id();
            let (retained, payload) = retain(ctx).map_err(DiscoveryError::Callback)?;
            verify_remainder(&retained, remainder)?;
            let mut failure = None;
            let origins = prepare_step_origins(
                &mut self.parent.origin_publisher,
                step,
                source,
                &mut failure,
            )
            .map_err(|error| {
                failure.map_or(DiscoveryError::Store(error), DiscoveryError::Projection)
            })?;
            Ok((
                CompositeRowKey::new(row_id, retained),
                (row_id, origins, payload),
            ))
        };
        let mut admitted_source = self.physical;
        let result = if let Some(source) = self.physical {
            let row_id = source.id();
            let query = CompositeRowKey::new(row_id, remainder);
            self.parent
                .store
                .discover_checked_row(parent_id, parent_row, step, &query, |_, _| {
                    let prepare = || {
                        charge = prepare_sidecars(
                            &self.parent.allowance,
                            None,
                            remainder,
                            self.parent.row_ids,
                            self.parent.origins,
                        )?;
                        retain_position(source)
                    };
                    prepare().map_err(|error| capture(&mut failure, error))
                })
                .map_err(DiscoveryError::Store)
        } else {
            ensure_slot(self.parent.store)?;
            charge = prepare_sidecars(
                &self.parent.allowance,
                Some(row),
                remainder,
                self.parent.row_ids,
                self.parent.origins,
            )?;
            // The prospective row ID supports the borrowed composite query.
            // Only the admitted miss stages the row and retains the payload.
            self.parent
                .rows
                .reserve_admitted(row, |slot| {
                    let row_id = slot.id();
                    let query = CompositeRowKey::new(row_id, remainder);
                    let result = self
                        .parent
                        .store
                        .discover_checked_row(parent_id, parent_row, step, &query, |_, _| {
                            let prepare = || {
                                let source = slot.source_witness();
                                let (key, payload) = retain_position(source)?;
                                admitted_source = Some(source);
                                let reservation = slot.stage().map_err(DiscoveryError::Row)?;
                                Ok((key, (reservation, payload)))
                            };
                            prepare().map_err(|error| capture(&mut failure, error))
                        })
                        .map_err(DiscoveryError::Store)?;
                    match result {
                        CheckedStepDiscovery::New(id, (reservation, payload)) => {
                            Ok((reservation, CheckedStepDiscovery::New(id, payload)))
                        }
                        CheckedStepDiscovery::Existing(_) => Err(key_mismatch()),
                    }
                })
                .map_err(DiscoveryError::Row)?
        };
        if let Some(error) = failure {
            return Err(error);
        }
        match result? {
            CheckedStepDiscovery::Existing(id) => Ok(CheckedStepDiscovery::Existing(id)),
            CheckedStepDiscovery::New(id, (row_id, origins, payload)) => {
                commit_c1_sidecars(
                    id,
                    row_id,
                    origins,
                    self.parent.row_ids,
                    self.parent.origins,
                );
                self.physical = admitted_source;
                charge_retention(&mut self.parent.allowance, charge);
                Ok(CheckedStepDiscovery::New(id, (row_id, payload)))
            }
        }
    }
}

impl<
        R: ExactKeyView + ExactKeyFingerprint,
        B: ExactKeyBackend<CompositeRowKey<R>> + TypedExactKeyBackend<CompositeRowKey<R>>,
    > CheckedProductPublisher<'_, '_, '_, '_, '_, '_, B, R>
{
    /// Publish one typed C5 target through this authenticated, reusable step
    /// scope. The scope performs the physical C1 lookup once; each call uses
    /// that row identity for an independent full-composite C2 probe.
    pub fn discover<P, E>(
        &mut self,
        remainder_fingerprint: u64,
        equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId) -> Result<P, E>,
        on_miss: impl FnOnce(
            StoreProductStateId,
            ModelRowId,
            StepRef<'_>,
            &mut EvalContext<'_>,
        ) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        let mut publisher = PreparedStepPublisher {
            step: self.step,
            physical: self.physical,
            parent: &mut *self.parent,
        };
        let result = publisher.discover_prepared(
            remainder_fingerprint,
            equals_retained,
            ctx,
            on_existing,
            on_miss,
        );
        self.physical = publisher.physical;
        result
    }
}

impl<'a, 'step, 'p, 'r, 's, 'm, B, K> PreparedStepPublisher<'a, 'step, 'p, 'r, 's, 'm, B, K>
where
    B: ExactKeyBackend<K> + TypedExactKeyBackend<K>,
    K: ExactKeyFingerprint,
{
    /// Borrow the authenticated producer step for ordered transition metadata.
    pub fn step(&self) -> StepRef<'_> {
        self.step
    }

    /// Publish one logical C5 target through this reusable step boundary.
    /// C1 row identity is derived from the authenticated post-state; C2 uses
    /// the supplied fingerprint only to select candidates and calls the full
    /// retained-product equality callback before any miss reservation.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_prepared<P, E>(
        &mut self,
        remainder_fingerprint: u64,
        mut equals_retained: impl FnMut(StoreProductStateId) -> Result<bool, E>,
        ctx: &mut EvalContext<'_>,
        on_existing: impl FnOnce(StoreProductStateId, ModelRowId) -> Result<P, E>,
        on_miss: impl FnOnce(
            StoreProductStateId,
            ModelRowId,
            StepRef<'_>,
            &mut EvalContext<'_>,
        ) -> Result<P, E>,
    ) -> Result<CheckedStepDiscovery<P::Output>, DiscoveryError<E>>
    where
        P: PreparedProductCommit,
    {
        let step = self.step;
        let physical = self.physical;
        let candidate_row = step.post_state();
        let parent = &mut *self.parent;
        let mut retention_limit = None;
        let mut projection_failure = None;
        let mut charge = 0;
        let bounds = ctx.bounds().clone();
        let mut cancellation: Option<Stop> = None;
        let discovered = if let Some(source) = physical {
            let row_id = source.id();
            if parent.store.backend_len() != parent.row_ids.len()
                || parent.row_ids.len() != parent.origins.len()
            {
                return Err(DiscoveryError::Store(StoreError::new(
                    StoreErrorCode::KeyMismatch,
                )));
            }
            let row_ids = RefCell::new(&mut *parent.row_ids);
            let origins = RefCell::new(&mut *parent.origins);
            let origin_publisher = &mut *parent.origin_publisher;
            let c2_len = parent.store.backend_len();
            let result = parent.store.discover_step_prepared_by_fingerprint(
                product_fingerprint(row_id, remainder_fingerprint),
                parent.parent,
                parent.parent_row,
                step,
                |id| {
                    if row_ids.borrow().get(id.index()).copied() != Some(row_id) {
                        Ok(false)
                    } else {
                        equals_retained(id)
                    }
                },
                |id| {
                    on_existing(id, row_id)
                        .map(PreparedC1ProductCommit::existing)
                        .map_err(ExactStoreError::Projection)
                },
                |id| {
                    // This branch reuses an admitted C1 row. Charge its new
                    // C2 position overhead without charging the row image again.
                    charge = check_position_retention(&parent.allowance, &mut retention_limit)?;
                    reserve_c1_sidecars(
                        c2_len,
                        id,
                        &mut row_ids.borrow_mut(),
                        &mut origins.borrow_mut(),
                    )
                    .map_err(ExactStoreError::Store)?;
                    let origins = prepare_step_origins(
                        origin_publisher,
                        step,
                        source,
                        &mut projection_failure,
                    )
                    .map_err(ExactStoreError::Store)?;
                    let product =
                        on_miss(id, row_id, step, ctx).map_err(ExactStoreError::Projection)?;
                    Ok(PreparedC1ProductCommit::new(product, row_id, origins))
                },
                || match bounds.poll() {
                    Ok(()) => Ok(()),
                    Err(stop) => {
                        cancellation = Some(stop);
                        Err(ExactStoreError::Store(StoreError::new(
                            StoreErrorCode::Cancelled,
                        )))
                    }
                },
            );
            drop(row_ids);
            drop(origins);
            result
        } else {
            ensure_slot(parent.store)?;
            let rows = &parent.rows;
            let row_ids = RefCell::new(&mut parent.row_ids);
            let origins = RefCell::new(&mut parent.origins);
            let allowance = &parent.allowance;
            let store = &mut parent.store;
            let origin_publisher = &mut parent.origin_publisher;
            let c2_len = store.backend_len();
            let parent_id = parent.parent;
            let parent_row = parent.parent_row;
            let mut row_failure = None;
            let mut callback_failure = None;
            let mut admitted_source = None;
            let result = rows.reserve_admitted(candidate_row, |slot| {
                let mut row_reservation = None;
                if c2_len != row_ids.borrow().len()
                    || row_ids.borrow().len() != origins.borrow().len()
                {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                }
                let row_id = slot.id();
                let result = store.discover_step_prepared_by_fingerprint(
                    product_fingerprint(row_id, remainder_fingerprint),
                    parent_id,
                    parent_row,
                    step,
                    |id| {
                        if row_ids.borrow().get(id.index()).copied() != Some(row_id) {
                            Ok(false)
                        } else {
                            equals_retained(id)
                        }
                    },
                    |id| {
                        on_existing(id, row_id)
                            .map(PreparedC1ProductCommit::existing)
                            .map_err(ExactStoreError::Projection)
                    },
                    |id| {
                        charge =
                            check_row_retention(allowance, candidate_row, &mut retention_limit)?;
                        reserve_c1_sidecars(
                            c2_len,
                            id,
                            &mut row_ids.borrow_mut(),
                            &mut origins.borrow_mut(),
                        )
                        .map_err(ExactStoreError::Store)?;
                        let source = slot.source_witness();
                        let origins = prepare_step_origins(
                            origin_publisher,
                            step,
                            source,
                            &mut projection_failure,
                        )
                        .map_err(ExactStoreError::Store)?;
                        admitted_source = Some(source);
                        let prepared =
                            on_miss(id, row_id, step, ctx).map_err(ExactStoreError::Projection)?;
                        row_reservation = Some(slot.stage().map_err(|error| {
                            row_failure = Some(error);
                            ExactStoreError::Store(StoreError::new(StoreErrorCode::UnknownId))
                        })?);
                        Ok(PreparedC1ProductCommit::new(prepared, row_id, origins))
                    },
                    || match bounds.poll() {
                        Ok(()) => Ok(()),
                        Err(stop) => {
                            cancellation = Some(stop);
                            Err(ExactStoreError::Store(StoreError::new(
                                StoreErrorCode::Cancelled,
                            )))
                        }
                    },
                );
                match result {
                    Ok(TypedDiscovery::New(id, committed)) => {
                        let reservation = row_reservation.take().ok_or_else(|| {
                            DiscoveryError::Store(StoreError::new(StoreErrorCode::UnknownId))
                        })?;
                        Ok((reservation, (id, committed)))
                    }
                    Ok(TypedDiscovery::Existing(_)) => Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    ))),
                    Err(ExactStoreError::Store(error)) => Err(DiscoveryError::Store(error)),
                    Err(ExactStoreError::Projection(error)) => {
                        callback_failure = Some(error);
                        Err(DiscoveryError::Store(StoreError::new(
                            StoreErrorCode::UnknownId,
                        )))
                    }
                }
            });
            drop(row_ids);
            drop(origins);
            if let Some(stop) = cancellation {
                return Err(DiscoveryError::Cancelled(
                    *crate::model_check::exec::record(ctx, stop)
                        .expect("a poll refusal is a canonical stop"),
                ));
            }
            if let Some(error) = row_failure {
                return Err(DiscoveryError::Row(error));
            }
            if let Some(error) = callback_failure {
                return Err(DiscoveryError::Callback(error));
            }
            if let Some(error) = projection_failure {
                return Err(DiscoveryError::Projection(error));
            }
            if let Some(limit) = retention_limit {
                return Err(DiscoveryError::RetainedBytes { limit });
            }
            let admitted = result.map_err(DiscoveryError::Row)?;
            let (id, committed) = admitted?;
            let CommittedC1Product::New {
                row_id,
                origins,
                output,
            } = committed
            else {
                return Err(DiscoveryError::Store(StoreError::new(
                    StoreErrorCode::KeyMismatch,
                )));
            };
            commit_c1_sidecars(
                id,
                row_id,
                origins,
                &mut parent.row_ids,
                &mut parent.origins,
            );
            if let Some(allowance) = parent.allowance {
                allowance.used = allowance.used.saturating_add(charge);
            }
            self.physical = admitted_source;
            return Ok(CheckedStepDiscovery::New(id, output));
        };
        if let Some(error) = projection_failure {
            return Err(DiscoveryError::Projection(error));
        }
        if let Some(stop) = cancellation {
            return Err(DiscoveryError::Cancelled(
                *crate::model_check::exec::record(ctx, stop)
                    .expect("a poll refusal is a canonical stop"),
            ));
        }
        if let Some(limit) = retention_limit {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match discovered {
            Ok(TypedDiscovery::Existing(id)) => Ok(CheckedStepDiscovery::Existing(id)),
            Ok(TypedDiscovery::New(id, committed)) => {
                let CommittedC1Product::New {
                    row_id,
                    origins,
                    output,
                } = committed
                else {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                };
                commit_c1_sidecars(
                    id,
                    row_id,
                    origins,
                    &mut parent.row_ids,
                    &mut parent.origins,
                );
                if let Some(allowance) = parent.allowance {
                    allowance.used = allowance.used.saturating_add(charge);
                }
                Ok(CheckedStepDiscovery::New(id, output))
            }
            Err(ExactStoreError::Store(error)) => Err(DiscoveryError::Store(error)),
            Err(ExactStoreError::Projection(error)) => Err(DiscoveryError::Callback(error)),
        }
    }
}

/// Exact retained-key validation for the unmoved composite C5 path.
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

/// Retained-key accounting remains local to the unmoved composite C5 path.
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
        .and_then(|bytes| bytes.checked_add(crate::model_check::check::EN1_STATE_OVERHEAD_BYTES));
    match charge.filter(|charge| *charge <= allowance.limit - allowance.used) {
        Some(charge) => Ok(charge),
        None => {
            *denied = Some(allowance.limit);
            Err(StoreError::new(StoreErrorCode::Bound))
        }
    }
}

#[implements("FR-1097-AC-8", "FR-203-AC-14")]
fn verify_remainder<R: ExactKeyView + ExactKeyFingerprint, Q: ExactKeyView + ?Sized, E>(
    retained: &R,
    remainder: &Q,
) -> Result<(), DiscoveryError<E>> {
    verify_retained_key(retained, remainder).map_err(DiscoveryError::Store)?;
    let fingerprint = exact_key_view_fingerprint(remainder)
        .map_err(|_| DiscoveryError::Store(StoreError::new(StoreErrorCode::Read)))?;
    if ExactKeyFingerprint::exact_key_fingerprint(retained) != fingerprint {
        return Err(key_mismatch());
    }
    Ok(())
}

#[implements("FR-1097-AC-8", "FR-203-AC-14")]
fn prepare_sidecars<Q: ExactKeyView + ?Sized, E>(
    allowance: &Option<RetainedAllowance>,
    row: Option<RowRef<'_>>,
    remainder: &Q,
    row_ids: &mut Vec<ModelRowId>,
    origins: &mut Vec<RetainedRowOrigins>,
) -> Result<u64, DiscoveryError<E>> {
    let mut refused = None;
    let charge = if allowance.is_some() {
        let physical = match row {
            Some(row) => row
                .retention_bytes()
                .and_then(|bytes| u64::try_from(bytes).ok())
                .ok_or_else(|| {
                    DiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow))
                })?,
            None => 0,
        };
        let c1_identity_bytes = 16;
        let bytes = physical
            .checked_add(c1_identity_bytes)
            .ok_or_else(|| DiscoveryError::Store(StoreError::new(StoreErrorCode::IdOverflow)))?;
        let result = check_retention_bytes(allowance, bytes, remainder, &mut refused);
        if let Some(limit) = refused {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        result.map_err(DiscoveryError::Store)?
    } else {
        0
    };
    row_ids.try_reserve(1).map_err(|_| {
        DiscoveryError::Store(StoreError::allocation(std::mem::size_of::<ModelRowId>()))
    })?;
    origins.try_reserve(1).map_err(|_| {
        DiscoveryError::Store(StoreError::allocation(std::mem::size_of::<
            RetainedRowOrigins,
        >()))
    })?;
    Ok(charge)
}

fn charge_retention(allowance: &mut Option<RetainedAllowance>, charge: u64) {
    if let Some(allowance) = allowance {
        allowance.used += charge;
    }
}

fn key_mismatch<E>() -> DiscoveryError<E> {
    DiscoveryError::Store(StoreError::new(StoreErrorCode::KeyMismatch))
}

fn capture<E>(failure: &mut Option<DiscoveryError<E>>, error: DiscoveryError<E>) -> StoreError {
    *failure = Some(error);
    StoreError::new(StoreErrorCode::UnknownId)
}

#[cfg(test)]
mod tests;

#[cfg(test)]
mod typed_step_tests {
    use std::cell::Cell;

    use filament_semantic_value::checking::CheckMode;
    use fsl_eval::simulation::model::ModelSystem;
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
    };
    use fsl_eval::simulation::{test_route::with_ctx, ExpansionFailure, TransitionSystem};
    use fsl_replay_base::model_check::fingerprint::{FingerprintBits, FingerprintSeed};
    use ix_trace_rs::trace;

    use crate::counter::{self, CounterStarts as _};

    use super::*;

    #[test]
    #[trace("FR-126-AC-33")]
    fn fingerprint_row_discovery_matches_the_complete_digest() {
        let mut store = ExactStateStore::<Vec<u8>>::new(2);
        let options = FingerprintOptions {
            bits: FingerprintBits::Bits128,
            seed: FingerprintSeed::from_hex(&"31".repeat(32)).unwrap(),
        };
        let mut membership = FingerprintMembership::new(options);
        let first = StateDigest([0; 16]);
        let mut second = first;
        second.0[15] = 1;
        assert_eq!(first.index_fingerprint(), second.index_fingerprint());
        for digest in [first, second] {
            let result = store
                .discover_root_by_fingerprint(
                    digest.index_fingerprint(),
                    |id| membership.matches(id, digest),
                    |_, _| Ok(()),
                )
                .unwrap();
            assert!(matches!(result, TypedRootDiscovery::New(..)));
            membership.digests.push(digest);
        }
        for (ordinal, digest) in [first, second].into_iter().enumerate() {
            let result = store
                .discover_root_by_fingerprint(
                    digest.index_fingerprint(),
                    |id| membership.matches(id, digest),
                    |_, _| panic!("a digest hit at capacity must skip retention"),
                )
                .unwrap();
            assert!(
                matches!(result, TypedRootDiscovery::<()>::Existing(id) if id.index() == ordinal)
            );
        }
    }

    type CompositeMemoryPublisher<'p, 'r, 's, 'm> = ParentPublisher<
        'p,
        'r,
        's,
        'm,
        MemoryBackend<CompositeRowKey<Vec<u8>>>,
        CompositeRowKey<Vec<u8>>,
    >;

    #[derive(Default)]
    struct Product {
        state: Cell<Option<(StoreProductStateId, ModelRowId, u8)>>,
        edges: Cell<usize>,
        root_occurrences: std::cell::RefCell<Vec<(RootOrdinal, u8)>>,
    }

    struct Commit<'a> {
        product: &'a Product,
        new_state: Option<(ModelRowId, u8)>,
    }

    impl PreparedProductCommit for Commit<'_> {
        type Output = StoreProductStateId;

        fn commit(self, id: StoreProductStateId) -> Self::Output {
            if let Some((row, remainder)) = self.new_state {
                self.product.state.set(Some((id, row, remainder)));
            }
            self.product.edges.set(self.product.edges.get() + 1);
            id
        }
    }

    struct RootCommit<'a> {
        product: &'a Product,
        new_state: Option<(ModelRowId, u8)>,
        source: RootOrdinal,
        metadata: u8,
    }

    impl PreparedProductCommit for RootCommit<'_> {
        type Output = StoreProductStateId;

        fn commit(self, id: StoreProductStateId) -> Self::Output {
            if let Some((row, remainder)) = self.new_state {
                self.product.state.set(Some((id, row, remainder)));
            }
            self.product
                .root_occurrences
                .borrow_mut()
                .push((self.source, self.metadata));
            id
        }
    }

    struct PublishStep<'a, 'p, 'r, 's, 'm> {
        publisher: &'a mut CompositeMemoryPublisher<'p, 'r, 's, 'm>,
        product: &'a Product,
    }

    impl SuccessorSink for PublishStep<'_, '_, '_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            let product = self.product;
            self.publisher
                .with_product_step(step, ctx, |mut publisher, ctx| {
                    for remainder in [7, 8] {
                        let candidate = vec![remainder];
                        let result = publisher.discover(
                            exact_key_view_fingerprint(&candidate).unwrap(),
                            |id| {
                                Ok::<_, ()>(product.state.get().is_some_and(
                                    |(retained, _, value)| retained == id && value == remainder,
                                ))
                            },
                            ctx,
                            |_id, _row| {
                                Ok(Commit {
                                    product,
                                    new_state: None,
                                })
                            },
                            |_, row, _, _| {
                                Ok(Commit {
                                    product,
                                    new_state: Some((row, remainder)),
                                })
                            },
                        )?;
                        let CheckedStepDiscovery::New(id, committed) = result else {
                            panic!("both distinct targets must be new C2 positions");
                        };
                        assert_eq!(id, committed);
                    }
                    // The store is now at its three-position limit (root plus
                    // two branches). Repeating an exact target must probe the
                    // retained composite before attempting any reservation.
                    let candidate = vec![8];
                    let repeated =
                        publisher.discover(
                            exact_key_view_fingerprint(&candidate).unwrap(),
                            |id| {
                                Ok::<_, ()>(product.state.get().is_some_and(
                                    |(retained, _, value)| retained == id && value == 8,
                                ))
                            },
                            ctx,
                            |_id, _row| {
                                Ok(Commit {
                                    product,
                                    new_state: None,
                                })
                            },
                            |_, row, _, _| {
                                Ok(Commit {
                                    product,
                                    new_state: Some((row, 8)),
                                })
                            },
                        )?;
                    assert!(matches!(repeated, CheckedStepDiscovery::Existing(_)));
                    Ok::<_, DiscoveryError<()>>(())
                })
                .unwrap();
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-9", "FR-1097-AC-11", "FR-203-AC-14")]
    fn scoped_typed_step_publishes_multiple_branches_from_one_visit() {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = CompositeDiscoveryStore::new_composite(&relation, 3);
            let product = Product::default();
            let root = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        let candidate = vec![0];
                        publisher.discover_branch(
                            exact_key_view_fingerprint(&candidate).unwrap(),
                            11,
                            |_id| Ok::<_, ()>(false),
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, row, source, _, metadata, _| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: Some((row, 0)),
                                    source,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap();
            let CheckedStepDiscovery::New(root, root_commit) = root.unwrap() else {
                panic!("new root");
            };
            assert_eq!(root_commit, root);
            let root_row = store.row_id(root).unwrap();
            let repeated = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        let candidate = vec![0];
                        publisher.discover_branch(
                            exact_key_view_fingerprint(&candidate).unwrap(),
                            22,
                            |id| {
                                Ok::<_, ()>(product.state.get().is_some_and(
                                    |(retained, _, value)| retained == id && value == 0,
                                ))
                            },
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, row, source, _, metadata, _| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: Some((row, 0)),
                                    source,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap()
                .unwrap();
            let CheckedStepDiscovery::Existing(repeated_id) = repeated else {
                panic!("the second source root must hit the existing product ID")
            };
            assert_eq!(repeated_id, root);
            assert_eq!(
                *product.root_occurrences.borrow(),
                vec![(RootOrdinal(0), 11), (RootOrdinal(1), 22)]
            );
            let first_root_ordinal = store
                .store()
                .with_predecessor(root, |predecessor| predecessor.root_ordinal())
                .unwrap();
            assert_eq!(first_root_ordinal, Some(RootOrdinal(0)));
            store
                .with_parent(root, |row, context, publisher| {
                    let mut sink = PublishStep {
                        publisher,
                        product: &product,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )
                })
                .unwrap();
            assert_eq!(product.edges.get(), 3);
            let (id, row, _) = product.state.get().unwrap();
            assert_ne!(root_row, row);
            assert_eq!(store.row_id(id).unwrap(), row);
            assert_eq!(store.store().backend_len(), 3);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), 2);
        });
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn composite_fingerprint_collision_rejects_a_different_c1_row_before_c5_equality() {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![
            documents.start("first", &[("a", 0)]),
            documents.start("second", &[("a", 1)]),
        ];
        let first_candidate = vec![0];
        let first_remainder_fingerprint = exact_key_view_fingerprint(&first_candidate).unwrap();
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let roots = system.try_initial(ctx).unwrap();
            let first = &roots[0];
            let second = &roots[1];
            let relation = system
                .borrowed_relation(first, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = CompositeDiscoveryStore::<Vec<u8>>::new_composite(&relation, 4);
            let product = Product::default();
            let first_id = relation
                .with_admitted_root(first, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        publisher.discover_branch(
                            first_remainder_fingerprint,
                            1,
                            |_| Ok::<_, ()>(false),
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, row, source, _, metadata, _| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: Some((row, 0)),
                                    source,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap()
                .unwrap();
            let CheckedStepDiscovery::New(first_id, _) = first_id else {
                panic!("first root product must be new")
            };
            let first_row = store.row_id(first_id).unwrap();
            let second_row = relation
                .with_admitted_root(second, ctx, |root, _| {
                    Ok(store.rows.intern_row(root.row()).unwrap())
                })
                .unwrap();
            assert_ne!(first_row, second_row);

            // The combination is bijective in the mixed input. Choose the
            // second remainder fingerprint so both different row IDs land in
            // the same C2 candidate bucket.
            let second_fingerprint = (row_id_fingerprint(first_row)
                ^ first_remainder_fingerprint.rotate_left(23)
                ^ row_id_fingerprint(second_row))
            .rotate_right(23);
            assert_eq!(
                product_fingerprint(first_row, first_remainder_fingerprint),
                product_fingerprint(second_row, second_fingerprint)
            );
            let equality_calls = Cell::new(0);
            let second_id = relation
                .with_admitted_root(second, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        publisher.discover_branch(
                            second_fingerprint,
                            2,
                            |_| {
                                equality_calls.set(equality_calls.get() + 1);
                                Ok::<_, ()>(false)
                            },
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, row, source, _, metadata, _| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: Some((row, 1)),
                                    source,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap()
                .unwrap();
            assert!(matches!(second_id, CheckedStepDiscovery::New(_, _)));
            assert_eq!(equality_calls.get(), 0);
            let CheckedStepDiscovery::New(second_id, _) = second_id else {
                unreachable!()
            };
            assert_eq!(store.row_id(second_id).unwrap(), second_row);
        });
    }

    #[test]
    #[trace("FR-1097-AC-7", "FR-1097-AC-8", "FR-1097-AC-10")]
    fn dropped_origin_reservation_does_not_consume_the_next_binding() {
        let mut document: serde_json::Value =
            serde_json::from_slice(&counter::document(false)).unwrap();
        let counter_type = counter::key("Counter").node;
        document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == counter_type)
            .unwrap()["fields"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "identity": counter::key("Counter/link").node,
                "name": "link",
                "typeRef": counter_type,
                "presence": "optional",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {"generated": {
                    "generatorIdentity": counter::key("link").node,
                    "generatorVersion": "1.0.0",
                    "inputIdentities": [counter::key("link").node]
                }},
            }));
        let document = serde_json::to_vec(&document).unwrap();
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.write(
            "initial",
            counter::PACKAGE,
            vec![serde_json::json!({
                "population": counter::key("counters").node,
                "complete": true,
                "objects": [{
                    "key": "a",
                    "type": counter::key("Counter").node,
                    "fields": {
                        "value": {"integer": "0"},
                        "link": {"present": {"reference": {
                            "population": counter::key("counters").node,
                            "key": "a"
                        }}}
                    }
                }]
            })],
        )];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = CompositeDiscoveryStore::<Vec<u8>>::new_composite(&relation, 2);
            assert!(store.origin_publisher.is_some());
            let product = Product::default();
            let failed = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        publisher.discover_branch(
                            91,
                            9,
                            |_| Ok::<_, &'static str>(false),
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, &'static str>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, _, _, _, _, _| Err::<RootCommit<'_>, _>("staged failure"),
                        )
                    }))
                })
                .unwrap();
            assert!(matches!(
                failed,
                Err(DiscoveryError::Callback("staged failure"))
            ));
            assert_eq!(store.store().backend_len(), 0);
            assert!(store.rows.row_arenas.lock().unwrap().is_empty());

            let retry = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, ctx| {
                        publisher.discover_branch(
                            91,
                            10,
                            |_| Ok::<_, ()>(false),
                            ctx,
                            |_, _, source, metadata| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: None,
                                    source,
                                    metadata,
                                })
                            },
                            |_, row, source, _, metadata, _| {
                                Ok::<_, ()>(RootCommit {
                                    product: &product,
                                    new_state: Some((row, 9)),
                                    source,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap()
                .unwrap();
            let CheckedStepDiscovery::New(id, _) = retry else {
                panic!("retry after a dropped origin reservation must publish")
            };
            store.with_parent(id, |_, _, _| Ok::<_, ()>(())).unwrap();
        });
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn scoped_product_root_allocates_one_ordinal_for_zero_branches() {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = CompositeDiscoveryStore::<Vec<u8>>::new_composite(&relation, 2);
            let ordinal = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store.with_product_root(root, ctx, |publisher, _| {
                        Ok::<_, DiscoveryError<()>>(publisher.ordinal())
                    }))
                })
                .unwrap();
            let ordinal = ordinal.unwrap();
            assert_eq!(ordinal, RootOrdinal(0));
            assert_eq!(store.store().backend_len(), 0);
            assert!(store.rows.row_arenas.lock().unwrap().is_empty());
            assert!(store.rows.arenas.lock().unwrap().is_empty());
        });
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn typed_alias_keeps_row_custody_for_fifo_reopen() {
        let mut document: serde_json::Value =
            serde_json::from_slice(&counter::document(false)).unwrap();
        let counter_type = counter::key("Counter").node;
        let link_identity = counter::key("Counter/link").node;
        let generator_identity = counter::key("link").node;
        let object_type = document["types"]
            .as_array_mut()
            .unwrap()
            .iter_mut()
            .find(|ty| ty["identity"] == counter_type)
            .unwrap();
        object_type["fields"]
            .as_array_mut()
            .unwrap()
            .push(serde_json::json!({
                "identity": link_identity.clone(),
                "name": "link",
                "typeRef": counter_type,
                "presence": "optional",
                "nullable": false,
                "defaultKind": "none",
                "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
                "origin": {"generated": {"generatorIdentity": generator_identity.clone(),
                    "generatorVersion": "1.0.0", "inputIdentities": [generator_identity.clone()]}},
            }));
        let document = serde_json::to_vec(&document).unwrap();
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.write(
            "initial",
            counter::PACKAGE,
            vec![serde_json::json!({
                "population": counter::key("counters").node,
                "complete": true,
                "objects": [{
                    "key": "a",
                    "type": counter::key("Counter").node,
                    "fields": {
                        "value": {"integer": "0"},
                        "link": {"present": {"reference": {
                            "population": counter::key("counters").node,
                            "key": "a"
                        }}}
                    }
                }]
            })],
        )];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = ProductDiscoveryStore::new(&relation, 8);
            assert!(store.origin_publisher.is_some());
            let root = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store
                        .discover_root(root, ctx, |_, _| Ok::<_, ()>(()))
                        .unwrap())
                })
                .unwrap();
            let CheckedStepDiscovery::New(root, ()) = root else {
                panic!("new root")
            };
            let root_product = Product::default();
            let typed_root = relation
                .with_admitted_root(&start, ctx, |root_loan, ctx| {
                    Ok(store.with_root_batch(root_loan, ctx, |_root, batch, ctx| {
                        batch.discover_branch(
                            29,
                            7u8,
                            |_| Ok::<_, ()>(false),
                            ctx,
                            |_, _, ordinal, metadata| {
                                Ok(RootCommit {
                                    product: &root_product,
                                    new_state: None,
                                    source: ordinal,
                                    metadata,
                                })
                            },
                            |_, row, ordinal, _, metadata, _| {
                                Ok(RootCommit {
                                    product: &root_product,
                                    new_state: Some((row, 3)),
                                    source: ordinal,
                                    metadata,
                                })
                            },
                        )
                    }))
                })
                .unwrap()
                .unwrap();
            let CheckedStepDiscovery::New(typed_root, _) = typed_root else {
                panic!("typed root product must publish")
            };
            let root_existing_called = Cell::new(false);
            let root_alias = store
                .with_parent(typed_root, |_, _, publisher| {
                    publisher.discover_prepared_alias(
                        |_| 29,
                        |id, row| {
                            Ok::<_, ()>(root_product.state.get().is_some_and(
                                |(retained_id, retained_row, remainder)| {
                                    retained_id == id && retained_row == row && remainder == 3
                                },
                            ))
                        },
                        ctx,
                        |_, _| {
                            root_existing_called.set(true);
                            Ok(Commit {
                                product: &root_product,
                                new_state: None,
                            })
                        },
                        |_, _, _| panic!("matching root identity must take Existing"),
                    )
                })
                .unwrap();
            assert!(matches!(root_alias, CheckedStepDiscovery::Existing(id) if id == typed_root));
            assert!(root_existing_called.get());
            assert_eq!(root_product.edges.get(), 1);
            store
                .with_parent(root, |row, _, _| {
                    assert!(!row.bytes().is_empty());
                    Ok::<_, ()>(())
                })
                .unwrap();
            let physical_ids = store
                .with_parent(root, |row, observation, publisher| {
                    let mut sink = OriginStepSink {
                        publisher,
                        published: Vec::new(),
                    };
                    relation
                        .expand(
                            row,
                            &observation,
                            ctx,
                            &mut ExpansionScratch::new(&mut []),
                            &mut sink,
                        )
                        .expect("reference-bearing physical expansion succeeds");
                    Ok::<_, DiscoveryError<()>>(sink.published)
                })
                .unwrap();
            let step = *physical_ids.first().expect("physical successor exists");
            let step_row = store.row_id(step).unwrap();
            store
                .with_parent(step, |row, _, _| {
                    assert!(!row.bytes().is_empty());
                    Ok::<_, ()>(())
                })
                .unwrap();
            let product = Product::default();
            let alias = store
                .with_parent(step, |_, _, publisher| {
                    publisher.discover_prepared_alias(
                        |row| {
                            assert_eq!(row, step_row);
                            29
                        },
                        |_, row| {
                            Ok::<_, ()>(
                                product
                                    .state
                                    .get()
                                    .is_some_and(|(_, retained, _)| retained == row),
                            )
                        },
                        ctx,
                        |_id, _row| {
                            Ok(Commit {
                                product: &product,
                                new_state: None,
                            })
                        },
                        |_, row, _| {
                            Ok(Commit {
                                product: &product,
                                new_state: Some((row, 3)),
                            })
                        },
                    )
                })
                .unwrap();
            let CheckedStepDiscovery::New(alias, committed) = alias else {
                panic!("typed alias must be new")
            };
            assert_eq!(committed, alias);
            assert_eq!(store.row_id(alias).unwrap(), step_row);
            store
                .with_parent(alias, |row, _, _| {
                    assert!(row.bytes().len() > 0);
                    Ok::<_, ()>(())
                })
                .unwrap();
        });
    }

    struct OriginStepSink<'a, 'p, 'r, 's, 'm> {
        publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm>,
        published: Vec<StoreProductStateId>,
    }

    impl SuccessorSink for OriginStepSink<'_, '_, '_, '_, '_> {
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
            let discovered = self
                .publisher
                .discover_checked_step(step, ctx, |_, _| Ok::<_, ()>(()))
                .expect("origin-bearing step publishes under its exact parent visit");
            self.published.push(match discovered {
                CheckedStepDiscovery::New(id, ()) | CheckedStepDiscovery::Existing(id) => id,
            });
            Ok(())
        }
    }

    struct CancelAfterStage<'a, 'p, 'r, 's, 'm> {
        publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm>,
        product: &'a Product,
        fingerprint: u64,
        cancelled: bool,
    }

    impl SuccessorSink for CancelAfterStage<'_, '_, '_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            if self.cancelled {
                return Ok(());
            }
            let product = self.product;
            let fingerprint = self.fingerprint;
            let result = self
                .publisher
                .with_prepared_step(step, ctx, |publisher, ctx| {
                    publisher.discover_prepared(
                        fingerprint,
                        |_id| Ok::<_, ()>(false),
                        ctx,
                        |_, _| {
                            Ok(Commit {
                                product,
                                new_state: None,
                            })
                        },
                        |_, row, _, ctx| {
                            ctx.bounds()
                                .cancel()
                                .cancel(filament_exact::CancelCause::Requested);
                            Ok(Commit {
                                product,
                                new_state: Some((row, 5)),
                            })
                        },
                    )
                });
            assert!(matches!(result, Err(DiscoveryError::Cancelled(_))));
            self.cancelled = true;
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn cancellation_after_staging_does_not_publish_product_or_edge() {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = ProductDiscoveryStore::new(&relation, 3);
            let root = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store
                        .discover_root(root, ctx, |_, _| Ok::<_, ()>(()))
                        .unwrap())
                })
                .unwrap();
            let CheckedStepDiscovery::New(root, ()) = root else {
                panic!("new root")
            };
            let root_row = store.row_id(root).unwrap();
            let product = Product::default();
            store
                .with_parent(root, |row, context, publisher| {
                    let mut sink = CancelAfterStage {
                        publisher,
                        product: &product,
                        fingerprint: super::super::row_id_fingerprint(root_row),
                        cancelled: false,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    assert!(sink.cancelled);
                    Ok::<_, ExpansionFailure>(())
                })
                .unwrap();
            assert_eq!(store.store().backend_len(), 1);
            assert_eq!(product.edges.get(), 0);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), 1);
        });
    }

    struct DifferentRemainders<'a, 'p, 'r, 's, 'm> {
        publisher: &'a mut ParentPublisher<'p, 'r, 's, 'm>,
        product: &'a Product,
        fingerprints: [u64; 2],
        admitted: bool,
    }

    impl SuccessorSink for DifferentRemainders<'_, '_, '_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            ctx: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            if self.admitted {
                return Ok(());
            }
            let product = self.product;
            let fingerprints = self.fingerprints;
            let result = self
                .publisher
                .with_prepared_step(step, ctx, |publisher, ctx| {
                    for (index, remainder) in [3u8, 4].into_iter().enumerate() {
                        let result = publisher.discover_prepared(
                            fingerprints[index],
                            |id| {
                                Ok::<_, ()>(product.state.get().is_some_and(
                                    |(retained, _, value)| retained == id && value == remainder,
                                ))
                            },
                            ctx,
                            |_id, _row| {
                                Ok(Commit {
                                    product,
                                    new_state: None,
                                })
                            },
                            |_, row, _, _| {
                                Ok(Commit {
                                    product,
                                    new_state: Some((row, remainder)),
                                })
                            },
                        )?;
                        assert!(matches!(result, CheckedStepDiscovery::New(_, _)));
                        if index == 0 {
                            let allowance = publisher.parent.allowance.as_mut().unwrap();
                            allowance.limit = allowance
                                .used
                                .checked_add(super::super::super::check::EN1_STATE_OVERHEAD_BYTES)
                                .unwrap();
                        } else {
                            let allowance = publisher.parent.allowance.as_ref().unwrap();
                            assert_eq!(allowance.used, allowance.limit);
                        }
                    }
                    Ok::<_, DiscoveryError<()>>(())
                });
            assert!(result.is_ok(), "typed remainder publication failed");
            self.admitted = true;
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn new_remainder_on_retained_row_does_not_charge_row_again() {
        let document = counter::document(false);
        let source = format!(
            "{}invariant Safe using v on M::Counter at current {{ self.value >= 0 }}\n",
            counter::CONTRACT,
        );
        let package = counter::package_with_mode(&document, &source, CheckMode::Linked);
        let mut documents = crate::shared_world::ModelDocuments::new(document);
        let initial = vec![documents.start("initial", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, initial, &["a"]);
        with_ctx(|ctx| {
            let system = ModelSystem::new(subject.simulation, ctx).unwrap();
            let start = system.try_initial(ctx).unwrap().into_iter().next().unwrap();
            let relation = system
                .borrowed_relation(&start, "Safe", ctx)
                .unwrap()
                .unwrap();
            let mut store = ProductDiscoveryStore::new(&relation, 3).with_retained_limit(u64::MAX);
            let root = relation
                .with_admitted_root(&start, ctx, |root, ctx| {
                    Ok(store
                        .discover_root(root, ctx, |_, _| Ok::<_, ()>(()))
                        .unwrap())
                })
                .unwrap();
            let CheckedStepDiscovery::New(root, ()) = root else {
                panic!("new root")
            };
            let root_row = store.row_id(root).unwrap();
            let product = Product::default();
            store
                .with_parent(root, |row, context, publisher| {
                    let mut sink = DifferentRemainders {
                        publisher,
                        product: &product,
                        fingerprints: [31, 32],
                        admitted: false,
                    };
                    relation.expand(
                        row,
                        &context,
                        ctx,
                        &mut ExpansionScratch::new(&mut []),
                        &mut sink,
                    )?;
                    assert!(sink.admitted);
                    Ok::<_, ExpansionFailure>(())
                })
                .unwrap();
            assert_eq!(store.store().backend_len(), 3);
            assert_eq!(store.row_id(root).unwrap(), root_row);
            assert_eq!(store.rows.row_arenas.lock().unwrap().len(), 2);
        });
    }
}
