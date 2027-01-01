// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit a full C2 identity before retaining its authoritative C1 row.

use super::*;
use fsl_engine_kernel::model_check::runtime_contract::Insertion;
use fsl_engine_kernel::model_check::store::{
    exact_key_view_fingerprint, exact_key_views_equal, ExactKeyAccessError, ExactKeyFingerprint,
    ExactKeyView,
};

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
        let physical = self.rows.lookup(row).map_err(DiscoveryError::Row)?;
        let mut custody = None;
        let mut failure = None;
        let result = if let Some(row_id) = physical {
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
                        let origins = root.retain_origins();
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
                                let origins = root.retain_origins();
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
                self.record_row(id, Some(row), Some(origins))
                    .map_err(DiscoveryError::Store)?;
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
                    let origins = self
                        .origins
                        .get(ordinal)
                        .cloned()
                        .ok_or_else(key_mismatch)?;
                    let (key, payload) = retain(ctx).map_err(DiscoveryError::Callback)?;
                    verify_remainder(&key, remainder)?;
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
                self.record_row(id, row, Some(origins))?;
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
            .lookup(step.post_state())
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

/// Publication authority scoped to one producer-issued StepRef.
pub struct CheckedProductPublisher<'a, 'step, 'p, 'r, 's, 'm, B, R> {
    parent: &'a mut ParentPublisher<'p, 'r, 's, 'm, B, CompositeRowKey<R>>,
    step: StepRef<'step>,
    physical: Option<ModelRowId>,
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
            .map(|row| {
                self.parent
                    .store
                    .lookup_bytes(&CompositeRowKey::new(row, remainder))
            })
            .transpose()
            .map(Option::flatten)
    }

    /// Admit the step's original C1 row and supplied full logical remainder.
    /// The caller supplies the remainder only; it cannot name a different row.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover<Q: ExactKeyView + ?Sized, T, E>(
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
        let retain_position = |row_id| {
            let (retained, payload) = retain(ctx).map_err(DiscoveryError::Callback)?;
            verify_remainder(&retained, remainder)?;
            let origins = step
                .retain_origins()
                .map_err(|error| DiscoveryError::Projection(error.into()))?;
            Ok((
                CompositeRowKey::new(row_id, retained),
                (row_id, origins, payload),
            ))
        };
        let result = if let Some(row_id) = self.physical {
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
                        retain_position(row_id)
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
                                let (key, payload) = retain_position(row_id)?;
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
                self.parent.record_row(id, row_id, Some(origins))?;
                self.physical = Some(row_id);
                charge_retention(&mut self.parent.allowance, charge);
                Ok(CheckedStepDiscovery::New(id, (row_id, payload)))
            }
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
