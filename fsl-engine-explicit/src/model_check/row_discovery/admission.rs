// SPDX-License-Identifier: AGPL-3.0-or-later
//! Admit a full C2 identity before retaining its authoritative C1 row.

use fsl_eval::simulation::NativeParentOrdinal;
use ix_trace_rs::implements;

use super::*;

impl<B: ExactKeyBackend<K>, K: ExactKeyView + ExactKeyFingerprint>
    ProductDiscoveryStore<'_, '_, '_, B, K>
{
    /// Publish a root by the caller's complete composite query. Its retained
    /// key and sidecar are made only after exact lookup and slot admission.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover_product_root<Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        root: AdmittedRoot<'_>,
        query: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(AdmittedRoot<'_>, &mut EvalContext<'_>) -> Result<(K, T), E>,
    ) -> Result<CheckedStepDiscovery<T>, DiscoveryError<E>> {
        self.check_root(&root).map_err(DiscoveryError::Store)?;
        self.publish_root(root, query, ctx, |root, ctx| {
            retain(root, ctx).map_err(DiscoveryError::Callback)
        })
    }
}

impl<'p, 'r, 's, 'm, B: ExactKeyBackend<K>, K> ParentPublisher<'p, 'r, 's, 'm, B, K> {
    /// Admit product control that leaves the pinned model row unchanged.
    /// A pending draw or a stutter keeps the parent's C1 ID and its original
    /// observation origins. The full alias key takes a C2 slot before any
    /// subsequent physical post can be admitted for that product state.
    #[implements("FR-1097-AC-11", "FR-196-AC-8", "FR-203-AC-14")]
    pub fn discover_alias<Q: ExactKeyView + ExactKeyFingerprint + ?Sized, T, E>(
        &mut self,
        query: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(&mut EvalContext<'_>) -> Result<(K, T), E>,
    ) -> Result<CheckedStepDiscovery<(ModelRowId, T)>, DiscoveryError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        let ordinal = self
            .store
            .discovery_ordinal(self.parent)
            .map_err(DiscoveryError::Store)?;
        let unknown = || StoreError::new(StoreErrorCode::UnknownId);
        let row = *self
            .row_ids
            .get(ordinal)
            .ok_or_else(|| DiscoveryError::Store(unknown()))?;
        let mut denied = None;
        let mut refused = None;
        let mut charge = 0;
        let result = self
            .store
            .discover_successor_by(self.parent, None, query, || {
                charge = check_retention_bytes(self.allowance, 0, query, &mut denied)?;
                self.row_ids
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(std::mem::size_of::<ModelRowId>()))?;
                self.origins.try_reserve(1).map_err(|_| {
                    StoreError::allocation(std::mem::size_of::<RetainedRowOrigins>())
                })?;
                let origins = self.origins.get(ordinal).cloned().ok_or_else(unknown)?;
                let (key, payload) = retain(ctx).map_err(|error| {
                    refused = Some(error);
                    unknown()
                })?;
                Ok((key, (origins, payload)))
            });
        if let Some(error) = refused {
            return Err(DiscoveryError::Callback(error));
        }
        if let Some(limit) = denied {
            return Err(DiscoveryError::RetainedBytes { limit });
        }
        match result.map_err(DiscoveryError::Store)? {
            CheckedStepDiscovery::Existing(id) => {
                let existing = self
                    .store
                    .discovery_ordinal(id)
                    .map_err(DiscoveryError::Store)?;
                if self.row_ids.get(existing) != Some(&row) {
                    return Err(DiscoveryError::Store(StoreError::new(
                        StoreErrorCode::KeyMismatch,
                    )));
                }
                Ok(CheckedStepDiscovery::Existing(id))
            }
            CheckedStepDiscovery::New(id, (origins, payload)) => {
                self.record_row(id, row, Some(origins))?;
                if let Some(allowance) = &mut self.allowance {
                    allowance.used += charge;
                }
                Ok(CheckedStepDiscovery::New(id, (row, payload)))
            }
        }
    }

    /// Lend the original occurrence and its model projection without
    /// publishing either a C2 position or C1 row. The visitor uses the same
    /// owner to look up or admit the complete product identity.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn with_product_step<T, E>(
        &mut self,
        step: StepRef<'_>,
        ctx: &mut EvalContext<'_>,
        visit: impl FnOnce(
            &CanonicalKeyProjection,
            CheckedProductPublisher<'_, '_, 'p, 'r, 's, 'm, B, K>,
            &mut EvalContext<'_>,
        ) -> Result<T, DiscoveryError<E>>,
    ) -> Result<T, DiscoveryError<E>> {
        let ordinal = self
            .store
            .discovery_ordinal(self.parent)
            .map_err(DiscoveryError::Store)?;
        if !step.is_successor_of(
            self.relation,
            self.parent_row,
            NativeParentOrdinal(ordinal as u128),
        ) {
            return Err(DiscoveryError::Store(StoreError::new(
                StoreErrorCode::UnknownId,
            )));
        }
        let model = self
            .producer
            .project_canonical_key(step.post_state(), ctx)
            .map_err(DiscoveryError::Projection)?;
        let publisher = CheckedProductPublisher {
            parent: self,
            step,
            model: &model,
        };
        visit(&model, publisher, ctx)
    }
}

/// Scoped publication authority for one original borrowed successor.
pub struct CheckedProductPublisher<'a, 'step, 'p, 'r, 's, 'm, B, K> {
    parent: &'a mut ParentPublisher<'p, 'r, 's, 'm, B, K>,
    step: StepRef<'step>,
    model: &'a CanonicalKeyProjection,
}

impl<B: ExactKeyBackend<K>, K> CheckedProductPublisher<'_, '_, '_, '_, '_, '_, B, K> {
    /// Lend the successful occurrence and its original weighted draw.
    pub fn step(&self) -> StepRef<'_> {
        self.step
    }

    /// Query the complete product identity in this owner's C2 history.
    #[implements("FR-1097-AC-8", "FR-203-AC-14")]
    pub fn lookup<Q: ExactKeyView + ?Sized>(
        &self,
        query: &Q,
    ) -> Result<Option<StoreProductStateId>, StoreError> {
        self.parent.store.lookup_bytes(query)
    }

    /// Discover the complete position in this owner's C2 history. The caller
    /// provides both full queries using the original model projections and its
    /// own property progress. Only an admitted composite miss calls `retain`
    /// and attaches a C1 row. The new payload has the C1 row ID and caller data.
    #[implements("FR-1097-AC-8", "FR-1097-AC-11", "FR-203-AC-14")]
    pub fn discover<P: ExactKeyView + ?Sized, Q: ExactKeyView + ?Sized, T, E>(
        &mut self,
        parent: &P,
        query: &Q,
        ctx: &mut EvalContext<'_>,
        retain: impl FnOnce(&mut EvalContext<'_>) -> Result<(K, T), E>,
    ) -> Result<CheckedStepDiscovery<(ModelRowId, T)>, DiscoveryError<E>>
    where
        K: ExactKeyView + ExactKeyFingerprint,
    {
        self.parent
            .publish_checked_step(self.step, ctx, parent, query, self.model, |_, ctx| {
                retain(ctx).map_err(DiscoveryError::Callback)
            })
    }
}

#[cfg(test)]
mod tests;
