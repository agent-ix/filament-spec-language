// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed product-key projection for the shared C2 discovery store.

use super::{BoundedState, FingerprintOptions, ProductKey};
use fsl_engine_kernel::model_check::runtime_contract::{
    StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{
    ExactKeyAccessError, ExactKeyBackend, ExactKeyFingerprint, ExactKeyView, ExactStateStore,
};
use fsl_eval::automaton::StateId;
use fsl_eval_kernel::exact_key_index::ExactKeyFingerprintBuilder;
use fsl_replay_base::model_check::fingerprint::fingerprint_into;

/// The original, in-memory identity supplied by the evaluator. Compare
/// slices directly in root and successor ordering, without a second copy
/// or the file-transfer buffers used by general state-key ordering.
pub(super) struct Original(pub(super) super::StateKey);

impl std::ops::Deref for Original {
    type Target = [u8];

    fn deref(&self) -> &[u8] {
        self.0.as_bytes()
    }
}

impl PartialEq for Original {
    fn eq(&self, other: &Self) -> bool {
        self.0.as_bytes() == other.0.as_bytes()
    }
}

impl Eq for Original {}

impl PartialOrd for Original {
    fn partial_cmp(&self, other: &Self) -> Option<std::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

impl Ord for Original {
    fn cmp(&self, other: &Self) -> std::cmp::Ordering {
        self.0.as_bytes().cmp(other.0.as_bytes())
    }
}

/// Fixed scratch retained while a borrowed composite query is active.
pub(super) const WORKSPACE: u64 = std::mem::size_of::<ProductKeyView<'static>>() as u64;

/// Borrowed full product identity. Its logical byte stream is stable across
/// chunk boundaries and includes the residual monitor state.
pub(super) struct ProductKeyView<'a> {
    model: &'a [u8],
    fingerprint: [u8; 16],
    fingerprint_len: usize,
    monitor: &'a [StateId],
    distance: usize,
    canonical: &'a [BoundedState],
}

impl<'a> ProductKeyView<'a> {
    /// Build a borrowed query, allocating model-key bytes only in fingerprint mode.
    pub(super) fn new(product: ProductKey<'a>, options: Option<FingerprintOptions>) -> Self {
        let (model, monitor, distance, canonical) = product;
        let mut fingerprint = [0; 16];
        let fingerprint_len = options.map_or(0, |options| {
            fingerprint_into(options, model, &mut fingerprint)
        });
        Self {
            model,
            fingerprint,
            fingerprint_len,
            monitor,
            distance,
            canonical,
        }
    }

    fn model_bytes(&self) -> &[u8] {
        if self.fingerprint_len == 0 {
            self.model
        } else {
            &self.fingerprint[..self.fingerprint_len]
        }
    }

    fn visit<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        fn number<V>(visitor: &mut V, value: u64) -> Result<(), ExactKeyAccessError>
        where
            V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
        {
            visitor(&value.to_le_bytes())
        }

        visitor(b"FSL-product-key-v1")?;
        number(
            visitor,
            u64::try_from(self.model_bytes().len()).map_err(|_| ExactKeyAccessError::Read)?,
        )?;
        visitor(self.model_bytes())?;
        number(
            visitor,
            u64::try_from(self.monitor.len()).map_err(|_| ExactKeyAccessError::Read)?,
        )?;
        for state in self.monitor {
            number(
                visitor,
                u64::try_from(state.index()).map_err(|_| ExactKeyAccessError::Read)?,
            )?;
        }
        number(
            visitor,
            u64::try_from(self.distance).map_err(|_| ExactKeyAccessError::Read)?,
        )?;
        number(
            visitor,
            u64::try_from(self.canonical.len()).map_err(|_| ExactKeyAccessError::Read)?,
        )?;
        for state in self.canonical {
            match state {
                BoundedState::Open { remaining } => {
                    visitor(&[0])?;
                    number(visitor, *remaining)?;
                }
                BoundedState::Idle => visitor(&[1])?,
                BoundedState::Accept => visitor(&[2])?,
                BoundedState::Reject => visitor(&[3])?,
            }
        }
        Ok(())
    }
}

impl ExactKeyView for ProductKeyView<'_> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        self.visit(visitor)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        let mut length = 0_u64;
        self.visit(&mut |chunk| {
            length = length
                .checked_add(u64::try_from(chunk.len()).map_err(|_| ExactKeyAccessError::Read)?)
                .ok_or(ExactKeyAccessError::Read)?;
            Ok(())
        })?;
        Ok(length)
    }
}

impl ExactKeyFingerprint for ProductKeyView<'_> {
    fn exact_key_fingerprint(&self) -> u64 {
        if self.exact_len().is_err() {
            return u64::MAX;
        }
        let mut fingerprint = ExactKeyFingerprintBuilder::default();
        match self.visit(&mut |chunk| {
            fingerprint.update(chunk).ok_or(ExactKeyAccessError::Read)?;
            Ok(())
        }) {
            Ok(()) => fingerprint.finish(),
            Err(_) => u64::MAX,
        }
    }
}

/// Materialize the exact retained key only after the C2 lookup misses.
pub(super) fn retain_key(view: &ProductKeyView<'_>) -> Result<Vec<u8>, ExactKeyAccessError> {
    let length = usize::try_from(view.exact_len()?).map_err(|_| ExactKeyAccessError::Read)?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(length)
        .map_err(|_| ExactKeyAccessError::Allocation {
            requested_bytes: length,
        })?;
    view.visit(&mut |chunk| {
        bytes.extend_from_slice(chunk);
        Ok(())
    })?;
    Ok(bytes)
}

/// Reconstruct the model-key component from a retained composite C2 key.
/// Only that component is materialized, and only when a witness or certificate
/// needs it; the node itself retains the store-issued ID.
pub(super) fn retained_model_key<B>(
    store: &ExactStateStore<Vec<u8>, B>,
    id: StoreProductStateId,
) -> Result<Vec<u8>, StoreError>
where
    B: ExactKeyBackend<Vec<u8>>,
{
    let mut collector = ModelKeyCollector::default();
    store.with_key(id, |chunk| collector.push(chunk))?;
    collector
        .finish()
        .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))
}

#[derive(Default)]
struct ModelKeyCollector {
    header: Vec<u8>,
    model_len: Option<usize>,
    model: Vec<u8>,
}

impl ModelKeyCollector {
    fn push(&mut self, mut chunk: &[u8]) -> Result<(), ExactKeyAccessError> {
        let header_len = b"FSL-product-key-v1".len() + std::mem::size_of::<u64>();
        if self.model_len.is_none() {
            let count = (header_len - self.header.len()).min(chunk.len());
            self.header
                .try_reserve(count)
                .map_err(|_| ExactKeyAccessError::Allocation {
                    requested_bytes: header_len,
                })?;
            self.header.extend_from_slice(&chunk[..count]);
            chunk = &chunk[count..];
            if self.header.len() < header_len {
                return Ok(());
            }
            let (magic, encoded_len) = self.header.split_at(b"FSL-product-key-v1".len());
            if magic != b"FSL-product-key-v1" {
                return Err(ExactKeyAccessError::KeyMismatch);
            }
            let encoded_len: [u8; 8] = encoded_len
                .try_into()
                .map_err(|_| ExactKeyAccessError::KeyMismatch)?;
            let model_len = usize::try_from(u64::from_le_bytes(encoded_len))
                .map_err(|_| ExactKeyAccessError::Read)?;
            self.model.try_reserve_exact(model_len).map_err(|_| {
                ExactKeyAccessError::Allocation {
                    requested_bytes: model_len,
                }
            })?;
            self.model_len = Some(model_len);
        }
        if let Some(model_len) = self.model_len {
            let count = model_len.saturating_sub(self.model.len()).min(chunk.len());
            self.model.extend_from_slice(&chunk[..count]);
        }
        Ok(())
    }

    fn finish(self) -> Result<Vec<u8>, ExactKeyAccessError> {
        if self.model_len == Some(self.model.len()) {
            Ok(self.model)
        } else {
            Err(ExactKeyAccessError::KeyMismatch)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::store::{ExactStateStore, Insertion};
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn composite_hit_does_not_retain_again_and_residuals_remain_distinct() {
        let monitor = [StateId::interned(3)];
        let idle = [BoundedState::Idle];
        let open = [BoundedState::Open { remaining: 2 }];
        let idle_key = ProductKeyView::new((b"same-model", &monitor, 1, &idle), None);
        let open_key = ProductKeyView::new((b"same-model", &monitor, 1, &open), None);
        let mut store = ExactStateStore::<Vec<u8>>::new(4);
        let Insertion::New(idle_id) = store
            .discover_root_bytes(&idle_key, || Ok(retain_key(&idle_key).expect("valid key")))
            .unwrap()
        else {
            panic!("first composite is a new root");
        };

        let mut retained = false;
        assert_eq!(
            store
                .discover_bytes(&idle_key, |_| {
                    retained = true;
                    Err(
                        fsl_engine_kernel::model_check::runtime_contract::StoreError::new(
                            fsl_engine_kernel::model_check::runtime_contract::StoreErrorCode::Bound,
                        ),
                    )
                })
                .unwrap(),
            Insertion::Existing(idle_id)
        );
        assert!(!retained, "a repeated composite hit keeps no second key");
        assert_eq!(store.lookup_bytes(&open_key).unwrap(), None);

        let Insertion::New(open_id) = store
            .discover_root_bytes(&open_key, || Ok(retain_key(&open_key).expect("valid key")))
            .unwrap()
        else {
            panic!("a distinct residual is a separate product state");
        };
        assert_ne!(idle_id, open_id);
        assert_eq!(store.backend_len(), 2);

        let mut spilled = ExactStateStore::with_backend(
            2,
            fsl_replay_base::model_check::spill::SeenSetBackend::<Vec<u8>>::new(Some(0)),
        );
        let Insertion::New(spilled_id) = spilled
            .discover_root_bytes(&idle_key, || Ok(retain_key(&idle_key).expect("valid key")))
            .unwrap()
        else {
            panic!("spilled composite is a new root");
        };
        assert_eq!(
            retained_model_key(&spilled, spilled_id).unwrap(),
            b"same-model"
        );
        spilled.close().unwrap();
    }
}
