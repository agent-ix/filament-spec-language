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
use fsl_eval::simulation::StateKey;
use fsl_eval_kernel::exact_key_index::{ExactKeyFingerprintBuilder, ExactKeyStorageFailure};
use fsl_replay_base::model_check::fingerprint::fingerprint_into;
use std::os::unix::fs::FileExt;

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
    violation_occurrence: Option<u64>,
}

impl<'a> ProductKeyView<'a> {
    /// Build a borrowed query, allocating model-key bytes only in fingerprint mode.
    pub(super) fn new(product: ProductKey<'a>, options: Option<FingerprintOptions>) -> Self {
        Self::new_with_violation(product, options, None)
    }

    /// Give one path-specific violating occurrence its own terminal identity.
    pub(super) fn new_with_violation(
        product: ProductKey<'a>,
        options: Option<FingerprintOptions>,
        violation_occurrence: Option<u64>,
    ) -> Self {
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
            violation_occurrence,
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
        if let Some(occurrence) = self.violation_occurrence {
            visitor(&[4])?;
            number(visitor, occurrence)?;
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

/// Return a persistent model-key reference backed by the existing C2 key
/// segment, when the exact backend spills its keys.
pub(super) fn retained_model_key_ref<B>(
    store: &ExactStateStore<Vec<u8>, B>,
    id: StoreProductStateId,
) -> Result<Option<StateKey>, StoreError>
where
    B: ExactKeyBackend<Vec<u8>>,
{
    let Some((file, offset, len)) = store.retained_file_range(id)? else {
        return Ok(None);
    };
    const MAGIC: &[u8] = b"FSL-product-key-v1";
    let header_len = MAGIC.len() + std::mem::size_of::<u64>();
    if len < header_len {
        return Err(StoreError::new(StoreErrorCode::KeyMismatch));
    }
    let mut header = [0_u8; 26];
    file.read_exact_at(&mut header, offset)
        .map_err(|error| spill_key_read_error(Some(0), error))?;
    let (magic, encoded_len) = header.split_at(MAGIC.len());
    if magic != MAGIC {
        return Err(StoreError::new(StoreErrorCode::KeyMismatch));
    }
    let encoded_len: [u8; 8] = encoded_len
        .try_into()
        .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
    let model_len = usize::try_from(u64::from_le_bytes(encoded_len))
        .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))?;
    if model_len > len.saturating_sub(header_len) {
        return Err(StoreError::new(StoreErrorCode::KeyMismatch));
    }
    let model_offset = offset
        .checked_add(u64::try_from(header_len).map_err(|_| StoreError::new(StoreErrorCode::Read))?)
        .ok_or_else(|| StoreError::new(StoreErrorCode::KeyMismatch))?;
    StateKey::from_file_range(file, model_offset, model_len)
        .map(Some)
        .map_err(|error| spill_key_read_error(Some(0), error))
}

fn spill_key_read_error(segment: Option<u64>, error: std::io::Error) -> StoreError {
    StoreError::storage(ExactKeyStorageFailure {
        store: "seen-set",
        operation: "read",
        category: match error.kind() {
            std::io::ErrorKind::PermissionDenied => "permission-denied",
            std::io::ErrorKind::InvalidData | std::io::ErrorKind::UnexpectedEof => "invalid-data",
            std::io::ErrorKind::StorageFull => "no-space",
            _ => "other",
        },
        segment,
        requested_bytes: None,
    })
}

/// Compare the model component through C2's borrowed key visitor without
/// allocating a second model-key buffer.
pub(super) fn retained_model_key_matches<B>(
    store: &ExactStateStore<Vec<u8>, B>,
    id: StoreProductStateId,
    expected: &[u8],
) -> Result<bool, StoreError>
where
    B: ExactKeyBackend<Vec<u8>>,
{
    let mut matcher = ModelKeyMatcher::new(expected);
    store.with_key(id, |chunk| matcher.push(chunk))?;
    matcher
        .finish()
        .map_err(|_| StoreError::new(StoreErrorCode::KeyMismatch))
}

pub(super) fn retained_model_key_matches_identity<B>(
    store: &ExactStateStore<Vec<u8>, B>,
    id: StoreProductStateId,
    key: &[u8],
    options: Option<FingerprintOptions>,
) -> Result<bool, StoreError>
where
    B: ExactKeyBackend<Vec<u8>>,
{
    let mut fingerprint = [0_u8; 16];
    let expected = options.map_or(key, |options| {
        let len = fingerprint_into(options, key, &mut fingerprint);
        &fingerprint[..len]
    });
    retained_model_key_matches(store, id, expected)
}

struct ModelKeyMatcher<'a> {
    expected: &'a [u8],
    header: Vec<u8>,
    model_len: Option<usize>,
    compared: usize,
    matches: bool,
}

impl<'a> ModelKeyMatcher<'a> {
    fn new(expected: &'a [u8]) -> Self {
        Self {
            expected,
            header: Vec::new(),
            model_len: None,
            compared: 0,
            matches: true,
        }
    }

    fn push(&mut self, mut chunk: &[u8]) -> Result<(), ExactKeyAccessError> {
        const MAGIC: &[u8] = b"FSL-product-key-v1";
        let header_len = MAGIC.len() + std::mem::size_of::<u64>();
        if self.model_len.is_none() {
            let count = (header_len - self.header.len()).min(chunk.len());
            self.header.extend_from_slice(&chunk[..count]);
            chunk = &chunk[count..];
            if self.header.len() < header_len {
                return Ok(());
            }
            let (magic, encoded_len) = self.header.split_at(MAGIC.len());
            if magic != MAGIC {
                return Err(ExactKeyAccessError::KeyMismatch);
            }
            let encoded_len: [u8; 8] = encoded_len
                .try_into()
                .map_err(|_| ExactKeyAccessError::KeyMismatch)?;
            let model_len = usize::try_from(u64::from_le_bytes(encoded_len))
                .map_err(|_| ExactKeyAccessError::Read)?;
            self.matches &= model_len == self.expected.len();
            self.model_len = Some(model_len);
        }
        let remaining = self
            .model_len
            .unwrap_or_default()
            .saturating_sub(self.compared);
        let model_count = remaining.min(chunk.len());
        let comparable = model_count.min(self.expected.len().saturating_sub(self.compared));
        if comparable > 0 {
            self.matches &=
                chunk[..comparable] == self.expected[self.compared..self.compared + comparable];
        }
        self.matches &= comparable == model_count;
        self.compared += model_count;
        Ok(())
    }

    fn finish(self) -> Result<bool, ExactKeyAccessError> {
        let Some(model_len) = self.model_len else {
            return Err(ExactKeyAccessError::KeyMismatch);
        };
        if self.compared != model_len {
            return Err(ExactKeyAccessError::KeyMismatch);
        }
        Ok(self.matches)
    }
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
    use fsl_engine_kernel::model_check::runtime_contract::{CheckedStepDiscovery, Insertion};
    use fsl_engine_kernel::model_check::store::ExactStateStore;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-1097-AC-8", "FR-1097-AC-11")]
    fn composite_hit_does_not_retain_again_and_residuals_remain_distinct() {
        let monitor = [StateId::interned(3)];
        let idle = [BoundedState::Idle];
        let open = [BoundedState::Open { remaining: 2 }];
        let idle_key = ProductKeyView::new((b"same-model", &monitor, 1, &idle), None);
        let open_key = ProductKeyView::new((b"same-model", &monitor, 1, &open), None);
        let occurrence_one =
            ProductKeyView::new_with_violation((b"same-model", &monitor, 1, &idle), None, Some(8));
        let occurrence_two =
            ProductKeyView::new_with_violation((b"same-model", &monitor, 1, &idle), None, Some(9));
        assert!(
            !fsl_engine_kernel::model_check::store::exact_key_views_equal(
                &occurrence_one,
                &occurrence_two
            )
            .unwrap()
        );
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
        let violation = store
            .discover_successor_by(idle_id, Some(7), &occurrence_one, || {
                Ok((retain_key(&occurrence_one).expect("valid key"), ()))
            })
            .unwrap();
        let CheckedStepDiscovery::New(violation_id, ()) = violation else {
            panic!("a path-specific violation is retained as its own occurrence");
        };
        assert_eq!(
            store
                .with_predecessor(violation_id, |predecessor| predecessor.parent())
                .unwrap(),
            Some(idle_id)
        );
        assert_eq!(
            store
                .with_predecessor(violation_id, |predecessor| predecessor.action_index())
                .unwrap(),
            Some(7)
        );
        let duplicate_violation = store
            .discover_successor_by(
                violation_id,
                Some(99),
                &occurrence_one,
                || -> Result<
                    (Vec<u8>, ()),
                    fsl_engine_kernel::model_check::runtime_contract::StoreError,
                > { panic!("a retained violating occurrence is an exact hit") },
            )
            .unwrap();
        assert!(matches!(
            duplicate_violation,
            CheckedStepDiscovery::Existing(found) if found == violation_id
        ));
        assert_eq!(store.backend_len(), 3);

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
        #[cfg(feature = "test-support")]
        {
            fsl_replay_base::model_check::spill::inject_failure_once("seen-set", "read");
            let read_error = retained_model_key_ref(&spilled, spilled_id)
                .expect_err("a failed spill-range read remains typed");
            let refusal = super::super::product_store_error(read_error);
            assert!(matches!(
                refusal,
                super::super::ModelCheckRefusal::SpillStorage(error)
                    if error.store == "seen-set"
                        && error.operation == "read"
                        && error.category == "other"
                        && error.segment == Some(1)
                        && error.requested_bytes.is_none()
            ));
        }
        assert_eq!(
            retained_model_key(&spilled, spilled_id).unwrap(),
            b"same-model"
        );
        assert!(retained_model_key_matches(&spilled, spilled_id, b"same-model").unwrap());
        assert!(!retained_model_key_matches(&spilled, spilled_id, b"other-model").unwrap());
        let model_key_ref = retained_model_key_ref(&spilled, spilled_id)
            .unwrap()
            .expect("spill keys keep file-backed references");
        spilled.close().unwrap();
        assert_eq!(model_key_ref.as_bytes(), b"same-model");
    }

    #[test]
    #[trace("FR-126-AC-35")]
    fn truncated_persistent_product_header_keeps_invalid_data_category() {
        let key = ProductKeyView::new((b"model", &[], 0, &[]), None);
        let mut store = ExactStateStore::with_backend(
            1,
            fsl_replay_base::model_check::spill::SeenSetBackend::<Vec<u8>>::new(Some(0)),
        );
        let Insertion::New(id) = store
            .discover_root_bytes(&key, || Ok(retain_key(&key).expect("valid product key")))
            .unwrap()
        else {
            panic!("the spill control inserts a root");
        };
        let (file, offset, _) = store
            .retained_file_range(id)
            .unwrap()
            .expect("spill-backed root has a file range");
        let truncated_len = offset + (b"FSL-product-key-v1".len() + 8) as u64 - 1;
        file.set_len(truncated_len).unwrap();
        let error = retained_model_key_ref(&store, id).expect_err("truncated header is rejected");
        assert!(matches!(
            error.storage.as_ref(),
            Some(ExactKeyStorageFailure {
                store: "seen-set",
                operation: "read",
                category: "invalid-data",
                segment: Some(0),
                ..
            })
        ));
    }
}
