// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrowed product-key projection for the shared C2 discovery store.

use super::{BoundedState, FingerprintOptions, ProductKey};
use fsl_engine_kernel::model_check::store::{
    ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView,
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
