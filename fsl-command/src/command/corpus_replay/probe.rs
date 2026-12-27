// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional comparison after native corpus publication.

use std::num::NonZeroUsize;

use filament_exact::{Cancel, CancelCause};
use fsl_eval::temporal::FiniteWindowProbe;
use ix_trace_rs::implements;

/// One projected scan associated with a unique published corpus ordinal.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TemporalProbeRow {
    /// The ordinal in the accompanying native corpus result.
    pub ordinal: u64,
    /// The input word and independently computed native verdict.
    pub scan: FiniteWindowProbe,
}

/// Bounded scratch from native results that have already published.
#[derive(Debug)]
pub struct TemporalProbeBatch {
    rows: Vec<TemporalProbeRow>,
    limit: usize,
    denied: bool,
}

/// Why no match could be published for the entire submitted batch.
#[derive(Debug, thiserror::Error)]
pub enum TemporalProbeFailure<E: std::error::Error> {
    /// The host could not retain the bounded projection or its input words.
    #[error("temporal probe capacity denied")]
    Capacity,
    /// The probe's own cancellation handle carried an interruption.
    #[error("temporal probe cancelled: {0:?}")]
    Cancelled(CancelCause),
    /// The optional device or other comparator failed.
    #[error("temporal probe backend failed: {0}")]
    Backend(E),
    /// The reply had the wrong number of words or a non-Boolean result.
    #[error("malformed temporal probe reply")]
    Malformed,
    /// A valid reply disagreed with the native verdict at this corpus ordinal.
    #[error("temporal probe disagreed at ordinal {0}")]
    Disagreement(u64),
}

impl TemporalProbeBatch {
    pub(super) fn new(limit: NonZeroUsize) -> Self {
        let limit = limit
            .get()
            .min(usize::try_from(u32::MAX).unwrap_or(usize::MAX))
            .min(usize::MAX / std::mem::size_of::<TemporalProbeRow>());
        Self {
            rows: Vec::new(),
            limit,
            denied: false,
        }
    }

    pub(super) fn push(&mut self, row: TemporalProbeRow) {
        if self.denied {
            return;
        }
        if self.rows.len() == self.limit || self.rows.try_reserve_exact(1).is_err() {
            self.rows.clear();
            self.denied = true;
            return;
        }
        self.rows.push(row);
    }

    pub(super) fn sort(&mut self) {
        self.rows.sort_unstable_by_key(|row| row.ordinal);
    }

    /// Compare one word per row, in corpus ordinal order, using a caller-owned
    /// backend and its independent cancellation handle. An empty batch
    /// launches nothing. A match returns all compared rows together.
    ///
    /// # Errors
    /// Returns the operational, validation, cancellation or agreement failure
    /// before any comparison is published.
    #[implements("FR-1076-AC-1", "FR-1076-AC-2")]
    pub fn compare<E: std::error::Error>(
        &self,
        cancel: &Cancel,
        dispatch: impl FnOnce(&[u32], &Cancel) -> Result<Vec<u32>, E>,
    ) -> Result<&[TemporalProbeRow], TemporalProbeFailure<E>> {
        let check_cancel = || {
            cancel
                .cause()
                .map_or(Ok(()), |cause| Err(TemporalProbeFailure::Cancelled(cause)))
        };
        check_cancel()?;
        if self.denied {
            return Err(TemporalProbeFailure::Capacity);
        }
        if self.rows.is_empty() {
            return Ok(&self.rows);
        }
        let mut words = Vec::new();
        words
            .try_reserve_exact(self.rows.len())
            .map_err(|_| TemporalProbeFailure::Capacity)?;
        words.extend(self.rows.iter().map(|row| row.scan.true_positions));
        let output = dispatch(&words, cancel);
        check_cancel()?;
        let output = output.map_err(TemporalProbeFailure::Backend)?;
        if output.len() != self.rows.len() || output.iter().any(|word| *word > 1) {
            return Err(TemporalProbeFailure::Malformed);
        }
        for (row, word) in self.rows.iter().zip(output) {
            if u32::from(row.scan.native_holds) != word {
                return Err(TemporalProbeFailure::Disagreement(row.ordinal));
            }
        }
        check_cancel()?;
        Ok(&self.rows)
    }

    /// Compare the bounded native scan projections on a caller-prepared GPU
    /// word kernel. The device byte ceiling covers both word buffers.
    ///
    /// # Errors
    /// Returns a typed device, capacity, cancellation, validation or
    /// agreement failure without publishing a comparison.
    #[cfg(feature = "gpu-temporal-probe")]
    #[implements("FR-1076-AC-1", "FR-1076-AC-2")]
    pub fn compare_on_gpu(
        &self,
        kernel: &mut fsl_gpu::PreparedNonzeroWords,
        max_device_bytes: usize,
        cancel: &Cancel,
    ) -> Result<&[TemporalProbeRow], TemporalProbeFailure<fsl_gpu::GpuError>> {
        self.compare(cancel, |words, cancel| {
            kernel.dispatch(words, max_device_bytes, cancel)
        })
    }
}
