// SPDX-License-Identifier: AGPL-3.0-or-later
//! One allowance for all simultaneously live stores of a state search.
use super::{Frontier, Scratch, SeenSet, StateKeyStore};
use ix_trace_rs::implements;
use std::sync::atomic::{AtomicU64, Ordering};

/// Index probes, rehashes, range comparisons, journal I/O and FIFO transfers
/// are serialized by the owner. The largest operation uses two 32-byte halves.
const TRANSFER: usize = 64;

/// A search's fixed store workspace and any additional live reservations.
#[derive(Debug)]
pub struct Resident {
    ceiling: Option<u64>,
    held: AtomicU64,
    peak: AtomicU64,
}

/// Credit returns only when the owner's last use of the storage has ended.
#[derive(Debug)]
#[must_use]
pub struct Reservation<'a> {
    owner: &'a Resident,
    bytes: u64,
}

impl Drop for Reservation<'_> {
    fn drop(&mut self) {
        self.owner.held.fetch_sub(self.bytes, Ordering::Relaxed);
    }
}

impl Resident {
    /// A nested discovery index uses its own directory and cursor while the
    /// outer files are idle. It reuses the transfer area and transient paths.
    #[implements("FR-126-AC-35")]
    pub fn nested_index_bytes() -> u64 {
        (size_of::<SeenSet>()
            + size_of::<Option<Scratch>>()
            + size_of::<usize>()
            + size_of::<Reservation<'_>>()
            + std::env::temp_dir().capacity()
            + super::DIRECTORY_BYTES) as u64
    }

    /// Fixed resident bytes of a bounded store pair, including its resize file,
    /// state-key spool, file cursors, and the largest pair of live scratch paths.
    /// Both container capacities remain zero for the entire bounded run.
    #[implements("FR-126-AC-35")]
    pub fn minimum() -> u64 {
        const FIXED: usize = size_of::<Resident>()
            + size_of::<Frontier>()
            + size_of::<SeenSet>()
            + size_of::<Option<Scratch>>()
            + size_of::<StateKeyStore>()
            + size_of::<std::fs::File>() * 2
            + size_of::<usize>() * 2
            + size_of::<std::path::PathBuf>()
            + size_of::<[u64; 8]>()
            + TRANSFER;
        let base = std::env::temp_dir().capacity();
        (FIXED + 2 * (base + super::DIRECTORY_BYTES) + super::SEGMENT_BYTES) as u64
    }

    /// A search without a ceiling makes no store reservation or scratch files.
    pub fn new(ceiling: Option<u64>) -> Self {
        let minimum = ceiling.map_or(0, |_| Self::minimum());
        let peak = if ceiling.is_some_and(|limit| limit < minimum) {
            0
        } else {
            minimum
        };
        #[cfg(feature = "test-support")]
        crate::measurement_support::record_spill_resident_peak(peak);
        Self {
            ceiling,
            held: AtomicU64::new(minimum),
            peak: AtomicU64::new(peak),
        }
    }

    /// A capacity owner starts with no resident stores and applies its ceiling
    /// only to explicitly reported collection-capacity growth.
    pub fn capacity_owner(ceiling: u64) -> Self {
        Self {
            ceiling: Some(ceiling),
            held: AtomicU64::new(0),
            peak: AtomicU64::new(0),
        }
    }

    /// Reserve actual retained collection capacity before a collection grows.
    pub fn reserve_capacity(&self, bytes: u64) -> bool {
        let Some(before) = self
            .held
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                used.checked_add(bytes)
                    .filter(|total| self.ceiling.is_none_or(|limit| *total <= limit))
            })
            .ok()
        else {
            return false;
        };
        let total = before + bytes;
        self.peak.fetch_max(total, Ordering::Relaxed);
        true
    }

    /// Release capacity after a failed growth or replacement of an old buffer.
    pub fn release_capacity(&self, bytes: u64) {
        let previous = self.held.fetch_sub(bytes, Ordering::Relaxed);
        debug_assert!(previous >= bytes);
    }

    /// Configured collection-capacity ceiling.
    pub fn ceiling(&self) -> Option<u64> {
        self.ceiling
    }

    /// Check a fixed store before the first key input or scratch operation.
    pub fn fits(&self, extra: u64) -> bool {
        self.held
            .load(Ordering::Relaxed)
            .checked_add(extra)
            .is_some_and(|total| self.ceiling.is_none_or(|limit| total <= limit))
    }

    /// Admit additional, concurrent storage before allocation. Overflow is a
    /// denial even if the original supplied bound is the largest integer.
    #[implements("FR-126-AC-35")]
    pub fn try_reserve(&self, bytes: u64) -> Option<Reservation<'_>> {
        let before = self
            .held
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |used| {
                used.checked_add(bytes)
                    .filter(|total| self.ceiling.is_none_or(|limit| *total <= limit))
            })
            .ok()?;
        self.peak.fetch_max(before + bytes, Ordering::Relaxed);
        #[cfg(feature = "test-support")]
        crate::measurement_support::record_spill_resident_peak(before + bytes);
        Some(Reservation { owner: self, bytes })
    }

    /// The largest simultaneous admitted working set.
    #[cfg(test)]
    pub(super) fn peak(&self) -> u64 {
        self.peak.load(Ordering::Relaxed)
    }
}
