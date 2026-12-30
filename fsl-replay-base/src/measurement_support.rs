// SPDX-License-Identifier: AGPL-3.0-or-later
//! Narrow observation of storage owners during a single calling thread.

use std::cell::Cell;

/// Actual backing capacity left in the in-memory frontier and seen-set
/// collections when their owners finish. Other resident bytes remain outside
/// this measurement.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct SpillCollectionCapacities {
    /// `VecDeque<usize>` backing capacity in the frontier.
    pub frontier_bytes: u64,
    /// Slot-table and key-arena backing capacities in the seen set.
    pub seen_set_bytes: u64,
}

thread_local! {
    static SPILL_RESIDENT_PEAK: Cell<u64> = const { Cell::new(0) };
    static SPILL_COLLECTION_CAPACITIES: Cell<SpillCollectionCapacities> = const { Cell::new(SpillCollectionCapacities { frontier_bytes: 0, seen_set_bytes: 0 }) };
}

/// Clear the spill resident peak observed by the current thread.
pub fn reset_spill_resident_peak() {
    SPILL_RESIDENT_PEAK.with(|peak| peak.set(0));
}

/// Record one admitted simultaneous spill working-set size.
pub(crate) fn record_spill_resident_peak(bytes: u64) {
    SPILL_RESIDENT_PEAK.with(|peak| peak.set(peak.get().max(bytes)));
}

/// Take and clear the spill resident peak observed by the current thread.
pub fn take_spill_resident_peak() -> u64 {
    SPILL_RESIDENT_PEAK.with(|peak| peak.replace(0))
}

/// Clear the actual frontier and seen-set capacity report.
pub fn reset_spill_collection_capacities() {
    SPILL_COLLECTION_CAPACITIES
        .with(|capacities| capacities.set(SpillCollectionCapacities::default()));
}

/// Record the largest actual Vec capacity observed for one store.
pub(crate) fn record_spill_collection_capacity(store: &'static str, bytes: u64) {
    SPILL_COLLECTION_CAPACITIES.with(|capacities| {
        let mut current = capacities.get();
        match store {
            "frontier" => current.frontier_bytes = current.frontier_bytes.max(bytes),
            "seen-set" => current.seen_set_bytes = current.seen_set_bytes.max(bytes),
            _ => return,
        }
        capacities.set(current);
    });
}

/// Take the actual frontier and seen-set capacity report and clear it.
pub fn take_spill_collection_capacities() -> SpillCollectionCapacities {
    SPILL_COLLECTION_CAPACITIES
        .with(|capacities| capacities.replace(SpillCollectionCapacities::default()))
}

#[cfg(test)]
mod tests {
    use super::{
        record_spill_collection_capacity, reset_spill_collection_capacities,
        take_spill_collection_capacities, SpillCollectionCapacities,
    };

    #[test]
    fn collection_capacity_snapshot_keeps_owner_maxima_and_resets() {
        reset_spill_collection_capacities();
        record_spill_collection_capacity("frontier", 24);
        record_spill_collection_capacity("frontier", 16);
        record_spill_collection_capacity("seen-set", 128);

        assert_eq!(
            take_spill_collection_capacities(),
            SpillCollectionCapacities {
                frontier_bytes: 24,
                seen_set_bytes: 128,
            }
        );
        assert_eq!(
            take_spill_collection_capacities(),
            SpillCollectionCapacities::default()
        );
    }
}
