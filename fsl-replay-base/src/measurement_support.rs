// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only observation of storage owners during a single calling thread.

use std::cell::Cell;

thread_local! {
    static SPILL_RESIDENT_PEAK: Cell<u64> = const { Cell::new(0) };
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
