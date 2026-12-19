// SPDX-License-Identifier: AGPL-3.0-or-later
//! Narrow per-thread diagnostics for test-only checker resource measurements.

use std::cell::Cell;

/// Bytes admitted through `CheckerResources::retain` since the last reset.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RetainedBytesMeasurement {
    /// Total successfully admitted retained bytes.
    pub total: u64,
    /// Largest cumulative retained-byte value observed.
    pub peak: u64,
}

thread_local! {
    static RETAINED: Cell<RetainedBytesMeasurement> = const { Cell::new(RetainedBytesMeasurement { total: 0, peak: 0 }) };
}

/// Reset and return the current thread's checker-retention measurement.
pub fn take_retained_bytes_measurement() -> RetainedBytesMeasurement {
    RETAINED.with(|value| value.replace(RetainedBytesMeasurement::default()))
}

pub(crate) fn record_retained_bytes(bytes: u64) {
    RETAINED.with(|value| {
        let current = value.get();
        let total = current.total.saturating_add(bytes);
        value.set(RetainedBytesMeasurement {
            total,
            peak: current.peak.max(total),
        });
    });
}
