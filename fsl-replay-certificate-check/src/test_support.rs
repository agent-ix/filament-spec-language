// SPDX-License-Identifier: AGPL-3.0-or-later
//! Narrow per-thread diagnostics for test-only checker resource measurements.

use std::cell::Cell;

/// Top-level graph work performed by the independent probability checker.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ProbabilityGraphWorkCounts {
    /// Complete graph-build entry points, counted once per top-level batch.
    pub graph_builds: usize,
    /// Explicit graph partition passes.
    pub partitions: usize,
    /// Exact checker solves.
    pub solves: usize,
}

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
    static PROBABILITY_GRAPH_WORK: Cell<ProbabilityGraphWorkCounts> = const { Cell::new(ProbabilityGraphWorkCounts { graph_builds: 0, partitions: 0, solves: 0 }) };
}

/// Reset and return the current thread's probability-graph work counters.
pub fn take_probability_graph_work_counts() -> ProbabilityGraphWorkCounts {
    PROBABILITY_GRAPH_WORK.with(|value| value.replace(ProbabilityGraphWorkCounts::default()))
}

pub(crate) fn observe_probability_graph_build() {
    PROBABILITY_GRAPH_WORK.with(|value| {
        let mut counts = value.get();
        counts.graph_builds += 1;
        value.set(counts);
    });
}

pub(crate) fn observe_probability_partition() {
    PROBABILITY_GRAPH_WORK.with(|value| {
        let mut counts = value.get();
        counts.partitions += 1;
        value.set(counts);
    });
}

pub(crate) fn observe_probability_solve() {
    PROBABILITY_GRAPH_WORK.with(|value| {
        let mut counts = value.get();
        counts.solves += 1;
        value.set(counts);
    });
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
