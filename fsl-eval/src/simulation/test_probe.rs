// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scoped test controls and observations for the ordinary explorer entries.

use std::cell::Cell;

/// Typed product retention mode for a scoped test run.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Packing {
    /// Use ordinary optional packing admission.
    #[default]
    Auto,
    /// Keep native retention even with sufficient packing capacity.
    Off,
}

/// Test controls for a checked exploration on the calling thread.
#[derive(Clone, Copy, Default)]
pub struct SeenSetProbe {
    /// Replace the scalar explorer's index hash.
    pub hash: Option<fn(&[u8]) -> u64>,
    /// Select the typed product retention mode.
    pub packing: Packing,
}

/// Representations actually admitted to the ordinary explorer queues.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct RetentionCounts {
    /// Opaque serial rows retained as the original state.
    pub serial_native: usize,
    /// Serial rows retained using the system's packed-state hook.
    pub serial_packed: usize,
    /// Checked scalar rows retained as their native scalar.
    pub scalar_native: usize,
}

thread_local! {
    static PROBE: Cell<SeenSetProbe> = const {
        Cell::new(SeenSetProbe { hash: None, packing: Packing::Auto })
    };
    static RETENTION: Cell<Option<RetentionCounts>> = const { Cell::new(None) };
    static UNCACHED_SAMPLED_MODEL_RUNS: Cell<bool> = const { Cell::new(false) };
}

/// Run the ordinary Analyze simulation path without ordered-walk memoization.
///
/// This is a scoped test control for comparing the complete serialized result
/// against the memoized path while keeping the production writer unchanged.
pub fn with_uncached_sampled_model_runs<R>(run: impl FnOnce() -> R) -> R {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            UNCACHED_SAMPLED_MODEL_RUNS.set(self.0);
        }
    }

    let _restore = Restore(UNCACHED_SAMPLED_MODEL_RUNS.replace(true));
    run()
}

pub(super) fn sampled_model_runs_are_uncached() -> bool {
    UNCACHED_SAMPLED_MODEL_RUNS.get()
}

/// Use the probe through the ordinary entries for the duration of `run`.
pub fn with_seen_set_probe<R>(probe: SeenSetProbe, run: impl FnOnce() -> R) -> R {
    struct Restore(SeenSetProbe);
    impl Drop for Restore {
        fn drop(&mut self) {
            PROBE.set(self.0);
        }
    }
    let _restore = Restore(PROBE.replace(probe));
    run()
}

/// Observe actual retained queue payloads without holding any state handles.
pub fn observe_explorer_retention<R>(run: impl FnOnce() -> R) -> (R, RetentionCounts) {
    struct Restore(Option<RetentionCounts>);
    impl Drop for Restore {
        fn drop(&mut self) {
            RETENTION.set(self.0);
        }
    }
    let _restore = Restore(RETENTION.replace(Some(RetentionCounts::default())));
    let result = run();
    (result, RETENTION.get().unwrap_or_default())
}

pub(super) fn probe() -> SeenSetProbe {
    PROBE.get()
}

pub(super) fn record_retention(record: impl FnOnce(&mut RetentionCounts)) {
    if let Some(mut counts) = RETENTION.get() {
        record(&mut counts);
        RETENTION.set(Some(counts));
    }
}
