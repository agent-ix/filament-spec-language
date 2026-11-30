// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-run work counters for focused model-check measurements.

use std::collections::BTreeSet;
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

/// Counters observed inside one model-check run.
#[derive(Default)]
pub struct ModelCheckProbe {
    safety_atom_evaluations: AtomicU64,
    liveness_atom_evaluations: AtomicU64,
    raw_liveness_expansions: AtomicU64,
    product_states: AtomicU64,
    model_keys: Mutex<BTreeSet<Vec<u8>>>,
}

/// A stable snapshot of one model-check probe.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelCheckProbeSnapshot {
    /// Safety atom evaluations performed by the engine.
    pub safety_atom_evaluations: u64,
    /// Liveness atom evaluations performed by the engine.
    pub liveness_atom_evaluations: u64,
    /// Raw model expansions performed by the liveness engine.
    pub raw_liveness_expansions: u64,
    /// Product states admitted by the engine.
    pub product_states: u64,
    /// Distinct model-state keys observed by the engine.
    pub distinct_model_keys: u64,
}

impl ModelCheckProbe {
    /// Snapshot the counters accumulated by the run using this probe.
    pub fn snapshot(&self) -> ModelCheckProbeSnapshot {
        ModelCheckProbeSnapshot {
            safety_atom_evaluations: self.safety_atom_evaluations.load(Ordering::Relaxed),
            liveness_atom_evaluations: self.liveness_atom_evaluations.load(Ordering::Relaxed),
            raw_liveness_expansions: self.raw_liveness_expansions.load(Ordering::Relaxed),
            product_states: self.product_states.load(Ordering::Relaxed),
            distinct_model_keys: u64::try_from(
                self.model_keys
                    .lock()
                    .unwrap_or_else(|poison| poison.into_inner())
                    .len(),
            )
            .unwrap_or(u64::MAX),
        }
    }

    pub(super) fn safety_atom(&self) {
        saturating_increment(&self.safety_atom_evaluations);
    }

    pub(super) fn liveness_atom(&self) {
        saturating_increment(&self.liveness_atom_evaluations);
    }

    pub(super) fn raw_liveness_expansion(&self, count: usize) {
        saturating_add(
            &self.raw_liveness_expansions,
            u64::try_from(count).unwrap_or(u64::MAX),
        );
    }

    pub(super) fn product_state(&self) {
        saturating_increment(&self.product_states);
    }

    pub(super) fn model_key(&self, key: &[u8]) {
        self.model_keys
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .insert(key.to_vec());
    }
}

fn saturating_increment(counter: &AtomicU64) {
    saturating_add(counter, 1);
}

fn saturating_add(counter: &AtomicU64, amount: u64) {
    let _ = counter.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
        Some(current.saturating_add(amount))
    });
}
