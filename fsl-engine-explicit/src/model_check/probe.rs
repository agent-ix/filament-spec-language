// SPDX-License-Identifier: AGPL-3.0-or-later
//! Per-run work counters for focused model-check measurements.

use fsl_eval::simulation::model::probe::{ModelWorkEvent, ModelWorkObserver};
use ix_trace_rs::implements;
use serde::Serialize;
use std::cell::Cell;
use std::collections::{BTreeMap, BTreeSet};
use std::sync::atomic::{AtomicU64, Ordering};
use std::sync::Mutex;

const SUCCESSOR_WIDTH_OVERFLOW: usize = 16;

/// Counts from the ordered borrowed discovery path that actually ran.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
pub struct OrderedDiscoveryCounts {
    /// Whether search, result binding, and store close all completed.
    /// `false` receipts carry route/layout evidence only; their work totals
    /// may be partial.
    pub completed: bool,
    /// The chosen action producer used the prepared scalar specialization.
    pub scalar_specialized: bool,
    /// Whether a completed C3 parent visit lent steps directly in final order.
    pub direct: Option<bool>,
    /// Whether a completed C3 parent visit staged steps for ordered delivery.
    pub staged: Option<bool>,
    /// Whether the producer selected direct packed delivery, including when
    /// the first attempted parent did not complete.
    pub packed_direct: bool,
    /// Whether the producer selected staged packed delivery, including when
    /// the first attempted parent did not complete.
    pub packed_staged: bool,
    /// Fixed packed row stride in bytes, as reported by C3.
    pub row_stride_bytes: usize,
    /// Logical bits in each packed row, excluding stride padding.
    pub row_bits: usize,
    /// Identity of one position in this product.
    pub product: OrderedDiscoveryProduct,
    /// The C2 backend configured for this run.
    pub storage: OrderedDiscoveryStorage,
    /// Workers that executed the ordered discovery loop.
    pub workers: usize,
    /// Distinct positions in the shared C2 store.
    pub states: u64,
    /// Candidate positions consumed by completed producer visits.
    pub positions: u64,
    /// Successful transitions, including duplicate targets.
    pub transitions: u64,
}

/// Complete C2 identity retained for an ordinary invariant position.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OrderedDiscoveryProduct {
    /// A checked model row with no additional product components.
    ModelRow,
}

/// C2 storage selected by the ordinary invariant coordinator.
#[derive(Clone, Copy, Debug, Eq, PartialEq, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum OrderedDiscoveryStorage {
    /// In-memory C2 storage.
    Memory,
    /// Spill-capable C2 storage, without asserting that a write spilled.
    SpillCapable,
}

thread_local! {
    static ORDERED_DISCOVERY: Cell<Option<Option<OrderedDiscoveryCounts>>> = const { Cell::new(None) };
    static GENERIC_FIXED_STRIDE: Cell<Option<u64>> = const { Cell::new(None) };
}

/// Observe one borrowed discovery run on this thread through the public command.
/// Absence means the borrowed route did not run to closure.
#[implements("FR-127-AC-23")]
pub fn probe_ordered_discovery<R>(run: impl FnOnce() -> R) -> (R, Option<OrderedDiscoveryCounts>) {
    struct Restore(Option<Option<OrderedDiscoveryCounts>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ORDERED_DISCOVERY.set(self.0);
        }
    }
    let restore = Restore(ORDERED_DISCOVERY.replace(Some(None)));
    let result = run();
    let counts = ORDERED_DISCOVERY.get().flatten();
    drop(restore);
    (result, counts)
}

pub(super) fn ordered_discovery_requested() -> bool {
    ORDERED_DISCOVERY.get().is_some()
}

pub(super) fn ordered_discovery_completed(counts: OrderedDiscoveryCounts) {
    ORDERED_DISCOVERY.set(Some(Some(counts)));
}

/// Publish producer-known route and layout evidence as soon as the shared
/// search starts. A later completed receipt replaces this partial snapshot.
pub(super) fn ordered_discovery_started(counts: OrderedDiscoveryCounts) {
    ORDERED_DISCOVERY.set(Some(Some(counts)));
}

/// Run a qualification item without preparing the register specialization.
/// The scope keeps packed rows, compiled frame and predicate preparation, and
/// the normal checked expansion and discovery interfaces.
pub fn with_generic_fixed_stride<R>(request_index: u64, run: impl FnOnce() -> R) -> R {
    struct Restore(Option<u64>);
    impl Drop for Restore {
        fn drop(&mut self) {
            GENERIC_FIXED_STRIDE.set(self.0);
        }
    }
    let _restore = Restore(GENERIC_FIXED_STRIDE.replace(Some(request_index)));
    run()
}

pub(super) fn generic_fixed_stride_requested(request_index: Option<u64>) -> bool {
    GENERIC_FIXED_STRIDE
        .get()
        .is_some_and(|selected| request_index == Some(selected))
}

/// Counters observed inside one model-check run.
#[derive(Default)]
pub struct ModelCheckProbe {
    safety_atom_evaluations: AtomicU64,
    liveness_atom_evaluations: AtomicU64,
    raw_liveness_expansions: AtomicU64,
    product_states: AtomicU64,
    model_keys: Mutex<BTreeSet<Vec<u8>>>,
    identity_work: [AtomicU64; 8],
    successor_widths: [AtomicU64; SUCCESSOR_WIDTH_OVERFLOW + 1],
    product_key_encodes: AtomicU64,
    fingerprint_key_inputs: AtomicU64,
    liveness_automaton_key_occurrences: AtomicU64,
    liveness_automaton_key_bindings: Mutex<BTreeMap<Vec<u8>, u64>>,
    liveness_emitted_automaton_keys: Mutex<BTreeSet<Vec<u8>>>,
    liveness_model_key_bindings: Mutex<BTreeMap<Vec<u8>, u64>>,
    liveness_automaton_cache_slots: AtomicU64,
    liveness_automaton_cache_key_bytes: AtomicU64,
    liveness_state_id_distinct: AtomicU64,
    liveness_state_id_reused_occurrences: AtomicU64,
    liveness_memoized_state_ids: AtomicU64,
    liveness_product_ref_capacity_slots: AtomicU64,
    liveness_component_build_peak_net_live_bytes: AtomicU64,
    liveness_certificate_assembly_peak_net_live_bytes: AtomicU64,
    liveness_component_handoff_retained_vec_capacity_slots: AtomicU64,
    safety_certificate_handoff_peak_net_live_bytes: AtomicU64,
    safety_certificate_handoff_retained_vec_capacity_slots: AtomicU64,
    refinement_certificate_transfer_peak_net_live_bytes: AtomicU64,
    refinement_certificate_transfer_node_capacity_slots: AtomicU64,
    refinement_certificate_transfer_output_vec_capacity_slots: AtomicU64,
}

/// A stable snapshot of one model-check probe.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct ModelCheckProbeSnapshot {
    /// Whole raw-state writes through the unmetered identity provider.
    pub raw_state_encodes: u64,
    /// Whole raw-state writes under caller admission.
    pub budgeted_state_encodes: u64,
    /// Whole raw-state writes through the generic ModelKey encoder.
    pub tree_state_encodes: u64,
    /// Canonical transition-order writes on memo misses.
    pub transition_encodes: u64,
    /// Object sort-key writes during symmetry canonicalisation.
    pub symmetry_object_encodes: u64,
    /// Completed raw model expansions before explorer deduplication.
    pub model_expansions: u64,
    /// Successors emitted by raw model expansions, including revisits.
    pub generated_successors: u64,
    /// Candidate-budget units used by completed raw expansions.
    pub completed_candidate_budget_uses: u64,
    /// Completed raw expansions at widths zero through fifteen, with width sixteen or greater last.
    pub successor_widths: [u64; SUCCESSOR_WIDTH_OVERFLOW + 1],
    /// Liveness product-key framing writes on product-key memo misses.
    pub product_key_encodes: u64,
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
    /// Canonical-key occurrences processed in fingerprint mode.
    pub fingerprint_key_inputs: u64,
    /// Product-state occurrences that carry an automaton key into a liveness certificate.
    pub liveness_automaton_key_occurrences: u64,
    /// Distinct complete canonical automaton keys across all liveness bindings.
    pub liveness_distinct_automaton_keys: u64,
    /// Complete canonical keys repeated across bindings. FR-338 context makes
    /// different bindings' keys distinct; this is not model-graph overlap.
    pub liveness_automaton_keys_shared_between_bindings: u64,
    /// Distinct model-state keys found in liveness product graphs.
    pub liveness_distinct_model_graph_keys: u64,
    /// Distinct model-state keys found in more than one liveness binding graph.
    pub liveness_model_graph_keys_shared_between_bindings: u64,
    /// Sum of per-binding StateId-to-key memo capacities. Tables are built
    /// sequentially and dropped before the next binding.
    pub liveness_automaton_cache_cumulative_capacity_slots: u64,
    /// Sum of canonical key bytes in those sequential per-binding memo tables.
    pub liveness_automaton_cache_key_bytes: u64,
    /// Distinct automaton StateIds in the liveness product graphs.
    pub liveness_state_id_distinct: u64,
    /// StateId occurrences beyond the first occurrence, which can reuse a key.
    pub liveness_state_id_reused_occurrences: u64,
    /// StateIds whose key is retained because the product graph reuses them.
    pub liveness_memoized_state_ids: u64,
    /// Capacity slots of the ProductStateRef vectors handed to certificate assembly.
    pub liveness_product_ref_capacity_slots: u64,
    /// Peak positive net live growth during production graph, product-reference
    /// and component construction, measured relative to that phase's entry.
    /// This is not absolute or continuous live heap. Populated only with the
    /// `handoff-allocation` feature.
    pub liveness_component_build_peak_net_live_bytes: u64,
    /// Peak positive net live growth during final certificate assembly,
    /// measured relative to its separate phase entry. This is not absolute or
    /// continuous live heap. Populated only with `handoff-allocation`.
    pub liveness_certificate_assembly_peak_net_live_bytes: u64,
    /// Cumulative retained Vec capacities across component handoffs: closure
    /// states, the outer components vector, every component's states vector,
    /// every nested sub-components vector and states vector, and witness
    /// constraint-index vectors.
    pub liveness_component_handoff_retained_vec_capacity_slots: u64,
    /// Maximum per-handoff allocation-counter `bytes_max` for safety closure
    /// certificate construction. Populated only with `handoff-allocation`.
    pub safety_certificate_handoff_peak_net_live_bytes: u64,
    /// Retained closure-state vector capacity at the safety certificate handoff.
    pub safety_certificate_handoff_retained_vec_capacity_slots: u64,
    /// Maximum per-handoff allocation-counter `bytes_max` for refinement
    /// certificate assembly. This is peak positive net live growth above each
    /// measurement entry, not the absolute live heap or process peak.
    /// Populated only with the `handoff-allocation` feature.
    pub refinement_certificate_transfer_peak_net_live_bytes: u64,
    /// Cumulative `Run.nodes` Vec capacity retained at refinement transfer.
    pub refinement_certificate_transfer_node_capacity_slots: u64,
    /// Cumulative output Vec capacities across refinement transfers: positions,
    /// initial positions, successors outer vector and each successor edge vector.
    pub refinement_certificate_transfer_output_vec_capacity_slots: u64,
}

impl ModelCheckProbe {
    /// Snapshot the counters accumulated by the run using this probe.
    pub fn snapshot(&self) -> ModelCheckProbeSnapshot {
        let automaton_bindings = self
            .liveness_automaton_key_bindings
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        let model_bindings = self
            .liveness_model_key_bindings
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        ModelCheckProbeSnapshot {
            raw_state_encodes: self.identity_work[0].load(Ordering::Relaxed),
            budgeted_state_encodes: self.identity_work[1].load(Ordering::Relaxed),
            tree_state_encodes: self.identity_work[2].load(Ordering::Relaxed),
            transition_encodes: self.identity_work[3].load(Ordering::Relaxed),
            symmetry_object_encodes: self.identity_work[4].load(Ordering::Relaxed),
            model_expansions: self.identity_work[5].load(Ordering::Relaxed),
            generated_successors: self.identity_work[6].load(Ordering::Relaxed),
            completed_candidate_budget_uses: self.identity_work[7].load(Ordering::Relaxed),
            successor_widths: std::array::from_fn(|width| {
                self.successor_widths[width].load(Ordering::Relaxed)
            }),
            product_key_encodes: self.product_key_encodes.load(Ordering::Relaxed),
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
            fingerprint_key_inputs: self.fingerprint_key_inputs.load(Ordering::Relaxed),
            liveness_automaton_key_occurrences: self
                .liveness_automaton_key_occurrences
                .load(Ordering::Relaxed),
            liveness_distinct_automaton_keys: u64::try_from(
                self.liveness_emitted_automaton_keys
                    .lock()
                    .unwrap_or_else(|poison| poison.into_inner())
                    .len(),
            )
            .unwrap_or(u64::MAX),
            liveness_automaton_keys_shared_between_bindings: u64::try_from(
                automaton_bindings
                    .values()
                    .filter(|count| **count > 1)
                    .count(),
            )
            .unwrap_or(u64::MAX),
            liveness_distinct_model_graph_keys: u64::try_from(model_bindings.len())
                .unwrap_or(u64::MAX),
            liveness_model_graph_keys_shared_between_bindings: u64::try_from(
                model_bindings.values().filter(|count| **count > 1).count(),
            )
            .unwrap_or(u64::MAX),
            liveness_automaton_cache_cumulative_capacity_slots: self
                .liveness_automaton_cache_slots
                .load(Ordering::Relaxed),
            liveness_automaton_cache_key_bytes: self
                .liveness_automaton_cache_key_bytes
                .load(Ordering::Relaxed),
            liveness_state_id_distinct: self.liveness_state_id_distinct.load(Ordering::Relaxed),
            liveness_state_id_reused_occurrences: self
                .liveness_state_id_reused_occurrences
                .load(Ordering::Relaxed),
            liveness_memoized_state_ids: self.liveness_memoized_state_ids.load(Ordering::Relaxed),
            liveness_product_ref_capacity_slots: self
                .liveness_product_ref_capacity_slots
                .load(Ordering::Relaxed),
            liveness_component_build_peak_net_live_bytes: self
                .liveness_component_build_peak_net_live_bytes
                .load(Ordering::Relaxed),
            liveness_certificate_assembly_peak_net_live_bytes: self
                .liveness_certificate_assembly_peak_net_live_bytes
                .load(Ordering::Relaxed),
            liveness_component_handoff_retained_vec_capacity_slots: self
                .liveness_component_handoff_retained_vec_capacity_slots
                .load(Ordering::Relaxed),
            safety_certificate_handoff_peak_net_live_bytes: self
                .safety_certificate_handoff_peak_net_live_bytes
                .load(Ordering::Relaxed),
            safety_certificate_handoff_retained_vec_capacity_slots: self
                .safety_certificate_handoff_retained_vec_capacity_slots
                .load(Ordering::Relaxed),
            refinement_certificate_transfer_peak_net_live_bytes: self
                .refinement_certificate_transfer_peak_net_live_bytes
                .load(Ordering::Relaxed),
            refinement_certificate_transfer_node_capacity_slots: self
                .refinement_certificate_transfer_node_capacity_slots
                .load(Ordering::Relaxed),
            refinement_certificate_transfer_output_vec_capacity_slots: self
                .refinement_certificate_transfer_output_vec_capacity_slots
                .load(Ordering::Relaxed),
        }
    }

    pub(super) fn product_key_encode(&self) {
        saturating_increment(&self.product_key_encodes);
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

    #[implements("FR-126-AC-33")]
    pub(super) fn fingerprint_key_input(&self) {
        saturating_increment(&self.fingerprint_key_inputs);
    }

    pub(super) fn model_key(&self, key: &[u8]) {
        self.model_keys
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .insert(key.to_vec());
    }

    pub(super) fn liveness_automaton_memo(
        &self,
        occurrences: usize,
        cache_slots: usize,
        cache_key_bytes: usize,
        product_ref_slots: usize,
        distinct_state_ids: usize,
        reused_state_id_occurrences: usize,
        memoized_state_ids: usize,
    ) {
        saturating_add(
            &self.liveness_automaton_key_occurrences,
            u64::try_from(occurrences).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_automaton_cache_slots,
            u64::try_from(cache_slots).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_automaton_cache_key_bytes,
            u64::try_from(cache_key_bytes).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_state_id_distinct,
            u64::try_from(distinct_state_ids).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_state_id_reused_occurrences,
            u64::try_from(reused_state_id_occurrences).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_memoized_state_ids,
            u64::try_from(memoized_state_ids).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.liveness_product_ref_capacity_slots,
            u64::try_from(product_ref_slots).unwrap_or(u64::MAX),
        );
    }

    pub(super) fn liveness_binding_automaton_keys(&self, keys: &BTreeSet<Vec<u8>>) {
        let mut bindings = self
            .liveness_automaton_key_bindings
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        for key in keys {
            let count = bindings.entry(key.clone()).or_default();
            *count = count.saturating_add(1);
        }
    }

    pub(super) fn liveness_emitted_automaton_keys(&self, keys: &BTreeSet<Vec<u8>>) {
        self.liveness_emitted_automaton_keys
            .lock()
            .unwrap_or_else(|poison| poison.into_inner())
            .extend(keys.iter().cloned());
    }

    pub(super) fn liveness_model_keys(&self, keys: &BTreeSet<Vec<u8>>) {
        let mut bindings = self
            .liveness_model_key_bindings
            .lock()
            .unwrap_or_else(|poison| poison.into_inner());
        for key in keys {
            let count = bindings.entry(key.clone()).or_default();
            *count = count.saturating_add(1);
        }
    }

    pub(super) fn liveness_component_handoff(
        &self,
        component_build_peak_net_live_bytes: Option<u64>,
        certificate_assembly_peak_net_live_bytes: Option<u64>,
        retained_capacity_slots: usize,
    ) {
        if let Some(peak_net_live_bytes) = component_build_peak_net_live_bytes {
            self.liveness_component_build_peak_net_live_bytes
                .fetch_max(peak_net_live_bytes, Ordering::Relaxed);
        }
        if let Some(peak_net_live_bytes) = certificate_assembly_peak_net_live_bytes {
            self.liveness_certificate_assembly_peak_net_live_bytes
                .fetch_max(peak_net_live_bytes, Ordering::Relaxed);
        }
        saturating_add(
            &self.liveness_component_handoff_retained_vec_capacity_slots,
            u64::try_from(retained_capacity_slots).unwrap_or(u64::MAX),
        );
    }

    pub(super) fn safety_certificate_handoff(
        &self,
        peak_net_live_bytes: Option<u64>,
        retained_capacity_slots: usize,
    ) {
        if let Some(peak_net_live_bytes) = peak_net_live_bytes {
            self.safety_certificate_handoff_peak_net_live_bytes
                .fetch_max(peak_net_live_bytes, Ordering::Relaxed);
        }
        saturating_add(
            &self.safety_certificate_handoff_retained_vec_capacity_slots,
            u64::try_from(retained_capacity_slots).unwrap_or(u64::MAX),
        );
    }

    pub(super) fn refinement_certificate_transfer(
        &self,
        peak_net_live_bytes: Option<u64>,
        node_capacity_slots: usize,
        output_vec_capacity_slots: usize,
    ) {
        if let Some(peak_net_live_bytes) = peak_net_live_bytes {
            self.refinement_certificate_transfer_peak_net_live_bytes
                .fetch_max(peak_net_live_bytes, Ordering::Relaxed);
        }
        saturating_add(
            &self.refinement_certificate_transfer_node_capacity_slots,
            u64::try_from(node_capacity_slots).unwrap_or(u64::MAX),
        );
        saturating_add(
            &self.refinement_certificate_transfer_output_vec_capacity_slots,
            u64::try_from(output_vec_capacity_slots).unwrap_or(u64::MAX),
        );
    }
}

#[cfg(feature = "handoff-allocation")]
pub(super) fn measure_handoff<T>(assemble: impl FnOnce() -> T) -> (T, u64) {
    let mut result = None;
    let allocation = allocation_counter::measure(|| {
        result = Some(assemble());
    });
    let value = result.expect("the measured handoff assembly stores its result");
    (value, allocation.bytes_max)
}

fn saturating_increment(counter: &AtomicU64) {
    saturating_add(counter, 1);
}

fn saturating_add(counter: &AtomicU64, amount: u64) {
    let _ = counter.try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
        Some(current.saturating_add(amount))
    });
}

#[cfg(test)]
mod tests {
    use super::{ModelCheckProbe, ModelWorkEvent, ModelWorkObserver, SUCCESSOR_WIDTH_OVERFLOW};
    use std::collections::BTreeSet;

    #[test]
    fn certificate_handoff_counters_keep_phase_local_allocation_and_capacity_values() {
        let probe = ModelCheckProbe::default();
        probe.liveness_component_handoff(Some(31), Some(17), 7);
        probe.liveness_component_handoff(Some(11), Some(29), 3);
        probe.liveness_component_handoff(None, None, 5);
        probe.liveness_automaton_memo(12, 4, 100, 16, 6, 7, 3);
        probe.safety_certificate_handoff(Some(37), 19);
        probe.safety_certificate_handoff(None, 2);
        probe.refinement_certificate_transfer(Some(47), 4, 13);

        let snapshot = probe.snapshot();
        assert_eq!(snapshot.liveness_component_build_peak_net_live_bytes, 31);
        assert_eq!(
            snapshot.liveness_certificate_assembly_peak_net_live_bytes,
            29
        );
        assert_eq!(
            snapshot.liveness_component_handoff_retained_vec_capacity_slots,
            15
        );
        assert_eq!(snapshot.liveness_automaton_key_occurrences, 12);
        assert_eq!(snapshot.liveness_distinct_automaton_keys, 0);
        assert_eq!(snapshot.liveness_state_id_distinct, 6);
        assert_eq!(snapshot.liveness_state_id_reused_occurrences, 7);
        assert_eq!(snapshot.liveness_memoized_state_ids, 3);
        assert_eq!(
            snapshot.liveness_automaton_cache_cumulative_capacity_slots,
            4
        );
        assert_eq!(snapshot.liveness_automaton_cache_key_bytes, 100);
        assert_eq!(snapshot.liveness_product_ref_capacity_slots, 16);
        assert_eq!(snapshot.safety_certificate_handoff_peak_net_live_bytes, 37);
        assert_eq!(
            snapshot.safety_certificate_handoff_retained_vec_capacity_slots,
            21
        );
        assert_eq!(
            snapshot.refinement_certificate_transfer_peak_net_live_bytes,
            47
        );
        assert_eq!(
            snapshot.refinement_certificate_transfer_node_capacity_slots,
            4
        );
        assert_eq!(
            snapshot.refinement_certificate_transfer_output_vec_capacity_slots,
            13
        );
    }

    #[test]
    fn emitted_automaton_key_count_includes_keys_without_memo_entries() {
        let probe = ModelCheckProbe::default();
        probe.liveness_automaton_memo(3, 0, 0, 3, 3, 0, 0);
        let emitted = BTreeSet::from([b"a".to_vec(), b"b".to_vec(), b"c".to_vec()]);
        probe.liveness_emitted_automaton_keys(&emitted);

        assert_eq!(probe.snapshot().liveness_distinct_automaton_keys, 3);
        assert_eq!(probe.snapshot().liveness_memoized_state_ids, 0);
    }

    #[cfg(feature = "handoff-allocation")]
    #[test]
    fn certificate_handoff_measurement_returns_the_assembled_value_and_phase_capacity() {
        let (value, peak_net_live_bytes) = super::measure_handoff(|| Vec::<u64>::with_capacity(8));

        assert_eq!(value.capacity(), 8);
        assert!(peak_net_live_bytes >= 8 * std::mem::size_of::<u64>() as u64);
    }

    #[test]
    fn successor_width_bins_include_empty_and_overflowing_expansions() {
        let probe = ModelCheckProbe::default();
        for width in [0, 3, 3, 15, 16, u64::MAX] {
            probe.record(ModelWorkEvent::ModelExpansion, 1);
            probe.record(ModelWorkEvent::GeneratedSuccessor, width);
        }
        let snapshot = probe.snapshot();
        assert_eq!(snapshot.successor_widths[0], 1);
        assert_eq!(snapshot.successor_widths[3], 2);
        assert_eq!(snapshot.successor_widths[15], 1);
        assert_eq!(snapshot.successor_widths[SUCCESSOR_WIDTH_OVERFLOW], 2);
        assert_eq!(
            snapshot.successor_widths.iter().sum::<u64>(),
            snapshot.model_expansions
        );
    }
}

impl ModelWorkObserver for ModelCheckProbe {
    fn record(&self, event: ModelWorkEvent, count: u64) {
        saturating_add(&self.identity_work[event as usize], count);
        if matches!(event, ModelWorkEvent::GeneratedSuccessor) {
            let width = usize::try_from(count)
                .unwrap_or(SUCCESSOR_WIDTH_OVERFLOW)
                .min(SUCCESSOR_WIDTH_OVERFLOW);
            saturating_increment(&self.successor_widths[width]);
        }
    }
}
