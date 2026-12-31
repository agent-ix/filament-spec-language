// SPDX-License-Identifier: AGPL-3.0-or-later
//! Staging-only C2 discovery over the general checked borrowed-row evaluator.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, StateStore, StoreError, StoreErrorCode,
};
use fsl_engine_kernel::model_check::store::{
    ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView,
};
use fsl_eval::simulation::model::BorrowedRelation;
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, RetainedObservation, SuccessorSink,
};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStream, NativeParentOrdinal, SubjectSystem,
};
use fsl_eval_kernel::row_view::RowRef;
use fsl_foundation::stop_record::StopRecord;

use super::ordered_frontier::{FrontierError, OrderedFrontier, PendingState};
use super::ordered_witness;
use super::{
    native_preparation_refusal, native_prepare, widen, EvalContext, ModelCheckLimit,
    ModelCheckOutcome, ModelCheckRefusal, ModelSystem, NativePreparationLimits, RunStats,
};

trait RetainedKey: Borrow<[u8]> + Eq + Hash + ExactKeyFingerprint + ExactKeyView {
    fn retain(bytes: &[u8]) -> Result<Self, ExpansionFailure>
    where
        Self: Sized;
}

impl RetainedKey for Box<[u8]> {
    fn retain(bytes: &[u8]) -> Result<Self, ExpansionFailure> {
        let mut key = Vec::new();
        key.try_reserve_exact(bytes.len())
            .map_err(|_| ExpansionFailure::allocation(bytes.len()))?;
        key.extend_from_slice(bytes);
        Ok(key.into_boxed_slice())
    }
}

/// Keep short fixed-width rows directly in the key array. Every byte,
/// including the validated padding, participates in exact identity.
#[derive(Eq, PartialEq)]
struct InlineKey<const N: usize>([u8; N]);

impl<const N: usize> RetainedKey for InlineKey<N> {
    fn retain(bytes: &[u8]) -> Result<Self, ExpansionFailure> {
        bytes
            .try_into()
            .map(Self)
            .map_err(|_| checkpoint_fault("borrowed-checkpoint-inline-key-size"))
    }
}

impl<const N: usize> Borrow<[u8]> for InlineKey<N> {
    fn borrow(&self) -> &[u8] {
        &self.0
    }
}

impl<const N: usize> ExactKeyFingerprint for InlineKey<N> {
    fn exact_key_fingerprint(&self) -> u64 {
        ExactKeyFingerprint::exact_key_fingerprint(self.0.as_slice())
    }
}

impl<const N: usize> ExactKeyView for InlineKey<N> {
    fn visit_chunks<V>(&self, visitor: &mut V) -> Result<(), ExactKeyAccessError>
    where
        V: FnMut(&[u8]) -> Result<(), ExactKeyAccessError>,
    {
        visitor(&self.0)
    }

    fn exact_len(&self) -> Result<u64, ExactKeyAccessError> {
        u64::try_from(N).map_err(|_| ExactKeyAccessError::Read)
    }
}

impl<const N: usize> Hash for InlineKey<N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Borrow::<[u8]>::borrow(self).hash(state);
    }
}

struct Successors<'a, 's, 'm, K> {
    relation: &'a BorrowedRelation<'s, 'm>,
    frontier: &'a mut OrderedFrontier<K>,
    parent: PendingState,
    parent_ordinal: NativeParentOrdinal,
    parent_row: RowRef<'a>,
    parent_key: &'a [u8],
    custody: &'a mut Vec<RetainedObservation>,
    limits: ExplorationLimits,
    stats: &'a mut RunStats,
    positions: &'a mut u64,
    selected: Option<PendingState>,
}

fn checkpoint_fault(cause: &'static str) -> ExpansionFailure {
    ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
        "runtime_invariant",
        cause,
    ))
}

fn frontier_failure(error: FrontierError) -> ExpansionFailure {
    match error {
        FrontierError::Stopped(record) => record.into(),
        FrontierError::QueueAllocation(_) => ExpansionFailure::allocation(0),
        FrontierError::Store(error) if error.code == StoreErrorCode::Allocation => {
            ExpansionFailure::allocation(error.requested_bytes.unwrap_or(0))
        }
        _ => checkpoint_fault("borrowed-checkpoint-store-insert"),
    }
}

impl<K: RetainedKey> SuccessorSink for Successors<'_, '_, '_, K> {
    type Error = fsl_eval::simulation::model::RowKeyExpansionError;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        *self.positions += 1;
        let step = match event {
            ExpansionEvent::Disabled { .. } => return Ok(()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
            _ => {
                return Err(checkpoint_fault(
                    "borrowed-checkpoint-needs-finding-settlement",
                ))
            }
        };
        if self.stats.product_edges >= widen(self.limits.max_transitions) {
            return Err(ModelCheckLimit::MaxTransitions
                .stop_record(widen(self.limits.max_transitions), None)
                .into());
        }
        self.stats.product_edges += 1;
        let row = step.post_state();
        let candidate_key = self.relation.canonical_key_bytes(row, eval)?;
        let mut holds = true;
        let mut retention_error = None;
        let mut retained_row = None;
        let relation = self.relation;
        let insertion = self.frontier.admit_step(
            self.parent.id,
            self.parent_key,
            &candidate_key,
            self.parent_row,
            step,
            || {
                let retained = relation
                    .step_holds(self.parent_ordinal, step, eval)
                    .and_then(|value| {
                        holds = value;
                        retained_row = Some(
                            step.retain_observation()
                                .map_err(|_| ExpansionFailure::allocation(row.bytes().len()))?,
                        );
                        K::retain(&candidate_key)
                    });
                retained.map_err(|error| {
                    retention_error = Some(error);
                    StoreError::allocation(row.bytes().len())
                })
            },
        );
        if let Some(error) = retention_error {
            return Err(error);
        }
        let insertion = insertion.map_err(frontier_failure)?;
        let Insertion::New(id) = insertion else {
            return Ok(());
        };
        self.custody.try_reserve(1).map_err(|_| {
            ExpansionFailure::allocation(std::mem::size_of::<RetainedObservation>())
        })?;
        self.custody.push(
            retained_row.ok_or_else(|| checkpoint_fault("borrowed-checkpoint-missing-custody"))?,
        );
        self.stats.product_states = widen(self.frontier.discovered());
        self.stats.depth = self.stats.depth.max(widen(self.parent.depth + 1));
        if !holds {
            self.selected = Some(PendingState {
                id,
                depth: self.parent.depth + 1,
            });
            // End the producer visit. The coordinator handles the retained
            // finding before interpreting the sink's terminating result.
            return Err(checkpoint_fault("borrowed-checkpoint-selected-finding").into());
        }
        if matches!(
            self.stats.product_states,
            32_768 | 65_536 | 100_000 | 524_288 | 524_289
        ) {
            self.record_memory();
        }
        Ok(())
    }
}

impl<K: RetainedKey> Successors<'_, '_, '_, K> {
    fn record_memory(&self) {
        let (queued, frontier_capacity) = self.frontier.pending_occupancy();
        let (rss_kib, peak_rss_kib) = resident_sample();
        eprintln!(
            "QSL-5107 memory route=borrowed-interpreted states={} rss_kib={rss_kib:?} peak_rss_kib={peak_rss_kib:?} queued={queued} frontier_capacity={frontier_capacity} key_size={} predecessor_record_size={} store_capacity_bytes={}",
            self.stats.product_states,
            size_of::<K>(),
            self.frontier.store().predecessor_record_bytes(),
            self.frontier.store().retained_capacity_bytes(),
        );
    }
}

/// Explore the draft producer from one admitted root. The probe grants no
/// proof until the producer carries value-size and selected-edge semantics.
#[derive(Debug, thiserror::Error)]
pub(super) enum CheckpointError {
    #[error("{0}")]
    Diagnostic(String),
    #[error("{0:?}")]
    Refusal(ModelCheckRefusal),
}

impl From<String> for CheckpointError {
    fn from(message: String) -> Self {
        Self::Diagnostic(message)
    }
}

impl From<&str> for CheckpointError {
    fn from(message: &str) -> Self {
        Self::Diagnostic(message.to_owned())
    }
}

impl CheckpointError {
    fn from_expansion(error: ExpansionFailure) -> Self {
        if matches!(error, ExpansionFailure::Allocation { .. }) {
            Self::Refusal(ModelCheckRefusal::StateUnobservable(error))
        } else {
            Self::Diagnostic(format!("borrowed expansion: {error:?}"))
        }
    }
}

pub(super) fn measure(
    system: &ModelSystem<'_>,
    invariant: &str,
    limits: ExplorationLimits,
    compilation: Option<NativePreparationLimits>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    let mut roots = system.initial_for_search(limits.max_states, None, None, None);
    let initial = roots
        .next_with(ctx)
        .ok_or("the borrowed probe needs an initial state")?
        .map_err(|error| format!("initial admission: {error:?}"))?;
    if roots.next_with(ctx).is_some() {
        return Err("the draft relation lends only its selected initial row".into());
    }
    let mut relation = system
        .borrowed_relation(&initial, invariant, ctx)
        .map_err(|error| format!("borrowed relation preparation: {error:?}"))?
        .ok_or("the borrowed producer declined the checked invariant")?;
    let route = if let Some(limits) = compilation {
        let coverage = native_prepare::prepare_borrowed_relation(&mut relation, limits, ctx)
            .map_err(native_preparation_refusal)
            .map_err(CheckpointError::Refusal)?;
        eprintln!("QSL-5107 borrowed compiler coverage={coverage:?}");
        if coverage.is_some() {
            "borrowed-compiler-installed"
        } else {
            "borrowed-interpreted"
        }
    } else {
        "borrowed-interpreted"
    };
    let (root, initial_finding) = relation
        .with_admitted_root(&initial, ctx, |root, ctx| {
            let retained = root.retain_observation()?;
            let finding = root.first_finding(invariant, ctx)?;
            Ok((retained, finding))
        })
        .map_err(|error| format!("root row loan: {error:?}"))?;
    if initial_finding.is_some() {
        return Err("initial invariant finding requires the shared witness path".into());
    }
    let root_view = root
        .row()
        .map_err(|error| format!("retained root row: {error:?}"))?;
    let root_key = relation
        .canonical_key_bytes(root_view, ctx)
        .map_err(|error| format!("canonical root key: {error:?}"))?;
    match root_key.len() {
        8 => measure_retention::<InlineKey<8>>(&relation, root, root_key, limits, route, ctx),
        16 => measure_retention::<InlineKey<16>>(&relation, root, root_key, limits, route, ctx),
        _ => measure_retention::<Box<[u8]>>(&relation, root, root_key, limits, route, ctx),
    }
}

fn measure_retention<K: RetainedKey>(
    relation: &BorrowedRelation<'_, '_>,
    root: RetainedObservation,
    root_key: Vec<u8>,
    limits: ExplorationLimits,
    route: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    let root_key = root_key.as_slice();
    let mut frontier =
        OrderedFrontier::<K>::for_relation(limits.max_states, relation.discovery_key());
    if let Err(error) = frontier.admit_root(root_key, || {
        K::retain(root_key).map_err(|_| StoreError::allocation(root_key.len()))
    }) {
        return match frontier_failure(error) {
            ExpansionFailure::Stopped(stop) => Ok(ModelCheckOutcome::Stopped {
                stop,
                stats: RunStats::default(),
            }),
            error => Err(CheckpointError::from_expansion(error)),
        };
    }
    let mut stats = RunStats {
        product_states: 1,
        ..RunStats::default()
    };
    let mut positions = 0;
    let mut completed_parents = 0;
    let mut custody = Vec::new();
    custody.try_reserve(1).map_err(|_| {
        CheckpointError::from_expansion(ExpansionFailure::allocation(std::mem::size_of::<
            RetainedObservation,
        >()))
    })?;
    custody.push(root);
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut stop: Option<StopRecord> = None;
    while let Some(parent) = frontier.pop() {
        let ordinal = frontier
            .store()
            .discovery_ordinal(parent.id)
            .map_err(|error| error.to_string())?;
        let parent_custody = custody
            .get(ordinal)
            .ok_or_else(|| format!("retained row custody missing at discovery ordinal {ordinal}"))?
            .try_clone()
            .map_err(|_| CheckpointError::from_expansion(ExpansionFailure::allocation(0)))?;
        let row = parent_custody
            .row()
            .map_err(|error| format!("retained row: {error:?}"))?;
        let parent_key = frontier
            .store()
            .with_key(parent.id, |key| {
                let key = key.borrow();
                let mut copy = Vec::new();
                copy.try_reserve_exact(key.len()).map_err(|_| {
                    CheckpointError::from_expansion(ExpansionFailure::allocation(key.len()))
                })?;
                copy.extend_from_slice(key);
                Ok::<_, CheckpointError>(copy)
            })
            .map_err(|error| error.to_string())??;
        let context = relation
            .retained_context(NativeParentOrdinal(ordinal as u128), &parent_custody)
            .map_err(|error| format!("borrowed parent context: {error:?}"))?;
        let mut successors = Successors {
            relation,
            frontier: &mut frontier,
            parent,
            parent_ordinal: NativeParentOrdinal(ordinal as u128),
            parent_row: row,
            parent_key: &parent_key,
            custody: &mut custody,
            limits,
            stats: &mut stats,
            positions: &mut positions,
            selected: None,
        };
        let expansion = relation.expand(row, &context, ctx, &mut scratch, &mut successors);
        if let Some(end) = successors.selected {
            let (_, root, labels) = ordered_witness::fold(
                frontier.store(),
                end.id,
                end.depth,
                |_, _, selected_parent, _, occurrence, _, _, _| {
                    let ordinal = frontier
                        .store()
                        .discovery_ordinal(selected_parent)
                        .map_err(std::io::Error::other)?;
                    relation
                        .retained_label(occurrence, NativeParentOrdinal(ordinal as u128), ctx)
                        .map_err(|error| std::io::Error::other(format!("{error:?}")))
                },
            )
            .map_err(|error| format!("selected occurrence: {error}"))?;
            eprintln!(
                "QSL-5107 retained finding root={} selected_labels={}",
                root.0,
                labels.len(),
            );
            return Err(
                "selected labels recovered; ordinary witness settlement remains open".into(),
            );
        }
        match expansion {
            Ok(_) => completed_parents += 1,
            Err(fsl_eval::simulation::model::RowKeyExpansionError::Expansion(
                fsl_eval::simulation::model::RowExpansionFailure::Expansion(
                    ExpansionFailure::Stopped(record),
                ),
            )) => {
                stop = Some(record);
                break;
            }
            Err(error) => return Err(format!("borrowed row-key expansion: {error:?}").into()),
        }
    }
    eprintln!(
        "QSL-5107 route={route} states={} parents_completed={completed_parents} positions={positions} transitions={}",
        stats.product_states, stats.product_edges,
    );
    match stop {
        Some(stop) => Ok(ModelCheckOutcome::Stopped { stop, stats }),
        None => {
            Err("borrowed traversal closed; the ordinary proof settlement gate remains open".into())
        }
    }
}

fn resident_sample() -> (Option<u64>, Option<u64>) {
    let Ok(status) = std::fs::read_to_string("/proc/self/status") else {
        return (None, None);
    };
    let kib = |name: &str| {
        status.lines().find_map(|line| {
            line.strip_prefix(name)?
                .split_ascii_whitespace()
                .next()?
                .parse::<u64>()
                .ok()
        })
    };
    (kib("VmRSS:"), kib("VmHWM:"))
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::hash::DefaultHasher;

    #[test]
    #[trace("FR-1097-AC-8")]
    fn frontier_preserves_known_store_allocation_size() {
        assert_eq!(
            frontier_failure(FrontierError::Store(StoreError::allocation(37))),
            ExpansionFailure::Allocation {
                requested_bytes: 37
            }
        );
    }

    #[test]
    #[trace("FR-1097-AC-8")]
    fn inline_key_keeps_length_in_exact_borrowed_identity() {
        let short = InlineKey::<8>::retain(&[1, 2, 0, 0, 0, 0, 0, 0]).unwrap();
        let other = InlineKey::<8>::retain(&[1, 2, 0, 0, 0, 0, 0, 1]).unwrap();
        let borrowed = Borrow::<[u8]>::borrow(&short);
        assert_eq!(borrowed, &[1, 2, 0, 0, 0, 0, 0, 0]);
        assert!(short != other);
        let mut owned_hash = DefaultHasher::new();
        let mut borrowed_hash = DefaultHasher::new();
        short.hash(&mut owned_hash);
        borrowed.hash(&mut borrowed_hash);
        assert_eq!(owned_hash.finish(), borrowed_hash.finish());
        assert!(InlineKey::<8>::retain(&[0; 7]).is_err());
    }
}
