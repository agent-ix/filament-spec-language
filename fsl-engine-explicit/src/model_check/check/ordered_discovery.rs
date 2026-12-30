// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered C2 discovery over the general checked borrowed-row evaluator.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, PredecessorStep, RootOrdinal, StateStore, StoreError, StoreErrorCode,
    StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, ModelFinding, ModelKeyExpansionError, ModelSimState,
    ModelSystem,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, BorrowedRelationKey, ExpansionEvent, ExpansionScratch,
    SuccessorSink,
};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStateRefusal, InitialStream, NativeParentOrdinal,
    SubjectSystem,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::{ModelStep, TemporalCounterexample};
use fsl_replay_base::model_check::item::CheckItem;

use super::super::{ModelDiscoveryHistory, ModelWitnessError};
use super::ordered_frontier::{FrontierError, OrderedFrontier, PendingState};
use super::ordered_witness::{self, OrderedWitnessError};
use super::{
    model_expansion_outcome, model_initial_refusal, widen, EvalContext, ModelCheckLimit,
    ModelCheckLimits, ModelCheckOutcome, RunSettlementBinding, RunStats, UndecidedCause,
};

trait RetainedKey: Borrow<[u8]> + Eq + Hash {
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

impl<const N: usize> Hash for InlineKey<N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Borrow::<[u8]>::borrow(self).hash(state);
    }
}

struct Successors<'a, 's, 'm, K> {
    relation: &'a BorrowedRelation<'s, 'm>,
    invariant: &'a str,
    frontier: &'a mut OrderedFrontier<K>,
    parent: PendingState,
    parent_row: RowRef<'a>,
    parent_ordinal: NativeParentOrdinal,
    limits: ExplorationLimits,
    stats: &'a mut RunStats,
    positions: Option<&'a mut u64>,
    selected: &'a mut Option<PendingFinding>,
}

struct PendingFinding {
    end: PendingState,
    finding: ModelFinding,
    occurrence: Option<ActionOccurrence>,
}

enum DiscoveryExit<K> {
    NoRoots,
    Exhausted,
    Stopped(StopRecord),
    RootAdmission(RootStreamError),
    Finding(SelectedDiscovery<K>),
}

#[derive(Debug)]
enum RootStreamError {
    Intake(InitialStateRefusal),
    Projection(ModelKeyExpansionError),
    Publication(ExpansionFailure),
}

impl From<InitialStateRefusal> for RootStreamError {
    fn from(error: InitialStateRefusal) -> Self {
        Self::Intake(error)
    }
}

impl From<ModelKeyExpansionError> for RootStreamError {
    fn from(error: ModelKeyExpansionError) -> Self {
        Self::Projection(error)
    }
}

impl From<ExpansionFailure> for RootStreamError {
    fn from(error: ExpansionFailure) -> Self {
        Self::Publication(error)
    }
}

/// The first admitted root prepares C3. The remainder is the stream that issued
/// it, so preparation and discovery cannot advance separate initial domains.
struct SearchRoots<'s> {
    first: ModelSimState,
    remaining: Box<dyn InitialStream<ModelSimState, InitialStateRefusal> + 's>,
}

impl<'s> SearchRoots<'s> {
    fn open(
        system: &'s ModelSystem<'_>,
        limits: ModelCheckLimits,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Self>, InitialStateRefusal> {
        let mut remaining =
            system.initial_for_search(limits.limits.max_states, None, Some(limits.identity), None);
        Ok(remaining
            .next_with(ctx)
            .transpose()?
            .map(|first| Self { first, remaining }))
    }

    /// Publish the root used for preparation, then continue the same admitted
    /// stream. C1 receives the full row and the original evaluation context.
    fn publish(
        self,
        relation: &BorrowedRelation<'_, '_>,
        ctx: &mut EvalContext<'_>,
        mut publish: impl for<'loan> FnMut(
            AdmittedRoot<'loan>,
            &EvalContext<'_>,
        ) -> Result<(), RootStreamError>,
    ) -> Result<(), RootStreamError> {
        let Self {
            first,
            mut remaining,
        } = self;
        let mut next = Some(Ok(first));
        while let Some(initial) = next {
            // Keep publisher failures separate from failures issuing the C3 loan.
            relation.with_admitted_root(&initial?, ctx, |root| Ok(publish(root, ctx)))??;
            next = remaining.next_with(ctx);
        }
        Ok(())
    }
}

struct SelectedDiscovery<K> {
    selection: PendingFinding,
    history: ExactStateStore<K>,
}

impl<K> SelectedDiscovery<K>
where
    K: Borrow<[u8]> + Eq + Hash,
{
    /// Transfer the exact reached-state store to settlement. Edge and ending
    /// projections are lent by the semantic owner of the original relation.
    fn into_history<'a>(
        self,
        bounds: filament_exact::Bounds,
        lift: impl Fn(
                &ExactStateStore<K>,
                StoreProductStateId,
                StoreProductStateId,
                PredecessorStep<'_>,
            ) -> Result<ModelStep, ModelWitnessError>
            + 'a,
        finish: impl Fn(
                &PendingFinding,
                RootOrdinal,
                Vec<ModelStep>,
            ) -> Result<TemporalCounterexample, ModelWitnessError>
            + 'a,
    ) -> Result<ModelDiscoveryHistory<'a>, ModelWitnessError>
    where
        K: 'a,
    {
        let selection = self.selection;
        ModelDiscoveryHistory::for_selected_state::<K, ExactStateStore<K>>(
            self.history,
            selection.end.id,
            move |store, end| {
                let (_, root, steps) = ordered_witness::fold(
                    store,
                    end,
                    selection.end.depth,
                    || poll_witness(&bounds),
                    |root, _, child, step| lift(store, root, child, step),
                )
                .map_err(witness_error)?;
                finish(&selection, root, steps)
            },
        )
    }
}

fn poll_witness(bounds: &filament_exact::Bounds) -> Result<(), ModelWitnessError> {
    bounds
        .poll()
        .map_err(ModelKeyExpansionError::from)
        .map_err(ModelWitnessError::from)
}

fn witness_error(error: OrderedWitnessError<ModelWitnessError>) -> ModelWitnessError {
    match error {
        OrderedWitnessError::Store(error) => error.into(),
        OrderedWitnessError::Lift(error) => error,
        OrderedWitnessError::Allocation(error) => ModelWitnessError::Allocation(error),
        OrderedWitnessError::DepthMismatch { .. } | OrderedWitnessError::BrokenLink { .. } => {
            ModelWitnessError::CorruptHistory
        }
    }
}

struct DiscoveryRun<K> {
    exit: DiscoveryExit<K>,
    stats: RunStats,
    positions: u64,
    completed_parents: usize,
}

impl<K> DiscoveryRun<K> {
    /// Bind the established outcome to the original checked claim. A selected
    /// witness and its endpoint come from the same retained discovery store.
    fn bind<'a>(
        self,
        claim: CheckItem<'a>,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        history_for: impl FnOnce(
            SelectedDiscovery<K>,
        ) -> Result<ModelDiscoveryHistory<'a>, ModelWitnessError>,
    ) -> Result<(ModelCheckOutcome, RunSettlementBinding<'a>), ModelWitnessError> {
        let Self { exit, stats, .. } = self;
        let mut history = None;
        let outcome = match exit {
            DiscoveryExit::NoRoots => ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats,
            },
            DiscoveryExit::Exhausted => ModelCheckOutcome::HoldsUnchecked { stats },
            DiscoveryExit::Stopped(stop) => ModelCheckOutcome::Stopped { stop, stats },
            DiscoveryExit::RootAdmission(error) => match error {
                RootStreamError::Intake(error) => {
                    model_initial_refusal(error, ctx, system.max_candidates(), stats)?
                }
                RootStreamError::Projection(error) => match ModelWitnessError::from(error) {
                    ModelWitnessError::Stopped(stop) => ModelCheckOutcome::Stopped { stop, stats },
                    error => return Err(error),
                },
                RootStreamError::Publication(error) => {
                    model_expansion_outcome(error, ctx, system.max_candidates(), stats)?
                }
            },
            DiscoveryExit::Finding(selected) => {
                let concrete = history_for(selected).and_then(|selected_history| {
                    let witness = selected_history.selected_end()?.reconstruct()?;
                    history = Some(selected_history);
                    Ok(witness)
                });
                match concrete {
                    Ok(witness) => ModelCheckOutcome::Violated {
                        counterexample: Box::new(witness),
                        stats,
                    },
                    Err(ModelWitnessError::Stopped(stop)) => {
                        ModelCheckOutcome::Stopped { stop, stats }
                    }
                    Err(error) => return Err(error),
                }
            }
        };
        Ok((
            outcome,
            RunSettlementBinding {
                subject: None,
                claim,
                history,
            },
        ))
    }
}

struct RootPublisher<'a, K> {
    frontier: &'a mut OrderedFrontier<K>,
    relation: BorrowedRelationKey,
    schema: RowSchema,
    selected: Option<PendingFinding>,
}

impl<K: RetainedKey> RootPublisher<'_, K> {
    fn observe(
        &mut self,
        root: AdmittedRoot<'_>,
        invariant: &str,
        ctx: &EvalContext<'_>,
        insert: impl FnOnce(
            &mut OrderedFrontier<K>,
            RowRef<'_>,
            &EvalContext<'_>,
        ) -> Result<Insertion, RootStreamError>,
    ) -> Result<(), RootStreamError> {
        let row = root.row();
        if root.discovery_key() != self.relation || row.schema() != self.schema {
            return Err(checkpoint_fault("borrowed-discovery-foreign-root").into());
        }
        if let Insertion::New(id) = insert(self.frontier, row, ctx)? {
            if let Some(finding) = root.first_finding(invariant)? {
                if self.selected.is_none() {
                    self.selected = Some(PendingFinding {
                        end: PendingState { id, depth: 0 },
                        finding,
                        occurrence: None,
                    });
                }
            }
        }
        Ok(())
    }
}

fn is_selected_invariant(finding: &ModelFinding, name: &str) -> bool {
    matches!(finding,
        ModelFinding::InvariantViolated { clause, .. }
        | ModelFinding::InvariantUndetermined { clause, .. } if clause == name
    )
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
            ExpansionFailure::allocation(0)
        }
        _ => checkpoint_fault("borrowed-checkpoint-store-insert"),
    }
}

impl<K: RetainedKey> SuccessorSink for Successors<'_, '_, '_, K> {
    fn observe(&mut self, event: ExpansionEvent<'_>) -> Result<(), ExpansionFailure> {
        if let Some(positions) = &mut self.positions {
            **positions += 1;
        }
        let step = match event {
            ExpansionEvent::Disabled { .. } => return Ok(()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
            ExpansionEvent::Finding {
                occurrence,
                finding,
            } => {
                if self
                    .selected
                    .as_ref()
                    .is_none_or(|pending| pending.end != self.parent)
                {
                    *self.selected = Some(PendingFinding {
                        end: self.parent,
                        finding: finding.clone(),
                        occurrence: Some(occurrence),
                    });
                }
                return Ok(());
            }
            _ => {
                return Err(checkpoint_fault(
                    "borrowed-checkpoint-needs-finding-settlement",
                ))
            }
        };
        // The producer still validates the ordered suffix. No later state
        // may enter the FIFO once its first finding is pending.
        if self.selected.is_some() {
            if !step.is_successor_of(
                self.relation.discovery_key(),
                self.parent_row,
                self.parent_ordinal,
            ) {
                return Err(checkpoint_fault("borrowed-discovery-foreign-successor"));
            }
            return Ok(());
        }
        if self.stats.product_edges >= widen(self.limits.max_transitions) {
            return Err(ModelCheckLimit::MaxTransitions
                .stop_record(widen(self.limits.max_transitions), None)
                .into());
        }
        self.stats.product_edges += 1;
        let row = step.post_state();
        let mut finding = None;
        let mut retention_error = None;
        let relation = self.relation;
        let invariant = self.invariant;
        let parent_ordinal = self.parent_ordinal;
        let insertion = self
            .frontier
            .admit_step(self.parent, self.parent_row, step, || {
                let retained = relation.holds(row).and_then(|holds| {
                    if !holds {
                        relation.visit_step_findings(parent_ordinal, step, |candidate| {
                            if finding.is_none() && is_selected_invariant(&candidate, invariant) {
                                finding = Some(candidate);
                            }
                            Ok(())
                        })?;
                        if finding.is_none() {
                            return Err(checkpoint_fault("borrowed-discovery-missing-finding"));
                        }
                    }
                    K::retain(row.bytes())
                });
                retained.map_err(|error| {
                    retention_error = Some(error);
                    StoreError::new(StoreErrorCode::Allocation)
                })
            });
        if let Some(error) = retention_error {
            return Err(error);
        }
        let insertion = insertion.map_err(frontier_failure)?;
        let Insertion::New(id) = insertion else {
            return Ok(());
        };
        self.stats.product_states = widen(self.frontier.discovered());
        self.stats.depth = self.stats.depth.max(widen(self.parent.depth + 1));
        if let Some(finding) = finding {
            *self.selected = Some(PendingFinding {
                end: PendingState {
                    id,
                    depth: self.parent.depth + 1,
                },
                finding,
                occurrence: Some(step.occurrence()),
            });
        }
        if self.positions.is_some()
            && matches!(
                self.stats.product_states,
                32_768 | 65_536 | 100_000 | 524_288 | 524_289
            )
        {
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

fn search<K: RetainedKey>(
    relation: &BorrowedRelation<'_, '_>,
    roots: SearchRoots<'_>,
    schema: RowSchema,
    invariant: &str,
    limits: ExplorationLimits,
    measure: bool,
    ctx: &mut EvalContext<'_>,
    mut insert_root: impl FnMut(
        &mut OrderedFrontier<K>,
        RowRef<'_>,
        &EvalContext<'_>,
    ) -> Result<Insertion, RootStreamError>,
) -> Result<DiscoveryRun<K>, ExpansionFailure> {
    let mut frontier =
        OrderedFrontier::<K>::for_relation(limits.max_states, relation.discovery_key());
    let mut publisher = RootPublisher {
        frontier: &mut frontier,
        relation: relation.discovery_key(),
        schema,
        selected: None,
    };
    let admission = roots.publish(relation, ctx, |root, ctx| {
        publisher.observe(root, invariant, ctx, &mut insert_root)
    });
    let mut selected = publisher.selected;
    let mut stats = RunStats {
        product_states: widen(frontier.discovered()),
        ..RunStats::default()
    };
    if let Err(error) = admission {
        return Ok(DiscoveryRun {
            exit: DiscoveryExit::RootAdmission(error),
            stats,
            positions: 0,
            completed_parents: 0,
        });
    }
    if stats.product_states == 0 {
        return Ok(DiscoveryRun {
            exit: DiscoveryExit::NoRoots,
            stats,
            positions: 0,
            completed_parents: 0,
        });
    }
    frontier.finish_roots();
    let mut positions = 0;
    let mut completed_parents = 0;
    let mut parent_bytes = Vec::new();
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut exit = DiscoveryExit::Exhausted;
    while let Some(parent) = frontier.begin_parent().map_err(frontier_failure)? {
        if selected
            .as_ref()
            .is_some_and(|pending| pending.end == parent)
        {
            break;
        }
        parent_bytes.clear();
        frontier
            .store()
            .with_key(parent.id, |retained| {
                let retained = retained.borrow();
                parent_bytes
                    .try_reserve_exact(retained.len())
                    .map_err(|_| ExpansionFailure::allocation(retained.len()))?;
                parent_bytes.extend_from_slice(retained);
                Ok::<(), ExpansionFailure>(())
            })
            .map_err(|error| frontier_failure(error.into()))??;
        // The bytes are a private copy from this relation's exact store.
        // Reopen them under the immutable schema lent by the original root.
        let row = RowRef::try_from_bytes(&parent_bytes, schema)
            .map_err(|_| checkpoint_fault("retained-row-could-not-be-opened"))?;
        let ordinal = NativeParentOrdinal(
            frontier
                .store()
                .discovery_ordinal(parent.id)
                .map_err(|error| frontier_failure(error.into()))? as u128,
        );
        let context = relation.context(ordinal, row)?;
        let mut successors = Successors {
            relation,
            invariant,
            frontier: &mut frontier,
            parent,
            parent_row: row,
            parent_ordinal: ordinal,
            limits,
            stats: &mut stats,
            positions: measure.then_some(&mut positions),
            selected: &mut selected,
        };
        match relation.expand(row, &context, ctx, &mut scratch, &mut successors) {
            Ok(_) => {
                frontier.finish_parent(parent).map_err(frontier_failure)?;
                completed_parents += 1;
                if selected
                    .as_ref()
                    .is_some_and(|pending| pending.end == parent)
                {
                    break;
                }
            }
            Err(ExpansionFailure::Stopped(record)) => {
                exit = DiscoveryExit::Stopped(record);
                break;
            }
            Err(error) => return Err(error),
        }
    }
    if let (DiscoveryExit::Exhausted, Some(selection)) = (&exit, selected) {
        exit = match ctx.bounds().poll() {
            Ok(()) => DiscoveryExit::Finding(SelectedDiscovery {
                selection,
                history: frontier.into_store(),
            }),
            Err(error) => match ExpansionFailure::from_stop(error) {
                ExpansionFailure::Stopped(stop) => DiscoveryExit::Stopped(stop),
                error => return Err(error),
            },
        }
    }
    Ok(DiscoveryRun {
        exit,
        stats,
        positions,
        completed_parents,
    })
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
    #[trace("FR-127-AC-22")]
    fn ordered_witness_keeps_cancellation_distinct_from_corruption() {
        let mut store = ExactStateStore::<Box<[u8]>>::new(1);
        let Insertion::New(root) = store
            .discover_root(&b"root"[..], || Ok(Box::from(&b"root"[..])))
            .unwrap()
        else {
            panic!("root did not publish");
        };
        let cancel = filament_exact::Cancel::new();
        let bounds = filament_exact::Bounds::new(
            fsl_foundation::setting::default_value_limits(),
            cancel.clone(),
        );
        let resolve = |_, _, _, _: PredecessorStep<'_>| -> Result<ModelStep, ModelWitnessError> {
            panic!("a root has no edge to resolve");
        };
        let interrupted = filament_exact::CancelCause::Requested;
        cancel.cancel(interrupted);
        let failure = ordered_witness::fold(&store, root, 0, || poll_witness(&bounds), resolve)
            .map_err(witness_error);
        assert!(matches!(failure, Err(ModelWitnessError::Stopped(stop))
            if stop == StopRecord::interruption(interrupted)));
        assert!(matches!(
            ordered_witness::fold(&store, root, 1, || Ok(()), resolve).map_err(witness_error),
            Err(ModelWitnessError::CorruptHistory)
        ));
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
