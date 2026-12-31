// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered C2 discovery over the general checked borrowed-row evaluator.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, RootOrdinal, StateStore, StoreError, StoreErrorCode, StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{
    ExactKeyAccessError, ExactKeyFingerprint, ExactKeyView, ExactStateStore,
};
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, ModelFinding, ModelKeyError, ModelKeyExpansionError,
    ModelSimState, ModelSystem, RowExpansionFailure, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, ExpansionEvent, ExpansionScratch, RetainedObservation,
    SuccessorSink,
};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStateRefusal, InitialStream, NativeIrExportError,
    NativeParentOrdinal, StateKey,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema};
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, ModelStep, TemporalCounterexample,
};
use fsl_replay_base::model_check::item::CheckItem;

use super::super::{ModelDiscoveryHistory, ModelWitnessError};
use super::ordered_frontier::{FrontierError, OrderedFrontier, PendingState};
use super::ordered_witness::{self, OrderedWitnessError};
use super::{
    fault, model_expansion_outcome, model_initial_refusal, product_store_error, widen, EvalContext,
    ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome, ModelCheckRefusal, RunSettlementBinding,
    RunStats, UndecidedCause,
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

impl<const N: usize> Hash for InlineKey<N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        Borrow::<[u8]>::borrow(self).hash(state);
    }
}

impl<const N: usize> ExactKeyFingerprint for InlineKey<N> {
    fn exact_key_fingerprint(&self) -> u64 {
        self.0.as_slice().exact_key_fingerprint()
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

struct Successors<'a, 's, 'm, K> {
    relation: &'a BorrowedRelation<'s, 'm>,
    invariant: &'a str,
    frontier: &'a mut OrderedFrontier<K>,
    parent: PendingState,
    parent_row: RowRef<'a>,
    parent_key: &'a [u8],
    custody: &'a mut Vec<RetainedObservation>,
    parent_ordinal: NativeParentOrdinal,
    limits: ExplorationLimits,
    stats: &'a mut RunStats,
    positions: Option<&'a mut u64>,
    selected: &'a mut Option<PendingFinding>,
    horizon: Option<usize>,
    horizon_cut: &'a mut bool,
}

struct PendingFinding {
    end: PendingState,
    finding: ModelFinding,
    occurrence: Option<ActionOccurrence>,
}

enum DiscoveryExit<K> {
    NoRoots,
    Exhausted,
    Horizon(usize),
    Stopped(StopRecord),
    RootAdmission(RootStreamError),
    Finding(SelectedDiscovery<K>),
}

#[derive(Debug)]
enum RootStreamError {
    Intake(InitialStateRefusal),
    Projection(RowKeyExpansionError),
    Store(StoreError),
    Publication(ExpansionFailure),
}

impl From<InitialStateRefusal> for RootStreamError {
    fn from(error: InitialStateRefusal) -> Self {
        Self::Intake(error)
    }
}

impl From<RowKeyExpansionError> for RootStreamError {
    fn from(error: RowKeyExpansionError) -> Self {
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
            &mut EvalContext<'_>,
        ) -> Result<(), RootStreamError>,
    ) -> Result<(), RootStreamError> {
        let Self {
            first,
            mut remaining,
        } = self;
        let mut next = Some(Ok(first));
        while let Some(initial) = next {
            // Keep publisher failures separate from failures issuing the C3 loan.
            relation.with_admitted_root(&initial?, ctx, |root, ctx| Ok(publish(root, ctx)))??;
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
    K: RetainedKey,
{
    /// Transfer the exact reached-state store to settlement. Edge and ending
    /// projections are lent by the semantic owner of the original relation.
    fn into_history<'a>(
        self,
        relation: &BorrowedRelation<'_, '_>,
        ctx: &EvalContext<'_>,
    ) -> Result<(TemporalCounterexample, ModelDiscoveryHistory<'a>), ModelWitnessError>
    where
        K: 'a,
    {
        let end = self.selection.end;
        let store = self.history;
        let (_, root, steps) = ordered_witness::fold(
            &store,
            end.id,
            end.depth,
            || poll_witness(ctx.bounds()),
            |_, _, child, step| {
                let transition = relation
                    .retained_label(
                        step.occurrence,
                        NativeParentOrdinal(step.parent.index() as u128),
                        ctx,
                    )?
                    .transition;
                let key = StateStore::with_key(store, child, |key| key.borrow().to_vec())?;
                Ok(ModelStep {
                    transition,
                    post_state: StateKey::from_canonical_bytes(key),
                    delay: None,
                })
            },
        )
        .map_err(witness_error)?;
        if !matches!(
            self.selection.finding,
            ModelFinding::InvariantViolated { .. }
        ) {
            return Err(fault("ordered-discovery-unsettled-finding").into());
        }
        let RootOrdinal(root) = root;
        let root = usize::try_from(root).map_err(|_| ModelWitnessError::CorruptHistory)?;
        let bounds = ctx.bounds().clone();
        let witness = counterexample(root, &steps);
        let history = ModelDiscoveryHistory::for_selected_state::<K, ExactStateStore<K>>(
            store,
            end.id,
            move |_, _| {
                poll_witness(&bounds)?;
                Ok(counterexample(root, &steps))
            },
        )?;
        Ok((witness, history))
    }
}

fn counterexample(root: usize, steps: &[ModelStep]) -> TemporalCounterexample {
    TemporalCounterexample {
        initial_state: root,
        prefix: steps
            .iter()
            .map(|step| ModelStep {
                transition: step.transition.clone(),
                post_state: step.post_state.clone(),
                delay: None,
            })
            .collect(),
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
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

impl<K: RetainedKey> DiscoveryRun<K> {
    /// Bind the established outcome to the original checked claim. A selected
    /// witness and its endpoint come from the same retained discovery store.
    fn bind<'a>(
        self,
        claim: CheckItem<'a>,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        relation: &BorrowedRelation<'_, '_>,
    ) -> Result<(ModelCheckOutcome, RunSettlementBinding<'a>), ModelWitnessError>
    where
        K: 'a,
    {
        let Self { exit, stats, .. } = self;
        let mut history = None;
        let outcome = match exit {
            DiscoveryExit::NoRoots => ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats,
            },
            DiscoveryExit::Exhausted => ModelCheckOutcome::HoldsUnchecked { stats },
            DiscoveryExit::Horizon(depth) => ModelCheckOutcome::BoundReached {
                depth: widen(depth),
                stats,
            },
            DiscoveryExit::Stopped(stop) => ModelCheckOutcome::Stopped { stop, stats },
            DiscoveryExit::RootAdmission(error) => match error {
                RootStreamError::Intake(error) => {
                    model_initial_refusal(error, ctx, system.max_candidates(), stats)?
                }
                RootStreamError::Projection(error) => model_expansion_outcome(
                    expansion_error(error)?,
                    ctx,
                    system.max_candidates(),
                    stats,
                )?,
                RootStreamError::Store(error) => return Err(product_store_error(error).into()),
                RootStreamError::Publication(error) => {
                    model_expansion_outcome(error, ctx, system.max_candidates(), stats)?
                }
            },
            DiscoveryExit::Finding(selected) => {
                let concrete =
                    selected
                        .into_history(relation, ctx)
                        .map(|(witness, selected_history)| {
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

struct RootPublisher<'a, 's, 'm, K> {
    frontier: &'a mut OrderedFrontier<K>,
    relation: &'a BorrowedRelation<'s, 'm>,
    schema: RowSchema,
    selected: Option<PendingFinding>,
    custody: &'a mut Vec<RetainedObservation>,
}

impl<K: RetainedKey> RootPublisher<'_, '_, '_, K> {
    fn observe(
        &mut self,
        root: AdmittedRoot<'_>,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), RootStreamError> {
        let row = root.row();
        if root.discovery_key() != self.relation.discovery_key() || row.schema() != self.schema {
            return Err(checkpoint_fault("borrowed-discovery-foreign-root").into());
        }
        let key = self.relation.canonical_key_bytes(row, ctx)?;
        let mut observation = None;
        let insertion = self
            .frontier
            .admit_root(&key, || {
                self.custody
                    .try_reserve(1)
                    .map_err(|_| StoreError::allocation(size_of::<RetainedObservation>()))?;
                observation = Some(
                    root.retain_observation()
                        .map_err(|_| StoreError::allocation(row.bytes().len()))?,
                );
                K::retain(&key).map_err(|_| StoreError::allocation(key.len()))
            })
            .map_err(root_frontier_failure)?;
        if let Insertion::New(id) = insertion {
            self.custody
                .push(observation.ok_or_else(|| checkpoint_fault("discovery-missing-root"))?);
            if self.selected.is_none() {
                if let Some(finding) = root.first_finding(invariant, ctx)? {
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
            ExpansionFailure::allocation(error.requested_bytes.unwrap_or(0))
        }
        _ => checkpoint_fault("borrowed-checkpoint-store-insert"),
    }
}

fn root_frontier_failure(error: FrontierError) -> RootStreamError {
    match error {
        FrontierError::Store(error) => RootStreamError::Store(error),
        error => frontier_failure(error).into(),
    }
}

fn expansion_error(error: RowKeyExpansionError) -> Result<ExpansionFailure, ModelCheckRefusal> {
    match error {
        RowKeyExpansionError::Key(ModelKeyError::Stopped(stop)) => Ok(stop.into()),
        RowKeyExpansionError::Key(error) => Err(ModelCheckRefusal::KeyConstruction(error)),
        RowKeyExpansionError::Expansion(RowExpansionFailure::Expansion(error)) => Ok(error),
        RowKeyExpansionError::Expansion(RowExpansionFailure::Layout(error)) => error
            .stop
            .map(ExpansionFailure::from_stop)
            .ok_or_else(|| fault("ordered-discovery-row-layout")),
    }
}

impl<K: RetainedKey> SuccessorSink for Successors<'_, '_, '_, K> {
    type Error = RowKeyExpansionError;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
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
            ExpansionEvent::Undefined { .. } | ExpansionEvent::Refused { .. } => {
                return Err(checkpoint_fault("borrowed-checkpoint-needs-finding-settlement").into())
            }
        };
        // Complete the producer visit without publishing later states when
        // the current parent itself has already established a finding.
        if self
            .selected
            .as_ref()
            .is_some_and(|finding| finding.end == self.parent)
        {
            if !step.is_successor_of(
                self.relation.discovery_key(),
                self.parent_row,
                self.parent_ordinal,
            ) {
                return Err(checkpoint_fault("borrowed-discovery-foreign-successor").into());
            }
            return Ok(());
        }
        if self.horizon.is_some_and(|limit| self.parent.depth >= limit) {
            *self.horizon_cut = true;
            return Ok(());
        }
        if self.stats.product_edges >= widen(self.limits.max_transitions) {
            return Err(ModelCheckLimit::MaxTransitions
                .stop_record(widen(self.limits.max_transitions), None)
                .into());
        }
        self.stats.product_edges += 1;
        let row = step.post_state();
        let key = self.relation.canonical_key_bytes(row, eval)?;
        let mut finding = None;
        let mut retention_error = None;
        let mut observation = None;
        let relation = self.relation;
        let invariant = self.invariant;
        let parent_ordinal = self.parent_ordinal;
        let insertion = self.frontier.admit_step(
            self.parent.id,
            self.parent_key,
            &key,
            self.parent_row,
            step,
            || {
                let retained = relation
                    .step_holds(parent_ordinal, step, eval)
                    .and_then(|holds| {
                        if !holds {
                            relation.visit_step_findings(
                                parent_ordinal,
                                step,
                                eval,
                                |candidate| {
                                    if finding.is_none()
                                        && is_selected_invariant(&candidate, invariant)
                                    {
                                        finding = Some(candidate);
                                    }
                                    Ok(())
                                },
                            )?;
                            if finding.is_none() {
                                return Err(checkpoint_fault("borrowed-discovery-missing-finding"));
                            }
                        }
                        self.custody.try_reserve(1).map_err(|_| {
                            ExpansionFailure::allocation(size_of::<RetainedObservation>())
                        })?;
                        observation = Some(
                            step.retain_observation()
                                .map_err(|_| ExpansionFailure::allocation(row.bytes().len()))?,
                        );
                        K::retain(&key)
                    });
                retained.map_err(|error| {
                    retention_error = Some(error);
                    StoreError::new(StoreErrorCode::Allocation)
                })
            },
        );
        if let Some(error) = retention_error {
            return Err(error.into());
        }
        let insertion = insertion.map_err(frontier_failure)?;
        let Insertion::New(id) = insertion else {
            return Ok(());
        };
        self.custody
            .push(observation.ok_or_else(|| checkpoint_fault("discovery-missing-step-row"))?);
        self.stats.product_states = widen(self.frontier.discovered());
        self.stats.depth = self.stats.depth.max(widen(self.parent.depth + 1));
        if let Some(finding) = finding.filter(|_| self.selected.is_none()) {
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
    max_depth: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<DiscoveryRun<K>, ModelCheckRefusal> {
    let mut frontier =
        OrderedFrontier::<K>::for_relation(limits.max_states, relation.discovery_key());
    let mut custody = Vec::new();
    let mut publisher = RootPublisher {
        frontier: &mut frontier,
        relation,
        schema,
        selected: None,
        custody: &mut custody,
    };
    let admission = roots.publish(relation, ctx, |root, ctx| {
        publisher.observe(root, invariant, ctx)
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
    let mut positions = 0;
    let mut completed_parents = 0;
    let mut parent_key = Vec::new();
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut exit = DiscoveryExit::Exhausted;
    let mut horizon_cut = false;
    while let Some(parent) = frontier.pop() {
        if selected
            .as_ref()
            .is_some_and(|pending| pending.end == parent)
        {
            break;
        }
        parent_key.clear();
        StateStore::with_key(frontier.store(), parent.id, |key| {
            let key = key.borrow();
            parent_key
                .try_reserve(key.len())
                .map_err(|_| StoreError::allocation(key.len()))?;
            parent_key.extend_from_slice(key);
            Ok(())
        })
        .map_err(product_store_error)?
        .map_err(product_store_error)?;
        let index = parent.id.index();
        let observation = custody
            .get(index)
            .ok_or_else(|| fault("discovery-missing-parent-row"))?
            .try_clone()
            .map_err(|error| {
                ModelCheckRefusal::StateUnobservable(
                    expansion_error(error.into())
                        .unwrap_or_else(|_| checkpoint_fault("discovery-parent-copy")),
                )
            })?;
        let row = observation
            .row()
            .map_err(|_| fault("discovery-parent-row"))?;
        let ordinal = NativeParentOrdinal(index as u128);
        let context = relation
            .retained_context(ordinal, &observation)
            .map_err(ModelCheckRefusal::StateUnobservable)?;
        let mut successors = Successors {
            relation,
            invariant,
            frontier: &mut frontier,
            parent,
            parent_row: row,
            parent_key: &parent_key,
            custody: &mut custody,
            parent_ordinal: ordinal,
            limits,
            stats: &mut stats,
            positions: Some(&mut positions),
            selected: &mut selected,
            horizon: max_depth,
            horizon_cut: &mut horizon_cut,
        };
        match relation.expand(row, &context, ctx, &mut scratch, &mut successors) {
            Ok(_) => {
                completed_parents += 1;
                if selected
                    .as_ref()
                    .is_some_and(|pending| pending.end == parent)
                {
                    break;
                }
            }
            Err(error) => match expansion_error(error)? {
                ExpansionFailure::Stopped(stop) => {
                    exit = DiscoveryExit::Stopped(stop);
                    break;
                }
                error => return Err(ModelCheckRefusal::StateUnobservable(error)),
            },
        }
    }
    if matches!(exit, DiscoveryExit::Exhausted) {
        if let Some(selection) = selected {
            exit = match ctx.bounds().poll() {
                Ok(()) => DiscoveryExit::Finding(SelectedDiscovery {
                    selection,
                    history: frontier.into_store(),
                }),
                Err(error) => match ExpansionFailure::from_stop(error) {
                    ExpansionFailure::Stopped(stop) => DiscoveryExit::Stopped(stop),
                    error => return Err(ModelCheckRefusal::StateUnobservable(error)),
                },
            };
        } else if horizon_cut {
            exit = DiscoveryExit::Horizon(max_depth.unwrap_or(0));
        }
    }
    Ok(DiscoveryRun {
        exit,
        stats,
        positions,
        completed_parents,
    })
}

pub(super) fn decide<'a>(
    system: &ModelSystem<'_>,
    claim: CheckItem<'a>,
    invariant: &str,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(ModelCheckOutcome, RunSettlementBinding<'a>)>, ModelCheckRefusal> {
    let roots = match SearchRoots::open(system, limits, ctx) {
        Ok(Some(roots)) => roots,
        Ok(None) => {
            return Ok(Some((
                ModelCheckOutcome::Undecided {
                    cause: UndecidedCause::NoInitialState,
                    stats: RunStats::default(),
                },
                RunSettlementBinding {
                    subject: None,
                    claim,
                    history: None,
                },
            )))
        }
        Err(error) => {
            return Ok(Some((
                model_initial_refusal(error, ctx, system.max_candidates(), RunStats::default())?,
                RunSettlementBinding {
                    subject: None,
                    claim,
                    history: None,
                },
            )))
        }
    };
    let relation = match system.borrowed_relation(&roots.first, invariant, ctx) {
        Ok(Some(relation)) => relation,
        Ok(None)
        | Err(
            NativeIrExportError::Unsupported { .. } | NativeIrExportError::UnrepresentableLayout,
        ) => return Ok(None),
        Err(NativeIrExportError::Model(error) | NativeIrExportError::Meter(error)) => {
            return Ok(Some((
                model_expansion_outcome(error, ctx, system.max_candidates(), RunStats::default())?,
                RunSettlementBinding {
                    subject: None,
                    claim,
                    history: None,
                },
            )));
        }
        Err(NativeIrExportError::Admission(error)) => {
            return Err(ModelCheckRefusal::Admission(Box::new(error)))
        }
    };
    let schema = relation
        .root()
        .row_view()
        .map_err(|_| fault("discovery-root-row"))?
        .schema();
    search::<Box<[u8]>>(
        &relation,
        roots,
        schema,
        invariant,
        limits.limits,
        max_depth,
        ctx,
    )?
    .bind(claim, system, ctx, &relation)
    .map(Some)
    .map_err(|error| match error {
        ModelWitnessError::Store(error) => product_store_error(error),
        ModelWitnessError::Reconstruction(error) => error,
        ModelWitnessError::Stopped(error) => ModelCheckRefusal::StateUnobservable(error.into()),
        ModelWitnessError::Allocation(_)
        | ModelWitnessError::CorruptHistory
        | ModelWitnessError::ForeignSelection => fault("discovery-witness"),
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
    use fsl_engine_kernel::model_check::runtime_contract::PredecessorStep;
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
