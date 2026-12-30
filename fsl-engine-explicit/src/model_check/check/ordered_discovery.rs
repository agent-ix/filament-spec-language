// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered C2 discovery over the general checked borrowed-row evaluator.

use std::borrow::Borrow;
use std::hash::{Hash, Hasher};

use fsl_engine_kernel::model_check::runtime_contract::{
    Insertion, PredecessorStep, RootOrdinal, StateStore, StoreError, StoreErrorCode,
    StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::ExactStateStore;
#[cfg(feature = "engine-probe")]
use fsl_eval::simulation::model::ModelKeyError;
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, ModelFinding, ModelKeyExpansionError, ModelSimState,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ActionOccurrence, BorrowedRelationKey, ExpansionEvent, ExpansionScratch,
    SuccessorSink,
};
#[cfg(feature = "engine-probe")]
use fsl_eval::simulation::SubjectSystem;
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStateRefusal, InitialStream, NativeParentOrdinal,
};
use fsl_eval_kernel::row_view::{RowRef, RowSchema};
use fsl_foundation::stop_record::StopRecord;

use super::ordered_frontier::{FrontierError, OrderedFrontier, PendingState};
use super::ordered_witness::{self, OrderedWitnessError};
#[cfg(feature = "engine-probe")]
use super::{
    initial_admission_stats, model_initial_refusal, native_preparation_refusal, native_prepare,
    ModelCheckLimits, ModelCheckOutcome, ModelSystem, NativePreparationLimits, UndecidedCause,
};
use super::{widen, EvalContext, ModelCheckLimit, ModelCheckRefusal, RunStats};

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

/// Publish the root used for preparation, then continue the same admitted stream.
/// The publisher receives the whole C3 loan so C1 can retain its payload
/// directory and C2 can defer the typed finding until after exact deduplication.
fn publish_admitted_roots(
    relation: &BorrowedRelation<'_, '_>,
    first: ModelSimState,
    rest: &mut impl InitialStream<ModelSimState, InitialStateRefusal>,
    ctx: &mut EvalContext<'_>,
    mut publish: impl for<'loan> FnMut(AdmittedRoot<'loan>) -> Result<(), ExpansionFailure>,
) -> Result<(), RootStreamError> {
    let mut next = Some(Ok(first));
    while let Some(initial) = next {
        // Carry the callback result separately from failures issuing the C3 loan.
        relation.with_admitted_root(&initial?, ctx, |root| Ok(publish(root)))??;
        next = rest.next_with(ctx);
    }
    Ok(())
}

struct SelectedDiscovery<K> {
    selection: PendingFinding,
    history: ExactStateStore<K>,
}

impl<K> SelectedDiscovery<K>
where
    K: Borrow<[u8]> + Eq + Hash,
{
    /// Visit the selected prefix in forward order with the original store,
    /// root ordinal and typed predecessor data still in custody.
    fn fold<Step, Error: std::error::Error + Send + Sync + 'static>(
        &self,
        lift: impl FnMut(
            StoreProductStateId,
            RootOrdinal,
            StoreProductStateId,
            PredecessorStep<'_>,
        ) -> Result<Step, Error>,
    ) -> Result<(StoreProductStateId, RootOrdinal, Vec<Step>), OrderedWitnessError<Error>> {
        ordered_witness::fold(
            &self.history,
            self.selection.end.id,
            self.selection.end.depth,
            lift,
        )
    }
}

struct DiscoveryRun<K> {
    exit: DiscoveryExit<K>,
    stats: RunStats,
    positions: u64,
    completed_parents: usize,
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
        issuer: BorrowedRelationKey,
        row: RowRef<'_>,
        first_finding: impl FnOnce() -> Result<Option<ModelFinding>, ExpansionFailure>,
    ) -> Result<(), ExpansionFailure> {
        if issuer != self.relation || row.schema() != self.schema {
            return Err(checkpoint_fault("borrowed-discovery-foreign-root"));
        }
        let mut retention_error = None;
        let insertion = self.frontier.admit_root(row.bytes(), || {
            K::retain(row.bytes()).map_err(|error| {
                retention_error = Some(error);
                StoreError::new(StoreErrorCode::Allocation)
            })
        });
        if let Some(error) = retention_error {
            return Err(error);
        }
        if let Insertion::New(id) = insertion.map_err(frontier_failure)? {
            if let Some(finding) = first_finding()? {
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
        Self::Refusal(ModelCheckRefusal::StateUnobservable(error))
    }
}

#[cfg(feature = "engine-probe")]
pub(super) fn measure(
    system: &ModelSystem<'_>,
    invariant: &str,
    limits: ModelCheckLimits,
    compilation: Option<NativePreparationLimits>,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    let mut roots =
        system.initial_for_search(limits.limits.max_states, None, Some(limits.identity), None);
    let initial = match roots.next_with(ctx) {
        Some(Ok(root)) => root,
        Some(Err(refusal)) => {
            return root_failure(system, refusal.into(), initial_admission_stats(system), ctx);
        }
        None => {
            return Ok(ModelCheckOutcome::Undecided {
                cause: UndecidedCause::NoInitialState,
                stats: RunStats::default(),
            });
        }
    };
    match roots.next_with(ctx) {
        Some(Ok(_)) => {
            return Err("the draft relation lends only its selected initial row".into());
        }
        Some(Err(refusal)) => {
            return root_failure(system, refusal.into(), initial_admission_stats(system), ctx);
        }
        None => {}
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
    let limits = limits.limits;
    relation
        .root()
        .with_row_view(|root| match root.bytes().len() {
            8 => measure_retention::<InlineKey<8>>(
                system, &relation, root, invariant, limits, route, ctx,
            ),
            16 => measure_retention::<InlineKey<16>>(
                system, &relation, root, invariant, limits, route, ctx,
            ),
            _ => measure_retention::<Box<[u8]>>(
                system, &relation, root, invariant, limits, route, ctx,
            ),
        })
        .map_err(|error| format!("root row loan: {error:?}"))?
}

#[cfg(feature = "engine-probe")]
fn measure_retention<K: RetainedKey>(
    system: &ModelSystem<'_>,
    relation: &BorrowedRelation<'_, '_>,
    root: RowRef<'_>,
    invariant: &str,
    limits: ExplorationLimits,
    route: &str,
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    // The present probe lends a single root. The coordinator below consumes
    // it using the same publisher intended for the complete C3 root stream.
    let run = search::<K>(
        relation,
        root.schema(),
        invariant,
        limits,
        true,
        ctx,
        |publisher, _| {
            publisher
                .observe(relation.discovery_key(), root, || {
                    let mut first = None;
                    relation.visit_root_findings(|finding| {
                        if first.is_none() && is_selected_invariant(&finding, invariant) {
                            first = Some(finding);
                        }
                        Ok(())
                    })?;
                    Ok(first)
                })
                .map_err(RootStreamError::from)
        },
    )?;
    let DiscoveryRun {
        exit,
        stats,
        positions,
        completed_parents,
    } = run;
    eprintln!(
        "QSL-5107 route={route} states={} parents_completed={completed_parents} positions={positions} transitions={}",
        stats.product_states, stats.product_edges,
    );
    match exit {
        DiscoveryExit::NoRoots => Ok(ModelCheckOutcome::Undecided {
            cause: UndecidedCause::NoInitialState,
            stats,
        }),
        DiscoveryExit::Stopped(stop) => Ok(ModelCheckOutcome::Stopped { stop, stats }),
        DiscoveryExit::RootAdmission(error) => root_failure(system, error, stats, ctx),
        DiscoveryExit::Finding(selected) => probe_finding(relation, &selected, ctx),
        DiscoveryExit::Exhausted => {
            Err("borrowed traversal closed; the ordinary proof settlement gate remains open".into())
        }
    }
}

#[cfg(feature = "engine-probe")]
fn root_failure(
    system: &ModelSystem<'_>,
    error: RootStreamError,
    stats: RunStats,
    ctx: &EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    match error {
        RootStreamError::Intake(error) => {
            model_initial_refusal(error, ctx, system.max_candidates(), stats)
                .map_err(CheckpointError::Refusal)
        }
        RootStreamError::Projection(ModelKeyExpansionError::Key(ModelKeyError::Stopped(stop)))
        | RootStreamError::Projection(ModelKeyExpansionError::Expansion(
            ExpansionFailure::Stopped(stop),
        ))
        | RootStreamError::Publication(ExpansionFailure::Stopped(stop)) => {
            Ok(ModelCheckOutcome::Stopped { stop, stats })
        }
        RootStreamError::Projection(ModelKeyExpansionError::Key(error)) => Err(
            CheckpointError::Refusal(ModelCheckRefusal::KeyConstruction(error)),
        ),
        RootStreamError::Projection(ModelKeyExpansionError::Expansion(error))
        | RootStreamError::Publication(error) => Err(CheckpointError::from_expansion(error)),
    }
}

fn search<K: RetainedKey>(
    relation: &BorrowedRelation<'_, '_>,
    schema: RowSchema,
    invariant: &str,
    limits: ExplorationLimits,
    measure: bool,
    ctx: &mut EvalContext<'_>,
    visit_roots: impl FnOnce(
        &mut RootPublisher<'_, K>,
        &mut EvalContext<'_>,
    ) -> Result<(), RootStreamError>,
) -> Result<DiscoveryRun<K>, CheckpointError> {
    let mut frontier =
        OrderedFrontier::<K>::for_relation(limits.max_states, relation.discovery_key());
    let mut publisher = RootPublisher {
        frontier: &mut frontier,
        relation: relation.discovery_key(),
        schema,
        selected: None,
    };
    let admission = visit_roots(&mut publisher, ctx);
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
    while let Some(parent) = frontier
        .begin_parent()
        .map_err(frontier_failure)
        .map_err(CheckpointError::from_expansion)?
    {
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
                    .map_err(|_| {
                        CheckpointError::from_expansion(ExpansionFailure::allocation(
                            retained.len(),
                        ))
                    })?;
                parent_bytes.extend_from_slice(retained);
                Ok::<(), CheckpointError>(())
            })
            .map_err(|error| error.to_string())??;
        // The bytes are a private copy from this relation's exact store.
        // Reopen them under the immutable schema lent by the original root.
        let row = RowRef::try_from_bytes(&parent_bytes, schema)
            .map_err(|error| format!("retained row: {error:?}"))?;
        let ordinal = NativeParentOrdinal(
            frontier
                .store()
                .discovery_ordinal(parent.id)
                .map_err(|error| error.to_string())? as u128,
        );
        let context = relation
            .context(ordinal, row)
            .map_err(|error| format!("borrowed parent context: {error:?}"))?;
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
                frontier
                    .finish_parent(parent)
                    .map_err(frontier_failure)
                    .map_err(CheckpointError::from_expansion)?;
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
            Err(error) => return Err(CheckpointError::from_expansion(error)),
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
                error => return Err(CheckpointError::from_expansion(error)),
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

#[cfg(feature = "engine-probe")]
fn probe_finding<K: RetainedKey>(
    relation: &BorrowedRelation<'_, '_>,
    selected: &SelectedDiscovery<K>,
    ctx: &EvalContext<'_>,
) -> Result<ModelCheckOutcome, CheckpointError> {
    let (_, root, labels) = selected
        .fold(|_, _, _, predecessor| {
            let ordinal = selected
                .history
                .discovery_ordinal(predecessor.parent)
                .map_err(std::io::Error::other)?;
            relation
                .retained_label(
                    predecessor.occurrence,
                    NativeParentOrdinal(ordinal as u128),
                    ctx,
                )
                .map_err(|error| std::io::Error::other(format!("{error:?}")))
        })
        .map_err(|error| format!("selected occurrence: {error}"))?;
    eprintln!(
        "QSL-5107 retained finding root={} selected_labels={} finding={:?} occurrence={:?}",
        root.0,
        labels.len(),
        selected.selection.finding,
        selected.selection.occurrence,
    );
    Err("selected labels recovered; ordinary witness settlement remains open".into())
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
