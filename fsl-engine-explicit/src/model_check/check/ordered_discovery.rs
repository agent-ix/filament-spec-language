// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered C2 discovery over checked borrowed-row evaluators.

use std::cell::Cell;

use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::model_check::graph::RetainedTransitionSystem;
use fsl_engine_kernel::model_check::ordered_frontier::{self, OrderedProducer};
use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, ExecutedRouteClass, RootOrdinal, StoreError, StoreErrorCode,
    StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{
    ExactKeyBackend, ExactStateStore, TypedExactKeyBackend,
};
use fsl_eval::automaton::SafetyState;
use fsl_eval::simulation::model::{
    compiled_rows::ActionExecution, AdmittedRoot, BorrowedRelation, ClauseOutcome,
    FusedPrepareError, ModelFinding, ModelKeyError, ModelKeyExpansionError, ModelSimState,
    ModelSystem, NativeModelPreparationError, RowExpansionFailure, RowKeyExpansionError,
    SelectedInvariantFinding,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, StepRef, SuccessorSink,
};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStateRefusal, InitialStream,
    NativeExpansionProviderStop, NativeIrExportError, NativeKernelCompileError,
    NativeParentOrdinal, StateKey, SubjectSystem,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_eval_kernel::model_rows::ModelRowError;
use fsl_eval_kernel::row_view::RowRef;
use fsl_foundation::budget::Budget;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::native_execution_limits::{
    NativeExecutionBudget, NativeExecutionLimit, NativeExecutionLimitsV1, ResidentLease,
    ResidentUsage,
};
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::Setting;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, ModelStep, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
    UndefinedSite,
};
use fsl_replay_base::model_check::fingerprint::FingerprintOptions;
use fsl_replay_base::model_check::item::{CheckItem, Instance, Translation};
use fsl_replay_base::model_check::spill::{Resident, SeenSetBackend};
use fsl_replay_base::outcome::accounting::{AccountingError, ItemAccounting};
use fsl_replay_base::proof_result::proof_certificate::{
    ClosureCertificate, ProductStateRef, ProofCertificate,
};
use fsl_replay_base::result::terminal_data::{IncompleteCause, RetainedClauseSemanticIncomplete};
use ix_trace_rs::implements;

use super::super::native_prepare::{NativePreparationError, PreparationMeter};
#[cfg(feature = "engine-probe")]
use super::super::probe::{
    self, OrderedDiscoveryCounts, OrderedDiscoveryProduct, OrderedDiscoveryStorage,
};
use super::super::row_discovery::{DiscoveryError, ProductDiscoveryStore};
use super::super::{ModelDiscoveryHistory, ModelWitnessError};
use super::ordered_witness::{self, OrderedWitnessError};
use super::{
    fault, initial_admission_stats, model_expansion_outcome, model_initial_refusal,
    product_store_error, record_execution_class, widen, EvalContext, GraphIdentityStore, Halt,
    IndexedExpansion, Item, ModelCheckLimit, ModelCheckLimits, ModelCheckOutcome,
    ModelCheckRefusal, ModelCheckRequest, Run, RunSettlementBinding, RunStats, Step,
    UndecidedCause,
};

struct Successors<'a, 'budget, Publish> {
    publish: Publish,
    parent: PendingState,
    limits: ExplorationLimits,
    stats: &'a mut RunStats,
    selected: &'a mut Option<PendingFinding>,
    budget: &'budget NativeExecutionBudget,
    producer_lease: &'a mut ResidentLease<'budget>,
    preflight_done: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct PendingState {
    id: StoreProductStateId,
    depth: usize,
}

struct PendingFinding {
    end: PendingState,
    finding: DiscoveryFinding,
}

fn pinned_parent_bytes(row: RowRef<'_>) -> Option<u128> {
    let mut bytes = row.bytes().len() as u128;
    if row.payload_count() == 0 {
        return Some(bytes);
    }
    for ordinal in 0..row.payload_count() {
        bytes = bytes.checked_add(row.payload_at(ordinal).ok()?.len() as u128)?;
    }
    Some(bytes)
}

enum DiscoveryFinding {
    Invariant(SelectedInvariantFinding),
    Parent(ModelFinding),
}

impl DiscoveryFinding {
    fn model_finding(&self) -> &ModelFinding {
        match self {
            Self::Invariant(reading) => &reading.finding,
            Self::Parent(finding) => finding,
        }
    }
}

enum FindingDisposition {
    Refuted(Option<UndefinedFinding>),
    Undecided,
    Incomplete(IncompleteCause),
    Stopped(StopRecord),
}

struct UndefinedFinding {
    locus: UndefinedLocus,
    transition: Option<ModelTransition>,
    cause: UndefinedCause,
}

fn disposition(finding: &ModelFinding) -> Result<FindingDisposition, ModelCheckRefusal> {
    let (evaluation, locus) = match finding {
        ModelFinding::InvariantViolated { .. } => return Ok(FindingDisposition::Refuted(None)),
        ModelFinding::InvariantUndetermined {
            clause, evaluation, ..
        } => (
            evaluation.as_ref(),
            UndefinedLocus::Invariant(clause.clone()),
        ),
        ModelFinding::ContractUndetermined {
            clause, evaluation, ..
        } => (&**evaluation, UndefinedLocus::Contract(clause.clone())),
        ModelFinding::ProtocolExpressionUndetermined { .. }
        | ModelFinding::WeakAccessShape(_)
        | ModelFinding::WeakAccessShared { .. }
        | ModelFinding::WeakAccessDeferred { .. } => {
            return Err(fault("discovery-foreign-finding"));
        }
    };
    if let Some(cause) = evaluation.undefined_cause() {
        let transition = finding
            .undefined_contract()
            .and_then(|contract| contract.guard_of);
        return Ok(FindingDisposition::Refuted(Some(UndefinedFinding {
            locus,
            transition,
            cause,
        })));
    }
    Ok(match evaluation {
        ClauseOutcome::KernelStopped(stop) => FindingDisposition::Stopped(stop.clone()),
        ClauseOutcome::Allocation { requested, .. } => {
            return Err(ModelCheckRefusal::StateUnobservable(
                ExpansionFailure::allocation(*requested),
            ));
        }
        ClauseOutcome::FamilyIncomplete(_) => match finding {
            ModelFinding::InvariantUndetermined { evaluation, .. } => {
                let cause = RetainedClauseSemanticIncomplete::new(evaluation.clone())
                    .map_err(|_| fault("discovery-incomplete-finding-missing-cause"))?;
                FindingDisposition::Incomplete(IncompleteCause::RetainedFamilySemanticIncomplete(
                    cause,
                ))
            }
            _ => FindingDisposition::Undecided,
        },
        ClauseOutcome::Stopped(code) => {
            return Err(ModelCheckRefusal::StateUnobservable(
                ExpansionFailure::fault(*code),
            ));
        }
        ClauseOutcome::KernelRefused(_)
        | ClauseOutcome::FamilyRefused(_)
        | ClauseOutcome::NotBoolean => FindingDisposition::Undecided,
        ClauseOutcome::KernelUndefined(_) | ClauseOutcome::FamilyUndefined(_) => {
            return Err(fault("discovery-undefined-finding-missing-cause"));
        }
    })
}

enum DiscoveryExit {
    NoRoots,
    Exhausted,
    Horizon(usize),
    Stopped(StopRecord),
    Failed(DiscoveryFailure),
    Finding(SelectedDiscovery),
}

#[derive(Debug)]
enum DiscoveryFailure {
    Intake(InitialStateRefusal),
    Projection(RowKeyExpansionError),
    Store(StoreError),
    Publication(ExpansionFailure),
    NativeProvider(NativeExpansionProviderStop),
}

impl From<InitialStateRefusal> for DiscoveryFailure {
    fn from(error: InitialStateRefusal) -> Self {
        Self::Intake(error)
    }
}

impl From<RowKeyExpansionError> for DiscoveryFailure {
    fn from(error: RowKeyExpansionError) -> Self {
        Self::Projection(error)
    }
}

impl From<ExpansionFailure> for DiscoveryFailure {
    fn from(error: ExpansionFailure) -> Self {
        Self::Publication(error)
    }
}

/// The first admitted root prepares C3. The remainder is the stream that issued
/// it, so preparation and discovery cannot advance separate initial domains.
struct SearchRoots<'s> {
    first: ModelSimState,
    remaining: Box<dyn InitialStream<ModelSimState, InitialStateRefusal> + 's>,
    discovered: &'s Cell<usize>,
}

impl<'s> SearchRoots<'s> {
    fn open(
        system: &'s ModelSystem<'_>,
        limits: ModelCheckLimits,
        discovered: &'s Cell<usize>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Self>, InitialStateRefusal> {
        let mut remaining = system.initial_for_search(
            limits.limits.max_states,
            None,
            Some(limits.identity),
            Some(discovered),
        );
        Ok(remaining.next_with(ctx).transpose()?.map(|first| Self {
            first,
            remaining,
            discovered,
        }))
    }

    /// Publish the root used for preparation, then continue the same admitted
    /// stream. C1 receives the full row and the original evaluation context.
    fn publish(
        &mut self,
        relation: &BorrowedRelation<'_, '_>,
        budget: &NativeExecutionBudget,
        ctx: &mut EvalContext<'_>,
        mut publish: impl for<'loan> FnMut(
            AdmittedRoot<'loan>,
            &mut EvalContext<'_>,
        ) -> Result<usize, DiscoveryFailure>,
    ) -> Result<(), DiscoveryFailure> {
        let mut admit = |initial: &ModelSimState, ctx: &mut EvalContext<'_>| {
            let mut lease = budget
                .reserve(ResidentUsage::default())
                .map_err(|stop| DiscoveryFailure::from(ExpansionFailure::Stopped(*stop)))?;
            // Keep publisher failures separate from failures issuing the C3 loan.
            let distinct =
                relation.with_funded_root(initial, Some(&mut lease), ctx, |root, ctx| {
                    Ok(publish(root, ctx))
                })??;
            self.discovered.set(distinct);
            Ok::<_, DiscoveryFailure>(())
        };
        admit(&self.first, ctx)?;
        while let Some(initial) = self.remaining.next_with(ctx) {
            admit(&initial?, ctx)?;
        }
        Ok(())
    }
}

struct SelectedDiscovery {
    selection: PendingFinding,
}

impl SelectedDiscovery {
    /// Form the selected C6 history while the issuing adapter is still alive.
    fn witness<B: ExactKeyBackend<Vec<u8>>>(
        self,
        adapter: &ProductDiscoveryStore<'_, '_, '_, B>,
        relation: &BorrowedRelation<'_, '_>,
        ctx: &EvalContext<'_>,
        undefined: Option<UndefinedFinding>,
    ) -> Result<TemporalCounterexample, ModelWitnessError> {
        let end = self.selection.end;
        let history = ModelDiscoveryHistory::for_selected_state::<
            Vec<u8>,
            ExactStateStore<Vec<u8>, B>,
        >(adapter.store(), end.id, |store, _| {
            self.reconstruct(adapter, store, relation, ctx, undefined.as_ref())
        })?;
        history.selected_end()?.reconstruct()
    }

    fn reconstruct<B: ExactKeyBackend<Vec<u8>>>(
        &self,
        adapter: &ProductDiscoveryStore<'_, '_, '_, B>,
        store: &ExactStateStore<Vec<u8>, B>,
        relation: &BorrowedRelation<'_, '_>,
        ctx: &EvalContext<'_>,
        undefined: Option<&UndefinedFinding>,
    ) -> Result<TemporalCounterexample, ModelWitnessError> {
        let end = self.selection.end;
        let (_, root, edges) = ordered_witness::fold(
            store,
            end.id,
            end.depth,
            || poll_witness(ctx.bounds()),
            |_, _, child, step| Ok((step.parent, step.occurrence, child)),
        )
        .map_err(witness_error)?;
        let mut steps = Vec::new();
        steps
            .try_reserve_exact(edges.len())
            .map_err(ModelWitnessError::Allocation)?;
        for (parent, occurrence, child) in edges {
            poll_witness(ctx.bounds())?;
            let transition = adapter
                .with_retained_row(parent, |row| {
                    relation.retained_label_at(
                        occurrence,
                        NativeParentOrdinal(parent.index() as u128),
                        row,
                        ctx,
                    )
                })??
                .transition;
            steps.push(ModelStep {
                transition,
                post_state: read_state_key(adapter, relation, ctx, child)?,
                delay: None,
            });
        }
        let RootOrdinal(root) = root;
        let root = usize::try_from(root).map_err(|_| ModelWitnessError::CorruptHistory)?;
        let kind = match undefined {
            Some(found) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                site: UndefinedSite {
                    position: widen(steps.len()),
                    state_key: read_state_key(adapter, relation, ctx, end.id)?,
                    locus: found.locus.clone(),
                    transition: found.transition.clone(),
                    time: None,
                },
                cause: found.cause.clone(),
            }),
            None => CounterexampleKind::Formula,
        };
        Ok(TemporalCounterexample {
            initial_state: root,
            prefix: steps,
            over_binding: None,
            fairness: Vec::new(),
            kind,
            lasso: None,
            blocked: Vec::new(),
            refinement: None,
            final_delay: None,
            closure_stutters: Vec::new(),
        })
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

struct DiscoveryRun {
    exit: DiscoveryExit,
    stats: RunStats,
    #[cfg(feature = "engine-probe")]
    positions: Option<u64>,
}

impl DiscoveryRun {
    /// Bind the established outcome to the original checked claim. A selected
    /// witness and its endpoint come from the same retained discovery store.
    fn bind<'a, B: ExactKeyBackend<Vec<u8>>>(
        self,
        claim: CheckItem<'a>,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        relation: &BorrowedRelation<'_, '_>,
        adapter: &ProductDiscoveryStore<'_, '_, '_, B>,
    ) -> Result<(ModelCheckOutcome, RunSettlementBinding<'a>), ModelWitnessError> {
        let Self { exit, stats, .. } = self;
        let mut selected_witness = false;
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
            DiscoveryExit::Failed(error) => match error {
                DiscoveryFailure::Intake(error) => {
                    model_initial_refusal(error, ctx, system.max_candidates(), stats)?
                }
                DiscoveryFailure::Projection(error) => model_expansion_outcome(
                    expansion_error(error)?,
                    ctx,
                    system.max_candidates(),
                    stats,
                )?,
                DiscoveryFailure::Store(error) => return Err(product_store_error(error).into()),
                DiscoveryFailure::NativeProvider(error) => {
                    return Err(ModelCheckRefusal::NativeProvider(error).into());
                }
                DiscoveryFailure::Publication(error) => {
                    model_expansion_outcome(error, ctx, system.max_candidates(), stats)?
                }
            },
            DiscoveryExit::Finding(selected) => {
                match disposition(selected.selection.finding.model_finding())? {
                    FindingDisposition::Stopped(stop) => ModelCheckOutcome::Stopped { stop, stats },
                    FindingDisposition::Incomplete(cause) => {
                        ModelCheckOutcome::Incomplete { cause, stats }
                    }
                    FindingDisposition::Undecided => ModelCheckOutcome::Undecided {
                        cause: UndecidedCause::UndecidedSuccessor,
                        stats,
                    },
                    FindingDisposition::Refuted(undefined) => {
                        match selected.witness(adapter, relation, ctx, undefined) {
                            Ok(witness) => {
                                selected_witness = true;
                                ModelCheckOutcome::Violated {
                                    counterexample: Box::new(witness),
                                    stats,
                                }
                            }
                            Err(ModelWitnessError::Stopped(stop)) => {
                                ModelCheckOutcome::Stopped { stop, stats }
                            }
                            Err(error) => return Err(error),
                        }
                    }
                }
            }
        };
        Ok((
            outcome,
            RunSettlementBinding {
                claim,
                selected_witness,
            },
        ))
    }
}

struct RootPublisher<'borrow, 'relation, 's, 'm, B> {
    store: &'borrow mut ProductDiscoveryStore<'relation, 's, 'm, B>,
    selected: Option<PendingFinding>,
}

impl<B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>> RootPublisher<'_, '_, '_, '_, B> {
    #[implements("FR-1097-AC-10")]
    fn observe(
        &mut self,
        root: AdmittedRoot<'_>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), DiscoveryFailure> {
        let max_states = self.store.store().max_states();
        let result = self
            .store
            .discover_root(root, ctx, |root, ctx| {
                if self.selected.is_none() {
                    root.selected_invariant_finding(ctx)
                        .map_err(DiscoveryFailure::from)
                } else {
                    Ok(None)
                }
            })
            .map_err(|error| adapter_failure(error, max_states));
        match result {
            Ok(CheckedStepDiscovery::New(id, finding)) => {
                if let Some(finding) = finding {
                    self.selected = Some(PendingFinding {
                        end: PendingState { id, depth: 0 },
                        finding: DiscoveryFinding::Invariant(finding),
                    });
                }
            }
            Ok(CheckedStepDiscovery::Existing(_)) => {}
            Err(error) => return Err(error),
        }
        Ok(())
    }
}

fn discovery_fault(cause: &'static str) -> ExpansionFailure {
    ExpansionFailure::fault(filament_semantic_value::catalog::CatalogCode::new(
        "runtime_invariant",
        cause,
    ))
}

fn store_failure(error: StoreError, max_states: usize) -> DiscoveryFailure {
    if error.code == StoreErrorCode::Bound {
        return ExpansionFailure::Stopped(
            ModelCheckLimit::MaxStates.stop_record(widen(max_states), None),
        )
        .into();
    }
    DiscoveryFailure::Store(error)
}

fn adapter_failure(error: DiscoveryError<DiscoveryFailure>, max_states: usize) -> DiscoveryFailure {
    match error {
        DiscoveryError::Store(error) => store_failure(error, max_states),
        DiscoveryError::Row(ModelRowError::Allocation) => {
            DiscoveryFailure::Store(StoreError::allocation(0))
        }
        DiscoveryError::Row(ModelRowError::OffsetOverflow) => {
            DiscoveryFailure::Store(StoreError::new(StoreErrorCode::IdOverflow))
        }
        DiscoveryError::Row(_) => discovery_fault("ordered-discovery-row-owner").into(),
        DiscoveryError::Projection(error) => DiscoveryFailure::Projection(error),
        DiscoveryError::Callback(error) => error,
        DiscoveryError::RetainedBytes { limit } => ExpansionFailure::Stopped(
            ModelCheckLimit::AnalysisRetainedBytes.stop_record(limit, None),
        )
        .into(),
        DiscoveryError::Cancelled(stop) => {
            DiscoveryFailure::Publication(ExpansionFailure::Stopped(stop))
        }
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

impl<Publish> SuccessorSink for Successors<'_, '_, Publish>
where
    Publish: for<'step, 'eval> FnMut(
        StepRef<'step>,
        &mut EvalContext<'eval>,
    ) -> Result<
        CheckedStepDiscovery<Option<SelectedInvariantFinding>>,
        DiscoveryFailure,
    >,
{
    type Error = DiscoveryFailure;

    fn observes_disabled(&self) -> bool {
        false
    }

    fn resize_producer(&mut self, usage: ResidentUsage) -> Result<(), ExpansionFailure> {
        self.producer_lease
            .resize(usage)
            .map_err(|stop| ExpansionFailure::Stopped(*stop))
    }

    fn producer_room(&self) -> Option<ResidentUsage> {
        Some(self.producer_lease.available())
    }

    fn with_label_reservation<R>(
        &mut self,
        visit: impl FnOnce(&mut Self, Option<ResidentLease<'_>>) -> R,
    ) -> R {
        let lease = self
            .budget
            .reserve(ResidentUsage::default())
            .expect("an empty native reservation always fits its limits");
        visit(self, Some(lease))
    }

    fn native_provider_failure(&mut self, error: NativeExpansionProviderStop) -> Self::Error {
        DiscoveryFailure::NativeProvider(error)
    }

    fn preflight_complete(&mut self, _: &mut EvalContext<'_>) -> Result<(), Self::Error> {
        if std::mem::replace(&mut self.preflight_done, true) {
            return Err(discovery_fault("discovery-repeated-parent-preflight").into());
        }
        Ok(())
    }

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        if matches!(event, ExpansionEvent::Finding { .. }) == self.preflight_done {
            return Err(discovery_fault("discovery-event-outside-its-parent-phase").into());
        }
        let step = match event {
            ExpansionEvent::Disabled { .. } => return Ok(()),
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
            ExpansionEvent::Finding { finding, .. } => {
                if self.selected.as_ref().is_none_or(|pending| {
                    pending.end != self.parent
                        || (pending
                            .finding
                            .model_finding()
                            .undefined_contract()
                            .is_none()
                            && finding.undefined_contract().is_some())
                }) {
                    *self.selected = Some(PendingFinding {
                        end: self.parent,
                        finding: DiscoveryFinding::Parent(finding.clone()),
                    });
                }
                return Ok(());
            }
            ExpansionEvent::Undefined { .. } | ExpansionEvent::Refused { .. } => {
                if self
                    .selected
                    .as_ref()
                    .is_some_and(|pending| pending.end == self.parent)
                {
                    return Ok(());
                }
                return Err(discovery_fault("borrowed-discovery-missing-parent-finding").into());
            }
        };
        // Complete the producer visit while keeping the first pending
        // position in the FIFO. Earlier parents can still report findings.
        if self.selected.is_some() {
            return Ok(());
        }
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::BeforeTransition(
                usize::try_from(self.stats.product_edges).unwrap_or(usize::MAX),
            ),
        );
        if self.stats.product_edges >= widen(self.limits.max_transitions) {
            return Err(ExpansionFailure::Stopped(
                ModelCheckLimit::MaxTransitions
                    .stop_record(widen(self.limits.max_transitions), None),
            )
            .into());
        }
        let discovery = (self.publish)(step, eval)?;
        self.stats.product_edges += 1;
        let CheckedStepDiscovery::New(id, finding) = discovery else {
            return Ok(());
        };
        self.stats.product_states = widen(id.index().saturating_add(1));
        self.stats.depth = self.stats.depth.max(widen(self.parent.depth + 1));
        if let Some(finding) = finding.filter(|_| self.selected.is_none()) {
            *self.selected = Some(PendingFinding {
                end: PendingState {
                    id,
                    depth: self.parent.depth + 1,
                },
                finding: DiscoveryFinding::Invariant(finding),
            });
        }
        Ok(())
    }
}

struct BorrowedProducer<'run, 'relation, 'system, 'model, B> {
    system: &'system ModelSystem<'model>,
    relation: &'relation BorrowedRelation<'system, 'model>,
    store: &'run mut ProductDiscoveryStore<'relation, 'system, 'model, B>,
    roots: Option<SearchRoots<'run>>,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
    budget: &'run NativeExecutionBudget,
    scratch: ExpansionScratch<'run>,
    producer_lease: ResidentLease<'run>,
    selected: Option<PendingFinding>,
    stats: RunStats,
    exit: DiscoveryExit,
    depth: usize,
    level_end: usize,
    horizon_cut: bool,
    #[cfg(feature = "engine-probe")]
    positions: Option<u64>,
}

impl<
        'run,
        'relation,
        'system,
        'model,
        B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>,
    > OrderedProducer<EvalContext<'_>> for BorrowedProducer<'run, 'relation, 'system, 'model, B>
{
    type Frontier = ProductDiscoveryStore<'relation, 'system, 'model, B>;
    type Error = ModelCheckRefusal;

    fn admit_roots(&mut self, ctx: &mut EvalContext<'_>) -> Result<bool, Self::Error> {
        let mut roots = self
            .roots
            .take()
            .ok_or_else(|| fault("discovery-root-admission-once"))?;
        let mut publisher = RootPublisher {
            store: &mut *self.store,
            selected: None,
        };
        let admission = roots.publish(self.relation, self.budget, ctx, |root, ctx| {
            publisher.observe(root, ctx)?;
            Ok(publisher.store.store().backend_len())
        });
        self.selected = publisher.selected.take();
        drop(publisher);
        self.level_end = self.store.store().backend_len();
        self.stats = RunStats {
            product_states: widen(self.level_end),
            ..initial_admission_stats(self.system)
        };
        if let Err(error) = admission {
            self.exit = DiscoveryExit::Failed(error);
            return Ok(false);
        }
        if self.level_end == 0 {
            self.exit = DiscoveryExit::NoRoots;
            return Ok(false);
        }
        Ok(true)
    }

    fn frontier(&mut self) -> &mut Self::Frontier {
        self.store
    }

    #[implements("FR-1070-AC-1", "FR-1070-AC-17", "FR-1097-AC-9", "FR-1097-AC-10")]
    fn publish_parent(
        &mut self,
        id: StoreProductStateId,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Self::Error> {
        let index = id.index();
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::OrderedParent(index),
        );
        if index == self.level_end {
            self.level_end = self.store.store().backend_len();
            self.depth += 1;
        }
        let parent = PendingState {
            id,
            depth: self.depth,
        };
        if self
            .selected
            .as_ref()
            .is_some_and(|pending| pending.end == parent)
        {
            return Ok(false);
        }
        if self.max_depth.is_some_and(|limit| parent.depth >= limit) {
            self.horizon_cut = true;
            return Ok(false);
        }
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::BeforeExpansion(index),
        );
        let ordinal = NativeParentOrdinal(index as u128);
        let expansion = self
            .store
            .with_parent(id, |row, context, publisher| {
                let row_bytes = pinned_parent_bytes(row).unwrap_or(u128::MAX);
                let _parent = self
                    .budget
                    .reserve(ResidentUsage {
                        candidate_tile_bytes: row_bytes,
                        parent_task_descriptors: 1,
                        ..ResidentUsage::default()
                    })
                    .map_err(|stop| DiscoveryFailure::from(ExpansionFailure::Stopped(*stop)))?;
                #[cfg(feature = "test-support")]
                fsl_eval::simulation::model::record_product_boundary(
                    fsl_eval::simulation::model::ProductRouteBoundary::BorrowedParent(index),
                );
                let publish = |step: StepRef<'_>, eval: &mut EvalContext<'_>| {
                    let result = publisher.discover_checked_step(step, eval, |step, eval| {
                        self.relation
                            .selected_step_invariant_finding(ordinal, step, eval)
                            .map_err(DiscoveryFailure::from)
                    });
                    match result {
                        Ok(CheckedStepDiscovery::New(id, finding)) => {
                            Ok(CheckedStepDiscovery::New(id, finding))
                        }
                        Ok(existing @ CheckedStepDiscovery::Existing(_)) => Ok(existing),
                        Err(error) => Err(adapter_failure(error, self.limits.max_states)),
                    }
                };
                let mut successors = Successors {
                    publish,
                    parent,
                    limits: self.limits,
                    stats: &mut self.stats,
                    selected: &mut self.selected,
                    budget: self.budget,
                    producer_lease: &mut self.producer_lease,
                    preflight_done: false,
                };
                self.relation
                    .expand(row, &context, ctx, &mut self.scratch, &mut successors)
            })
            .map_err(|error| adapter_failure(error, self.limits.max_states));
        match expansion {
            Ok(_summary) => {
                #[cfg(feature = "engine-probe")]
                if let Some(count) = self.positions.as_mut() {
                    *count = count.saturating_add(_summary.binding_positions);
                }
                Ok(!self
                    .selected
                    .as_ref()
                    .is_some_and(|pending| pending.end == parent))
            }
            Err(DiscoveryFailure::Projection(error)) => match expansion_error(error)? {
                ExpansionFailure::Stopped(stop) => {
                    self.stop(stop);
                    Ok(false)
                }
                error => Err(ModelCheckRefusal::StateUnobservable(error)),
            },
            Err(DiscoveryFailure::Publication(ExpansionFailure::Stopped(stop))) => {
                self.stop(stop);
                Ok(false)
            }
            Err(error) => {
                self.exit = DiscoveryExit::Failed(error);
                Ok(false)
            }
        }
    }

    fn store_error(error: StoreError) -> Self::Error {
        product_store_error(error)
    }
}

impl<'system, B> BorrowedProducer<'_, '_, 'system, '_, B> {
    fn stop(&mut self, stop: StopRecord) {
        if self.selected.is_none()
            || fsl_foundation::stop_record::is_interruption(&stop)
            || NativeExecutionLimit::from_stop(&stop).is_some()
        {
            self.exit = DiscoveryExit::Stopped(stop);
        }
    }

    fn into_run(self, ctx: &EvalContext<'_>) -> Result<DiscoveryRun, ModelCheckRefusal> {
        let mut exit = self.exit;
        if matches!(exit, DiscoveryExit::Exhausted) {
            exit = match (ctx.bounds().poll(), self.selected) {
                (Ok(()), Some(selection)) => {
                    DiscoveryExit::Finding(SelectedDiscovery { selection })
                }
                (Ok(()), None) if self.horizon_cut => {
                    DiscoveryExit::Horizon(self.max_depth.unwrap_or(0))
                }
                (Ok(()), None) => DiscoveryExit::Exhausted,
                (Err(error), _) => match ExpansionFailure::from_stop(error) {
                    ExpansionFailure::Stopped(stop) => DiscoveryExit::Stopped(stop),
                    error => return Err(ModelCheckRefusal::StateUnobservable(error)),
                },
            };
        }
        #[cfg(feature = "engine-probe")]
        let positions = self.positions;
        Ok(DiscoveryRun {
            exit,
            stats: self.stats,
            #[cfg(feature = "engine-probe")]
            positions,
        })
    }
}

fn search<'relation, 's, 'm, B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>>(
    system: &'s ModelSystem<'m>,
    relation: &'relation BorrowedRelation<'s, 'm>,
    store: &mut ProductDiscoveryStore<'relation, 's, 'm, B>,
    roots: SearchRoots<'_>,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
    budget: &'_ NativeExecutionBudget,
    #[cfg(feature = "engine-probe")] storage: OrderedDiscoveryStorage,
    ctx: &mut EvalContext<'_>,
) -> Result<DiscoveryRun, ModelCheckRefusal> {
    let mut producer = BorrowedProducer {
        system,
        relation,
        store,
        roots: Some(roots),
        limits,
        max_depth,
        budget,
        producer_lease: budget
            .reserve(ResidentUsage::default())
            .expect("an empty native reservation always fits its limits"),
        scratch: ExpansionScratch::new(&mut []),
        selected: None,
        stats: RunStats::default(),
        exit: DiscoveryExit::Exhausted,
        depth: 0,
        level_end: 0,
        horizon_cut: false,
        #[cfg(feature = "engine-probe")]
        positions: probe::ordered_discovery_requested().then_some(0),
    };
    let explored = ordered_frontier::explore(&mut producer, ctx);
    #[cfg(feature = "engine-probe")]
    if probe::ordered_discovery_requested() && producer.positions.is_some() {
        probe::ordered_discovery_started(discovery_prefix(
            relation,
            storage,
            producer.store.store().backend_len(),
            producer.positions,
            producer.stats.product_edges,
        ));
    }
    explored?;
    producer.into_run(ctx)
}

#[cfg(feature = "engine-probe")]
fn discovery_prefix(
    relation: &BorrowedRelation<'_, '_>,
    storage: OrderedDiscoveryStorage,
    states: usize,
    positions: Option<u64>,
    transitions: u64,
) -> OrderedDiscoveryCounts {
    let delivery = relation.entered_delivery();
    let (packed_staged, packed_direct) = relation.packed_action_execution();
    let layout = relation.packed_layout();
    let observed = packed_staged || packed_direct || delivery.is_some();
    OrderedDiscoveryCounts {
        completed: false,
        scalar_specialized: relation.scalar_specialized(),
        direct: observed
            .then(|| packed_direct || delivery.as_ref().is_some_and(|value| value.direct)),
        staged: observed
            .then(|| packed_staged || delivery.as_ref().is_some_and(|value| value.staged)),
        row_stride_bytes: delivery
            .as_ref()
            .map_or_else(|| layout.packed_row_bytes(), |value| value.row_stride_bytes),
        row_bits: delivery
            .as_ref()
            .map_or_else(|| layout.row_schema().bit_len(), |value| value.row_bits),
        product: OrderedDiscoveryProduct::ModelRow,
        storage,
        workers: 1,
        states: u64::try_from(states).ok(),
        positions,
        transitions: Some(transitions),
    }
}

/// Select the checked safety producer before allocating its discovery owner.
pub(super) fn decide_safety<'r, 'a, 'capture>(
    request: &ModelCheckRequest<'a>,
    system: &'r ModelSystem<'a>,
    item: &Item<'_>,
    instances: &[Instance],
    limits: ModelCheckLimits,
    evidence: EvidenceMode,
    native_meter: &mut PreparationMeter<'_>,
    native_execution_limits: NativeExecutionLimitsV1,
    retained: &Budget,
    mut accounting: Option<&'capture mut Result<ItemAccounting, AccountingError>>,
    execution_class: &mut Option<ExecutedRouteClass>,
    #[cfg(feature = "engine-probe")] request_index: Option<u64>,
    ctx: &mut EvalContext<'_>,
    materialized: impl FnOnce(
        Option<&'capture mut Result<ItemAccounting, AccountingError>>,
    ) -> Run<'r, 'capture, ModelSystem<'a>>,
) -> Result<(ModelCheckOutcome, Option<RunSettlementBinding<'a>>), ModelCheckRefusal> {
    if let Item::Invariant { name } = item {
        let confirm_fingerprint_findings = request.fingerprint.is_some() && accounting.is_some();
        let claim = ModelCheckRequest::check_item(&request.item, None)
            .ok_or_else(|| fault("invariant-has-checked-claim"))?;
        let (outcome, binding) = decide_borrowed_invariant(
            system,
            claim,
            name,
            instances,
            request.fingerprint,
            limits,
            request.max_depth,
            request.spill_memory_ceiling_bytes,
            retained.held_bound(fsl_foundation::held_setting!(
                Setting::AnalysisRetainedBytes
            )),
            native_meter,
            native_execution_limits,
            accounting.as_deref_mut(),
            request.fingerprint.is_none()
                && evidence.is_checked()
                && system.input().independent_evidence_requested(),
            execution_class,
            #[cfg(feature = "engine-probe")]
            probe::generic_fixed_stride_requested(request_index),
            ctx,
        )?;
        let outcome = if confirm_fingerprint_findings {
            match outcome {
                ModelCheckOutcome::Violated {
                    counterexample,
                    stats,
                } => ModelCheckOutcome::ViolatedUnchecked {
                    counterexample,
                    stats,
                },
                outcome => outcome,
            }
        } else {
            outcome
        };
        let outcome = match outcome {
            ModelCheckOutcome::HoldsUnchecked { stats }
                if request.fingerprint.is_none()
                    && evidence.is_checked()
                    && !system.input().independent_evidence_requested() =>
            {
                ModelCheckOutcome::HoldsReduced {
                    reductions: Vec::new(),
                    stats,
                }
            }
            outcome => outcome,
        };
        return Ok((outcome, Some(binding)));
    }
    record_execution_class(execution_class, ExecutedRouteClass::General);
    let mut run = materialized(accounting);
    settle_materialized(&mut run, instances, ctx).map(|outcome| (outcome, None))
}

/// Expand a materialized producer on the shared ordered FIFO driver.
#[implements("FR-126-AC-26", "FR-126-AC-34", "FR-101-AC-1")]
pub(super) fn explore_materialized<S>(
    run: &mut Run<'_, '_, S>,
    ctx: &mut EvalContext<'_>,
) -> Step<()>
where
    S: SubjectSystem + RetainedTransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
{
    ordered_frontier::explore(
        &mut MaterializedProducer {
            run,
            prefetched: Vec::new().into_iter(),
        },
        ctx,
    )
}

struct MaterializedProducer<'run, 'input, 'capture, S: SubjectSystem + RetainedTransitionSystem> {
    run: &'run mut Run<'input, 'capture, S>,
    prefetched: std::vec::IntoIter<IndexedExpansion<S::TransitionId, S::State>>,
}

impl<S> OrderedProducer<EvalContext<'_>> for MaterializedProducer<'_, '_, '_, S>
where
    S: SubjectSystem + RetainedTransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
{
    type Frontier = GraphIdentityStore;
    type Error = Halt;

    fn admit_roots(&mut self, ctx: &mut EvalContext<'_>) -> Step<bool> {
        self.run.seed_frontier(ctx)?;
        Ok(true)
    }

    fn frontier(&mut self) -> &mut Self::Frontier {
        &mut self.run.product_store
    }

    fn publish_parent(
        &mut self,
        parent: StoreProductStateId,
        ctx: &mut EvalContext<'_>,
    ) -> Step<bool> {
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::OrderedParent(parent.index()),
        );
        if self.prefetched.as_slice().is_empty() {
            let positions = if self.run.spill_memory_ceiling_bytes.is_some() {
                vec![parent.index()]
            } else {
                self.run
                    .product_store
                    .queued_front(self.run.workers.max(1))
                    .map_err(product_store_error)?
                    .into_iter()
                    .map(StoreProductStateId::index)
                    .collect()
            };
            self.prefetched = self.run.expand_batch(&positions, ctx)?.into_iter();
        }
        let prefetched = self
            .prefetched
            .next()
            .ok_or_else(|| fault("every-queued-expansion-has-a-result"))?;
        self.run.publish_parent(parent, prefetched, ctx)?;
        Ok(true)
    }

    fn store_error(error: StoreError) -> Self::Error {
        product_store_error(error).into()
    }
}

/// Settle a materialized producer after its FIFO has finished or stopped.
#[implements("FR-126-AC-33", "FR-126-AC-34", "FR-225-AC-4")]
pub(super) fn settle_materialized<S>(
    run: &mut Run<'_, '_, S>,
    instances: &[Instance],
    ctx: &mut EvalContext<'_>,
) -> Result<ModelCheckOutcome<S::TransitionId>, ModelCheckRefusal>
where
    S: SubjectSystem + RetainedTransitionSystem + Sync,
    S::State: Send,
    S::TransitionId: Send,
{
    run.capture_search_entry();
    let explored = explore_materialized(run, ctx);
    let outcome = run.settle_explored(explored, instances, ctx);
    run.finish_search(outcome)
}

#[implements("FR-1070-AC-1", "FR-1097-AC-9", "FR-1097-AC-10")]
fn decide_borrowed_invariant<'a>(
    system: &ModelSystem<'_>,
    claim: CheckItem<'a>,
    invariant: &str,
    instances: &[Instance],
    fingerprint: Option<FingerprintOptions>,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    spill: Option<u64>,
    retained_limit: u64,
    native_meter: &mut PreparationMeter<'_>,
    native_execution_limits: NativeExecutionLimitsV1,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    independent_evidence: bool,
    execution_class: &mut Option<ExecutedRouteClass>,
    #[cfg(feature = "engine-probe")] force_generic_fixed_stride: bool,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelCheckOutcome, RunSettlementBinding<'a>), ModelCheckRefusal> {
    if let Some(accounting) = accounting.as_deref_mut() {
        fsl_engine_kernel::analyze::accounting::update(accounting, |record| {
            record.set_limit("max_candidates", system.max_candidates())?;
            if let Some(bytes) = spill {
                record.set_spill_memory_ceiling(bytes)?;
            }
            if let Some(options) = fingerprint {
                record.add_fingerprint_key_inputs(options.bits.get(), &options.seed.bytes(), 0)?;
            }
            Ok(())
        });
    }
    let execution_budget = NativeExecutionBudget::new(native_execution_limits);
    let discovered = Cell::new(0);
    let roots = match SearchRoots::open(system, limits, &discovered, ctx) {
        Ok(Some(roots)) => roots,
        Ok(None) => {
            return Ok((
                ModelCheckOutcome::Undecided {
                    cause: UndecidedCause::NoInitialState,
                    stats: initial_admission_stats(system),
                },
                RunSettlementBinding {
                    claim,
                    selected_witness: false,
                },
            ))
        }
        Err(error) => {
            return Ok((
                model_initial_refusal(
                    error,
                    ctx,
                    system.max_candidates(),
                    initial_admission_stats(system),
                )?,
                RunSettlementBinding {
                    claim,
                    selected_witness: false,
                },
            ))
        }
    };
    let compiled = system.input().native_kernel_compiler().is_some();
    let mut prepare_native = compiled;
    let prepared = if compiled {
        match system.borrowed_relation(&roots.first, invariant, ctx) {
            Ok(Some(relation)) => Ok(Some(relation)),
            Ok(None)
            | Err(
                NativeIrExportError::Unsupported { .. }
                | NativeIrExportError::UnrepresentableLayout,
            ) => {
                prepare_native = false;
                system.interpreted_borrowed_relation(&roots.first, invariant, ctx)
            }
            Err(error) => Err(error),
        }
    } else {
        system.interpreted_borrowed_relation(&roots.first, invariant, ctx)
    };
    let mut relation = match prepared {
        Ok(Some(relation)) => relation,
        Ok(None)
        | Err(
            NativeIrExportError::Unsupported { .. } | NativeIrExportError::UnrepresentableLayout,
        ) => {
            prepare_native = false;
            match system.residual_borrowed_relation(&roots.first, invariant, ctx) {
                Ok(relation) => relation,
                Err(ExpansionFailure::Stopped(stop)) => {
                    return Ok((
                        ModelCheckOutcome::Stopped {
                            stop,
                            stats: initial_admission_stats(system),
                        },
                        RunSettlementBinding {
                            claim,
                            selected_witness: false,
                        },
                    ));
                }
                Err(error) => return Err(ModelCheckRefusal::StateUnobservable(error)),
            }
        }
        Err(NativeIrExportError::Model(error) | NativeIrExportError::Meter(error)) => {
            return Ok((
                model_expansion_outcome(
                    error,
                    ctx,
                    system.max_candidates(),
                    initial_admission_stats(system),
                )?,
                RunSettlementBinding {
                    claim,
                    selected_witness: false,
                },
            ));
        }
        Err(NativeIrExportError::Admission(error)) => {
            return Err(ModelCheckRefusal::Admission(Box::new(error)))
        }
    };
    if prepare_native {
        prepare_invariant_relation(
            &mut relation,
            &roots.first,
            ctx,
            native_meter,
            #[cfg(feature = "engine-probe")]
            force_generic_fixed_stride,
        )?;
    }
    let outcome = if let Some(ceiling) = spill {
        if Resident::minimum()
            .checked_add(super::product::WORKSPACE)
            .is_none_or(|needed| needed > ceiling)
        {
            return Ok((
                ModelCheckOutcome::Stopped {
                    stop: ModelCheckLimit::SpillMemoryBytes.stop_record(ceiling, None),
                    stats: initial_admission_stats(system),
                },
                RunSettlementBinding {
                    claim,
                    selected_witness: false,
                },
            ));
        }
        let adapter = ProductDiscoveryStore::with_backend(
            &relation,
            limits.limits.max_states,
            SeenSetBackend::new(spill),
            spill,
        )
        .with_retained_limit(retained_limit)
        .with_fingerprint(fingerprint)
        .with_native_budget(&execution_budget);
        settle_rows(
            system,
            &relation,
            adapter,
            roots,
            limits.limits,
            max_depth,
            &execution_budget,
            claim,
            instances,
            fingerprint,
            accounting.as_deref_mut(),
            independent_evidence,
            execution_class,
            #[cfg(feature = "engine-probe")]
            OrderedDiscoveryStorage::SpillCapable,
            ctx,
        )
    } else {
        let adapter = ProductDiscoveryStore::new(&relation, limits.limits.max_states)
            .with_retained_limit(retained_limit)
            .with_fingerprint(fingerprint)
            .with_native_budget(&execution_budget);
        settle_rows(
            system,
            &relation,
            adapter,
            roots,
            limits.limits,
            max_depth,
            &execution_budget,
            claim,
            instances,
            fingerprint,
            accounting.as_deref_mut(),
            independent_evidence,
            execution_class,
            #[cfg(feature = "engine-probe")]
            OrderedDiscoveryStorage::Memory,
            ctx,
        )
    }?;
    Ok(outcome)
}

fn prepare_invariant_relation(
    relation: &mut BorrowedRelation<'_, '_>,
    first_root: &ModelSimState,
    ctx: &mut EvalContext<'_>,
    meter: &mut PreparationMeter<'_>,
    #[cfg(feature = "engine-probe")] force_generic_fixed_stride: bool,
) -> Result<(), ModelCheckRefusal> {
    #[cfg(feature = "engine-probe")]
    if force_generic_fixed_stride {
        return relation
            .prepare_fixed_stride(first_root, ctx, meter)
            .map(|_| ())
            .map_err(|error| invariant_preparation_refusal(error, meter));
    }
    relation
        .prepare_invariant(first_root, ctx, meter)
        .map(|_| ())
        .map_err(|error| invariant_preparation_refusal(error, meter))
}

fn invariant_preparation_refusal(
    error: FusedPrepareError,
    meter: &mut PreparationMeter<'_>,
) -> ModelCheckRefusal {
    use NativeModelPreparationError::{Compile, Export};
    let error = match error {
        FusedPrepareError::Binding(ModelKeyExpansionError::Expansion(error)) => {
            return ModelCheckRefusal::StateUnobservable(error);
        }
        FusedPrepareError::Binding(ModelKeyExpansionError::Key(error)) => {
            return ModelCheckRefusal::KeyConstruction(error);
        }
        FusedPrepareError::Preparation(error) => error,
    };
    let failure = match error {
        Compile(NativeKernelCompileError::PreparationStopped)
        | Export(NativeIrExportError::Meter(_)) => meter.take_failure(),
        Compile(error) => NativePreparationError::Compiler(error),
        Export(NativeIrExportError::Model(error)) => NativePreparationError::Model(error),
        Export(NativeIrExportError::Admission(error)) => {
            return ModelCheckRefusal::Admission(Box::new(error));
        }
        _ => NativePreparationError::Compiler(NativeKernelCompileError::Backend),
    };
    super::native_preparation_refusal(failure)
}

fn settle_rows<
    'a,
    'relation,
    's,
    'm,
    B: ExactKeyBackend<Vec<u8>> + TypedExactKeyBackend<Vec<u8>>,
>(
    system: &'s ModelSystem<'m>,
    relation: &'relation BorrowedRelation<'s, 'm>,
    mut adapter: ProductDiscoveryStore<'relation, 's, 'm, B>,
    roots: SearchRoots<'_>,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
    budget: &NativeExecutionBudget,
    claim: CheckItem<'a>,
    instances: &[Instance],
    fingerprint: Option<FingerprintOptions>,
    mut accounting: Option<&mut Result<ItemAccounting, AccountingError>>,
    independent_evidence: bool,
    execution_class: &mut Option<ExecutedRouteClass>,
    #[cfg(feature = "engine-probe")] storage: OrderedDiscoveryStorage,
    ctx: &mut EvalContext<'_>,
) -> Result<(ModelCheckOutcome, RunSettlementBinding<'a>), ModelCheckRefusal> {
    let search = search(
        system,
        relation,
        &mut adapter,
        roots,
        limits,
        max_depth,
        budget,
        #[cfg(feature = "engine-probe")]
        storage,
        ctx,
    );
    let fingerprint_key_inputs = adapter.fingerprint_key_inputs();
    if let (Some(options), Some(accounting)) = (fingerprint, accounting.as_deref_mut()) {
        fsl_engine_kernel::analyze::accounting::update(accounting, |record| {
            record.add_fingerprint_key_inputs(
                options.bits.get(),
                &options.seed.bytes(),
                fingerprint_key_inputs,
            )
        });
    }
    if let Some(executed) = relation.action_execution() {
        record_execution_class(
            execution_class,
            match executed {
                ActionExecution::Interpreted => ExecutedRouteClass::General,
                ActionExecution::Compiled => ExecutedRouteClass::Compiled,
                ActionExecution::Mixed => ExecutedRouteClass::Mixed,
            },
        );
    }
    #[cfg(feature = "engine-probe")]
    let observed = search.as_ref().ok().and_then(|run| {
        let positions = run.positions?;
        let receipt = discovery_prefix(
            relation,
            storage,
            adapter.store().backend_len(),
            Some(positions),
            run.stats.product_edges,
        );
        probe::ordered_discovery_started(receipt);
        Some(receipt)
    });
    let outcome = search.and_then(|run| {
        run.bind(claim, system, ctx, relation, &adapter)
            .map_err(witness_refusal)
    });
    let settled = outcome.and_then(|(mut result, binding)| {
        if let Some(options) = fingerprint {
            result = match result {
                ModelCheckOutcome::HoldsUnchecked { stats } => {
                    ModelCheckOutcome::FingerprintComplete {
                        fingerprint_bits: options.bits.get(),
                        fingerprint_seed: options.seed.bytes(),
                        fingerprint_key_inputs,
                        stats,
                    }
                }
                outcome => outcome,
            };
        } else if independent_evidence {
            result = match result {
                ModelCheckOutcome::HoldsUnchecked { stats } => ModelCheckOutcome::Holds {
                    certificate: ProofCertificate::Closure(invariant_closure_certificate(
                        &adapter, relation, instances, ctx,
                    )?),
                    stats,
                },
                outcome => outcome,
            };
        }
        Ok((result, binding))
    });
    let close = adapter.close().map_err(product_store_error);
    let (result, binding) = settled?;
    close?;
    #[cfg(feature = "engine-probe")]
    let completed = matches!(
        &result,
        ModelCheckOutcome::HoldsUnchecked { .. }
            | ModelCheckOutcome::Holds { .. }
            | ModelCheckOutcome::FingerprintComplete { .. }
    );
    #[cfg(feature = "engine-probe")]
    if let Some(mut counts) = observed {
        counts.completed = completed;
        probe::ordered_discovery_completed(counts);
    }
    Ok((result, binding))
}

#[implements("FR-338-AC-27", "FR-951-AC-1")]
fn invariant_closure_certificate<B: ExactKeyBackend<Vec<u8>>>(
    adapter: &ProductDiscoveryStore<'_, '_, '_, B>,
    relation: &BorrowedRelation<'_, '_>,
    instances: &[Instance],
    ctx: &EvalContext<'_>,
) -> Result<ClosureCertificate, ModelCheckRefusal> {
    let store = adapter.store();
    let capacity = store
        .backend_len()
        .checked_mul(instances.len())
        .ok_or_else(|| fault("invariant-certificate-capacity"))?;
    let mut states = Vec::new();
    states
        .try_reserve_exact(capacity)
        .map_err(|_| fault("invariant-certificate-allocation"))?;
    let mut carried_keys = Vec::new();
    carried_keys
        .try_reserve_exact(instances.len())
        .map_err(|_| fault("invariant-certificate-allocation"))?;
    for instance in instances {
        let key = match &instance.translation {
            Translation::Safety(translation) => translation.key(SafetyState::Carried)?,
            _ => return Err(fault("invariant-certificate-safety-instance")),
        };
        carried_keys.push(key);
    }
    for index in 0..store.backend_len() {
        let id = store.id_at(index).map_err(product_store_error)?;
        let model_state = read_state_key(adapter, relation, ctx, id).map_err(witness_refusal)?;
        for automaton_state in &carried_keys {
            states.push(ProductStateRef {
                model_state: model_state.clone(),
                automaton_state: automaton_state.clone(),
            });
        }
    }
    states.sort();
    states.dedup();
    Ok(ClosureCertificate { states })
}

fn witness_refusal(error: ModelWitnessError) -> ModelCheckRefusal {
    match error {
        ModelWitnessError::Store(error) => product_store_error(error),
        ModelWitnessError::Reconstruction(error) => error,
        ModelWitnessError::Stopped(error) => ModelCheckRefusal::StateUnobservable(error.into()),
        ModelWitnessError::Allocation(_)
        | ModelWitnessError::CorruptHistory
        | ModelWitnessError::ForeignSelection => fault("discovery-witness"),
    }
}

fn read_state_key<B: ExactKeyBackend<Vec<u8>>>(
    adapter: &ProductDiscoveryStore<'_, '_, '_, B>,
    relation: &BorrowedRelation<'_, '_>,
    ctx: &EvalContext<'_>,
    id: StoreProductStateId,
) -> Result<StateKey, ModelWitnessError> {
    let bytes = adapter.with_retained_row(id, |row| relation.canonical_key_bytes(row, ctx))?;
    let bytes = match bytes {
        Ok(bytes) => bytes,
        Err(error) => match expansion_error(error) {
            Ok(error) => return Err(ModelKeyExpansionError::Expansion(error).into()),
            Err(refusal) => return Err(refusal.into()),
        },
    };
    Ok(StateKey::from_canonical_bytes(bytes))
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_engine_kernel::model_check::runtime_contract::{Insertion, PredecessorStep};
    use ix_trace_rs::trace;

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
}
