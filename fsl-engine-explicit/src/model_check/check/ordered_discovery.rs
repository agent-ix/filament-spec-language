// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ordered C2 discovery over checked borrowed-row evaluators.

use std::cell::Cell;

use filament_semantic_value::model_transition::ModelTransition;
use fsl_engine_kernel::model_check::graph::{drive_fifo, RetainedTransitionSystem};
use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, ExecutedRouteClass, RootOrdinal, StateStore, StoreError, StoreErrorCode,
    StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::{ExactKeyAccessError, ExactStateStore};
use fsl_eval::simulation::model::{
    AdmittedRoot, BorrowedRelation, ClauseOutcome, ModelFinding, ModelKeyError,
    ModelKeyExpansionError, ModelSimState, ModelSystem, NativeExecutionProbe, NativeScalarRelation,
    RowExpansionFailure, RowKeyExpansionError,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, StepRef, SuccessorSink,
};
use fsl_eval::simulation::{
    ExpansionFailure, ExplorationLimits, InitialStateRefusal, InitialStream, NativeIrExportError,
    NativeParentOrdinal, StateKey, SubjectSystem,
};
use fsl_eval::temporal::UndefinedCause;
use fsl_eval_kernel::model_rows::ModelRowError;
use fsl_eval_kernel::row_view::RowRef;
use fsl_foundation::evidence::EvidenceMode;
use fsl_foundation::stop_record::StopRecord;
use fsl_replay_base::model_check::counterexample::{
    CounterexampleKind, ModelStep, TemporalCounterexample, UndefinedEvaluation, UndefinedLocus,
    UndefinedSite,
};
use fsl_replay_base::model_check::item::{CheckItem, Instance};
use fsl_replay_base::result::terminal_data::{IncompleteCause, RetainedClauseSemanticIncomplete};
use ix_trace_rs::implements;

use super::super::row_discovery::{DiscoveryError, ProductDiscoveryStore};
use super::super::{ModelDiscoveryHistory, ModelWitnessError};
use super::ordered_frontier::{OrderedFrontier, PendingState};
use super::ordered_witness::{self, OrderedWitnessError};
use super::{
    fault, initial_admission_stats, model_expansion_outcome, model_initial_refusal,
    product_store_error, record_execution_class, widen, EvalContext, Item, ModelCheckLimit,
    ModelCheckLimits, ModelCheckOutcome, ModelCheckRefusal, ModelCheckRequest, Run,
    RunSettlementBinding, RunStats, Step, UndecidedCause,
};

struct Successors<'a, 's, 'm, Publish> {
    relation: &'a BorrowedRelation<'s, 'm>,
    scalar_probe: Option<&'a dyn NativeExecutionProbe>,
    publish: Publish,
    parent: PendingState,
    parent_row: RowRef<'a>,
    parent_ordinal: NativeParentOrdinal,
    limits: ExplorationLimits,
    stats: &'a mut RunStats,
    selected: &'a mut Option<PendingFinding>,
    horizon: Option<usize>,
    horizon_cut: &'a mut bool,
    preflight_done: bool,
    observed_operation: bool,
}

struct PendingFinding {
    end: PendingState,
    finding: ModelFinding,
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

enum DiscoveryExit<'s> {
    NoRoots,
    Exhausted,
    Horizon(usize),
    Stopped(StopRecord),
    Failed(DiscoveryFailure),
    Finding(SelectedDiscovery<'s>),
}

#[derive(Debug)]
enum DiscoveryFailure {
    Intake(InitialStateRefusal),
    Projection(RowKeyExpansionError),
    Store(StoreError),
    Publication(ExpansionFailure),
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
        ctx: &mut EvalContext<'_>,
        mut publish: impl for<'loan> FnMut(
            AdmittedRoot<'loan>,
            &mut EvalContext<'_>,
        ) -> Result<usize, DiscoveryFailure>,
    ) -> Result<(), DiscoveryFailure> {
        let mut admit = |initial: &ModelSimState, ctx: &mut EvalContext<'_>| {
            // Keep publisher failures separate from failures issuing the C3 loan.
            let distinct =
                relation.with_admitted_root(initial, ctx, |root, ctx| Ok(publish(root, ctx)))??;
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

struct SelectedDiscovery<'s> {
    selection: PendingFinding,
    scalar: Option<NativeScalarRelation<'s>>,
}

impl SelectedDiscovery<'_> {
    /// Form the selected C6 history while the issuing adapter is still alive.
    fn witness(
        self,
        adapter: &ProductDiscoveryStore<'_, '_, '_>,
        relation: &BorrowedRelation<'_, '_>,
        ctx: &EvalContext<'_>,
        undefined: Option<UndefinedFinding>,
    ) -> Result<TemporalCounterexample, ModelWitnessError> {
        let end = self.selection.end;
        let history = ModelDiscoveryHistory::for_selected_state::<Vec<u8>, ExactStateStore<Vec<u8>>>(
            adapter.store(),
            end.id,
            |store, _| self.reconstruct(store, relation, ctx, undefined.as_ref()),
        )?;
        history.selected_end()?.reconstruct()
    }

    fn reconstruct(
        &self,
        store: &ExactStateStore<Vec<u8>>,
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
            let parent = NativeParentOrdinal(parent.index() as u128);
            let transition = match &self.scalar {
                Some(scalar) => scalar
                    .retained_label(parent, occurrence)
                    .map_err(ModelKeyExpansionError::from)?
                    .transition
                    .clone(),
                None => relation.retained_label(occurrence, parent, ctx)?.transition,
            };
            steps.push(ModelStep {
                transition,
                post_state: read_state_key(store, child)?,
                delay: None,
            });
        }
        let RootOrdinal(root) = root;
        let root = usize::try_from(root).map_err(|_| ModelWitnessError::CorruptHistory)?;
        let kind = match undefined {
            Some(found) => CounterexampleKind::UndefinedEvaluation(UndefinedEvaluation {
                site: UndefinedSite {
                    position: widen(steps.len()),
                    state_key: read_state_key(store, end.id)?,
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

struct DiscoveryRun<'s> {
    exit: DiscoveryExit<'s>,
    stats: RunStats,
}

impl DiscoveryRun<'_> {
    /// Bind the established outcome to the original checked claim. A selected
    /// witness and its endpoint come from the same retained discovery store.
    fn bind<'a>(
        self,
        claim: CheckItem<'a>,
        system: &ModelSystem<'_>,
        ctx: &EvalContext<'_>,
        relation: &BorrowedRelation<'_, '_>,
        adapter: &ProductDiscoveryStore<'_, '_, '_>,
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
                DiscoveryFailure::Publication(error) => {
                    model_expansion_outcome(error, ctx, system.max_candidates(), stats)?
                }
            },
            DiscoveryExit::Finding(selected) => match disposition(&selected.selection.finding)? {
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
            },
        };
        Ok((
            outcome,
            RunSettlementBinding {
                subject: None,
                claim,
                selected_witness,
            },
        ))
    }
}

struct RootPublisher<'a, 'relation, 's, 'm> {
    store: &'a mut ProductDiscoveryStore<'relation, 's, 'm>,
    selected: Option<PendingFinding>,
}

impl RootPublisher<'_, '_, '_, '_> {
    fn observe(
        &mut self,
        root: AdmittedRoot<'_>,
        invariant: &str,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), DiscoveryFailure> {
        let max_states = self.store.store().max_states();
        let result = self
            .store
            .discover_root(root, ctx, |root, ctx| {
                if self.selected.is_none() {
                    Ok::<_, DiscoveryFailure>(root.first_finding(invariant, ctx)?)
                } else {
                    Ok(None)
                }
            })
            .map_err(|error| adapter_failure(error, max_states))?;
        if let CheckedStepDiscovery::New(id, Some(finding)) = result {
            self.selected = Some(PendingFinding {
                end: PendingState { id, depth: 0 },
                finding,
            });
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

impl<Publish> SuccessorSink for Successors<'_, '_, '_, Publish>
where
    Publish: for<'step, 'eval> FnMut(
        StepRef<'step>,
        &mut EvalContext<'eval>,
    ) -> Result<
        CheckedStepDiscovery<Option<ModelFinding>>,
        DiscoveryFailure,
    >,
{
    type Error = DiscoveryFailure;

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
            ExpansionEvent::Disabled { .. } => {
                self.observed_operation = true;
                return Ok(());
            }
            ExpansionEvent::Enabled(step) | ExpansionEvent::EnabledSelfLoop(step) => step,
            ExpansionEvent::Finding { finding, .. } => {
                if self.selected.as_ref().is_none_or(|pending| {
                    pending.end != self.parent
                        || (pending.finding.undefined_contract().is_none()
                            && finding.undefined_contract().is_some())
                }) {
                    *self.selected = Some(PendingFinding {
                        end: self.parent,
                        finding: finding.clone(),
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
        self.observed_operation = true;
        // Complete the producer visit while keeping the first pending
        // position in the FIFO. Earlier parents can still report findings.
        if self.selected.is_some() {
            if !step.is_successor_of(
                self.relation.discovery_key(),
                self.parent_row,
                self.parent_ordinal,
            ) {
                return Err(discovery_fault("borrowed-discovery-foreign-successor").into());
            }
            return Ok(());
        }
        if self.horizon.is_some_and(|limit| self.parent.depth >= limit) {
            *self.horizon_cut = true;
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
        self.stats.product_edges += 1;
        if let Some(probe) = self.scalar_probe {
            probe.scalar_probes(1);
        }
        let CheckedStepDiscovery::New(id, finding) = (self.publish)(step, eval)? else {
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
                finding,
            });
        }
        Ok(())
    }
}

fn prepare_step_finding(
    relation: &BorrowedRelation<'_, '_>,
    scalar: Option<&NativeScalarRelation<'_>>,
    invariant: &str,
    parent: NativeParentOrdinal,
    step: StepRef<'_>,
    eval: &mut EvalContext<'_>,
) -> Result<Option<ModelFinding>, DiscoveryFailure> {
    let holds = match scalar {
        Some(scalar) => scalar.step_holds(parent, step)?,
        None => relation.step_holds(parent, step, eval)?,
    };
    if holds {
        return Ok(None);
    }
    let mut finding = None;
    relation.visit_step_findings(parent, step, eval, |candidate| {
        if finding.is_none() && is_selected_invariant(&candidate, invariant) {
            finding = Some(candidate);
        }
        Ok(())
    })?;
    finding
        .map(Some)
        .ok_or_else(|| discovery_fault("borrowed-discovery-missing-finding").into())
}

fn search<'relation, 's, 'm>(
    system: &'s ModelSystem<'m>,
    relation: &'relation BorrowedRelation<'s, 'm>,
    store: &mut ProductDiscoveryStore<'relation, 's, 'm>,
    mut roots: SearchRoots<'_>,
    invariant: &str,
    limits: ExplorationLimits,
    max_depth: Option<usize>,
    execution_class: &mut Option<ExecutedRouteClass>,
    ctx: &mut EvalContext<'_>,
) -> Result<DiscoveryRun<'s>, ModelCheckRefusal> {
    let mut publisher = RootPublisher {
        store: &mut *store,
        selected: None,
    };
    let native_probe = system.input().native_probe();
    let mut root_lookups = 0_u64;
    let admission = roots.publish(relation, ctx, |root, ctx| {
        publisher.observe(root, invariant, ctx)?;
        if native_probe.is_some() {
            root_lookups += 1;
        }
        Ok(publisher.store.store().backend_len())
    });
    let mut selected = publisher.selected;
    let mut stats = RunStats {
        product_states: widen(store.store().backend_len()),
        ..initial_admission_stats(system)
    };
    if let Err(error) = admission {
        return Ok(DiscoveryRun {
            exit: DiscoveryExit::Failed(error),
            stats,
        });
    }
    if stats.product_states == 0 {
        return Ok(DiscoveryRun {
            exit: DiscoveryExit::NoRoots,
            stats,
        });
    }
    let scalar = if selected.is_none() {
        match relation.prepare_scalar_expansion(&roots.first, invariant, ctx) {
            Ok(scalar) => scalar,
            Err(error) => {
                return Ok(DiscoveryRun {
                    exit: DiscoveryExit::Failed(DiscoveryFailure::Projection(error.into())),
                    stats,
                });
            }
        }
    } else {
        None
    };
    drop(roots);
    let scalar_probe = native_probe.filter(|_| scalar.is_some());
    if let Some(probe) = scalar_probe {
        probe.scalar_probes(root_lookups);
    }
    let mut frontier = OrderedFrontier::after_roots(store.store().backend_len());
    let mut scratch = ExpansionScratch::new(&mut []);
    let mut exit = DiscoveryExit::Exhausted;
    let mut horizon_cut = false;
    #[cfg(feature = "engine-probe")]
    let mut positions = super::super::probe::ordered_discovery_requested().then_some(0_u64);
    drive_fifo(|| -> Result<bool, ModelCheckRefusal> {
        let Some(parent) = frontier
            .next_parent(store.store().backend_len(), |index| {
                store.store().id_at(index)
            })
            .map_err(product_store_error)?
        else {
            return Ok(false);
        };
        if selected
            .as_ref()
            .is_some_and(|pending| pending.end == parent)
        {
            return Ok(false);
        }
        let index = parent.id.index();
        #[cfg(feature = "test-support")]
        fsl_eval::simulation::model::record_product_boundary(
            fsl_eval::simulation::model::ProductRouteBoundary::BeforeExpansion(index),
        );
        let ordinal = NativeParentOrdinal(index as u128);
        let expansion = store
            .with_parent(parent.id, |row, context, publisher| {
                let publish = |step: StepRef<'_>, eval: &mut EvalContext<'_>| {
                    publisher
                        .discover_checked_step(step, eval, |step, eval| {
                            prepare_step_finding(
                                relation,
                                scalar.as_ref(),
                                invariant,
                                ordinal,
                                step,
                                eval,
                            )
                        })
                        .map_err(|error| adapter_failure(error, limits.max_states))
                };
                let mut successors = Successors {
                    relation,
                    scalar_probe,
                    publish,
                    parent,
                    parent_row: row,
                    parent_ordinal: ordinal,
                    limits,
                    stats: &mut stats,
                    selected: &mut selected,
                    horizon: max_depth,
                    horizon_cut: &mut horizon_cut,
                    preflight_done: false,
                    observed_operation: false,
                };
                let expansion = match &scalar {
                    Some(scalar) => {
                        scalar.expand(row, &context, ctx, &mut scratch, &mut successors)
                    }
                    None => relation.expand(row, &context, ctx, &mut scratch, &mut successors),
                };
                if successors.observed_operation {
                    let class = if scalar.is_some() {
                        ExecutedRouteClass::Compiled
                    } else {
                        ExecutedRouteClass::General
                    };
                    record_execution_class(execution_class, class);
                }
                expansion
            })
            .map_err(|error| adapter_failure(error, limits.max_states));
        match expansion {
            Ok(_summary) => {
                #[cfg(feature = "engine-probe")]
                if let Some(count) = positions.as_mut() {
                    *count = count.saturating_add(_summary.candidates);
                }
                if selected
                    .as_ref()
                    .is_some_and(|pending| pending.end == parent)
                {
                    return Ok(false);
                }
            }
            Err(DiscoveryFailure::Projection(error)) => match expansion_error(error)? {
                ExpansionFailure::Stopped(stop) => {
                    if selected.is_none() || fsl_foundation::stop_record::is_interruption(&stop) {
                        exit = DiscoveryExit::Stopped(stop);
                    }
                    return Ok(false);
                }
                error => return Err(ModelCheckRefusal::StateUnobservable(error)),
            },
            Err(DiscoveryFailure::Publication(ExpansionFailure::Stopped(stop))) => {
                if selected.is_none() || fsl_foundation::stop_record::is_interruption(&stop) {
                    exit = DiscoveryExit::Stopped(stop);
                }
                return Ok(false);
            }
            Err(error) => {
                exit = DiscoveryExit::Failed(error);
                return Ok(false);
            }
        }
        Ok(true)
    })?;
    if matches!(exit, DiscoveryExit::Exhausted) {
        exit = match (ctx.bounds().poll(), selected) {
            (Ok(()), Some(selection)) => {
                DiscoveryExit::Finding(SelectedDiscovery { selection, scalar })
            }
            (Ok(()), None) if horizon_cut => DiscoveryExit::Horizon(max_depth.unwrap_or(0)),
            (Ok(()), None) => DiscoveryExit::Exhausted,
            (Err(error), _) => match ExpansionFailure::from_stop(error) {
                ExpansionFailure::Stopped(stop) => DiscoveryExit::Stopped(stop),
                error => return Err(ModelCheckRefusal::StateUnobservable(error)),
            },
        };
    }
    #[cfg(feature = "engine-probe")]
    if let Some(positions) = positions.filter(|_| matches!(exit, DiscoveryExit::Exhausted)) {
        super::super::probe::ordered_discovery_completed(
            super::super::probe::OrderedDiscoveryCounts {
                states: stats.product_states,
                positions,
                transitions: stats.product_edges,
            },
        );
    }
    Ok(DiscoveryRun { exit, stats })
}

/// Select the checked safety producer before allocating its discovery owner.
pub(super) fn decide_safety<'r, 'a, 'capture>(
    request: &ModelCheckRequest<'a>,
    system: &'r ModelSystem<'a>,
    item: &Item<'_>,
    instances: &[Instance],
    limits: ModelCheckLimits,
    evidence: EvidenceMode,
    native: bool,
    execution_class: &mut Option<ExecutedRouteClass>,
    ctx: &mut EvalContext<'_>,
    materialized: impl FnOnce() -> Run<'r, 'capture, ModelSystem<'a>>,
) -> Result<(ModelCheckOutcome, Option<RunSettlementBinding<'a>>), ModelCheckRefusal> {
    if request.workers == 1
        && request.spill_memory_ceiling_bytes.is_none()
        && request.fingerprint.is_none()
        && (!evidence.is_checked() || (native && !system.input().independent_evidence_requested()))
    {
        if let (Item::Invariant { name }, Some(claim)) =
            (item, ModelCheckRequest::check_item(&request.item, None))
        {
            if let Some((outcome, binding)) = decide_borrowed_invariant(
                system,
                claim,
                name,
                limits,
                request.max_depth,
                execution_class,
                ctx,
            )? {
                let outcome = match outcome {
                    ModelCheckOutcome::HoldsUnchecked { stats } if evidence.is_checked() => {
                        ModelCheckOutcome::HoldsReduced {
                            reductions: Vec::new(),
                            stats,
                        }
                    }
                    outcome => outcome,
                };
                return Ok((outcome, Some(binding)));
            }
        }
    }
    record_execution_class(execution_class, ExecutedRouteClass::General);
    let mut run = materialized();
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
    run.seed_frontier(ctx)?;
    drive_fifo(|| run.advance_frontier(ctx))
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

fn decide_borrowed_invariant<'a>(
    system: &ModelSystem<'_>,
    claim: CheckItem<'a>,
    invariant: &str,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    execution_class: &mut Option<ExecutedRouteClass>,
    ctx: &mut EvalContext<'_>,
) -> Result<Option<(ModelCheckOutcome, RunSettlementBinding<'a>)>, ModelCheckRefusal> {
    let discovered = Cell::new(0);
    let roots = match SearchRoots::open(system, limits, &discovered, ctx) {
        Ok(Some(roots)) => roots,
        Ok(None) => {
            return Ok(Some((
                ModelCheckOutcome::Undecided {
                    cause: UndecidedCause::NoInitialState,
                    stats: initial_admission_stats(system),
                },
                RunSettlementBinding {
                    subject: None,
                    claim,
                    selected_witness: false,
                },
            )))
        }
        Err(error) => {
            return Ok(Some((
                model_initial_refusal(
                    error,
                    ctx,
                    system.max_candidates(),
                    initial_admission_stats(system),
                )?,
                RunSettlementBinding {
                    subject: None,
                    claim,
                    selected_witness: false,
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
                model_expansion_outcome(
                    error,
                    ctx,
                    system.max_candidates(),
                    initial_admission_stats(system),
                )?,
                RunSettlementBinding {
                    subject: None,
                    claim,
                    selected_witness: false,
                },
            )));
        }
        Err(NativeIrExportError::Admission(error)) => {
            return Err(ModelCheckRefusal::Admission(Box::new(error)))
        }
    };
    let mut adapter = ProductDiscoveryStore::new(&relation, limits.limits.max_states);
    search(
        system,
        &relation,
        &mut adapter,
        roots,
        invariant,
        limits.limits,
        max_depth,
        execution_class,
        ctx,
    )?
    .bind(claim, system, ctx, &relation, &adapter)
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

fn read_state_key(
    store: &ExactStateStore<Vec<u8>>,
    id: StoreProductStateId,
) -> Result<StateKey, StoreError> {
    let mut output = Vec::new();
    store.visit_key(id, |chunk| {
        output
            .try_reserve(chunk.len())
            .map_err(|_| ExactKeyAccessError::Allocation {
                requested_bytes: chunk.len(),
            })?;
        output.extend_from_slice(chunk);
        Ok(())
    })?;
    Ok(StateKey::from_canonical_bytes(output))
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
