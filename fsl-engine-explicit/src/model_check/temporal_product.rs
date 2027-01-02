// SPDX-License-Identifier: AGPL-3.0-or-later
//! Progress a TL product lane from authenticated C4 observations.

use filament_exact::{Cancel, Value};
use super::row_discovery::{
    CompositeRowKey, DiscoveryError, ParentPublisher, ProductDiscoveryStore, ProductRootPublisher,
};
use fsl_engine_kernel::model_check::graph::{
    ProductEdgeReservation, ProductGraph, ProductPositionReservation,
};
use fsl_engine_kernel::model_check::product::{ProductState, RowProductIdentity};
use fsl_engine_kernel::model_check::runtime_contract::{
    CheckedStepDiscovery, ProductEdgeSink, ProductPositionSink, RootOrdinal, StoreError,
    StoreProductStateId,
};
use fsl_engine_kernel::model_check::store::PreparedProductCommit;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::{C4MaterializedPosition, ModelInstance, ModelLetters};
use fsl_eval::simulation::model::{
    BorrowedPredicateReader, BorrowedRelation, ModelRowId, PreparedClauseLetters,
};
use fsl_eval::simulation::runtime_contract::{ActionOccurrence, ObservationContext, RowRef};
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::hash::Hash;
use std::rc::Rc;
use tl_mltl::discrete::{
    ExecutionRegistryIdentity, PreparationLimits, TemporalBindingContext,
    TemporalBindingIdentity, TemporalCancellation, TemporalClosure, TemporalError, TemporalLimits,
    TemporalLiveState, TemporalLiveTransition, TemporalLiveness, TemporalMark, TemporalProgram,
    TemporalReadError, TemporalState, TemporalTransition, TemporalVisit,
};
use tl_syntax::formula::discrete::PreparedFormulaIdentity;

mod row_adapter;
mod proof;
pub use row_adapter::{
    reserve_temporal_storage, TemporalLoopAuthority, TemporalPositionAtoms, TemporalPositionProgress,
    TemporalPositionRead, TemporalPositionReading, TemporalRowAdapter, TemporalRowError,
};

/// One binding of the checked property to a model instance.
pub struct TemporalProductBinding<'a> {
    /// Original C4 instance.
    pub instance: &'a ModelInstance,
    /// Checked captures in declaration order.
    pub captures: &'a [Value],
    /// Owner identity of this activation lane.
    pub identity: TemporalBindingIdentity,
    /// Original stream extent, distance interpretation and activation mode.
    pub context: TemporalBindingContext,
    /// Caller-owned limits for every progression.
    pub limits: TemporalLimits,
    /// Whether the search follows the negated checked formula.
    pub negated: bool,
}

/// Semantic position assigned by the product's clock and terminal policy.
pub struct TemporalProductVisit<'a> {
    /// Ordered position of this progressed observation.
    pub position: u64,
    /// Whether this edge contributes counted distance.
    pub counted_edge: bool,
    /// Whether this observation starts the binding's activation.
    pub active: bool,
    /// Closure established for this position by the caller's product policy.
    pub closure: TemporalClosure<'a>,
}

/// A checked clause bound to its compiled TL program and one C5 lane.
pub struct TemporalProduct<'a, 's, 'm> {
    adapter: TemporalRowAdapter<'a, 's, 'm>,
    binding: TemporalProductBinding<'a>,
    root: u64,
}

/// A prepared temporal product with finite, fully comparable liveness states.
pub(crate) struct LiveTemporalProduct<'a, 's, 'm> {
    product: TemporalProduct<'a, 's, 'm>,
    plan: TemporalLiveness,
}

/// Failure before TL successors can be offered to the ordered coordinator.
#[derive(Debug, thiserror::Error)]
pub enum TemporalProductError {
    /// C4 could not read or authenticate the producer's observation.
    #[error(transparent)]
    Read(#[from] TemporalRowError),
    /// C5 graph reservation or commit failed.
    #[error(transparent)]
    Store(#[from] StoreError),
    /// TL refused the observation under the lane's original limits.
    #[error("cannot advance the temporal product: {0:?}")]
    Temporal(TemporalError),
}

fn progress_failure(error: TemporalRowError) -> TemporalProductError {
    match error {
        TemporalRowError::Progress(source) => TemporalProductError::Temporal(source),
        source => TemporalProductError::Read(source),
    }
}

/// Typed C5 occurrence retained beside TL marks and loop metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TemporalProductOccurrence {
    /// One branch from a producer admitted root.
    Root,
    /// One checked model step occurrence.
    Model(ActionOccurrence),
    /// Synthetic finite terminal continuation.
    TerminalStutter,
    /// Synthetic closure requested by the product policy.
    StutterClosure,
}

/// The TL marks and loop endpoint of an initial or successor transition.
#[derive(Clone)]
pub struct TemporalProductEdge {
    /// Ordered acceptance and resolution marks from the original TL transition.
    pub marks: Vec<TemporalMark>,
    /// Earlier semantic state when the observation closes a checked loop.
    pub loop_target: Option<TemporalState>,
    /// Root, checked model, or synthetic product occurrence identity.
    pub occurrence: Option<TemporalProductOccurrence>,
}

/// Owned TL branches ready to offer after the checked C4 reader is released.
pub struct TemporalProductBranches(Vec<TemporalTransition>);

type TemporalPosition<P> = ProductState<[ModelRowId; 1], P>;
pub(crate) type TemporalProductGraph<P> = ProductGraph<TemporalPosition<P>, TemporalProductEdge, (), ()>;
pub(crate) type SharedTemporalProductGraph<P> = Rc<RefCell<TemporalProductGraph<P>>>;

/// C5 capability pairing one C2 parent ID with the publisher issued for that
/// exact parent by `ProductDiscoveryStore::with_parent`.
pub(crate) struct TemporalParentPublisher<'scope, 'parent, 'r, 's, 'm, B, R> {
    parent_id: StoreProductStateId,
    publisher: &'scope mut ParentPublisher<'parent, 'r, 's, 'm, B, CompositeRowKey<R>>,
}

/// Bind the graph parent ID and C2 publisher at the scoped parent-loan seam.
pub(crate) fn with_temporal_parent<'r, 's, 'm, B, R, T, E>(
    discovery: &mut ProductDiscoveryStore<'r, 's, 'm, B, CompositeRowKey<R>>,
    parent_id: StoreProductStateId,
    visit: impl for<'scope, 'parent> FnOnce(
        RowRef<'parent>,
        ObservationContext<'parent>,
        &mut TemporalParentPublisher<'scope, 'parent, 'r, 's, 'm, B, R>,
    ) -> Result<T, E>,
) -> Result<T, DiscoveryError<E>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<CompositeRowKey<R>>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<CompositeRowKey<R>>,
    R: fsl_engine_kernel::model_check::store::ExactKeyView
        + fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
{
    discovery.with_parent(parent_id, |row, context, publisher| {
        let mut scoped = TemporalParentPublisher {
            parent_id,
            publisher,
        };
        visit(row, context, &mut scoped)
    })
}

/// A C5 sidecar staged without borrowing the graph across C2's equality
/// callback. Capacity is reserved before this guard is returned; C2 invokes
/// `commit` only after its own typed publication succeeds.
struct TemporalPreparedCommit<P> {
    graph: SharedTemporalProductGraph<P>,
    position: Option<(ProductPositionReservation, TemporalPosition<P>)>,
    edge: Option<(ProductEdgeReservation, TemporalProductEdge)>,
    root: Option<(RootOrdinal, TemporalProductEdge)>,
}

impl<P> PreparedProductCommit for TemporalPreparedCommit<P> {
    type Output = StoreProductStateId;

    fn commit(mut self, id: StoreProductStateId) -> Self::Output {
        let mut graph = self.graph.borrow_mut();
        if let Some((reservation, state)) = self.position.take() {
            graph.commit_reserved_position(reservation, id, state, ());
        }
        if let Some((reservation, edge)) = self.edge.take() {
            graph.commit_reserved_edge(reservation, id, edge);
        }
        if let Some((source, edge)) = self.root.take() {
            graph.commit_reserved_root_occurrence(source, id, edge);
        }
        id
    }
}

impl<P> Drop for TemporalPreparedCommit<P> {
    fn drop(&mut self) {
        if let Some((reservation, _)) = self.edge.take() {
            self.graph.borrow_mut().cancel_reserved_edge(reservation);
        }
    }
}

fn temporal_fingerprint<P: Eq + Hash>(state: &P) -> u64 {
    RowProductIdentity {
        model: &[],
        property: state,
    }
    .membership_fingerprint()
}

fn temporal_equals_retained<P: Eq>(
    graph: &SharedTemporalProductGraph<P>,
    id: StoreProductStateId,
    state: &P,
) -> Result<bool, TemporalProductError> {
    let graph = graph.borrow();
    let Some(retained) = graph.payload(id) else {
        return Ok(false);
    };
    Ok(retained.property == *state)
}

/// Publish one root transition through the C2 root batch. Equal products
/// retain every root occurrence; a miss stages its graph position and root
/// occurrence before C2 makes the position visible.
pub(crate) fn publish_temporal_root_branch<'a, 'root, 'r, 's, 'm, B, K, P>(
    batch: &mut ProductRootPublisher<'a, 'root, 'r, 's, 'm, B, K>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph<P>,
    state: P,
    mut edge: TemporalProductEdge,
) -> Result<CheckedStepDiscovery<StoreProductStateId>, DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<K>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<K>,
    K: fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
    P: Clone + Eq + Hash,
{
    let fingerprint = temporal_fingerprint(&state);
    let equality_state = state.clone();
    let miss_state = state;
    edge.occurrence = Some(TemporalProductOccurrence::Root);
    let equality_graph = Rc::clone(graph);
    let existing_graph = Rc::clone(graph);
    let miss_graph = Rc::clone(graph);
    batch.discover_branch(
        fingerprint,
        edge,
        move |id| temporal_equals_retained(&equality_graph, id, &equality_state),
        ctx,
        move |_id, _row, source, existing_edge| {
            existing_graph.borrow_mut().reserve_root_occurrence()?;
            Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                graph: existing_graph,
                position: None,
                edge: None,
                root: Some((source, existing_edge)),
            })
        },
        move |_id, row, source, _root, miss_edge, _ctx| {
            let mut graph = miss_graph.borrow_mut();
            let reservation = graph.reserve_position(None)?;
            graph.reserve_root_occurrence()?;
            drop(graph);
            Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                graph: miss_graph,
                position: Some((
                    reservation,
                    ProductState {
                        model: [row],
                        property: miss_state,
                    },
                )),
                edge: None,
                root: Some((source, miss_edge)),
            })
        },
    )
}

/// Publish the owned TL branches for one original producer-issued step under
/// one reusable C2 publisher. Hits reserve and append the edge occurrence;
/// misses reserve graph capacity and atomically commit the new position plus
/// its ordered edge when C2 issues the product ID.
pub(crate) fn publish_temporal_step_branches<'p, 'r, 's, 'm, B, R, P>(
    parent: &mut TemporalParentPublisher<'_, 'p, 'r, 's, 'm, B, R>,
    step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph<P>,
    branches: impl IntoIterator<Item = (P, TemporalProductEdge)>,
) -> Result<(), DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<CompositeRowKey<R>>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<CompositeRowKey<R>>,
    R: fsl_engine_kernel::model_check::store::ExactKeyView
        + fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
    P: Clone + Eq + Hash,
{
    let parent_id = parent.parent_id;
    parent
        .publisher
        .with_product_step(step, ctx, |mut publisher, ctx| {
            for (state, mut edge) in branches {
                edge.occurrence = Some(TemporalProductOccurrence::Model(step.occurrence()));
                let fingerprint = temporal_fingerprint(&state);
                let equality_state = state.clone();
                let miss_state = state;
                let existing_edge = edge.clone();
                let miss_edge = edge;
                let equality_graph = Rc::clone(graph);
                let existing_graph = Rc::clone(graph);
                let miss_graph = Rc::clone(graph);
                publisher.discover(
                    fingerprint,
                    move |id| temporal_equals_retained(&equality_graph, id, &equality_state),
                    ctx,
                    move |_id, _row| {
                        let edge_reservation =
                            existing_graph.borrow_mut().reserve_outgoing(parent_id)?;
                        Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                            graph: existing_graph,
                            position: None,
                            edge: Some((edge_reservation, existing_edge)),
                            root: None,
                        })
                    },
                    move |_id, row, _step, _ctx| {
                        let mut graph = miss_graph.borrow_mut();
                        let reservation = graph.reserve_position(Some(parent_id))?;
                        let edge_reservation = graph.reserve_outgoing(parent_id)?;
                        drop(graph);
                        Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                            graph: miss_graph,
                            position: Some((
                                reservation,
                                ProductState {
                                    model: [row],
                                    property: miss_state,
                                },
                            )),
                            edge: Some((edge_reservation, miss_edge)),
                            root: None,
                        })
                    },
                )?;
            }
            Ok(())
        })
}

/// Publish one C5 terminal or requested stutter alias over its retained C1
/// parent row. The synthetic occurrence remains in the C5 edge payload even
/// when its full composite target is already present.
pub(crate) fn publish_temporal_alias_branch<'p, 'r, 's, 'm, B, R, P>(
    parent: &mut TemporalParentPublisher<'_, 'p, 'r, 's, 'm, B, R>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph<P>,
    state: P,
    mut edge: TemporalProductEdge,
    occurrence: TemporalProductOccurrence,
) -> Result<CheckedStepDiscovery<StoreProductStateId>, DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<CompositeRowKey<R>>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<CompositeRowKey<R>>,
    R: fsl_engine_kernel::model_check::store::ExactKeyView
        + fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
    P: Clone + Eq + Hash,
{
    let parent_id = parent.parent_id;
    debug_assert!(matches!(
        occurrence,
        TemporalProductOccurrence::TerminalStutter | TemporalProductOccurrence::StutterClosure
    ));
    edge.occurrence = Some(occurrence);
    let fingerprint = temporal_fingerprint(&state);
    let equality_state = state.clone();
    let miss_state = state;
    let existing_edge = edge.clone();
    let miss_edge = edge;
    let equality_graph = Rc::clone(graph);
    let existing_graph = Rc::clone(graph);
    let miss_graph = Rc::clone(graph);
    parent.publisher.discover_prepared_alias(
        move |_| fingerprint,
        move |id, _row| temporal_equals_retained(&equality_graph, id, &equality_state),
        ctx,
        move |_id, _row| {
            let edge_reservation = existing_graph.borrow_mut().reserve_outgoing(parent_id)?;
            Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                graph: existing_graph,
                position: None,
                edge: Some((edge_reservation, existing_edge)),
                root: None,
            })
        },
        move |_id, row, _ctx| {
            let mut graph = miss_graph.borrow_mut();
            let reservation = graph.reserve_position(Some(parent_id))?;
            let edge_reservation = graph.reserve_outgoing(parent_id)?;
            drop(graph);
            Ok::<_, TemporalProductError>(TemporalPreparedCommit {
                graph: miss_graph,
                position: Some((
                    reservation,
                    ProductState {
                        model: [row],
                        property: miss_state,
                    },
                )),
                edge: Some((edge_reservation, miss_edge)),
                root: None,
            })
        },
    )
}

impl TemporalProductBranches {
    /// Offer the initial positions and their payloads in TL order.
    #[implements("FR-1097-AC-11")]
    pub fn emit_initial<S, E>(self, sink: &mut S) -> Result<(), E>
    where
        S: ProductPositionSink<TemporalState, TemporalProductEdge, E>,
    {
        self.emit(|state, payload| sink.emit(state, payload))
    }

    /// Offer successor positions and their payloads in TL order.
    #[implements("FR-1097-AC-11")]
    pub fn emit_successors<S, E>(self, sink: &mut S) -> Result<(), E>
    where
        S: ProductEdgeSink<TemporalState, TemporalProductEdge, E>,
    {
        self.emit(|state, payload| sink.emit(state, payload))
    }

    fn emit<E>(
        self,
        mut emit: impl FnMut(TemporalState, TemporalProductEdge) -> Result<(), E>,
    ) -> Result<(), E> {
        for TemporalTransition {
            state,
            marks,
            loop_target,
        } in self.0
        {
            emit(
                state,
                TemporalProductEdge {
                    marks,
                    loop_target,
                    occurrence: None,
                },
            )?;
        }
        Ok(())
    }
}

struct CallerCancel<'a>(&'a Cancel);

impl TemporalCancellation for CallerCancel<'_> {
    fn cancelled_at(&self, _visit: u64) -> bool {
        self.0.poll()
    }
}

impl<'a, 's, 'm> TemporalProduct<'a, 's, 'm> {
    /// Compile the checked occurrence and select its positive or negated root.
    pub fn prepare(
        prepared: &'a PreparedClauseLetters<'s, 'm>,
        registry: ExecutionRegistryIdentity,
        formula: PreparedFormulaIdentity,
        limits: PreparationLimits,
        binding: TemporalProductBinding<'a>,
        eval: &mut EvalContext<'_>,
    ) -> Result<Self, TemporalRowError> {
        let adapter = TemporalRowAdapter::prepare(
            prepared,
            binding.context.stream.extent,
            registry,
            formula,
            limits,
            eval,
        )?;
        let root = if binding.negated {
            adapter.program().negative_root()
        } else {
            adapter.program().positive_root()
        };
        Ok(Self {
            adapter,
            binding,
            root,
        })
    }

    pub(crate) fn for_liveness(self) -> Result<LiveTemporalProduct<'a, 's, 'm>, TemporalProductError> {
        let plan = self.adapter.program().prepare_liveness(
            !self.binding.negated,
            self.binding.identity,
            self.binding.context,
        ).map_err(TemporalProductError::Temporal)?;
        Ok(LiveTemporalProduct { product: self, plan })
    }

    /// Process a progressed visit using a reader scoped to the producer's
    /// current root, parent or successor callback. TL demands atoms from that
    /// loan and returns ordered transitions with their full typed states.
    #[implements("FR-1097-AC-10", "FR-1097-AC-11")]
    fn visit(
        &self,
        previous: Option<&TemporalState>,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        reader: &mut BorrowedPredicateReader<'_, '_, 's, 'm>,
        cancel: &Cancel,
    ) -> Result<Vec<TemporalTransition>, TemporalProductError> {
        let observation = TemporalVisit {
            position: visit.position,
            progressed: true,
            counted_edge: visit.counted_edge,
            active: visit.active,
            closure: visit.closure,
        };
        let cancel = CallerCancel(cancel);
        self.adapter
            .progress_position(
                reader,
                self.binding.instance,
                context,
                TemporalPositionRead::Progress {
                    captures: self.binding.captures,
                },
                visit.position,
                None,
                |program, atoms| match previous {
                    Some(state) => program.advance_pull_for_binding_cancellable(
                        self.binding.identity,
                        state,
                        observation,
                        atoms,
                        self.binding.limits,
                        &cancel,
                    ),
                    None => program.initial_pull_for_binding_cancellable(
                        self.root,
                        self.binding.identity,
                        self.binding.context,
                        observation,
                        atoms,
                        self.binding.limits,
                        &cancel,
                    ),
                },
            )
            .map(|progress| progress.transitions)
            .map_err(progress_failure)
    }

    /// Prepare ordered TL initial branches and release the current C4 reader.
    #[implements("FR-1097-AC-11")]
    pub fn initial(
        &self,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        mut reader: BorrowedPredicateReader<'_, '_, 's, 'm>,
        cancel: &Cancel,
    ) -> Result<TemporalProductBranches, TemporalProductError> {
        self.visit(None, visit, context, &mut reader, cancel)
            .map(TemporalProductBranches)
    }

    /// Prepare ordered TL successors and release the current C4 reader.
    /// The caller owns the observation's clock, activation and closure.
    #[implements("FR-1097-AC-11")]
    pub fn advance(
        &self,
        state: &TemporalState,
        visit: TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        mut reader: BorrowedPredicateReader<'_, '_, 's, 'm>,
        cancel: &Cancel,
    ) -> Result<TemporalProductBranches, TemporalProductError> {
        self.visit(Some(state), &visit, context, &mut reader, cancel)
            .map(TemporalProductBranches)
    }
}

impl<'s, 'm> LiveTemporalProduct<'_, 's, 'm> {
    pub(crate) fn acceptance_catalog(&self) -> &[tl_mltl::discrete::LiveAcceptance] {
        self.plan.acceptance_catalog()
    }

    /// Progress the checked step while its producer still owns both rows.
    /// The returned position reading is owned and can be published to C2.
    #[implements("FR-1097-AC-9", "FR-1097-AC-11")]
    pub(crate) fn visit_successor(
        &self,
        relation: &BorrowedRelation<'s, 'm>,
        parent: &ObservationContext<'_>,
        step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
        previous: &TemporalLiveState,
        visit: &TemporalProductVisit<'_>,
        read: TemporalPositionRead<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<TemporalPositionProgress<TemporalLiveTransition>, TemporalProductError> {
        let context = relation.product_child_observation(parent, step)
            .map_err(|error| TemporalRowError::Observation(error.into()))?;
        let cancel = eval.bounds().cancel().clone();
        self.visit(Some(previous), visit, &context, relation.predicate_reader(eval), read, &cancel)
    }

    /// Progress before publication and return the complete reached TL state
    /// and incoming marks. The caller provides the original position loan.
    #[implements("FR-1097-AC-10", "FR-1097-AC-11")]
    pub(crate) fn visit(
        &self,
        previous: Option<&TemporalLiveState>,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        mut reader: BorrowedPredicateReader<'_, '_, 's, 'm>,
        read: TemporalPositionRead<'_>,
        cancel: &Cancel,
    ) -> Result<TemporalPositionProgress<TemporalLiveTransition>, TemporalProductError> {
        self.product.adapter.progress_position(
            &mut reader,
            self.product.binding.instance,
            context,
            read,
            visit.position,
            None,
            |program, atoms| self.advance(program, atoms, previous, visit, cancel),
        ).map_err(progress_failure)
    }

    /// Progress a liveness visit over the original materialized observation.
    #[implements("FR-1097-AC-10", "FR-1097-AC-11")]
    pub(crate) fn visit_materialized(
        &self,
        letters: &dyn ModelLetters,
        observation: C4MaterializedPosition<'_>,
        previous: Option<&TemporalLiveState>,
        visit: &TemporalProductVisit<'_>,
        read: TemporalPositionRead<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<TemporalPositionProgress<TemporalLiveTransition>, TemporalProductError> {
        let cancel = eval.bounds().cancel().clone();
        self.product.adapter.progress_materialized(
            letters, self.product.binding.instance, observation, read, visit.position, eval,
            |program, atoms| self.advance(program, atoms, previous, visit, &cancel),
        ).map_err(progress_failure)
    }

    fn advance(
        &self,
        program: &TemporalProgram,
        atoms: &mut TemporalPositionAtoms<'_, '_, '_>,
        previous: Option<&TemporalLiveState>,
        visit: &TemporalProductVisit<'_>,
        cancel: &Cancel,
    ) -> Result<Vec<TemporalLiveTransition>, TemporalReadError<TemporalRowError>> {
        let observation = TemporalVisit {
            position: visit.position,
            progressed: true,
            counted_edge: visit.counted_edge,
            active: visit.active && atoms.activation_eligible().unwrap_or(true),
            closure: visit.closure,
        };
        let cancel = CallerCancel(cancel);
        match previous {
            Some(state) => program.advance_live(
                &self.plan, state, observation, atoms, self.product.binding.limits, &cancel,
            ),
            None => program.initial_live(
                &self.plan, observation, atoms, self.product.binding.limits, &cancel,
            ),
        }
    }
}
