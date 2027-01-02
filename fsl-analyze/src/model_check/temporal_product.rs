// SPDX-License-Identifier: AGPL-3.0-or-later
//! Progress a TL product lane from authenticated C4 observations.

use filament_exact::{Cancel, Value};
use fsl_engine_explicit::model_check::row_discovery::{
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
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{BorrowedPredicateReader, ModelRowId, PreparedClauseLetters};
use fsl_eval::simulation::runtime_contract::{ActionOccurrence, ObservationContext, RowRef};
use ix_trace_rs::implements;
use std::cell::RefCell;
use std::rc::Rc;
use tl_mltl::discrete::{
    AtomCell, ExecutionRegistryIdentity, PreparationLimits, TemporalBindingContext,
    TemporalBindingIdentity, TemporalCancellation, TemporalClosure, TemporalError, TemporalLimits,
    TemporalMark, TemporalObservation, TemporalState, TemporalTransition,
};
use tl_syntax::formula::discrete::PreparedFormulaIdentity;

use crate::tl_adapter::{TemporalRowAdapter, TemporalRowError};

/// One binding of the checked property to a model instance.
pub(crate) struct TemporalProductBinding<'a> {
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
pub(crate) struct TemporalProductVisit<'a> {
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
pub(crate) struct TemporalProduct<'a, 's, 'm> {
    adapter: TemporalRowAdapter<'a, 's, 'm>,
    binding: TemporalProductBinding<'a>,
    root: u64,
}

/// Failure before TL successors can be offered to the ordered coordinator.
#[derive(Debug, thiserror::Error)]
pub(crate) enum TemporalProductError {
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

/// Typed C5 occurrence retained beside TL marks and loop metadata.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum TemporalProductOccurrence {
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
pub(crate) struct TemporalProductEdge {
    /// Ordered acceptance and resolution marks from the original TL transition.
    pub marks: Vec<TemporalMark>,
    /// Earlier semantic state when the observation closes a checked loop.
    pub loop_target: Option<TemporalState>,
    /// Root, checked model, or synthetic product occurrence identity.
    pub occurrence: Option<TemporalProductOccurrence>,
}

/// Owned TL branches ready to offer after the checked C4 reader is released.
pub(crate) struct TemporalProductBranches(Vec<TemporalTransition>);

type TemporalPosition = ProductState<[ModelRowId; 1], TemporalState>;
pub(crate) type TemporalProductGraph = ProductGraph<TemporalPosition, TemporalProductEdge, (), ()>;
pub(crate) type SharedTemporalProductGraph = Rc<RefCell<TemporalProductGraph>>;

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
struct TemporalPreparedCommit {
    graph: SharedTemporalProductGraph,
    position: Option<(ProductPositionReservation, TemporalPosition)>,
    edge: Option<(ProductEdgeReservation, TemporalProductEdge)>,
    root: Option<(RootOrdinal, TemporalProductEdge)>,
}

impl PreparedProductCommit for TemporalPreparedCommit {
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

impl Drop for TemporalPreparedCommit {
    fn drop(&mut self) {
        if let Some((reservation, _)) = self.edge.take() {
            self.graph.borrow_mut().cancel_reserved_edge(reservation);
        }
    }
}

fn temporal_fingerprint(state: &TemporalState) -> u64 {
    RowProductIdentity {
        model: &[],
        property: state,
    }
    .membership_fingerprint()
}

fn temporal_equals_retained(
    graph: &SharedTemporalProductGraph,
    id: StoreProductStateId,
    state: &TemporalState,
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
pub(crate) fn publish_temporal_root_branch<'a, 'root, 'r, 's, 'm, B, K>(
    batch: &mut ProductRootPublisher<'a, 'root, 'r, 's, 'm, B, K>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph,
    state: TemporalState,
    mut edge: TemporalProductEdge,
) -> Result<CheckedStepDiscovery<StoreProductStateId>, DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<K>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<K>,
    K: fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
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
pub(crate) fn publish_temporal_step_branches<'p, 'r, 's, 'm, B, R>(
    parent: &mut TemporalParentPublisher<'_, 'p, 'r, 's, 'm, B, R>,
    step: fsl_eval::simulation::runtime_contract::StepRef<'_>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph,
    branches: impl IntoIterator<Item = (TemporalState, TemporalProductEdge)>,
) -> Result<(), DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<CompositeRowKey<R>>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<CompositeRowKey<R>>,
    R: fsl_engine_kernel::model_check::store::ExactKeyView
        + fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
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
pub(crate) fn publish_temporal_alias_branch<'p, 'r, 's, 'm, B, R>(
    parent: &mut TemporalParentPublisher<'_, 'p, 'r, 's, 'm, B, R>,
    ctx: &mut EvalContext<'_>,
    graph: &SharedTemporalProductGraph,
    state: TemporalState,
    mut edge: TemporalProductEdge,
    occurrence: TemporalProductOccurrence,
) -> Result<CheckedStepDiscovery<StoreProductStateId>, DiscoveryError<TemporalProductError>>
where
    B: fsl_engine_kernel::model_check::store::ExactKeyBackend<CompositeRowKey<R>>
        + fsl_engine_kernel::model_check::store::TypedExactKeyBackend<CompositeRowKey<R>>,
    R: fsl_engine_kernel::model_check::store::ExactKeyView
        + fsl_engine_kernel::model_check::store::ExactKeyFingerprint,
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
    pub(crate) fn emit_initial<S, E>(self, sink: &mut S) -> Result<(), E>
    where
        S: ProductPositionSink<TemporalState, TemporalProductEdge, E>,
    {
        self.emit(|state, payload| sink.emit(state, payload))
    }

    /// Offer successor positions and their payloads in TL order.
    #[implements("FR-1097-AC-11")]
    pub(crate) fn emit_successors<S, E>(self, sink: &mut S) -> Result<(), E>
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
    pub(crate) fn prepare(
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

    /// Process a progressed visit using a reader scoped to the producer's
    /// current root, parent or successor callback. TL receives the C4 cells
    /// directly and returns ordered transitions with their full typed states.
    #[implements("FR-1097-AC-10", "FR-1097-AC-11")]
    fn visit(
        &self,
        previous: Option<&TemporalState>,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        reader: &mut BorrowedPredicateReader<'_, '_, 's, 'm>,
        cells: &mut Vec<AtomCell>,
        cancel: &Cancel,
    ) -> Result<Vec<TemporalTransition>, TemporalProductError> {
        // The adapter also authenticates observations with no atom slots.
        self.adapter.read_cells(
            reader,
            self.binding.instance,
            self.binding.captures,
            context,
            cells,
        )?;
        let observation = TemporalObservation {
            position: visit.position,
            progressed: true,
            counted_edge: visit.counted_edge,
            active: visit.active,
            closure: visit.closure,
            atoms: cells,
        };
        let program = self.adapter.program();
        let cancel = CallerCancel(cancel);
        match previous {
            Some(state) => program.advance_for_binding_cancellable(
                self.binding.identity,
                state,
                observation,
                self.binding.limits,
                &cancel,
            ),
            None => program.initial_for_binding_cancellable(
                self.root,
                self.binding.identity,
                self.binding.context,
                observation,
                self.binding.limits,
                &cancel,
            ),
        }
        .map_err(TemporalProductError::Temporal)
    }

    /// Prepare ordered TL initial branches and release the current C4 reader.
    #[implements("FR-1097-AC-11")]
    pub(crate) fn initial(
        &self,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        mut reader: BorrowedPredicateReader<'_, '_, 's, 'm>,
        cells: &mut Vec<AtomCell>,
        cancel: &Cancel,
    ) -> Result<TemporalProductBranches, TemporalProductError> {
        self.visit(None, visit, context, &mut reader, cells, cancel)
            .map(TemporalProductBranches)
    }

    /// Prepare ordered TL successors and release the current C4 reader.
    /// The caller owns the observation's clock, activation and closure.
    #[implements("FR-1097-AC-11")]
    pub(crate) fn advance(
        &self,
        state: &TemporalState,
        visit: TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        mut reader: BorrowedPredicateReader<'_, '_, 's, 'm>,
        cells: &mut Vec<AtomCell>,
        cancel: &Cancel,
    ) -> Result<TemporalProductBranches, TemporalProductError> {
        self.visit(Some(state), &visit, context, &mut reader, cells, cancel)
            .map(TemporalProductBranches)
    }
}

#[cfg(test)]
mod tests {
    use std::convert::Infallible;

    use fsl_engine_explicit::model_check::row_discovery::ProductDiscoveryStore;
    use fsl_engine_kernel::model_check::product::{
        ProductCompletionError, ProductTransition, RowProductEdge, RowProductParent,
    };
    use fsl_engine_kernel::model_check::runtime_contract::{
        CheckedStepDiscovery, ProductScratch, ProductStutter, RowProduct,
    };
    use fsl_eval::simulation::model::{
        BorrowedPredicateError, BorrowedRelation, ClauseSource, ModelSimState, ModelSystem,
    };
    use fsl_eval::simulation::runtime_contract::{
        ActionKernel, ActionOccurrence, ExpansionEvent, ExpansionScratch, ExpansionSummary,
        StepRef, SuccessorSink,
    };
    use fsl_eval::simulation::{ExpansionFailure, NativeParentOrdinal, TransitionSystem};
    use ix_trace_rs::trace;
    use tl_mltl::discrete::{DistanceMode, ExecutionStream, TemporalActivationMode};
    use tl_syntax::formula::discrete::{DiscreteExtent, DiscreteGraphLimits};

    use super::*;
    use crate::counter::{self, CounterStarts as _};
    use crate::shared_world::ModelDocuments;
    use crate::test_context::TestRoot;

    const ROOT_POSITION: u64 = 7;
    const SUCCESSOR_POSITION: u64 = 9;

    struct Branchless;

    impl RowProduct for Branchless {
        type State = ();
        type Edge = ();
        type Visit<'a> = TemporalProductVisit<'a>;
        type Reader<'a, 'bounds>
            = ()
        where
            'bounds: 'a;
        type Enabled = Vec<ActionOccurrence>;
        type Reading = u64;
        type Steps<'a> = [StepRef<'a>; 1];
        type Error = Infallible;

        fn initial<S, E>(
            &self,
            _: &ObservationContext<'_>,
            visit: &Self::Visit<'_>,
            _: &mut (),
            _: &mut ProductScratch<'_>,
            sink: &mut S,
        ) -> Result<(), E>
        where
            S: ProductPositionSink<(), (), E>,
            E: From<Infallible>,
        {
            assert_eq!(visit.position, ROOT_POSITION);
            assert!(visit.counted_edge && visit.active);
            assert_eq!(visit.closure, TemporalClosure::Open);
            sink.emit((), ())
        }

        fn classify(
            &self,
            _: &(),
            _: &ObservationContext<'_>,
            visit: &Self::Visit<'_>,
            _: &mut (),
        ) -> Result<u64, Infallible> {
            assert_eq!(visit.position, ROOT_POSITION);
            assert!(!visit.active);
            assert_eq!(visit.closure, TemporalClosure::Open);
            Ok(visit.position)
        }

        fn record_enabled(
            &self,
            step: StepRef<'_>,
            enabled: &mut Self::Enabled,
        ) -> Result<(), Infallible> {
            enabled.push(step.occurrence());
            Ok(())
        }

        fn advance<S, E>(
            &self,
            _: &(),
            _: Self::Steps<'_>,
            _: &ObservationContext<'_>,
            visit: &Self::Visit<'_>,
            _: &mut (),
            _: &mut ProductScratch<'_>,
            _: &mut S,
        ) -> Result<(), E>
        where
            S: ProductEdgeSink<(), (), E>,
            E: From<Infallible>,
        {
            assert_eq!(visit.position, SUCCESSOR_POSITION);
            assert!(!visit.counted_edge && !visit.active);
            assert_eq!(visit.closure, TemporalClosure::Open);
            Ok(())
        }

        fn finish_parent<S, E>(
            &self,
            _: &(),
            reading: &u64,
            visit: &Self::Visit<'_>,
            summary: &ExpansionSummary,
            enabled: &Self::Enabled,
            sink: &mut S,
        ) -> Result<(), E>
        where
            S: ProductEdgeSink<(), ProductStutter<()>, E>,
            E: From<Infallible>,
        {
            assert_eq!(summary.enabled, !enabled.is_empty());
            assert_eq!(*reading, ROOT_POSITION);
            assert_eq!(visit.position, ROOT_POSITION);
            assert_eq!(visit.closure == TemporalClosure::Finite, !summary.enabled);
            // A consumer that mistakes zero branches for deadlock asks for both.
            sink.emit((), ProductStutter::Terminal(()))
        }
    }

    struct RawProductSink<'a, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        ordinal: NativeParentOrdinal,
        parent: RowProductParent<'a, Branchless>,
    }

    impl SuccessorSink for RawProductSink<'_, '_, '_> {
        type Error = ExpansionFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            _: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            if let ExpansionEvent::Enabled(step) = event {
                self.parent.record_enabled(step).unwrap();
                let occurrence = step.occurrence();
                let context = self.relation.step_observation_context(self.ordinal, step)?;
                let visit = TemporalProductVisit {
                    position: SUCCESSOR_POSITION,
                    counted_edge: false,
                    active: false,
                    closure: TemporalClosure::Open,
                };
                self.parent
                    .advance(
                        [step],
                        occurrence,
                        &context,
                        &visit,
                        &mut (),
                        &mut ProductScratch::new(&mut []),
                        &mut |(),
                              _: RowProductEdge<ActionOccurrence, ()>|
                         -> Result<(), Infallible> {
                            panic!("the enabled occurrence has no property branches");
                        },
                    )
                    .unwrap();
            }
            Ok(())
        }
    }

    #[derive(Debug)]
    struct CompletionFailure(ProductCompletionError);

    impl From<Infallible> for CompletionFailure {
        fn from(never: Infallible) -> Self {
            match never {}
        }
    }

    impl From<ProductCompletionError> for CompletionFailure {
        fn from(error: ProductCompletionError) -> Self {
            Self(error)
        }
    }

    #[test]
    #[trace("FR-1097-AC-9", "FR-1097-AC-11")]
    fn qsl5113_c5_only_actual_deadlock_allows_terminal_stutter() {
        let document = counter::document(false);
        let package = counter::package_with_profiles(&document, "", counter::CONTRACT);
        for (level, expected_enabled) in [(0, true), (3, false)] {
            let mut documents = ModelDocuments::new(document.clone());
            let roots = vec![documents.start("raw-enabledness", &[("a", level)])];
            let subject = counter::subject(&package, &documents, roots, &["a"]);
            let run = TestRoot::new();
            let mut eval = run.exec();
            let system = ModelSystem::new(subject.simulation, &mut eval).unwrap();
            let initial = system.try_initial(&mut eval).unwrap().remove(0);
            let relation = system
                .borrowed_product_relation(&initial, &mut eval)
                .unwrap()
                .unwrap();
            let mut discovery = ProductDiscoveryStore::new(&relation, 1);
            let root_visit = TemporalProductVisit {
                position: ROOT_POSITION,
                counted_edge: true,
                active: true,
                closure: TemporalClosure::Open,
            };
            let CheckedStepDiscovery::New(root, ()) = relation
                .with_admitted_root(&initial, &mut eval, |root, eval| {
                    Branchless
                        .initial(
                            &root.observation_context(),
                            &root_visit,
                            &mut (),
                            &mut ProductScratch::new(&mut []),
                            &mut |(), ()| Ok::<_, Infallible>(()),
                        )
                        .unwrap();
                    Ok(discovery
                        .discover_root(root, eval, |_, _| Ok::<_, Infallible>(()))
                        .unwrap())
                })
                .unwrap()
            else {
                panic!("the model root is admitted");
            };
            let ordinal =
                NativeParentOrdinal(discovery.store().discovery_ordinal(root).unwrap() as u128);
            discovery
                .with_parent(root, |row, context, _| {
                    let parent_visit = TemporalProductVisit {
                        active: false,
                        ..root_visit
                    };
                    let mut sink = RawProductSink {
                        relation: &relation,
                        ordinal,
                        parent: RowProductParent::read(
                            &Branchless,
                            &(),
                            &context,
                            &parent_visit,
                            &mut (),
                        )
                        .unwrap(),
                    };
                    let summary = relation
                        .expand_all_results(
                            row,
                            &context,
                            &mut eval,
                            &mut ExpansionScratch::new(&mut []),
                            &mut sink,
                        )
                        .unwrap();
                    assert_eq!(summary.enabled, expected_enabled);
                    assert!(!summary.finding);
                    let mut published = Vec::new();
                    let finish_visit = TemporalProductVisit {
                        closure: if expected_enabled {
                            TemporalClosure::Open
                        } else {
                            TemporalClosure::Finite
                        },
                        ..parent_visit
                    };
                    let mut publish = |(), edge: RowProductEdge<ActionOccurrence, ()>| {
                        published.push(edge.transition);
                        Ok::<_, CompletionFailure>(())
                    };
                    let result = sink.parent.finish(&summary, &finish_visit, &mut publish);
                    if expected_enabled {
                        assert!(matches!(
                            result,
                            Err(CompletionFailure(
                                ProductCompletionError::TerminalWithEnabledStep
                            ))
                        ));
                        assert!(published.is_empty());
                    } else {
                        assert!(result.unwrap().unwrap().enabled.is_empty());
                        assert_eq!(published, [ProductTransition::TerminalStutter]);
                    }
                    Ok::<_, ExpansionFailure>(())
                })
                .unwrap();
        }
    }

    #[test]
    #[trace("FR-1097-AC-10", "FR-1097-AC-11")]
    fn qsl5113_c5_empty_letter_authenticates_before_emitting_zero_branches() {
        let document = counter::document(false);
        let package = counter::package_with_profiles(
            &document,
            "profile t = \"filament.temporal.event-position.false-extension/v1\";\n",
            &format!(
                "{}temporal Constant using t over (c: M::Counter) clock \"model-steps\" \
                 on origin {{ true }}",
                counter::CONTRACT,
            ),
        );
        let mut documents = ModelDocuments::new(document);
        let roots = vec![documents.start("atom-free", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, roots, &["a"]);
        let run = TestRoot::new();
        let mut eval = run.exec();
        let cancel = eval.bounds().cancel().clone();
        let system = ModelSystem::new(subject.simulation, &mut eval).unwrap();
        let initial = system.try_initial(&mut eval).unwrap().remove(0);
        let relation = system
            .borrowed_product_relation(&initial, &mut eval)
            .unwrap()
            .unwrap();
        let foreign = system
            .borrowed_product_relation(&initial, &mut eval)
            .unwrap()
            .unwrap();
        let prepared = system
            .prepare_plan_clause_letters(
                ClauseSource::Source(&package.checked().temporal_clauses()[0]),
                &mut eval,
            )
            .unwrap();
        let instance = counter::instance("a");

        for negated in [false, true] {
            let product = TemporalProduct::prepare(
                &prepared,
                ExecutionRegistryIdentity::new(1),
                PreparedFormulaIdentity::new(1),
                PreparationLimits {
                    graph: DiscreteGraphLimits {
                        max_nodes: 16,
                        max_atom_slots: 0,
                        max_work: 64,
                    },
                    max_work: 64,
                    max_plan_bytes: 4096,
                },
                TemporalProductBinding {
                    instance: &instance,
                    captures: &[],
                    identity: TemporalBindingIdentity::new(1),
                    context: TemporalBindingContext {
                        stream: ExecutionStream {
                            extent: DiscreteExtent::Closed { last: 0 },
                            origin: 0,
                            cutoff: Some(0),
                            active: true,
                        },
                        distance: DistanceMode::Position,
                        activation: TemporalActivationMode::Origin,
                    },
                    limits: TemporalLimits {
                        max_states: 16,
                        max_marks: 16,
                        max_work: 64,
                        max_past_positions: 0,
                    },
                    negated,
                },
                &mut eval,
            )
            .unwrap();
            relation
                .with_admitted_root(&initial, &mut eval, |root, eval| {
                    let context = root.observation_context();
                    let visit = TemporalProductVisit {
                        position: 0,
                        counted_edge: true,
                        active: true,
                        closure: TemporalClosure::Finite,
                    };
                    let mut cells = vec![AtomCell::Known(false)];
                    let refused = product.initial(
                        &visit,
                        &context,
                        foreign.predicate_reader(eval),
                        &mut cells,
                        &cancel,
                    );
                    assert!(matches!(
                        refused,
                        Err(TemporalProductError::Read(TemporalRowError::Observation(_)))
                    ));
                    assert!(cells.is_empty());
                    let outside_extent = TemporalProductVisit {
                        position: 1,
                        ..visit
                    };
                    let out_of_order = product.initial(
                        &outside_extent,
                        &context,
                        relation.predicate_reader(eval),
                        &mut cells,
                        &cancel,
                    );
                    assert!(matches!(
                        out_of_order,
                        Err(TemporalProductError::Temporal(TemporalError::PositionOrder))
                    ));
                    let mut admitted = 0;
                    product
                        .initial(
                            &visit,
                            &context,
                            relation.predicate_reader(eval),
                            &mut cells,
                            &cancel,
                        )
                        .unwrap()
                        .emit_initial(&mut |_, _: TemporalProductEdge| {
                            admitted += 1;
                            Ok::<_, TemporalProductError>(())
                        })
                        .unwrap();
                    assert!(cells.is_empty());
                    assert_eq!(admitted, usize::from(!negated));
                    Ok(())
                })
                .unwrap();
        }
    }

    #[derive(Debug, thiserror::Error)]
    enum ProgressFailure {
        #[error("{0}")]
        Expansion(ExpansionFailure),
        #[error(transparent)]
        Product(#[from] TemporalProductError),
        #[error("the test C5 sink refused publication")]
        Sink,
    }

    impl From<ExpansionFailure> for ProgressFailure {
        fn from(failure: ExpansionFailure) -> Self {
            Self::Expansion(failure)
        }
    }

    struct CheckedSuccessor<'a, 'p, 's, 'm> {
        relation: &'a BorrowedRelation<'s, 'm>,
        foreign: &'a BorrowedRelation<'s, 'm>,
        product: &'a TemporalProduct<'p, 's, 'm>,
        state: &'a TemporalState,
        cancel: &'a Cancel,
        published: usize,
    }

    impl SuccessorSink for CheckedSuccessor<'_, '_, '_, '_> {
        type Error = ProgressFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            let context = self
                .relation
                .step_observation_context(NativeParentOrdinal(0), step)?;
            let visit = || TemporalProductVisit {
                position: 1,
                counted_edge: true,
                active: false,
                closure: TemporalClosure::Finite,
            };
            let mut cells = Vec::new();
            let evaluator = std::ptr::from_mut(eval.exec_mut());
            let error = self.product.advance(
                self.state,
                visit(),
                &context,
                self.foreign.predicate_reader(eval),
                &mut cells,
                self.cancel,
            );
            assert!(matches!(
                error,
                Err(TemporalProductError::Read(TemporalRowError::Read {
                    source: BorrowedPredicateError::Expansion(_),
                    ..
                }))
            ));
            assert!(cells.is_empty());

            let error = self
                .product
                .advance(
                    self.state,
                    visit(),
                    &context,
                    self.relation.predicate_reader(eval),
                    &mut cells,
                    self.cancel,
                )?
                .emit_successors(&mut |_, _: TemporalProductEdge| {
                    assert_eq!(std::ptr::from_mut(eval.exec_mut()), evaluator);
                    Err(ProgressFailure::Sink)
                });
            assert!(matches!(error, Err(ProgressFailure::Sink)));

            self.product
                .advance(
                    self.state,
                    visit(),
                    &context,
                    self.relation.predicate_reader(eval),
                    &mut cells,
                    self.cancel,
                )?
                .emit_successors(&mut |_,
                                       edge: TemporalProductEdge|
                 -> Result<(), ProgressFailure> {
                    assert_eq!(std::ptr::from_mut(eval.exec_mut()), evaluator);
                    assert!(edge.loop_target.is_none());
                    assert_eq!(
                        edge.marks,
                        [TemporalMark::Acceptance {
                            obligation: 0,
                            accepting: true,
                        }]
                    );
                    self.published += 1;
                    Ok(())
                })
        }
    }

    fn with_counter_product(
        formula: &str,
        check: impl for<'p, 's, 'm> FnOnce(
            &TemporalProduct<'p, 's, 'm>,
            &BorrowedRelation<'s, 'm>,
            &BorrowedRelation<'s, 'm>,
            &ModelSimState,
            &mut EvalContext<'_>,
        ),
    ) {
        let document = counter::document(false);
        let package = counter::package_with_profiles(
            &document,
            "profile t = \"filament.temporal.event-position.false-extension/v1\";\n",
            &format!(
                "{}temporal Progress using t over (c: M::Counter) clock \"model-steps\" \
                 on origin {{ {formula} }}",
                counter::CONTRACT,
            ),
        );
        let mut documents = ModelDocuments::new(document);
        let roots = vec![documents.start("temporal-root", &[("a", 0)])];
        let subject = counter::subject(&package, &documents, roots, &["a"]);
        let run = TestRoot::new();
        let mut eval = run.exec();
        let system = ModelSystem::new(subject.simulation, &mut eval).unwrap();
        let initial = system.try_initial(&mut eval).unwrap().remove(0);
        let relation = system
            .borrowed_product_relation(&initial, &mut eval)
            .unwrap()
            .unwrap();
        let foreign = system
            .borrowed_product_relation(&initial, &mut eval)
            .unwrap()
            .unwrap();
        let prepared = system
            .prepare_plan_clause_letters(
                ClauseSource::Source(&package.checked().temporal_clauses()[0]),
                &mut eval,
            )
            .unwrap();
        let instance = counter::instance("a");
        let product = TemporalProduct::prepare(
            &prepared,
            ExecutionRegistryIdentity::new(1),
            PreparedFormulaIdentity::new(1),
            PreparationLimits {
                graph: DiscreteGraphLimits {
                    max_nodes: 16,
                    max_atom_slots: 1,
                    max_work: 64,
                },
                max_work: 64,
                max_plan_bytes: 4096,
            },
            TemporalProductBinding {
                instance: &instance,
                captures: &[],
                identity: TemporalBindingIdentity::new(1),
                context: TemporalBindingContext {
                    stream: ExecutionStream {
                        extent: DiscreteExtent::Closed { last: 1 },
                        origin: 0,
                        cutoff: Some(1),
                        active: true,
                    },
                    distance: DistanceMode::Position,
                    activation: TemporalActivationMode::Origin,
                },
                limits: TemporalLimits {
                    max_states: 16,
                    max_marks: 16,
                    max_work: 64,
                    max_past_positions: 0,
                },
                negated: false,
            },
            &mut eval,
        )
        .unwrap();
        check(&product, &relation, &foreign, &initial, &mut eval);
    }

    #[test]
    #[trace("FR-1097-AC-10", "FR-1097-AC-11")]
    fn qsl5113_c5_tl_successor_sink_keeps_marks_and_the_first_error() {
        with_counter_product(
            "eventually[1,1] holds(c.value = 1)",
            |product, relation, foreign, initial, eval| {
                let cancel = eval.bounds().cancel().clone();
                relation
                    .with_admitted_root(initial, eval, |root, eval| {
                        let start = TemporalProductVisit {
                            position: 0,
                            counted_edge: true,
                            active: true,
                            closure: TemporalClosure::Open,
                        };
                        let mut states = Vec::new();
                        product
                            .initial(
                                &start,
                                &root.observation_context(),
                                relation.predicate_reader(eval),
                                &mut Vec::new(),
                                &cancel,
                            )
                            .unwrap()
                            .emit_initial(&mut |state, _: TemporalProductEdge| {
                                states.push(state);
                                Ok::<_, ProgressFailure>(())
                            })
                            .unwrap();
                        let [first] = states.as_slice() else {
                            panic!("the root leaves exactly one pending next-position obligation");
                        };
                        let parent = relation.context(NativeParentOrdinal(0), root.row())?;
                        let mut sink = CheckedSuccessor {
                            relation,
                            foreign,
                            product,
                            state: first,
                            cancel: &cancel,
                            published: 0,
                        };
                        relation
                            .expand_all_results(
                                root.row(),
                                &parent,
                                eval,
                                &mut ExpansionScratch::new(&mut []),
                                &mut sink,
                            )
                            .unwrap();
                        assert_eq!(sink.published, 1);
                        Ok(())
                    })
                    .unwrap();
            },
        );
    }

    #[test]
    #[trace("FR-1097-AC-11")]
    fn qsl5113_c5_tl_root_sink_keeps_ordered_accepting_and_pending_marks() {
        with_counter_product(
            "eventually[0,1] holds(c.value = 0)",
            |product, relation, _, initial, eval| {
                let cancel = eval.bounds().cancel().clone();
                relation.with_admitted_root(initial, eval, |root, eval| {
                    let visit = TemporalProductVisit {
                        position: 0,
                        counted_edge: true,
                        active: true,
                        closure: TemporalClosure::Open,
                    };
                    let context = root.observation_context();
                    let mut cells = Vec::new();
                    let evaluator = std::ptr::from_mut(eval.exec_mut());
                    let mut refused = 0;
                    let error = product.initial(
                        &visit,
                        &context,
                        relation.predicate_reader(eval),
                        &mut cells,
                        &cancel,
                    ).unwrap().emit_initial(&mut |_, _: TemporalProductEdge| {
                            assert_eq!(std::ptr::from_mut(eval.exec_mut()), evaluator);
                            refused += 1;
                            Err(ProgressFailure::Sink)
                        });
                    assert!(matches!(error, Err(ProgressFailure::Sink)));
                    assert_eq!(refused, 1);

                    let mut branches = Vec::new();
                    product.initial(
                        &visit,
                        &context,
                        relation.predicate_reader(eval),
                        &mut cells,
                        &cancel,
                    ).unwrap().emit_initial(&mut |state, payload: TemporalProductEdge| {
                            assert_eq!(std::ptr::from_mut(eval.exec_mut()), evaluator);
                            branches.push((state, payload));
                            Ok::<_, ProgressFailure>(())
                        }).unwrap();
                    let [(witness, met), (continuation, pending)] = branches.as_slice() else {
                        panic!("the satisfied observation offers both a witness and a continuation");
                    };
                    assert_ne!(witness, continuation);
                    for (payload, accepting) in [(met, true), (pending, false)] {
                        assert_eq!(payload.marks, [TemporalMark::Acceptance { obligation: 0, accepting }]);
                        assert!(payload.loop_target.is_none());
                    }
                    Ok(())
                }).unwrap();
            },
        );
    }
}
