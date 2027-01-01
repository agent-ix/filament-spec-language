// SPDX-License-Identifier: AGPL-3.0-or-later
//! Progress a TL product lane from authenticated C4 observations.

use filament_exact::{Cancel, Value};
use fsl_engine_kernel::model_check::runtime_contract::ProductEdgeSink;
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{BorrowedPredicateReader, PreparedClauseLetters};
use fsl_eval::simulation::runtime_contract::ObservationContext;
use ix_trace_rs::implements;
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
    /// TL refused the observation under the lane's original limits.
    #[error("cannot advance the temporal product: {0:?}")]
    Temporal(TemporalError),
}

/// The TL marks and loop endpoint retained by a product edge.
pub(crate) struct TemporalProductEdge {
    /// Ordered acceptance and resolution marks from the original TL transition.
    pub marks: Vec<TemporalMark>,
    /// Earlier semantic state when the observation closes a checked loop.
    pub loop_target: Option<TemporalState>,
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
    pub(crate) fn visit(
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

    /// Offer the TL successors of one authenticated C3 observation to C5.
    /// The caller owns the observation's clock, activation and closure.
    #[implements("FR-1097-AC-11")]
    #[allow(
        clippy::too_many_arguments,
        reason = "The product consumes the caller's visit, reader, scratch and sink."
    )]
    pub(crate) fn advance<S, E>(
        &self,
        state: &TemporalState,
        visit: &TemporalProductVisit<'_>,
        context: &ObservationContext<'_>,
        reader: &mut BorrowedPredicateReader<'_, '_, 's, 'm>,
        cells: &mut Vec<AtomCell>,
        cancel: &Cancel,
        sink: &mut S,
    ) -> Result<(), E>
    where
        S: ProductEdgeSink<TemporalState, TemporalProductEdge, E>,
        E: From<TemporalProductError>,
    {
        for TemporalTransition {
            state,
            marks,
            loop_target,
        } in self.visit(Some(state), visit, context, reader, cells, cancel)?
        {
            sink.emit(state, TemporalProductEdge { marks, loop_target })?;
        }
        Ok(())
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
        CheckedStepDiscovery, ProductEdgeSink, ProductPositionSink, ProductScratch, ProductStutter,
        RowProduct,
    };
    use fsl_eval::simulation::model::{
        BorrowedPredicateError, BorrowedRelation, ClauseSource, ModelSystem,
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
            S: ProductPositionSink<(), E>,
            E: From<Infallible>,
        {
            assert_eq!(visit.position, ROOT_POSITION);
            assert!(visit.counted_edge && visit.active);
            assert_eq!(visit.closure, TemporalClosure::Open);
            sink.emit(())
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
                            &mut |()| Ok::<_, Infallible>(()),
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
                        .expand(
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
                    let refused = product.visit(
                        None,
                        &visit,
                        &context,
                        &mut foreign.predicate_reader(eval),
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
                    let out_of_order = product.visit(
                        None,
                        &outside_extent,
                        &context,
                        &mut relation.predicate_reader(eval),
                        &mut cells,
                        &cancel,
                    );
                    assert!(matches!(
                        out_of_order,
                        Err(TemporalProductError::Temporal(TemporalError::PositionOrder))
                    ));
                    let admitted = product
                        .visit(
                            None,
                            &visit,
                            &context,
                            &mut relation.predicate_reader(eval),
                            &mut cells,
                            &cancel,
                        )
                        .unwrap();
                    assert!(cells.is_empty());
                    assert_eq!(admitted.len(), usize::from(!negated));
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
        #[error("the test edge sink refused publication")]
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
            let visit = TemporalProductVisit {
                position: 1,
                counted_edge: true,
                active: false,
                closure: TemporalClosure::Finite,
            };
            let mut cells = Vec::new();
            let error = self.product.advance(
                self.state,
                &visit,
                &context,
                &mut self.foreign.predicate_reader(eval),
                &mut cells,
                self.cancel,
                &mut |_, _: TemporalProductEdge| -> Result<(), ProgressFailure> {
                    panic!("a foreign relation cannot publish a C5 edge")
                },
            );
            assert!(matches!(
                error,
                Err(ProgressFailure::Product(TemporalProductError::Read(
                    TemporalRowError::Read {
                        source: BorrowedPredicateError::Expansion(_),
                        ..
                    }
                )))
            ));
            assert!(cells.is_empty());

            let error = self.product.advance(
                self.state,
                &visit,
                &context,
                &mut self.relation.predicate_reader(eval),
                &mut cells,
                self.cancel,
                &mut |_, _: TemporalProductEdge| Err(ProgressFailure::Sink),
            );
            assert!(matches!(error, Err(ProgressFailure::Sink)));

            self.product.advance(
                self.state,
                &visit,
                &context,
                &mut self.relation.predicate_reader(eval),
                &mut cells,
                self.cancel,
                &mut |_, edge: TemporalProductEdge| -> Result<(), ProgressFailure> {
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
                },
            )
        }
    }

    #[test]
    #[trace("FR-1097-AC-10", "FR-1097-AC-11")]
    fn tl_progression_publishes_typed_successor_and_preserves_the_first_error() {
        let document = counter::document(false);
        let package = counter::package_with_profiles(
            &document,
            "profile t = \"filament.temporal.event-position.false-extension/v1\";\n",
            &format!(
                "{}temporal NextOne using t over (c: M::Counter) clock \"model-steps\" \
                 on origin {{ eventually[1,1] holds(c.value = 1) }}",
                counter::CONTRACT,
            ),
        );
        let mut documents = ModelDocuments::new(document);
        let roots = vec![documents.start("next-one", &[("a", 0)])];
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
        relation
            .with_admitted_root(&initial, &mut eval, |root, eval| {
                let start = TemporalProductVisit {
                    position: 0,
                    counted_edge: true,
                    active: true,
                    closure: TemporalClosure::Open,
                };
                let states = product
                    .visit(
                        None,
                        &start,
                        &root.observation_context(),
                        &mut relation.predicate_reader(eval),
                        &mut Vec::new(),
                        &cancel,
                    )
                    .unwrap();
                let [first] = states.as_slice() else {
                    panic!("the root leaves exactly one pending next-position obligation");
                };
                let parent = relation.context(NativeParentOrdinal(0), root.row())?;
                let mut sink = CheckedSuccessor {
                    relation: &relation,
                    foreign: &foreign,
                    product: &product,
                    state: &first.state,
                    cancel: &cancel,
                    published: 0,
                };
                relation
                    .expand(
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
    }
}
