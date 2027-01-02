// SPDX-License-Identifier: AGPL-3.0-or-later
//! Integrated controls for the explicit engine's C5 temporal product.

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

    use filament_exact::Cancel;
    use fsl_engine_explicit::model_check::temporal_product::{
        TemporalProduct, TemporalProductBinding, TemporalProductEdge, TemporalProductError,
        TemporalProductVisit, TemporalRowError,
    };
    use fsl_engine_kernel::model_check::runtime_contract::{ProductEdgeSink, ProductPositionSink};
    use fsl_eval::context::EvalContext;
    use fsl_eval::simulation::runtime_contract::ObservationContext;
    use tl_mltl::discrete::{
        ExecutionRegistryIdentity, PreparationLimits, TemporalBindingContext, TemporalBindingIdentity,
        TemporalClosure, TemporalError, TemporalLimits, TemporalMark, TemporalState,
    };
    use tl_syntax::formula::discrete::PreparedFormulaIdentity;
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
                    let refused = product.initial(
                        &visit,
                        &context,
                        foreign.predicate_reader(eval),
                        &cancel,
                    );
                    assert!(matches!(
                        refused,
                        Err(TemporalProductError::Read(TemporalRowError::Observation(_)))
                    ));
                    let outside_extent = TemporalProductVisit {
                        position: 1,
                        ..visit
                    };
                    let out_of_order = product.initial(
                        &outside_extent,
                        &context,
                        relation.predicate_reader(eval),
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
                            &cancel,
                        )
                        .unwrap()
                        .emit_initial(&mut |_, _: TemporalProductEdge| {
                            admitted += 1;
                            Ok::<_, TemporalProductError>(())
                        })
                        .unwrap();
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
            let evaluator = std::ptr::from_mut(eval.exec_mut());
            let error = self.product.advance(
                self.state,
                visit(),
                &context,
                self.foreign.predicate_reader(eval),
                self.cancel,
            );
            assert!(matches!(
                error,
                Err(TemporalProductError::Read(TemporalRowError::Observation(
                    BorrowedPredicateError::Expansion(_)
                )))
            ));

            let error = self
                .product
                .advance(
                    self.state,
                    visit(),
                    &context,
                    self.relation.predicate_reader(eval),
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
        contract: &str,
        binding_context: TemporalBindingContext,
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
                "{contract}temporal Progress using t over (c: M::Counter) clock \"model-steps\" \
                 on origin {{ {formula} }}",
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
                context: binding_context,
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

    fn two_position_binding() -> TemporalBindingContext {
        TemporalBindingContext {
            stream: ExecutionStream {
                extent: DiscreteExtent::Closed { last: 1 },
                origin: 0,
                cutoff: Some(1),
                active: true,
            },
            distance: DistanceMode::Position,
            activation: TemporalActivationMode::Origin,
        }
    }

    #[test]
    #[trace("FR-1097-AC-10", "FR-1097-AC-11")]
    fn qsl5113_c5_tl_successor_sink_keeps_marks_and_the_first_error() {
        with_counter_product(
            "eventually[1,1] holds(c.value = 1)",
            counter::CONTRACT,
            two_position_binding(),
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
            counter::CONTRACT,
            two_position_binding(),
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
                    let evaluator = std::ptr::from_mut(eval.exec_mut());
                    let mut refused = 0;
                    let error = product.initial(
                        &visit,
                        &context,
                        relation.predicate_reader(eval),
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

    struct ClosingVisit<'a, 'p, 's, 'm> {
        product: &'a TemporalProduct<'p, 's, 'm>,
        relation: &'a BorrowedRelation<'s, 'm>,
        foreign: &'a BorrowedRelation<'s, 'm>,
        row: fsl_eval_kernel::row_view::RowRef<'a>,
        target: &'a TemporalState,
        cancel: &'a Cancel,
        closed: bool,
    }

    impl SuccessorSink for ClosingVisit<'_, '_, '_, '_> {
        type Error = ProgressFailure;

        fn observe(
            &mut self,
            event: ExpansionEvent<'_>,
            eval: &mut EvalContext<'_>,
        ) -> Result<(), Self::Error> {
            let ExpansionEvent::Enabled(step) = event else {
                return Ok(());
            };
            let context = self.relation.step_observation_context(NativeParentOrdinal(0), step)?;
            assert_eq!(context.current_state(), Some(self.row));
            let visit = || TemporalProductVisit {
                position: 1,
                counted_edge: false,
                active: false,
                closure: TemporalClosure::Loop { target: self.target },
            };
            let authorizations = std::cell::Cell::new(0);
            let mut authorize = |scope: &tl_mltl::discrete::TemporalPullLoopScope<'_>| {
                authorizations.set(authorizations.get() + 1);
                scope.target() == self.target
                    && scope.target_position() == 0
                    && scope.closing_position() == 1
                    && !scope.counted_edge()
            };
            let foreign = self.product.advance_checked_loop(
                self.target, visit(), &context, self.foreign.predicate_reader(eval), self.cancel, &mut authorize,
            );
            assert!(matches!(foreign, Err(TemporalProductError::Read(TemporalRowError::Observation(_)))));
            assert_eq!(authorizations.get(), 0);

            let stale = self.product.advance_checked_loop(
                self.target, visit(), &context, self.relation.predicate_reader(eval), self.cancel,
                &mut |scope| scope.closing_position() == 2,
            );
            assert!(matches!(stale, Err(TemporalProductError::Temporal(TemporalError::InvalidClosure))));

            self.product.advance_checked_loop(
                self.target, visit(), &context, self.relation.predicate_reader(eval), self.cancel, &mut authorize,
            )?.emit_successors(&mut |_, edge: TemporalProductEdge| {
                self.closed |= edge.loop_target.as_ref() == Some(self.target);
                Ok::<_, ProgressFailure>(())
            })?;
            assert_eq!(authorizations.get(), 1);
            Ok(())
        }
    }

    #[test]
    #[trace("FR-1097-AC-10", "FR-1097-AC-11")]
    fn c5_checked_loop_uses_the_closing_loan_and_rejects_stale_authority() {
        with_counter_product(
            "eventually[0,0] holds(c.value = 1)",
            "post Inc using v on M::Counter::inc { self.value = pre(self.value) }\n",
            TemporalBindingContext {
                stream: ExecutionStream {
                    extent: DiscreteExtent::Open { origin: 0 },
                    origin: 0,
                    cutoff: None,
                    active: true,
                },
                distance: DistanceMode::Counted,
                activation: TemporalActivationMode::Origin,
            },
            |product, relation, foreign, initial, eval| {
                let cancel = eval.bounds().cancel().clone();
                relation.with_admitted_root(initial, eval, |root, eval| {
                    let mut targets = Vec::new();
                    product.initial(
                        &TemporalProductVisit {
                            position: 0, counted_edge: true, active: true, closure: TemporalClosure::Open,
                        },
                        &root.observation_context(),
                        relation.predicate_reader(eval),
                        &cancel,
                    )?.emit_initial(&mut |state, _: TemporalProductEdge| {
                        targets.push(state);
                        Ok::<_, ProgressFailure>(())
                    })?;
                    let [target] = targets.as_slice() else {
                        panic!("the bounded false letter leaves one pending target");
                    };
                    let parent = relation.context(NativeParentOrdinal(0), root.row())?;
                    let mut sink = ClosingVisit {
                        product, relation, foreign, row: root.row(), target, cancel: &cancel, closed: false,
                    };
                    relation.expand(root.row(), &parent, eval, &mut ExpansionScratch::new(&mut []), &mut sink)?;
                    assert!(sink.closed);
                    Ok::<_, ProgressFailure>(())
                }).unwrap();
            },
        );
    }
}
