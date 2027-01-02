// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::model_world::{counter, Clause, World, INFINITE};
use crate::route::TestRoot;
use filament_exact::Value;
use fsl_analyze::tl_adapter::{TemporalPositionRead, TemporalRowAdapter, TemporalRowError};
use fsl_eval::context::EvalContext;
use fsl_eval::model_subject::ModelInstance;
use fsl_eval::simulation::model::{
    BorrowedPredicateError, BorrowedRelation, ClauseSource, ModelSystem,
};
use fsl_eval::simulation::runtime_contract::{
    ActionKernel, ExpansionEvent, ExpansionScratch, SuccessorSink,
};
use fsl_eval::simulation::{ExpansionFailure, NativeParentOrdinal, TransitionSystem};
use fsl_eval::temporal::{AtomReading, CaptureReading};
use ix_trace_rs::trace;
use std::sync::atomic::AtomicBool;
use tl_mltl::discrete::{
    AtomCell, DistanceMode, ExecutionRegistryIdentity, ExecutionStream, PreparationLimits,
    TemporalActivationMode, TemporalBindingContext, TemporalBindingIdentity, TemporalClosure,
    TemporalLimits, TemporalObservation, TemporalState, TemporalVisit,
};
use tl_syntax::formula::discrete::{DiscreteExtent, DiscreteGraphLimits, PreparedFormulaIdentity};

#[test]
#[trace("FR-1097-AC-9", "FR-1097-AC-10")]
fn general_temporal_cells_follow_tl_order_and_refuse_foreign_rows() {
    let world = World::new(
        counter(),
        "pre AtOrigin using v on M::Counter::inc { self.value = 0 }\n\
         post Increment using v on M::Counter::inc { self.value = 1 }",
        INFINITE,
        &[
            Clause {
                activation: "on origin",
                formula: "capture at_origin: Boolean = c.value = 0;\n\
                          capture past_origin: Boolean = c.value = 1;\n\
                          holds(c.value = 0) and eventually[1,1] holds(c.value = 1 and not past_origin)",
            },
            Clause {
                activation: "on each (picked: M::Counter) when (picked.value = 1)",
                formula: "always true",
            },
        ],
        &[("a", serde_json::json!({"value": {"integer": "0"}}))],
    );
    let root = TestRoot::new();
    let mut eval = root.exec();
    let system = ModelSystem::new(world.subject(&["a"]).simulation, &mut eval).unwrap();
    let clauses = world.package.checked().temporal_clauses();
    let clause = &clauses[0];
    let prepared = system
        .prepare_plan_clause_letters(ClauseSource::Source(clause), &mut eval)
        .unwrap();
    let extent = DiscreteExtent::Open { origin: 0 };
    let limits = PreparationLimits {
        graph: DiscreteGraphLimits {
            max_nodes: 4,
            max_atom_slots: 2,
            max_work: 64,
        },
        max_work: 64,
        max_plan_bytes: 4096,
    };
    let adapter = TemporalRowAdapter::prepare(
        &prepared,
        extent,
        ExecutionRegistryIdentity::new(1),
        PreparedFormulaIdentity::new(1),
        limits,
        &mut eval,
    )
    .unwrap();
    let constant_prepared = system
        .prepare_plan_clause_letters(ClauseSource::Source(&clauses[1]), &mut eval)
        .unwrap();
    let constant = TemporalRowAdapter::prepare(
        &constant_prepared,
        extent,
        ExecutionRegistryIdentity::new(1),
        PreparedFormulaIdentity::new(2),
        limits,
        &mut eval,
    )
    .unwrap();
    let instances = system
        .instances_with_context(&clause.clause().over().1, &eval)
        .unwrap();
    let instance = instances.first().unwrap();
    let initial = system.try_initial(&mut eval).unwrap();
    let initial = initial.first().unwrap();
    let other = ModelSystem::new(world.subject(&["a"]).simulation, &mut eval).unwrap();
    let other_initial = other.try_initial(&mut eval).unwrap();
    let other_position = other
        .c4_observation(other_initial.first().unwrap())
        .unwrap();
    let authority = system.bind_materialized_c4(&prepared).unwrap();
    let letters = prepared.reader();
    assert!(letters
        .with_materialized_position(&authority, instance, other_position, &mut eval, |_| {
            panic!("a foreign issuer must fail before the C4 read");
        })
        .is_err());
    let relation = system
        .borrowed_product_relation(initial, &mut eval)
        .unwrap()
        .unwrap();
    let foreign = system
        .borrowed_product_relation(initial, &mut eval)
        .unwrap()
        .unwrap();
    relation
        .with_admitted_root(initial, &mut eval, |loan, eval| {
            let context = loan.observation_context();
            let reading = adapter
                .read_position(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &context,
                    TemporalPositionRead::Activation,
                )
                .unwrap();
            assert_eq!(reading.activation, Some(AtomReading::True));
            let (capture_reading, captures) = reading.captures.unwrap();
            assert_eq!(capture_reading, CaptureReading::Fixed);
            assert!(matches!(
                captures.as_slice(),
                [Value::Boolean(true), Value::Boolean(false)]
            ));
            let mut cells = Vec::with_capacity(reading.atoms.len());
            let capacity = cells.capacity();
            let allocation = cells.as_ptr();
            adapter
                .read_cells(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &captures,
                    &context,
                    &mut cells,
                )
                .unwrap();
            assert_eq!(cells, reading.atoms);
            assert_eq!(cells.capacity(), capacity);
            assert_eq!(cells.as_ptr(), allocation);
            assert_eq!(cells, [AtomCell::Known(false), AtomCell::Known(true)]);
            let execution_limits = TemporalLimits {
                max_states: 8,
                max_marks: 8,
                max_work: 64,
                max_past_positions: 0,
            };
            let binding_context = TemporalBindingContext {
                stream: ExecutionStream {
                    extent,
                    origin: 0,
                    cutoff: None,
                    active: true,
                },
                distance: DistanceMode::Position,
                activation: TemporalActivationMode::Origin,
            };
            let initial = adapter
                .program()
                .initial(
                    binding_context,
                    TemporalObservation {
                        position: 0,
                        progressed: true,
                        counted_edge: true,
                        active: true,
                        closure: TemporalClosure::Open,
                        atoms: &cells,
                    },
                    execution_limits,
                )
                .unwrap();
            assert_eq!(initial.len(), 1);
            let pulled = adapter
                .progress_position(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &context,
                    TemporalPositionRead::Activation,
                    0,
                    None,
                    |program, source| {
                        program.initial_pull_for_binding_cancellable(
                            program.positive_root(),
                            TemporalBindingIdentity::new(0),
                            binding_context,
                            TemporalVisit {
                                position: 0,
                                progressed: true,
                                counted_edge: true,
                                active: true,
                                closure: TemporalClosure::Open,
                            },
                            source,
                            execution_limits,
                            &AtomicBool::new(false),
                        )
                    },
                )
                .unwrap();
            assert_eq!(pulled.activation, Some(AtomReading::True));
            let (capture_reading, values) = pulled.captures.unwrap();
            assert_eq!(capture_reading, CaptureReading::Fixed);
            assert!(matches!(
                values.as_slice(),
                [Value::Boolean(true), Value::Boolean(false)]
            ));
            assert_eq!(pulled.transitions, initial);
            let root_cells = cells.clone();
            let parent_id = NativeParentOrdinal(0);
            let parent = relation.context(parent_id, loan.row())?;
            let mut successor = TlSuccessor {
                relation: &relation,
                adapter: &adapter,
                instance,
                parent_id,
                state: &initial[0].state,
                limits: execution_limits,
                root_cells: &root_cells,
                captures: &captures,
                advanced: false,
            };
            relation.expand(
                loan.row(),
                &parent,
                eval,
                &mut ExpansionScratch::new(&mut []),
                &mut successor,
            )?;
            assert!(successor.advanced);
            assert!(matches!(
                adapter.read_cells(
                    &mut foreign.predicate_reader(eval),
                    instance,
                    &captures,
                    &context,
                    &mut cells
                ),
                Err(TemporalRowError::Read {
                    source: BorrowedPredicateError::Expansion(_),
                    ..
                })
            ));
            assert!(cells.is_empty());
            let inactive = constant
                .read_position(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &context,
                    TemporalPositionRead::Activation,
                )
                .unwrap();
            assert_eq!(inactive.activation, Some(AtomReading::False));
            assert!(inactive.captures.is_none());
            assert!(inactive.atoms.is_empty());
            assert!(matches!(
                constant.read_position(
                    &mut foreign.predicate_reader(eval),
                    instance,
                    &context,
                    TemporalPositionRead::Progress { captures: &[] },
                ),
                Err(TemporalRowError::Observation(
                    BorrowedPredicateError::Expansion(_)
                ))
            ));
            assert!(matches!(
                constant.progress_position::<tl_mltl::discrete::TemporalTransition>(
                    &mut foreign.predicate_reader(eval),
                    instance,
                    &context,
                    TemporalPositionRead::Progress { captures: &[] },
                    0,
                    None,
                    |_, _| panic!("a foreign loan must fail before TL progression")
                ),
                Err(TemporalRowError::Observation(
                    BorrowedPredicateError::Expansion(_)
                ))
            ));
            constant
                .read_cells(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &[],
                    &context,
                    &mut cells,
                )
                .unwrap();
            assert!(cells.is_empty());
            assert!(matches!(
                constant.read_cells(
                    &mut foreign.predicate_reader(eval),
                    instance,
                    &[],
                    &context,
                    &mut cells
                ),
                Err(TemporalRowError::Observation(
                    BorrowedPredicateError::Expansion(_)
                ))
            ));
            Ok(())
        })
        .unwrap();
}

struct TlSuccessor<'r, 'a, 's, 'm> {
    relation: &'r BorrowedRelation<'s, 'm>,
    adapter: &'r TemporalRowAdapter<'a, 's, 'm>,
    instance: &'r ModelInstance,
    parent_id: NativeParentOrdinal,
    state: &'r TemporalState,
    limits: TemporalLimits,
    root_cells: &'r [AtomCell],
    captures: &'r [Value],
    advanced: bool,
}

impl SuccessorSink for TlSuccessor<'_, '_, '_, '_> {
    type Error = ExpansionFailure;

    fn observe(
        &mut self,
        event: ExpansionEvent<'_>,
        eval: &mut EvalContext<'_>,
    ) -> Result<(), Self::Error> {
        let step = match event {
            ExpansionEvent::Disabled { .. } => return Ok(()),
            ExpansionEvent::Enabled(step) => step,
            other => panic!("the checked increment emits a changed successor: {other:?}"),
        };
        assert!(!self.advanced);
        let context = self
            .relation
            .step_observation_context(self.parent_id, step)?;
        let reading = self
            .adapter
            .read_position(
                &mut self.relation.predicate_reader(eval),
                self.instance,
                &context,
                TemporalPositionRead::Progress {
                    captures: self.captures,
                },
            )
            .unwrap();
        assert!(reading.activation.is_none());
        assert!(reading.captures.is_none());
        assert_eq!(
            reading.atoms,
            [AtomCell::Known(true), AtomCell::Known(false)]
        );
        let advance = |atoms| {
            self.adapter
                .program()
                .advance(
                    self.state,
                    TemporalObservation {
                        position: 1,
                        progressed: true,
                        counted_edge: true,
                        active: false,
                        closure: TemporalClosure::Open,
                        atoms,
                    },
                    self.limits,
                )
                .unwrap()
        };
        assert!(advance(self.root_cells).is_empty());
        let next = advance(&reading.atoms);
        assert_eq!(next.len(), 1);
        let pulled = self
            .adapter
            .progress_position(
                &mut self.relation.predicate_reader(eval),
                self.instance,
                &context,
                TemporalPositionRead::Progress {
                    captures: self.captures,
                },
                1,
                None,
                |program, source| {
                    program.advance_pull_for_binding_cancellable(
                        TemporalBindingIdentity::new(0),
                        self.state,
                        TemporalVisit {
                            position: 1,
                            progressed: true,
                            counted_edge: true,
                            active: false,
                            closure: TemporalClosure::Open,
                        },
                        source,
                        self.limits,
                        &AtomicBool::new(false),
                    )
                },
            )
            .unwrap();
        assert!(pulled.activation.is_none() && pulled.captures.is_none());
        assert_eq!(pulled.transitions, next);
        self.advanced = true;
        Ok(())
    }
}
