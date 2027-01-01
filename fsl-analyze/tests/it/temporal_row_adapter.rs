// SPDX-License-Identifier: AGPL-3.0-or-later
use crate::model_world::{still_counter, Clause, World, INFINITE};
use crate::route::TestRoot;
use fsl_analyze::tl_adapter::{TemporalRowAdapter, TemporalRowError};
use fsl_eval::simulation::model::{BorrowedPredicateError, ClauseSource, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use ix_trace_rs::trace;
use tl_mltl::discrete::{
    AtomCell, DistanceMode, ExecutionRegistryIdentity, ExecutionStream, PreparationLimits,
    TemporalActivationMode, TemporalBindingContext, TemporalClosure, TemporalLimits,
    TemporalObservation,
};
use tl_syntax::formula::discrete::{DiscreteExtent, DiscreteGraphLimits, PreparedFormulaIdentity};

#[test]
#[trace("FR-1097-AC-10")]
fn general_temporal_cells_follow_tl_order_and_refuse_foreign_rows() {
    let world = World::new(
        still_counter(),
        "",
        INFINITE,
        &[
            Clause {
                activation: "on origin",
                formula: "always (holds(c.value = 0) or holds(c.value = 1))",
            },
            Clause {
                activation: "on origin",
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
            let mut cells = Vec::new();
            adapter
                .read_cells(
                    &mut relation.predicate_reader(eval),
                    instance,
                    &[],
                    &context,
                    &mut cells,
                )
                .unwrap();
            assert_eq!(cells, [AtomCell::Known(false), AtomCell::Known(true)]);
            let initial = adapter.program().initial(
                TemporalBindingContext {
                    stream: ExecutionStream {
                        extent,
                        origin: 0,
                        cutoff: None,
                        active: true,
                    },
                    distance: DistanceMode::Position,
                    activation: TemporalActivationMode::Origin,
                },
                TemporalObservation {
                    position: 0,
                    progressed: true,
                    counted_edge: true,
                    active: true,
                    closure: TemporalClosure::Open,
                    atoms: &cells,
                },
                TemporalLimits {
                    max_states: 8,
                    max_marks: 8,
                    max_work: 64,
                    max_past_positions: 0,
                },
            );
            assert!(!initial.unwrap().is_empty());
            assert!(matches!(
                adapter.read_cells(
                    &mut foreign.predicate_reader(eval),
                    instance,
                    &[],
                    &context,
                    &mut cells
                ),
                Err(TemporalRowError::Read {
                    source: BorrowedPredicateError::Expansion(_),
                    ..
                })
            ));
            assert!(cells.is_empty());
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
