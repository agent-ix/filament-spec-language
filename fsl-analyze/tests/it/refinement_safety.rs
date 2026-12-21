// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 (TC-547): the safety half of a refinement on the explicit-state
//! product, over ADR-020 §8's `CasRefinesCounter` and its lost-update model.

use crate::route::TestRoot;
use filament_exact::{Cancel, CancelCause};
use fsl_analyze::model_check::{check_refinement, RefinementCheckRequest};
use fsl_eval::model_subject::ModelSubject;
use fsl_eval::simulation::model::operation_identity_text;
use fsl_eval::simulation::ExplorationLimits;
use fsl_replay::{
    CounterexampleKind, IncompleteCause, MappingRowRef, MappingSite, ModelCheckLimit,
    ModelCheckLimits, ObjectKey, ReachedLimit, RefinementFailure, RefinementOutcome, SafetyOutcome,
    StepRejection, TemporalCounterexample, UndefinedLocus,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};
use ix_trace_rs::trace;

use crate::refinement_fixture::{
    cas_refines_counter, key, lost_update_refinement, mutated, Variant, World, CAS,
};
use crate::ring_world::{key as ring_key, RingWorld, Variant as RingVariant, QUEUE, RING};

fn run_with(
    world: &World,
    limits: ModelCheckLimits,
    max_depth: Option<usize>,
    cancel: &Cancel,
) -> SafetyOutcome {
    let root = TestRoot::with_cancel(cancel);
    let RefinementOutcome { safety, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth,
            limits,
            retained: None,
        },
        &mut root.exec(),
    )
    .expect("the refinement is checked");
    safety
}

fn run(world: &World) -> SafetyOutcome {
    run_with(world, ModelCheckLimits::default(), None, &Cancel::new())
}

fn violated(outcome: SafetyOutcome) -> TemporalCounterexample<fsl_replay::ConcreteTransition> {
    let SafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the refinement is violated: {outcome:?}");
    };
    *counterexample
}

/// The operations of `counterexample`'s prefix, by name.
fn operations(
    counterexample: &TemporalCounterexample<fsl_replay::ConcreteTransition>,
) -> Result<Vec<String>, fsl_eval::simulation::ExpansionStop> {
    let names = [
        "beginA", "beginB", "commitA", "commitB", "retryA", "retryB", "peek",
    ];
    let identities = names
        .iter()
        .map(|name| {
            operation_identity_text(&key(CAS, &format!("Counter/{name}")))
                .map(|identity| (*name, identity))
        })
        .collect::<Result<Vec<_>, _>>()?;
    Ok(counterexample
        .prefix
        .iter()
        .map(|step| {
            identities
                .iter()
                .find(|(_, identity)| {
                    identity.as_str() == step
                        .transition
                        .application()
                        .expect("model step")
                        .operation()
                })
                .map(|(name, _)| (*name).to_owned())
                .expect("a step of the concrete model")
        })
        .collect())
}

/// FR-142-AC-1 (TC-547 step 1): `CasRefinesCounter` holds over 28 product
/// states.
#[trace("TC-547", "FR-142-AC-1")]
#[test]
fn the_compare_and_set_counter_holds_over_twenty_eight_states() {
    let SafetyOutcome::Holds { stats, .. } = run(&World::new(&cas_refines_counter())) else {
        panic!("the refinement holds");
    };
    assert_eq!(stats.product_states, 28);
}

/// FR-142-AC-2 (TC-547 step 2): the lost-update model is refuted at the
/// fourth step, and with both commit rows `-> any` at the sixth.
#[trace("TC-547", "FR-142-AC-2")]
#[test]
fn the_lost_update_is_refuted_at_its_first_failing_edge() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let counterexample = violated(run(&world));
    assert_eq!(
        operations(&counterexample)
            .unwrap_or_else(|stop| panic!("operation identity text stopped: {stop:?}")),
        ["beginA", "beginB", "commitA", "commitB"]
    );
    assert_eq!(counterexample.kind, CounterexampleKind::Formula);
    let Some(RefinementFailure::AbstractStepRejected {
        position,
        transition,
        cause,
    }) = counterexample.refinement
    else {
        panic!("an abstract step is rejected");
    };
    assert_eq!(position, 4);
    assert_eq!(cause, StepRejection::Postcondition);
    assert!(transition.receiver().is_some());

    let any = lost_update_refinement()
        .replace(
            "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitA -> any;",
        )
        .replace(
            "step Impl::Counter::commitB -> Spec::Counter::inc(self);",
            "step Impl::Counter::commitB -> any;",
        );
    let counterexample = violated(run(&World::with(Variant::LOST_UPDATE, &any)));
    assert_eq!(counterexample.prefix.len(), 6);
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::NoAbstractMatch { position: 6 })
    );
}

/// FR-142-AC-3 (TC-547 step 3): a concrete initial `value` of 1 is not an
/// abstract initial state, and `commitA -> stutter` changes the mapped value.
#[trace("TC-547", "FR-142-AC-3")]
#[test]
fn a_wrong_initial_state_and_a_changing_stutter_are_refuted() {
    let initial = World::with(
        Variant {
            concrete_value: 1,
            ..Variant::CAS
        },
        &cas_refines_counter(),
    );
    let counterexample = violated(run(&initial));
    assert!(counterexample.prefix.is_empty());
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::InitialNotAbstract { initial: 0 })
    );

    let stutter = mutated(
        &cas_refines_counter(),
        "step Impl::Counter::commitA -> Spec::Counter::inc(self);",
        "step Impl::Counter::commitA -> stutter;",
    );
    let counterexample = violated(run(&World::new(&stutter)));
    assert_eq!(
        operations(&counterexample)
            .unwrap_or_else(|stop| panic!("operation identity text stopped: {stop:?}")),
        ["beginA", "commitA"]
    );
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::StutterChanged { position: 2 })
    );
}

/// FR-142-AC-7 (TC-547 step 7): `max_states` 5 stops the run, `max_depth` 2
/// reaches its horizon, and a cancelled handle stops it.
#[trace("TC-547", "FR-142-AC-7")]
#[test]
fn a_limit_a_horizon_and_a_cancellation_end_the_run() {
    let world = World::new(&cas_refines_counter());
    let few = ModelCheckLimits {
        limits: ExplorationLimits {
            max_states: 5,
            ..ExplorationLimits::default()
        },
        ..ModelCheckLimits::default()
    };
    let SafetyOutcome::Stopped { cause, limit, .. } = run_with(&world, few, None, &Cancel::new())
    else {
        panic!("the run is stopped");
    };
    assert!(matches!(cause, IncompleteCause::ResourceExhausted));
    assert_eq!(
        limit,
        Some(ReachedLimit {
            limit: ModelCheckLimit::MaxStates,
            value: 5
        })
    );

    let SafetyOutcome::BoundReached { depth, .. } =
        run_with(&world, ModelCheckLimits::default(), Some(2), &Cancel::new())
    else {
        panic!("the horizon is reached");
    };
    assert_eq!(depth, 2);

    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let SafetyOutcome::Stopped { cause, limit, .. } = run_with(
        &world,
        ModelCheckLimits::default(),
        None,
        fixture.bounds().cancel(),
    ) else {
        panic!("the run is cancelled");
    };
    assert!(matches!(
        cause,
        IncompleteCause::Cancelled {
            source: CancelCause::Requested
        }
    ));
    assert_eq!(limit, None);
}

/// FR-142-AC-7 (TC-547 step 7): the outcome and the counterexample are a
/// function of the request.
#[trace("TC-547", "FR-142-AC-7")]
#[test]
fn the_same_request_gives_the_same_outcome() {
    let world = World::with(Variant::LOST_UPDATE, &lost_update_refinement());
    let first = run(&world);
    let second = run(&world);
    let (
        SafetyOutcome::Violated {
            counterexample: first_counterexample,
            stats: first_stats,
        },
        SafetyOutcome::Violated {
            counterexample: second_counterexample,
            stats: second_stats,
        },
    ) = (&first, &second)
    else {
        panic!("the same lost-update request violates: {first:?} / {second:?}");
    };
    assert_eq!(first_counterexample, second_counterexample);
    assert_eq!(first_stats, second_stats);
}

/// The safety half of the ring world `world`, under the default limits.
fn run_ring(world: &RingWorld) -> SafetyOutcome {
    let RefinementOutcome { safety, .. } = check_refinement(
        RefinementCheckRequest {
            concrete_protocol_binding: None,
            abstract_protocol_binding: None,
            fingerprint: None,
            spill_memory_ceiling_bytes: None,
            refinement: &world.refinement(),
            concrete: ModelSubject {
                simulation: world.concrete_request(),
                proof_bounds: Vec::new(),
            },
            abstract_package: world.package(),
            abstract_initial: vec![world.abstract_initial()].into(),
            max_depth: None,
            limits: ModelCheckLimits::default(),
            retained: None,
        },
        &mut TestRoot::new().exec(),
    )
    .expect("the refinement is checked");
    safety
}

/// FR-142-AC-6 (TC-547 step 6): `RingIsQueue` holds.
#[trace("TC-547", "FR-142-AC-6")]
#[test]
fn the_ring_buffer_refines_the_queue() {
    let SafetyOutcome::Holds { stats, .. } = run_ring(&RingWorld::new()) else {
        panic!("the refinement holds");
    };
    assert!(stats.product_states > 1);
}

/// FR-142-AC-6 (TC-547 step 6): with the broken `take` it is refuted at
/// `deq(r)`'s postcondition.
#[trace("TC-547", "FR-142-AC-6")]
#[test]
fn the_broken_take_is_refuted_at_the_dequeue_postcondition() {
    let world = RingWorld::variant(RingVariant {
        broken_take: true,
        ..RingVariant::default()
    });
    let counterexample = violated(run_ring(&world));
    let Some(RefinementFailure::AbstractStepRejected {
        transition, cause, ..
    }) = counterexample.refinement
    else {
        panic!("an abstract step is rejected");
    };
    assert_eq!(cause, StepRejection::Postcondition);
    assert_eq!(
        transition.operation(),
        operation_identity_text(&ring_key(QUEUE, "Queue/deq")).expect("a text")
    );
}

/// FR-142-AC-6 (TC-547 step 6): with FR-140-AC-3's `only` the refinement is
/// refuted at the first state with `size >= 1` in canonical order, as an
/// undefined evaluation naming that position, the `items` row and object `r`.
#[trace("TC-547", "FR-142-AC-6")]
#[test]
fn an_undefined_items_row_refutes_at_the_first_non_empty_queue() {
    let world = RingWorld::variant(RingVariant {
        only_ring: true,
        ..RingVariant::default()
    });
    let counterexample = violated(run_ring(&world));
    assert_eq!(counterexample.prefix.len(), 1);
    let row = MappingRowRef::Field {
        object_type: ring_key(QUEUE, "Queue"),
        field: ring_key(QUEUE, "Queue/items"),
    };
    assert_eq!(
        counterexample.refinement,
        Some(RefinementFailure::Undefined {
            position: 1,
            row: row.clone()
        })
    );
    let (node, origin, _) = world
        .package()
        .checker_record()
        .occurrences(fixture_bounds(), fixture_storage())
        .expect("the bounded occurrence order is available")
        .next()
        .expect("the package holds an occurrence");
    let claim = filament_semantic_value::provenance::OccurrenceKey::new(node, origin);
    let wire = fsl_replay::temporal_wire(&counterexample, None, Some(&claim))
        .expect("the failure is spelled");
    assert_eq!(wire["refinement_failure"]["kind"], "Undefined");
    assert_eq!(wire["refinement_failure"]["position"], "1");
    // The written failure validates against the pinned `RefinementFailure`,
    // whose `position` is a canonical decimal string (FSpec FR-379).
    let schema = crate::published_fspec::json("proposals/backend-provider-v1/schema.json");
    let definition = serde_json::json!({
        "$schema": schema["$schema"],
        "$defs": schema["$defs"],
        "$ref": "#/$defs/RefinementFailure",
    });
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&definition)
        .expect("the schema compiles");
    if let Err(errors) = compiled.validate(&wire["refinement_failure"]) {
        let errors: Vec<_> = errors.map(|error| error.to_string()).collect();
        panic!("the written refinement failure violates the schema: {errors:?}");
    }
    let row_text = wire["refinement_failure"]["row"]
        .as_str()
        .expect("FR-379's row is one string");
    assert!(row_text.starts_with("field "), "{row_text}");
    assert_eq!(wire["kind"]["type"], "undefined-evaluation");
    // FR-364's `where`: the claim is the locus and FR-379's row its own member.
    assert_eq!(
        wire["kind"]["where"]["row"],
        wire["refinement_failure"]["row"]
    );
    assert!(wire["kind"]["where"]["locus"]["node"].is_object());
    assert_eq!(
        wire["kind"]["where"]["locus"]["occurrence"],
        serde_json::json!({
            "role": claim.origin().role().to_string(),
            "ordinal": claim.origin().ordinal(),
        })
    );
    let CounterexampleKind::UndefinedEvaluation(evaluation) = counterexample.kind else {
        panic!("the kind is an undefined evaluation");
    };
    assert_eq!(evaluation.site.position, 1);
    assert_eq!(
        evaluation.site.locus,
        UndefinedLocus::Mapping(Box::new(MappingSite {
            row,
            object: Some(ObjectKey {
                population: ring_key(RING, "rings"),
                key: "r".to_owned(),
            }),
        }))
    );
}
