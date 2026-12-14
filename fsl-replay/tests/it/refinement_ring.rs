// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-140 and FR-141 (TC-545, TC-546, TC-555, TC-1086) over ADR-020 §8's
//! ring buffer refined to a queue.

use std::sync::Arc;

use filament_exact::{FieldValue, Integer, Value, ValueType};
use filament_semantic_value::catalog::UndefinedReason;
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{operation_identity_text, ModelSimState, ModelSystem};
use fsl_eval::simulation::TransitionSystem;
use fsl_eval::temporal::UndefinedCause;
use fsl_replay::refinement::{check_step, map_state};
use fsl_replay::{
    ConcreteStep, EvalFailure, HistoryValues, MappingFailure, MappingRowRef, RefinementFailure,
    RefinementPosition, StepArgument, StepRejection, StepVerdict, Taken, Undetermined,
};
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::trace;

use crate::ring_world::{
    boxed_refinement, holder_refinement, key, pair_refinement, parcel_refinement, ring_is_queue,
    ring_state, RingWorld, Variant, QUEUE, RING, UNLIMITED, ZERO,
};

fn integer(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

/// The abstract state with the queue `r` holding `items`.
fn queue_state(system: &ModelSystem<'_>, items: &[i64]) -> ModelState {
    let queue = key(QUEUE, "Queue");
    let field = system
        .fields_of(&queue)
        .and_then(|fields| fields.iter().find(|field| field.name == "items"))
        .expect("the queue declares items");
    let ValueType::Collection(declared) = &field.value_type else {
        panic!("items is a collection");
    };
    let items = filament_exact::from_admitted(
        (**declared).clone(),
        items.iter().map(|item| integer(*item)).collect(),
    );
    let object = Arc::new(fsl_semantics::model::state::StateObject {
        type_identity: queue,
        fields: std::collections::BTreeMap::from([(field.key.clone(), items)]),
    });
    ModelState {
        populations: std::collections::BTreeMap::from([(
            key(QUEUE, "queues"),
            Arc::new(std::collections::BTreeMap::from([(
                Arc::<str>::from("r"),
                object,
            )])),
        )]),
        extents: Vec::new(),
    }
}

/// FR-140-AC-2 (TC-545 step 2): at `head = 1`, `size = 2`, `s0.value = 0`,
/// `s1.value = 1` the mapped state holds one `Queue` with key `r` and
/// `items = [1, 0]`, and no object for either slot. FR-140-AC-10 (TC-1086
/// step 5): it lists no relationship extent.
#[trace("TC-545", "FR-140-AC-2")]
#[trace("TC-1086", "FR-140-AC-10")]
#[test]
fn the_slots_map_to_the_items_of_one_queue() {
    let world = RingWorld::new();
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &ring_state(&concrete, 1, 2, [0, 1]),
        &HistoryValues::default(),
    )
    .expect("the state maps");
    assert!(mapped.hidden.is_empty());
    assert_eq!(mapped.visible.populations.len(), 1);
    assert_eq!(
        mapped.visible.populations[&key(QUEUE, "queues")]
            .keys()
            .map(|key| key.as_ref())
            .collect::<Vec<_>>(),
        ["r"]
    );
    assert!(mapped.visible.extents.is_empty());
    assert_eq!(
        abstracted.state_key_of(&mapped.visible).expect("a key").0,
        abstracted
            .state_key_of(&queue_state(&abstracted, &[1, 0]))
            .expect("a key")
            .0
    );
}

/// FR-140-AC-19 (TC-545): a nested record field is reconstructed under its
/// abstract type and its reference keeps the referenced object key.
#[trace("TC-545", "FR-140-AC-19")]
#[test]
fn a_reference_inside_a_record_is_lifted_by_field_name() {
    let variant = Variant {
        boxed_reference: true,
        composite_two_targets: true,
        ..Variant::default()
    };
    let world = RingWorld::with(variant, &boxed_refinement());
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        concrete
            .initial_iter()
            .next()
            .expect("the concrete initial state exists")
            .expect("the concrete initial state is admitted")
            .state(),
        &HistoryValues::default(),
    )
    .expect("the state maps");
    let mapped_box =
        &mapped.visible.populations[&key(QUEUE, "queues")]["a"].fields[&key(QUEUE, "Queue/box")];
    let Value::Composite(box_value) = mapped_box else {
        panic!("the mapped field is a Box record");
    };
    let [FieldValue::Present(Value::Reference(target))] = box_value.slots() else {
        panic!("Box.target is the mapped reference");
    };
    let expected = abstracted
        .object_reference(&key(QUEUE, "Queue"), "b")
        .expect("the abstract target b exists");
    assert_eq!(target, &expected);
}

/// FR-140-AC-20 (TC-545): tuple positions retain their order and only the
/// reference position changes its model type.
#[trace("TC-545", "FR-140-AC-20")]
#[test]
fn a_reference_inside_a_tuple_is_lifted_by_position() {
    let variant = Variant {
        tuple_reference: true,
        ..Variant::default()
    };
    let world = RingWorld::with(variant, &pair_refinement());
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &ring_state(&concrete, 0, 0, [0, 0]),
        &HistoryValues::default(),
    )
    .expect("the state maps");
    let Value::Composite(pair) =
        &mapped.visible.populations[&key(QUEUE, "queues")]["r"].fields[&key(QUEUE, "Queue/pair")]
    else {
        panic!("the mapped field is a Pair tuple");
    };
    let [FieldValue::Present(Value::Reference(target)), FieldValue::Present(Value::Boolean(true))] =
        pair.slots()
    else {
        panic!("Pair keeps its Boolean and lifts only position 0");
    };
    let expected = abstracted
        .object_reference(&key(QUEUE, "Queue"), "r")
        .expect("the abstract target exists");
    assert_eq!(target, &expected);
}

/// FR-140-AC-21 (TC-545): the active union tag is retained while its
/// positional reference payload is lifted.
#[trace("TC-545", "FR-140-AC-21")]
#[test]
fn an_active_union_payload_reference_is_lifted_under_its_tag() {
    let variant = Variant {
        union_reference: true,
        ..Variant::default()
    };
    let world = RingWorld::with(variant, &holder_refinement());
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &ring_state(&concrete, 0, 0, [0, 0]),
        &HistoryValues::default(),
    )
    .expect("the state maps");
    let Value::Union(holder) =
        &mapped.visible.populations[&key(QUEUE, "queues")]["r"].fields[&key(QUEUE, "Queue/holder")]
    else {
        panic!("the mapped field is a Holder union");
    };
    assert_eq!(holder.member().identifier(), "Has");
    let [Value::Reference(target)] = holder.payload() else {
        panic!("Has keeps its lifted reference payload");
    };
    let expected = abstracted
        .object_reference(&key(QUEUE, "Queue"), "r")
        .expect("the abstract target exists");
    assert_eq!(target, &expected);

    let ValueType::Composite(holder_type) = &concrete
        .fields_of(&key(RING, "Ring"))
        .and_then(|fields| fields.iter().find(|field| field.name == "holder"))
        .expect("Ring.holder")
        .value_type
    else {
        panic!("Ring.holder is a union");
    };
    let empty = filament_exact::UnionValue::from_admitted(
        filament_exact::UnionMember::from_admitted(holder_type.clone(), "Empty")
            .expect("the Empty tag is admitted"),
        Vec::new(),
    );
    let mut concrete_state = ring_state(&concrete, 0, 0, [0, 0]);
    concrete_state
        .object_mut(&key(RING, "rings"), "r")
        .expect("the Ring object")
        .fields
        .insert(key(RING, "Ring/holder"), empty);
    let mapped_empty = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &concrete_state,
        &HistoryValues::default(),
    )
    .expect("the Empty state maps");
    let Value::Union(empty) = &mapped_empty.visible.populations[&key(QUEUE, "queues")]["r"].fields
        [&key(QUEUE, "Queue/holder")]
    else {
        panic!("the mapped Empty value is a Holder union");
    };
    assert_eq!(empty.member().identifier(), "Empty");
    assert!(empty.payload().is_empty(), "Empty has no payload");
}

/// FR-140-AC-22 (TC-545): the record name, sequence order, and option
/// presence survive while the nested reference is lifted.
#[trace("TC-545", "FR-140-AC-22")]
#[test]
fn nested_sequence_options_and_references_are_preserved_by_map_state() {
    let variant = Variant {
        parcel_reference: true,
        composite_two_targets: true,
        ..Variant::default()
    };
    let world = RingWorld::with(variant, &parcel_refinement());
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        concrete
            .initial_iter()
            .next()
            .expect("the concrete initial state exists")
            .expect("the concrete initial state is admitted")
            .state(),
        &HistoryValues::default(),
    )
    .expect("the state maps");
    let Value::Composite(parcel) =
        &mapped.visible.populations[&key(QUEUE, "queues")]["a"].fields[&key(QUEUE, "Queue/parcel")]
    else {
        panic!("the mapped field is a Parcel record");
    };
    let [FieldValue::Present(Value::Collection(owners))] = parcel.slots() else {
        panic!("Parcel.owners is retained as a collection");
    };
    let [Value::Option(some), Value::Option(none)] = owners.elements() else {
        panic!("the sequence preserves its two option positions");
    };
    let Value::Reference(target) = some.payload().expect("the first option is present") else {
        panic!("Some contains the lifted reference");
    };
    assert!(none.payload().is_none(), "the second option stays None");
    let expected = abstracted
        .object_reference(&key(QUEUE, "Queue"), "b")
        .expect("the abstract target b exists");
    assert_eq!(target, &expected);
}

/// FR-140-AC-3 (TC-545 step 3) and FR-140-AC-9 (TC-1086 step 4): with the
/// `only` condition `s.ring = self` the `items` row is undefined wherever the
/// queue is not empty, with reason `only-not-one`.
#[trace("TC-545", "FR-140-AC-3")]
#[trace("TC-1086", "FR-140-AC-9")]
#[test]
fn an_only_that_finds_two_objects_is_undefined() {
    let world = RingWorld::variant(Variant {
        only_ring: true,
        ..Variant::default()
    });
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    for (head, size) in [(0, 1), (1, 2), (0, 2), (1, 1)] {
        let Err(MappingFailure::Undefined { row, object, cause }) = map_state(
            &world.refinement(),
            &concrete,
            &abstracted,
            &ring_state(&concrete, head, size, [0, 1]),
            &HistoryValues::default(),
        ) else {
            panic!("the mapping is undefined at {head}, {size}");
        };
        assert_eq!(
            row,
            MappingRowRef::Field {
                object_type: key(QUEUE, "Queue"),
                field: key(QUEUE, "Queue/items"),
            }
        );
        assert_eq!(object.expect("an object").key, "r");
        let UndefinedCause::Family(record) = *cause else {
            panic!("the cause is a family record");
        };
        assert_eq!(record.reason, UndefinedReason::OnlyNotOne);
    }
    assert!(map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &ring_state(&concrete, 1, 0, [0, 1]),
        &HistoryValues::default(),
    )
    .is_ok());
}

/// FR-140-AC-5 (TC-555 step 1): with a per-evaluation meter budget of zero
/// the `items` row is incomplete, so the mapping is undetermined at the row
/// and object `r`.
#[trace("TC-555", "FR-140-AC-5")]
#[test]
fn an_incomplete_items_row_leaves_the_mapping_undetermined() {
    let world = RingWorld::new();
    let concrete = world.concrete_system(ZERO);
    let abstracted = world.abstract_system(UNLIMITED);
    let Err(MappingFailure::Undetermined(undetermined)) = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &ring_state(&concrete, 1, 2, [0, 1]),
        &HistoryValues::default(),
    ) else {
        panic!("the mapping is undetermined");
    };
    assert_eq!(
        undetermined.row,
        MappingRowRef::Field {
            object_type: key(QUEUE, "Queue"),
            field: key(QUEUE, "Queue/items"),
        }
    );
    assert_eq!(undetermined.object.expect("an object").key, "r");
    assert!(
        matches!(undetermined.cause, EvalFailure::Evaluation(_)),
        "{:?}",
        undetermined.cause
    );
}

/// The concrete transition `operation` takes `pre` to `post`, with the state
/// it reaches.
fn step(
    system: &ModelSystem<'_>,
    pre: &ModelState,
    operation: &str,
    post: &ModelState,
) -> (ModelTransition, ModelSimState) {
    let text = operation_identity_text(&key(RING, &format!("Slot/{operation}")))
        .expect("an identity text");
    let wanted = system.state_key_of(post).expect("a key").0;
    system
        .expand_state(pre)
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(transition, reached)| {
            transition.operation() == text
                && system.state_key_of(reached.state()).expect("a key").0 == wanted
        })
        .unwrap_or_else(|| panic!("{operation} does not take the state to the other"))
}

fn position(world: &RingWorld, concrete: &ModelState) -> RefinementPosition {
    let mapped = map_state(
        &world.refinement(),
        &world.concrete_system(UNLIMITED),
        &world.abstract_system(UNLIMITED),
        concrete,
        &HistoryValues::default(),
    )
    .expect("the state maps");
    RefinementPosition {
        concrete_protocol: None,
        concrete: concrete.clone(),
        history: HistoryValues::default(),
        abstract_states: vec![mapped.visible],
        candidate_clock_blocks: vec![0],
        abstract_protocol_states: Vec::new(),
    }
}

/// `check_step` on `operation` from `pre` to `post` at position 1, with the
/// concrete system `concrete`.
fn verdict_with(
    world: &RingWorld,
    concrete: &ModelSystem<'_>,
    abstracted: &ModelSystem<'_>,
    pre: &ModelState,
    operation: &str,
    post: &ModelState,
) -> StepVerdict {
    let (transition, reached) = step(&world.concrete_system(UNLIMITED), pre, operation, post);
    check_step(
        &world.refinement(),
        concrete,
        abstracted,
        &position(world, pre),
        &ConcreteStep {
            position: 1,
            transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
            post: &reached,
        },
    )
    .verdict
}

fn verdict(world: &RingWorld, pre: &ModelState, operation: &str, post: &ModelState) -> StepVerdict {
    verdict_with(
        world,
        &world.concrete_system(UNLIMITED),
        &world.abstract_system(UNLIMITED),
        pre,
        operation,
        post,
    )
}

/// FR-140-AC-19..22: the evaluator accepts concrete `put` steps when mapping
/// a state that carries each composite reference shape; the abstract action
/// stutters because this fixture deliberately hides slot values.
#[trace(
    "TC-545",
    "FR-140-AC-19",
    "FR-140-AC-20",
    "FR-140-AC-21",
    "FR-140-AC-22"
)]
#[test]
fn composite_reference_lifting_survives_evaluated_steps() {
    for (name, variant, authored) in [
        (
            "Box",
            Variant {
                boxed_reference: true,
                ..Variant::default()
            },
            boxed_refinement(),
        ),
        (
            "Pair",
            Variant {
                tuple_reference: true,
                ..Variant::default()
            },
            pair_refinement(),
        ),
        (
            "Holder",
            Variant {
                union_reference: true,
                ..Variant::default()
            },
            holder_refinement(),
        ),
        (
            "Parcel",
            Variant {
                parcel_reference: true,
                ..Variant::default()
            },
            parcel_refinement(),
        ),
    ] {
        let refinement = authored
            .replace("Q::Queue::enq(self.ring, x)", "stutter")
            .replace("Q::Queue::deq(self.ring)", "stutter");
        let world = RingWorld::with(variant, &refinement);
        let concrete = world.concrete_system(UNLIMITED);
        let abstracted = world.abstract_system(UNLIMITED);
        let pre = ring_state(&concrete, 0, 0, [0, 0]);
        let operation =
            operation_identity_text(&key(RING, "Slot/put")).expect("the put operation identity");
        let (transition, reached) = concrete
            .expand_state(&pre)
            .expect("the pair-bearing Ring state expands")
            .successors
            .into_iter()
            .find(|(transition, _)| transition.operation() == operation)
            .unwrap_or_else(|| panic!("{name}: put is enabled"));
        let result = check_step(
            &world.refinement(),
            &concrete,
            &abstracted,
            &position(&world, &pre),
            &ConcreteStep {
                position: 1,
                transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
                post: &reached,
            },
        );
        assert!(
            matches!(result.verdict, StepVerdict::Passes { .. }),
            "{name}: {:?}",
            result.verdict
        );
    }
}

/// The one abstract transition `operation` takes the abstract `pre` to
/// `post`, as the abstract system's own expansion names it.
fn abstract_transition(
    system: &ModelSystem<'_>,
    pre: &[i64],
    operation: &str,
    post: &[i64],
) -> ModelTransition {
    let wanted = system
        .state_key_of(&queue_state(system, post))
        .expect("a key")
        .0;
    let text = operation_identity_text(&key(QUEUE, &format!("Queue/{operation}")))
        .expect("an identity text");
    system
        .expand_state(&queue_state(system, pre))
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(transition, reached)| {
            transition.operation() == text
                && system.state_key_of(reached.state()).expect("a key").0 == wanted
        })
        .map(|(transition, _)| transition)
        .expect("the abstract transition exists")
}

/// FR-141-AC-3 (TC-546 step 3): `take` from `head = 1`, `size = 2`,
/// `s0.value = 0`, `s1.value = 1`, returning 1, passes RS-4 as `deq(r)` with
/// the result bound.
#[trace("TC-546", "FR-141-AC-3")]
#[test]
fn a_take_that_returns_the_first_item_passes_as_a_dequeue() {
    let world = RingWorld::new();
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let StepVerdict::Passes { taken, .. } = verdict(
        &world,
        &ring_state(&concrete, 1, 2, [0, 1]),
        "take",
        &ring_state(&concrete, 0, 1, [0, 1]),
    ) else {
        panic!("the take passes");
    };
    assert_eq!(
        *taken,
        Taken::Abstract(vec![abstract_transition(&abstracted, &[1, 0], "deq", &[0])])
    );
}

/// FR-141-AC-3 (TC-546 step 3): the broken `take`, which returns the slot
/// after the head, returns 0 from the same state and fails `deq(r)`'s
/// postcondition.
#[trace("TC-546", "FR-141-AC-3")]
#[test]
fn a_take_that_returns_the_second_item_fails_the_dequeue_postcondition() {
    let world = RingWorld::variant(Variant {
        broken_take: true,
        ..Variant::default()
    });
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let StepVerdict::Fails(failure) = verdict(
        &world,
        &ring_state(&concrete, 1, 2, [0, 1]),
        "take",
        &ring_state(&concrete, 0, 1, [0, 1]),
    ) else {
        panic!("the take fails");
    };
    assert_eq!(
        *failure,
        RefinementFailure::AbstractStepRejected {
            position: 1,
            transition: abstract_transition(&abstracted, &[1, 0], "deq", &[0]),
            cause: StepRejection::Postcondition,
        }
    );
}

/// FR-141-AC-3 (TC-546 step 3): with `put -> enq(self.ring, _)`, `put(1)`
/// from the empty queue passes with `enq(r, 1)` only, the `_` argument
/// ranging over its domain.
#[trace("TC-546", "FR-141-AC-3")]
#[test]
fn an_any_argument_ranges_over_its_domain_and_only_the_value_put_passes() {
    let refinement = ring_is_queue(
        "items = seq(i in 0 .. self.size - 1: only(s in R::slots where s.ring = self and s.index + 0 = (self.head + i) mod 2: s.value));",
    )
    .replace("enq(self.ring, x)", "enq(self.ring, _)");
    let world = RingWorld::with(Variant::default(), &refinement);
    let concrete = world.concrete_system(UNLIMITED);
    let abstracted = world.abstract_system(UNLIMITED);
    let StepVerdict::Passes { taken, .. } = verdict(
        &world,
        &ring_state(&concrete, 0, 0, [0, 0]),
        "put",
        &ring_state(&concrete, 0, 1, [1, 0]),
    ) else {
        panic!("the put passes");
    };
    assert_eq!(
        *taken,
        Taken::Abstract(vec![abstract_transition(&abstracted, &[], "enq", &[1])])
    );
}

/// FR-141-AC-7 (TC-555 step 2): over the row `put -> enq(self.ring,
/// g(self.index))`, `put(1)` with receiver `s0` (index 0) from the empty
/// queue is undefined at the step-row argument, cause `division-by-zero`;
/// with receiver `s1` the argument is `g(1)`, which is defined.
#[trace("TC-555", "FR-141-AC-7")]
#[test]
fn an_undefined_step_row_argument_is_undefined() {
    let items = "items = seq(i in 0 .. self.size - 1: only(s in R::slots where s.ring = self and s.index + 0 = (self.head + i) mod 2: s.value));";
    let refinement = format!(
        "function g using v(i: Int[0, 1]): Int[0, 1] pure {{ if 1 mod i = 0 then 0 else 1 }}\n{}",
        ring_is_queue(items).replace("enq(self.ring, x)", "enq(self.ring, g(self.index))")
    );
    let world = RingWorld::with_mode(
        filament_semantic_value::checking::CheckMode::Kernel,
        Variant::default(),
        &refinement,
    );
    let concrete = world.concrete_system(UNLIMITED);
    let StepVerdict::Undefined(undefined) = verdict(
        &world,
        &ring_state(&concrete, 0, 0, [0, 0]),
        "put",
        &ring_state(&concrete, 0, 1, [1, 0]),
    ) else {
        panic!("the argument is undefined");
    };
    assert_eq!(undefined.site.position, 1);
    assert_eq!(
        undefined.site.locus,
        fsl_replay::UndefinedLocus::Mapping(Box::new(fsl_replay::MappingSite {
            row: MappingRowRef::Argument {
                operation: key(RING, "Slot/put"),
                argument: StepArgument::Parameter(0),
            },
            object: Some(fsl_replay::ObjectKey {
                population: key(RING, "slots"),
                key: "s0".to_owned(),
            }),
        }))
    );
}

/// FR-141-AC-7 (TC-555 step 2): with receiver `s1` (index 1) the argument is
/// `g(1)` = 0, which is defined; the step then fails the postcondition of
/// `enq(r, 0)`, since `put(1)` wrote 1.
#[trace("TC-555", "FR-141-AC-7")]
#[test]
fn a_defined_step_row_argument_is_judged_against_the_post_state() {
    let items = "items = seq(i in 0 .. self.size - 1: only(s in R::slots where s.ring = self and s.index + 0 = (self.head + i) mod 2: s.value));";
    let refinement = format!(
        "function g using v(i: Int[0, 1]): Int[0, 1] pure {{ if 1 mod i = 0 then 0 else 1 }}\n{}",
        ring_is_queue(items).replace("enq(self.ring, x)", "enq(self.ring, g(self.index))")
    );
    let world = RingWorld::with_mode(
        filament_semantic_value::checking::CheckMode::Kernel,
        Variant::default(),
        &refinement,
    );
    let concrete = world.concrete_system(UNLIMITED);
    let StepVerdict::Fails(failure) = verdict(
        &world,
        &ring_state(&concrete, 1, 0, [0, 0]),
        "put",
        &ring_state(&concrete, 1, 1, [0, 1]),
    ) else {
        panic!("the step fails the abstract postcondition");
    };
    let RefinementFailure::AbstractStepRejected { cause, .. } = *failure else {
        panic!("the failure is an abstract step rejection");
    };
    assert_eq!(cause, StepRejection::Postcondition);
}

/// FR-141-AC-7 (TC-555 step 2): with the original rows and an evaluation
/// budget that admits no charge, the step-row argument `self.ring` is
/// incomplete, so the step is undetermined at the argument.
#[trace("TC-555", "FR-141-AC-7")]
#[test]
fn an_incomplete_step_row_argument_is_undetermined() {
    let world = RingWorld::new();
    let concrete = world.concrete_system(UNLIMITED);
    let starved = world.concrete_system(ZERO);
    let StepVerdict::Undetermined(Undetermined::Mapping(undetermined)) = verdict_with(
        &world,
        &starved,
        &world.abstract_system(UNLIMITED),
        &ring_state(&concrete, 0, 0, [0, 0]),
        "put",
        &ring_state(&concrete, 0, 1, [1, 0]),
    ) else {
        panic!("the step is undetermined");
    };
    assert_eq!(
        undetermined.row,
        MappingRowRef::Argument {
            operation: key(RING, "Slot/put"),
            argument: StepArgument::Receiver,
        }
    );
}

/// FR-142 (TC-547): an abstract system with zero `work_units` and every other
/// accounting limit at its default stops the step check with `Stopped`, not a
/// fault: `take` from `head = 1`, `size = 2` exhausts `deq`'s precondition.
#[trace("TC-547")]
#[test]
fn an_exhausted_abstract_meter_stops_the_step_check() {
    let world = RingWorld::new();
    let concrete = world.concrete_system(UNLIMITED);
    let starved = world.abstract_system(fsl_replay::spine::default_accounting(0));
    let verdict = verdict_with(
        &world,
        &concrete,
        &starved,
        &ring_state(&concrete, 1, 2, [0, 1]),
        "take",
        &ring_state(&concrete, 0, 1, [0, 1]),
    );
    let StepVerdict::Stopped(reached) = verdict else {
        panic!("the check stops: {verdict:?}");
    };
    assert_eq!(
        reached.limit,
        fsl_replay::ModelCheckLimit::EvaluationMeter {
            counter: filament_exact::LimitKind::WorkUnits
        }
    );
}
