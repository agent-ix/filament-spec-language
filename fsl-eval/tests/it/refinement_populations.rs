// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-139 (TC-544): the population-valued forms of a refinement row,
//! evaluated through the one clause evaluator over a concrete state of
//! ADR-020 §8's ring buffer (`tests/support/ring_queue.rs`).

use crate::support::route;
use std::sync::Arc;

use std::collections::BTreeMap;

use filament_checked::model::refinement::{CheckedRefinement, PopulationValue};
use filament_eval::Evaluation;
use filament_eval::{FamilyOutcome, FamilyResult};
use filament_exact::{Integer, IntegerInterval, ObjectReference, Outcome, Value, ValueType};
use filament_semantic_value::catalog::UndefinedReason;
use fsl_eval::value::evaluate_refinement_row;
use fsl_foundation::Code;
use fsl_package::CheckedPackage;
use fsl_semantics::model::accounting::ModelNormalizationLimits;
use fsl_semantics::model::object_environment::{ObjectEnvironment, ObservedRead, ReadLog};
use fsl_semantics::model::observation::{declared_type_universe_for, DocumentRef};
use fsl_semantics::model::state::{ModelState, StateModel, StateObject};
use ix_trace_rs::trace;

use crate::ring_queue;
mod evaluator_closure_cases;

use ring_queue::{
    all_rows, check_over, checked, checked_over, key, node, queue_spec, ranged, ring_is_queue,
    Checked, QUEUE, RING,
};

/// The index of each `Queue` field row, in `all_rows` order.
const ITEMS: usize = 0;
const USED: usize = 1;
const BUSY: usize = 2;
const CELLS: usize = 3;
const LONE: usize = 4;
const GHOST: usize = 5;
const SOLID: usize = 6;
const TOTAL: usize = 7;

fn integer(value: i64) -> Value {
    Value::Integer(Integer::from(value))
}

struct World {
    package: CheckedPackage,
    packages: fsl_semantics::model::intake::ModelPackageInput,
}

impl World {
    fn new() -> Self {
        Self::of(checked(&ring_is_queue(&all_rows())))
    }

    fn of(Checked { graph, packages }: Checked) -> Self {
        Self {
            package: CheckedPackage::link(graph),
            packages,
        }
    }

    fn admit_universes(
        &self,
        universes: &BTreeMap<filament_checked::key::DeclarationKey, u64>,
    ) -> Result<(), Vec<fsl_semantics::check::RefinementRefusal>> {
        let [facts] = self.package.checker_record().refinement_facts() else {
            panic!("one refinement");
        };
        fsl_semantics::source::admit_universes(
            self.refinement(),
            facts,
            universes,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the route bounds admit the universes")
    }

    fn refinement(&self) -> &CheckedRefinement {
        let [refinement] = self.package.checked().refinements() else {
            panic!("one refinement");
        };
        refinement
    }

    fn reference(&self, object_type: &str, object: &str) -> ObjectReference {
        let (effective, universe) = declared_type_universe_for(
            self.package.checked().model_selections(),
            &self.packages,
            ModelNormalizationLimits::default(),
            &key(RING, object_type),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the universe derives")
        .expect("the type is declared");
        crate::object_reference(universe, effective, crate::object_id(object))
    }

    /// The state with the ring `r` at `head` holding `size` items, and the
    /// slots `s0` and `s1` (indices 0 and 1) holding `values`.
    fn state(&self, head: i64, size: i64, values: [i64; 2]) -> ModelState {
        self.state_keyed(head, size, values, ["s0", "s1"])
    }

    /// [`Self::state`] with the slots' keys `keys`.
    fn state_keyed(&self, head: i64, size: i64, values: [i64; 2], keys: [&str; 2]) -> ModelState {
        let ring = |field: &str| key(RING, &format!("Ring/{field}"));
        let slot = |field: &str| key(RING, &format!("Slot/{field}"));
        let rings = BTreeMap::from([(
            Arc::<str>::from("r"),
            Arc::new(StateObject {
                type_identity: key(RING, "Ring"),
                fields: BTreeMap::from([
                    (ring("head"), crate::boxed(integer(head))),
                    (ring("size"), crate::boxed(integer(size))),
                ]),
            }),
        )]);
        let slots = values
            .iter()
            .enumerate()
            .map(|(index, value)| {
                (
                    Arc::<str>::from(keys[index]),
                    Arc::new(StateObject {
                        type_identity: key(RING, "Slot"),
                        fields: BTreeMap::from([
                            (
                                slot("ring"),
                                crate::boxed(Value::Reference(self.reference("Ring", "r"))),
                            ),
                            (
                                slot("index"),
                                crate::boxed(integer(i64::try_from(index).expect("an index"))),
                            ),
                            (slot("value"), crate::boxed(integer(*value))),
                        ]),
                    }),
                )
            })
            .collect();
        ModelState {
            populations: BTreeMap::from([
                (key(RING, "rings"), Arc::new(rings)),
                (key(RING, "slots"), Arc::new(slots)),
            ]),
            extents: Vec::new(),
        }
    }

    fn observe(&self, state: &ModelState) -> ObjectEnvironment {
        let graph = &self.package.checked();
        StateModel::new(
            graph.model_selections(),
            crate::kernel::built(
                graph
                    .scope()
                    .types()
                    .checked_copy(&crate::kernel::bounds(), &crate::kernel::storage()),
            ),
            &self.packages,
            ModelNormalizationLimits::default(),
            &crate::kernel::bounds(),
            &crate::kernel::storage(),
        )
        .expect("model views")
        .observation(
            state,
            DocumentRef {
                authority: "test".to_owned(),
                identity: "state".to_owned(),
            },
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("the state observes")
        .environment
    }

    /// The `Queue` field row `index` evaluated at `state` for the ring `r`.
    fn evaluate(
        &self,
        state: &ModelState,
        index: usize,
        meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Evaluation {
        let [queue, _cell] = self.refinement().objects() else {
            panic!("the queue and the cell rows");
        };
        evaluate_refinement_row(
            &self.package,
            queue.fields()[index].expression(),
            &self.observe(state),
            vec![Value::Reference(self.reference("Ring", "r"))],
            meter,
        )
        .expect("the row evaluates")
    }

    fn value(&self, state: &ModelState, index: usize) -> Value {
        let meter_bounds = route::bounds();
        let mut meter = route::root(&meter_bounds);
        match self.evaluate(state, index, &mut meter).outcome {
            FamilyOutcome::Evaluated(Outcome::Completed(value)) => value,
            other => panic!("row {index} completes: {other:?}"),
        }
    }
}

/// The elements of the collection `value`, rendered.
fn elements(value: &Value) -> Vec<String> {
    let Value::Collection(collection) = value else {
        panic!("a collection: {value:?}");
    };
    collection.elements().iter().map(render).collect()
}

/// `value`, rendered: `Value` has no equality of its own.
fn render(value: &Value) -> String {
    crate::support::kernel::value_text(value)
}

/// FR-139-AC-3 (TC-544 step 3): at the state `head = 1`, `size = 2`,
/// `s0.value = 0`, `s1.value = 1`, `items` evaluates to `[1, 0]`; at `head =
/// 0`, `size = 0` it evaluates to `[]`; `count(s in R::slots where s.ring =
/// self)` evaluates to 2 and `all(s in R::slots where s.value = 1)` to
/// `false`.
#[trace(
    "TC-544",
    "FR-139-AC-3",
    "FSpec-TC-311",
    "FSpec-FR-376-AC-1",
    "FSpec-FR-376-AC-2",
    "FSpec-FR-376-AC-3"
)]
#[test]
fn the_ring_rows_evaluate_over_the_slots_in_the_observed_state() {
    let world = World::new();
    let full = world.state(1, 2, [0, 1]);
    assert_eq!(
        elements(&world.value(&full, ITEMS)),
        [render(&integer(1)), render(&integer(0))]
    );
    assert!(elements(&world.value(&world.state(0, 0, [0, 1]), ITEMS)).is_empty());
    assert_eq!(render(&world.value(&full, USED)), render(&integer(2)));
    assert_eq!(
        render(&world.value(&full, BUSY)),
        render(&Value::Boolean(true))
    );
    assert_eq!(
        render(&world.value(&world.state(0, 0, [0, 0]), BUSY)),
        render(&Value::Boolean(false))
    );
    assert_eq!(
        render(&world.value(&full, SOLID)),
        render(&Value::Boolean(false))
    );
    assert_eq!(
        render(&world.value(&world.state(0, 0, [1, 1]), SOLID)),
        render(&Value::Boolean(true))
    );
}

/// FR-139-AC-3, FSpec FR-376-AC-5: renaming the slot keys leaves every
/// mapped value unchanged, since no form orders the slots by identity.
#[trace("TC-544", "FSpec-TC-311", "FSpec-FR-376-AC-5")]
#[test]
fn renaming_the_slot_keys_leaves_every_mapped_value_unchanged() {
    let world = World::new();
    let renamed = world.state_keyed(1, 2, [0, 1], ["zeta", "alpha"]);
    // `alpha` now holds index 1 and value 1, `zeta` index 0 and value 0.
    let original = world.state(1, 2, [0, 1]);
    for row in [ITEMS, USED, SOLID] {
        assert_eq!(
            render(&world.value(&renamed, row)),
            render(&world.value(&original, row))
        );
    }
}

/// FR-139 behavior: a population name evaluates to the objects of that
/// population in the observed state, in ascending key order.
#[trace("TC-544")]
#[test]
fn a_population_name_evaluates_to_its_objects_in_ascending_key_order() {
    let world = World::new();
    let value = world.value(&world.state(0, 0, [0, 1]), CELLS);
    assert_eq!(
        elements(&value),
        [
            render(&Value::Reference(world.reference("Slot", "s0"))),
            render(&Value::Reference(world.reference("Slot", "s1"))),
        ]
    );
}

/// FR-139 behavior: the evaluation records the membership it read.
#[trace("TC-544")]
#[test]
fn a_form_records_each_object_it_reads() {
    let world = World::new();
    let state = world.state(1, 2, [0, 1]);

    let log = ReadLog::new();
    let environment = world.observe(&state).with_read_log(log.clone());
    let [queue, _cell] = world.refinement().objects() else {
        panic!("the queue and the cell rows");
    };
    evaluate_refinement_row(
        &world.package,
        queue.fields()[USED].expression(),
        &environment,
        vec![Value::Reference(world.reference("Ring", "r"))],
        &mut route::root(&route::bounds()),
    )
    .expect("the row evaluates");
    assert!(
        log.reads().iter().any(|read| matches!(
            read,
            ObservedRead::Membership { population, object: None, .. }
                if population == &key(RING, "slots")
        )),
        "{:?}",
        log.reads()
    );
}

/// The undefined reason and payload of `row` at `state`.
fn undefined(
    world: &World,
    state: &ModelState,
    row: usize,
) -> (UndefinedReason, BTreeMap<&'static str, String>) {
    let meter_bounds = route::bounds();
    let mut meter = route::root(&meter_bounds);
    match world.evaluate(state, row, &mut meter).outcome {
        FamilyOutcome::FamilyEvaluated(FamilyResult::Undefined(cause)) => {
            let record = cause.undefined_record();
            (record.reason, record.fields)
        }
        other => panic!("row {row} is undefined: {other:?}"),
    }
}

/// FR-139-AC-4 (TC-544 step 4): `only(s in R::slots where s.ring = self:
/// s.value)` is undefined at every state of the fixture (two slots satisfy
/// it), and `only(s in R::slots where s.ring = self and s.index = self.head +
/// 2: s.value)` is undefined (no slot satisfies it). FR-139-AC-7 (TC-544):
/// each carries an `UndefinedRecord` with reason `only-not-one`, for two
/// objects and for none.
#[trace(
    "TC-544",
    "FR-139-AC-4",
    "FR-139-AC-7",
    "FR-998-AC-2",
    "FSpec-TC-311",
    "FSpec-FR-376-AC-3"
)]
#[test]
fn only_is_undefined_for_no_object_and_for_several() {
    let world = World::new();
    for state in [world.state(1, 2, [0, 1]), world.state(0, 0, [1, 1])] {
        for (row, enclosing_row) in [(LONE, "Q::Queue.lone"), (GHOST, "Q::Queue.ghost")] {
            let (reason, fields) = undefined(&world, &state, row);
            assert_eq!(reason, UndefinedReason::OnlyNotOne);
            assert_eq!(
                fields.keys().copied().collect::<Vec<_>>(),
                ["locus", "population", "row"]
            );
            assert_eq!(fields["population"], key(RING, "slots").node);
            assert_eq!(fields["row"], enclosing_row);
            assert_eq!(fields["locus"], format!("{enclosing_row}#root"));
            assert!(!fields.contains_key("found"));
        }
    }
}

/// FR-998-AC-2: when no population object matches the `only` condition, the
/// result is undefined with the catalogued `only-not-one` reason.
#[trace("TC-544", "FR-998-AC-2", "FSpec-FR-376-AC-3")]
#[test]
fn only_over_a_population_with_no_matches_is_undefined() {
    let world = World::new();
    let state = world.state(0, 0, [1, 1]);
    let (reason, fields) = undefined(&world, &state, GHOST);
    assert_eq!(reason, UndefinedReason::OnlyNotOne);
    assert_eq!(
        fields.keys().copied().collect::<Vec<_>>(),
        ["locus", "population", "row"]
    );
    assert_eq!(fields["population"], key(RING, "slots").node);
    assert_eq!(fields["row"], "Q::Queue.ghost");
    assert_eq!(fields["locus"], "Q::Queue.ghost#root");
    assert!(!fields.contains_key("found"));
}

/// FR-139 (`sum`): `sum(s in R::slots where s.ring = self: s.value)` is the
/// sum over the slots passing the condition.
#[trace("TC-544", "FSpec-TC-311", "FSpec-FR-376-AC-1")]
#[test]
fn a_sum_adds_the_matching_objects() {
    let world = World::new();
    let state = world.state(1, 2, [0, 1]);
    assert_eq!(render(&world.value(&state, TOTAL)), render(&integer(1)));
}

/// The abstract package of the fixture with `Queue.total` typed `Int[lower,
/// upper]`.
fn queue_with_total(lower: u32, upper: u32) -> Vec<u8> {
    let mut document: serde_json::Value =
        serde_json::from_slice(&queue_spec()).expect("a document");
    let range = format!("Range{lower}To{upper}");
    let types = document["types"].as_array_mut().expect("types");
    types.push(ranged(QUEUE, &range, lower, upper));
    let queue = types
        .iter_mut()
        .find(|declared| declared["identity"] == node(QUEUE, "Queue"))
        .expect("the queue");
    let total = queue["fields"]
        .as_array_mut()
        .expect("fields")
        .iter_mut()
        .find(|field| field["name"] == "total")
        .expect("the total field");
    total["typeRef"] = serde_json::Value::String(node(QUEUE, &range));
    document.to_string().into_bytes()
}

/// `RingIsQueue`'s rows with `total` summing `s.value + 1`.
fn shifted_sum_rows() -> String {
    let rows = all_rows();
    let from = "total = sum(s in R::slots where s.ring = self: s.value);";
    assert_eq!(rows.matches(from).count(), 1);
    rows.replace(
        from,
        "total = sum(s in R::slots where s.ring = self: s.value + 1);",
    )
}

/// FR-139 (`sum`, TC-544): `sum(s in R::slots where s.ring = self: s.value +
/// 1)`, whose summand lies in `[1, 2]`, records the symbolic bound `[0, 2n]`
/// at S3 without refusing even when the row's required type is `Int[2, 4]`.
/// At subject admission with `slots = {s0, s1}`, `Int[0, 4]` is admitted and
/// `Int[2, 4]` refuses `ill_typed`/`type-mismatch`, naming `Q::Queue.total`,
/// `R::slots` and size 2. At a state where no slot satisfies the condition
/// it evaluates to 0.
#[trace("TC-544", "FR-139-AC-6")]
#[test]
fn a_sum_with_a_positive_summand_includes_zero_in_its_bound() {
    let wide = World::of(checked_over(
        &queue_with_total(0, 4),
        &ring_is_queue(&shifted_sum_rows()),
    ));
    let total = &wide.refinement().objects()[0].fields()[TOTAL].expression();
    let [used] = total.population_uses() else {
        panic!("the sum row records its bound");
    };
    let PopulationValue::Sum { .. } = used.value() else {
        panic!("the sum row records its summand interval");
    };
    for (size, upper) in [(0_u64, 0_i64), (1, 2), (2, 4), (3, 6)] {
        let expected = IntegerInterval::construct(
            0_i64.into(),
            upper.into(),
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES),
        )
        .expect("an interval");
        assert_eq!(
            fsl_semantics::source::admitted_population_type(
                used,
                size,
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            )
            .expect("the route bounds admit the population type"),
            Some(ValueType::Int(expected))
        );
    }
    let bound = IntegerInterval::construct(
        0_i64.into(),
        4_i64.into(),
        &route::bounds(),
        &route::builder(route::STORAGE_BYTES),
    )
    .expect("an interval");
    assert_eq!(
        fsl_semantics::source::admitted_population_type(
            used,
            2,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        )
        .expect("the route bounds admit the population type"),
        Some(ValueType::Int(
            IntegerInterval::construct(
                0_i64.into(),
                4_i64.into(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES),
            )
            .expect("an interval")
        ))
    );
    let universe = BTreeMap::from([(key(RING, "slots"), 2)]);
    assert!(wide.admit_universes(&universe).is_ok());

    let narrow = match check_over(&queue_with_total(2, 4), &ring_is_queue(&shifted_sum_rows())) {
        Ok(checked) => World::of(checked),
        Err(refusals) => panic!(
            "S3 must not refuse Int[2, 4] while n is symbolic; got {} refusals",
            refusals.len()
        ),
    };
    let narrow_total = &narrow.refinement().objects()[0].fields()[TOTAL].expression();
    let [narrow_use] = narrow_total.population_uses() else {
        panic!("S3 accepts Int[2, 4] and records the symbolic bound");
    };
    assert_eq!(
        narrow_use.required(),
        &ValueType::Int(
            IntegerInterval::construct(
                2_i64.into(),
                4_i64.into(),
                &route::bounds(),
                &route::builder(route::STORAGE_BYTES)
            )
            .expect("the target")
        )
    );
    assert_eq!(
        fsl_semantics::source::admitted_population_type(
            narrow_use,
            2,
            &route::bounds(),
            &route::builder(route::STORAGE_BYTES)
        )
        .expect("the route bounds admit the population type"),
        Some(ValueType::Int(bound))
    );
    let refusals = narrow
        .admit_universes(&universe)
        .expect_err("Int[2, 4] excludes the empty sum at subject admission");
    let [refusal] = refusals.as_slice() else {
        panic!("one refusal");
    };
    assert_eq!(
        (refusal.cause.code(), refusal.cause.cause()),
        (Code::IllTyped, Some("type-mismatch"))
    );
    match &refusal.cause {
        fsl_semantics::check::RefinementCause::PopulationBound {
            row,
            population,
            size,
        } => {
            assert_eq!(row, "Q::Queue.total");
            assert_eq!(population, "R::slots");
            assert_eq!(*size, 2);
        }
        cause => panic!("subject-admission population bound: {cause:?}"),
    }

    // Both slots satisfy the condition: (0 + 1) + (1 + 1).
    let full = wide.state(1, 2, [0, 1]);
    assert_eq!(render(&wide.value(&full, TOTAL)), render(&integer(3)));
    // Move both slots to a ring `q`, so none satisfies `s.ring = self`.
    let mut moved = full;
    let rings = Arc::make_mut(
        moved
            .populations
            .get_mut(&key(RING, "rings"))
            .expect("rings"),
    );
    let ring = rings["r"].clone();
    rings.insert(Arc::<str>::from("q"), ring);
    for slot in Arc::make_mut(
        moved
            .populations
            .get_mut(&key(RING, "slots"))
            .expect("slots"),
    )
    .values_mut()
    {
        Arc::make_mut(slot).fields.insert(
            key(RING, "Slot/ring"),
            crate::boxed(Value::Reference(wide.reference("Ring", "q"))),
        );
    }
    assert_eq!(render(&wide.value(&moved, TOTAL)), render(&integer(0)));
}
