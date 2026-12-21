// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-138 (TC-543, TC-554): the S3 check of `history` rows and the history
//! values `initial_history` and `step_history` compute along a concrete
//! behaviour, over `RegisterHistory`.

use filament_eval::StorageLimits;
use filament_exact::{Undefined, Value};
use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{ModelSimState, ModelSystem};
use fsl_foundation::Code;
use fsl_replay::refinement::{check_initial, check_step, initial_history, map_state, step_history};
use fsl_replay::{
    ConcreteStep, EvalFailure, HiddenSlot, HistoryValues, MappingFailure, MappingRowRef, ObjectKey,
    RefinementPosition, StepVerdict, Undetermined,
};
use fsl_replay_spine::route::{route_ctx, test_bounds};
use fsl_semantics::check::SourceCheckedGraph;
use fsl_semantics::model::state::ModelState;
use ix_trace_rs::trace;

use crate::refinement_aux::{
    int, register_history, Refused, Shape, Unit, World, INV, LAST, WRITES,
};

/// The concrete transition `write(r, x)` takes `pre` to the state with
/// `value` `x`, and the state it reaches, found in the concrete system's own
/// expansion.
fn write(world: &World<'_>, pre: &ModelState, x: i64) -> (ModelTransition, ModelSimState) {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let wanted = system
        .state_key_of(&world.concrete_state(&[("value", int(x))]), &ctx)
        .expect("a key")
        .0;
    system
        .expand_state(pre, &mut ctx)
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(_, reached)| system.state_key_of(reached.state(), &ctx).expect("a key").0 == wanted)
        .unwrap_or_else(|| panic!("write(r, {x}) does not reach the state"))
}

fn register(unit: &Unit) -> ObjectKey {
    ObjectKey {
        population: unit.concrete_key("regs"),
        key: "r".to_owned(),
    }
}

fn integer(value: Option<&Value>) -> String {
    match value {
        Some(Value::Integer(integer)) => {
            fsl_replay_base::test_support::FixtureNumberExt::fixture_to_string(integer)
        }
        other => panic!("an integer history value, got {other:?}"),
    }
}

/// The concrete states along `writes`, each with the history the step gave,
/// from the initial state: `Ok` while the step defines every update.
fn along(
    world: &World<'_>,
    system: &ModelSystem<'_>,
    writes: &[i64],
) -> Vec<Result<HistoryValues, MappingFailure>> {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let mut pre = world.concrete_state(&[("value", int(0))]);
    let mut history =
        initial_history(&world.refinement(), system, &pre, &ctx).expect("the route is not stopped");
    let mut found = Vec::new();
    for x in writes {
        let (transition, reached) = write(world, &pre, *x);
        let next = step_history(
            &world.refinement(),
            system,
            &history,
            &pre,
            &transition,
            &reached,
            &mut ctx,
        )
        .expect("the route is not stopped");
        if let Ok(values) = &next {
            history = values
                .copy_within(ctx.bounds(), ctx.builder())
                .expect("the fixture history copies");
        }
        found.push(next);
        pre = reached.state().clone();
    }
    found
}

fn codes(found: &[Refused]) -> Vec<(Code, Option<&'static str>)> {
    found
        .iter()
        .map(|refused| (refused.refusal.cause.code(), refused.refusal.cause.cause()))
        .collect()
}

/// The clause identities of `graph`'s state clauses.
fn identities(graph: &SourceCheckedGraph) -> Vec<filament_exact::NodeKey> {
    graph
        .checked()
        .state_clauses()
        .iter()
        .map(|clause| clause.identity().clone())
        .collect()
}

const BOUNDED: &str =
    "invariant Bounded using v on Impl::Register at current { self.value >= 0 }\n";

/// FR-138-AC-1 (TC-543 step 1): `RegisterHistory` checks with one
/// `HistoryRow` for `last`, whose type is `Int[0, 1]`, initial value 0 and
/// one update, on `write`.
#[trace("TC-543", "FR-138-AC-1")]
#[test]
fn a_register_with_a_history_row_checks_to_one_history_row() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let refinement = world.refinement();
    let [row] = refinement.history() else {
        panic!("one history row");
    };
    assert_eq!(row.object_type(), &unit.concrete_key("Register"));
    assert_eq!(row.field(), "last");
    assert_eq!(
        row.declared(),
        &filament_exact::ValueType::Int(
            filament_exact::IntegerInterval::construct(
                0_i64.into(),
                1_i64.into(),
                fsl_replay_base::test_support::fixture_bounds(),
                fsl_replay_base::test_support::fixture_storage()
            )
            .expect("a range")
        )
    );
    assert_eq!(integer(Some(row.initial())), "0");
    let [update] = row.updates() else {
        panic!("one update");
    };
    assert_eq!(update.operation(), &unit.concrete_key("Register/write"));
}

/// FR-138-AC-1 (TC-543 step 1): the concrete model's clause node
/// identities, its initial states and the successors `ModelSystem` gives
/// from its initial state are equal whether or not the refinement declares
/// the history row.
#[trace("TC-543", "FR-138-AC-1")]
#[test]
fn a_history_row_leaves_the_concrete_model_as_it_was() {
    let unit = Unit::register();
    let with = format!("{BOUNDED}{}", register_history(LAST));
    let without = format!(
        "{BOUNDED}refinement RegisterPlain using inf abstract Spec concrete Impl {{\n\
         population Spec::regs from Impl::regs;\n\
         object Spec::Register from Impl::Register {{ value = self.value; }}\n\
         step Impl::Register::write -> Spec::Register::write(self, x);\n\
         }}"
    );
    let (with, without) = (unit.world(&with), unit.world(&without));
    assert_eq!(
        identities(with.package().checker_record()),
        identities(without.package().checker_record())
    );
    let successors = |world: &World<'_>| {
        let bounds = test_bounds();
        let mut ctx = route_ctx(&bounds, StorageLimits::default());
        let system = world.concrete_system(&mut ctx);
        let initial = world.concrete_state(&[("value", int(0))]);
        let keys: Vec<_> = system
            .initial_states(&ctx)
            .expect("the fixture native initial domain constructs")
            .iter()
            .map(|state| system.state_key_of(state.state(), &ctx).expect("a key").0)
            .collect();
        let expansion = system
            .expand_state(&initial, &mut ctx)
            .expect("the state expands");
        let reached: Vec<_> = expansion
            .successors
            .iter()
            .map(|(transition, state)| {
                (
                    system.transition_key(transition).expect("a key"),
                    system.state_key_of(state.state(), &ctx).expect("a key").0,
                )
            })
            .collect();
        (keys, reached)
    };
    assert_eq!(successors(&with), successors(&without));
}

/// FR-138-AC-2 (TC-543 step 2): a history field named like a declared field
/// of the type refuses `invalid_model_binding`/`conflicting-binding`.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn a_history_field_named_like_a_declared_field_is_refused() {
    let unit = Unit::register();
    let bad = "history Impl::Register.value : Int[0, 1] = 0 { }";
    let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
    assert_eq!(
        codes(&found),
        [(Code::InvalidModelBinding, Some("conflicting-binding"))]
    );
}

/// FR-138-AC-2 (TC-543 step 2): an unbounded declared type refuses
/// `ill_typed`/`type-mismatch` at the type.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn an_unbounded_history_type_is_refused_at_the_type() {
    let unit = Unit::register();
    let bad = "history Impl::Register.big : Integer = 0 { }";
    let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
    assert_eq!(codes(&found), [(Code::IllTyped, Some("type-mismatch"))]);
    assert_eq!(found[0].at, "Integer");
}

/// FR-138-AC-2 (TC-543 step 2): an initial literal that is not a member of
/// the declared type's value set refuses `ill_typed`/`type-mismatch` at the
/// literal, decided statically.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn an_initial_literal_outside_the_value_set_is_refused_at_the_literal() {
    let unit = Unit::register();
    for literal in ["true", "5"] {
        let bad = format!("history Impl::Register.other : Int[0, 1] = {literal} {{ }}");
        let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
        assert_eq!(codes(&found), [(Code::IllTyped, Some("type-mismatch"))]);
        assert_eq!(found[0].at, literal);
    }
}

/// FR-138-AC-2 (TC-543 step 2): two updates for one operation refuse
/// `invalid_model_binding`/`conflicting-binding`.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn two_updates_for_one_operation_are_refused() {
    let unit = Unit::register();
    let bad = "history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); on Impl::Register::write : x; }";
    let found = unit.refused(&register_history(bad));
    assert_eq!(
        codes(&found),
        [(Code::InvalidModelBinding, Some("conflicting-binding"))]
    );
}

/// FR-138-AC-2 (TC-543 step 2): an update on an operation the type does not
/// declare refuses `missing_declaration`/`missing-name`.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn an_update_on_an_unknown_operation_is_refused() {
    let unit = Unit::register();
    let bad = "history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::erase : 0; }";
    let found = unit.refused(&register_history(bad));
    assert_eq!(
        codes(&found),
        [(Code::MissingDeclaration, Some("missing-name"))]
    );
}

/// FR-138-AC-2 (TC-543 step 2): a history field is readable only inside the
/// declaring refinement, so an invariant of the concrete type reading
/// `self.last` refuses `missing_declaration`/`missing-name`.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn a_concrete_clause_cannot_read_a_history_field() {
    let unit = Unit::register();
    let reads = "invariant Reads using v on Impl::Register at current { self.last = 0 }\n";
    let found = unit.refused(&format!("{reads}{}", register_history(LAST)));
    assert_eq!(
        codes(&found),
        [(Code::MissingDeclaration, Some("missing-name"))]
    );
}

/// FR-138-AC-3 (TC-543 step 3): along `write(r, 1)`, `write(r, 0)`,
/// `write(r, 1)` from the initial state, `step_history` gives `last` = 0, 1,
/// 0 after each step.
#[trace("TC-543", "FR-138-AC-3")]
#[test]
fn the_previous_value_is_kept_along_a_behaviour() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let initial = initial_history(
        &world.refinement(),
        &system,
        &world.concrete_state(&[("value", int(0))]),
        &ctx,
    )
    .expect("the route is not stopped");
    assert_eq!(integer(initial.get(&register(&unit), "last")), "0");
    let lasts: Vec<String> = along(&world, &system, &[1, 0, 1])
        .into_iter()
        .map(|history| {
            integer(
                history
                    .expect("every update is defined")
                    .get(&register(&unit), "last"),
            )
        })
        .collect();
    assert_eq!(lasts, ["0", "1", "0"]);
}

/// FR-138-AC-4 (TC-543 step 4): with the `writes` field added, `writes` is 1
/// after the first `write(r, 0)`, and the second returns
/// `MappingFailure::Undetermined` naming `writes`, `r` and the leaving of
/// the declared type, since the step stays one of the behaviour.
#[trace("TC-543", "FR-138-AC-4")]
#[test]
fn an_update_that_leaves_its_type_is_undetermined() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{WRITES}")));
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let [first, second] = &along(&world, &system, &[0, 0])[..] else {
        panic!("two steps");
    };
    assert_eq!(
        integer(
            first
                .as_ref()
                .expect("defined")
                .get(&register(&unit), "writes")
        ),
        "1"
    );
    let Err(MappingFailure::Undetermined(undetermined)) = second else {
        panic!("the second update is undetermined: {second:?}");
    };
    assert_eq!(
        undetermined.row,
        MappingRowRef::History {
            object_type: unit.concrete_key("Register"),
            field: "writes".to_owned(),
            operation: unit.concrete_key("Register/write"),
        }
    );
    assert_eq!(undetermined.object, Some(register(&unit)));
    assert!(matches!(undetermined.cause, EvalFailure::OutOfType));
}

/// FR-138-AC-5 (TC-554 step 1): with the `inv` field added, `write(r, 1)`
/// gives `inv` 1 and `write(r, 0)` returns `MappingFailure::Undefined`
/// naming `inv`, `r` and the cause `division-by-zero`.
#[trace("TC-554", "FR-138-AC-5")]
#[test]
fn an_undefined_update_is_undefined() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let defined = along(&world, &system, &[1]);
    assert_eq!(
        integer(
            defined[0]
                .as_ref()
                .expect("defined")
                .get(&register(&unit), "inv")
        ),
        "1"
    );
    let undefined = along(&world, &system, &[0]);
    let Err(MappingFailure::Undefined { row, object, cause }) = &undefined[0] else {
        panic!("the update is undefined: {:?}", undefined[0]);
    };
    assert_eq!(
        *row,
        MappingRowRef::History {
            object_type: unit.concrete_key("Register"),
            field: "inv".to_owned(),
            operation: unit.concrete_key("Register/write"),
        }
    );
    assert_eq!(*object, Some(register(&unit)));
    assert_eq!(
        **cause,
        fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// FR-140-AC-4 (TC-545 step 4): over `RegisterHistory`, the concrete state
/// `value` 1 with `last` 0 maps to `value` 1, `prev` 0, whose key equals the
/// key of that state built directly in the abstract system. With the `prev`
/// row removed the same state maps to a visible state with `value` 1 and
/// `hidden` the slot `(r, prev)`.
#[trace("TC-545", "FR-140-AC-4")]
#[test]
fn a_history_field_feeds_the_mapping_and_an_unmapped_field_is_hidden() {
    let unit = Unit::register();
    let state = |world: &World<'_>| world.concrete_state(&[("value", int(1))]);
    let world = unit.world(&register_history(LAST));
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let (concrete, abstracted) = (
        world.concrete_system(&mut ctx),
        world.abstract_system(&mut ctx),
    );
    let history = initial_history(&world.refinement(), &concrete, &state(&world), &ctx)
        .expect("the route is not stopped");
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &state(&world),
        &history,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("the state maps");
    assert!(mapped.hidden.is_empty());
    let key = |world: &World<'_>, fields: &[(&str, Value)]| {
        abstracted
            .state_key_of(&world.abstract_state(fields), &ctx)
            .expect("a key")
            .0
    };
    assert_eq!(
        abstracted
            .state_key_of(&mapped.visible, &ctx)
            .expect("a key")
            .0,
        key(&world, &[("value", int(1)), ("prev", int(0))])
    );

    let without = "refinement RegisterHidden using inf abstract Spec concrete Impl {\n\
         population Spec::regs from Impl::regs;\n\
         object Spec::Register from Impl::Register { value = self.value; }\n\
         history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }\n\
         step Impl::Register::write -> Spec::Register::write(self, x);\n\
         }";
    let world = unit.world(without);
    let (concrete, abstracted) = (
        world.concrete_system(&mut ctx),
        world.abstract_system(&mut ctx),
    );
    let history = initial_history(&world.refinement(), &concrete, &state(&world), &ctx)
        .expect("the route is not stopped");
    let mapped = map_state(
        &world.refinement(),
        &concrete,
        &abstracted,
        &state(&world),
        &history,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("the state maps");
    assert_eq!(
        mapped.hidden,
        [HiddenSlot {
            object: ObjectKey {
                population: unit.abstract_key("regs"),
                key: "r".to_owned(),
            },
            field: unit.abstract_key("Register/prev"),
        }]
    );
    let visible = &mapped.visible.populations[&unit.abstract_key("regs")]["r"];
    assert_eq!(
        visible.fields.keys().cloned().collect::<Vec<_>>(),
        [unit.abstract_key("Register/value")]
    );
}

/// `check_step` on `write(r, x)` from `pre` at position `at`.
fn check_write(world: &World<'_>, pre: &RefinementPosition, x: i64, at: u64) -> StepVerdict {
    let (transition, reached) = write(world, &pre.concrete, x);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let concrete_system = world.concrete_system(&mut ctx);
    let abstract_system = world.abstract_system(&mut ctx);
    check_step(
        &world.refinement(),
        &concrete_system,
        &abstract_system,
        pre,
        &ConcreteStep {
            position: at,
            transition: Some(&fsl_replay::ConcreteTransition::Model(transition.clone())),
            post: &reached,
        },
        &mut ctx,
    )
    .verdict
}

/// The position of the initial state of `world`.
fn start(world: &World<'_>) -> RefinementPosition {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let abstract_system = world.abstract_system(&mut ctx);
    let initial_states = system
        .initial_states(&ctx)
        .expect("the fixture native initial domain constructs");
    let StepVerdict::Passes { post, .. } = check_initial(
        &world.refinement(),
        &system,
        &abstract_system,
        0,
        initial_states[0].state(),
        &mut ctx,
    ) else {
        panic!("the initial state passes");
    };
    *post
}

/// FR-141-AC-6 (TC-554 step 2): over `RegisterHistory` with the `inv`
/// update, `check_step` on `write(r, 0)` from the initial state is
/// `Undefined` at position 1, naming the `inv` update, the object `r` and
/// the cause `division-by-zero`.
#[trace("TC-554", "FR-141-AC-6")]
#[test]
fn an_undefined_update_makes_the_step_undefined() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{INV}")));
    let StepVerdict::Undefined(evaluation) = check_write(&world, &start(&world), 0, 1) else {
        panic!("the update is undefined");
    };
    assert_eq!(evaluation.site.position, 1);
    assert_eq!(
        evaluation.site.locus,
        fsl_replay::UndefinedLocus::Mapping(Box::new(fsl_replay::MappingSite {
            row: MappingRowRef::History {
                object_type: unit.concrete_key("Register"),
                field: "inv".to_owned(),
                operation: unit.concrete_key("Register/write"),
            },
            object: Some(register(&unit)),
        }))
    );
    assert_eq!(
        evaluation.cause,
        fsl_eval::temporal::UndefinedCause::Kernel(Undefined::DivisionByZero)
    );
}

/// FR-141-AC-6 (TC-554 step 2): with the `writes` update instead, the first
/// `write(r, 0)` passes and the second returns
/// `Undetermined(MappingUndetermined)`.
#[trace("TC-554", "FR-141-AC-6")]
#[test]
fn an_update_that_leaves_its_type_makes_the_step_undetermined() {
    let unit = Unit::register();
    let world = unit.world(&register_history(&format!("{LAST}\n{WRITES}")));
    let StepVerdict::Passes { post, .. } = check_write(&world, &start(&world), 0, 1) else {
        panic!("the first write passes");
    };
    let StepVerdict::Undetermined(Undetermined::Mapping(undetermined)) =
        check_write(&world, &post, 0, 2)
    else {
        panic!("the second update is undetermined");
    };
    assert!(matches!(undetermined.cause, EvalFailure::OutOfType));
}

/// TC-543 step 2: a history row on a type that does not exist refuses
/// `missing_declaration`/`missing-name`; an update whose value is no
/// `Int[0, 1]` refuses `ill_typed`/`type-mismatch` at the update.
#[trace("TC-543")]
#[test]
fn an_unknown_type_and_an_ill_typed_update_are_refused() {
    let unit = Unit::register();
    let bad = "history Impl::Nothing.f : Int[0, 1] = 0 { }";
    let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
    assert_eq!(
        codes(&found),
        [(Code::MissingDeclaration, Some("missing-name"))]
    );
    let bad = "history Impl::Register.f : Int[0, 1] = 0 { on Impl::Register::write : true; }";
    let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
    assert_eq!(codes(&found), [(Code::IllTyped, Some("type-mismatch"))]);
    assert_eq!(found[0].at, "true");
}

/// TC-543 step 2: `none` is the initial value of an `Option` field only, and
/// an `Option` field starts as an option value that holds nothing.
#[trace("TC-543")]
#[test]
fn none_initialises_an_option_field_and_nothing_else() {
    let unit = Unit::register();
    let option = "history Impl::Register.maybe : Option<Int[0, 1]> = none { }";
    let world = unit.world(&register_history(&format!("{LAST}\n{option}")));
    let refinement = world.refinement();
    let rows = refinement.history();
    assert_eq!(rows.len(), 2);
    assert!(matches!(&rows[1].initial(), Value::Option(held) if held.payload().is_none()));
    let bad = "history Impl::Register.plain : Int[0, 1] = none { }";
    let found = unit.refused(&register_history(&format!("{LAST}\n{bad}")));
    assert_eq!(codes(&found), [(Code::IllTyped, Some("type-mismatch"))]);
    assert_eq!(found[0].at, "none");
}

/// FR-146-AC-2, the history case: a refinement with a history field writes
/// no `StepSimulationRecord`, since `map` is no function of the concrete
/// step.
#[trace("TC-551", "FR-146-AC-2")]
#[test]
fn a_history_field_writes_no_simulation_record() {
    let unit = Unit::register();
    let world = unit.world(&register_history(LAST));
    assert_eq!(world.refinement().facts().step_simulations(), []);
}

/// FR-138-AC-8: `writes` leaves its type on `write(r, 1)` and the `prev` row
/// reads it. The row would be undefined at the value the step started from, so
/// it is not evaluated there: the step is the update's `Undetermined`, never
/// `Undefined`.
#[trace("TC-546", "FR-138-AC-8")]
#[test]
fn a_row_reading_a_failed_update_is_not_evaluated_at_a_stand_in() {
    let unit = Unit::register();
    let text = "refinement RegisterHistory using inf abstract Spec concrete Impl {\n\
         population Spec::regs from Impl::regs;\n\
         object Spec::Register from Impl::Register { prev = if 1 mod (1 - self.value + self.writes) = 0 then self.last else self.last; value = self.value; }\n\
         history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }\n\
         history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes) + 2; }\n\
         step Impl::Register::write -> Spec::Register::write(self, x);\n\
         }";
    let world = unit.world(text);
    let verdict = check_write(&world, &start(&world), 1, 1);
    let StepVerdict::Undetermined(Undetermined::Mapping(undetermined)) = verdict else {
        panic!("the update is undetermined: {verdict:?}");
    };
    assert!(matches!(undetermined.cause, EvalFailure::OutOfType));
    assert_eq!(
        undetermined.row,
        MappingRowRef::History {
            object_type: unit.concrete_key("Register"),
            field: "writes".to_owned(),
            operation: unit.concrete_key("Register/write"),
        }
    );
}

/// FR-138 Layer 5 (TC-554): an update with no value leaves no state to read
/// the post-state rows over, so the step is the update's `Undefined` even
/// when a row would be undefined too, and `check_step` reads the update for a
/// `stutter` or `any` row as for an abstract one.
#[trace("TC-554")]
#[test]
fn an_update_is_read_whatever_the_row_of_its_operation_says() {
    let unit = Unit::register();
    for target in ["any", "stutter"] {
        let text = register_history(&format!("{LAST}\n{INV}")).replace(
            "step Impl::Register::write -> Spec::Register::write(self, x);",
            &format!("step Impl::Register::write -> {target};"),
        );
        let world = unit.world(&text);
        let verdict = check_write(&world, &start(&world), 0, 1);
        assert!(
            matches!(verdict, StepVerdict::Undefined(_)),
            "{target}: {verdict:?}"
        );
    }
}

/// The concrete state holding the registers `values`, by key.
fn registers(world: &World<'_>, values: &[(&str, i64)]) -> ModelState {
    let fields: Vec<Vec<(&str, Value)>> = values
        .iter()
        .map(|(_, value)| vec![("value", int(*value))])
        .collect();
    let objects: Vec<(&str, &[(&str, Value)])> = values
        .iter()
        .zip(&fields)
        .map(|((key, _), fields)| (*key, fields.as_slice()))
        .collect();
    world.concrete_objects(&objects)
}

/// The concrete transition `operation` takes `pre` to `post`, with the state
/// it reaches.
fn transition(
    world: &World<'_>,
    unit: &Unit,
    pre: &ModelState,
    operation: &str,
    post: &ModelState,
) -> (ModelTransition, ModelSimState) {
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let text = fsl_eval::simulation::model::operation_identity_text(
        &unit.concrete_key(&format!("Register/{operation}")),
    )
    .expect("a text");
    let wanted = system.state_key_of(post, &ctx).expect("a key").0;
    system
        .expand_state(pre, &mut ctx)
        .expect("the state expands")
        .successors
        .into_iter()
        .find(|(found, reached)| {
            found.operation() == text
                && system.state_key_of(reached.state(), &ctx).expect("a key").0 == wanted
        })
        .unwrap_or_else(|| panic!("{operation} does not reach the state"))
}

const LIFE: &str = "refinement RegisterLife using inf abstract Spec concrete Impl {\n\
     population Spec::regs from Impl::regs;\n\
     object Spec::Register from Impl::Register { value = self.value; }\n\
     history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }\n\
     step Impl::Register::write -> any;\n\
     step Impl::Register::spawn -> any;\n\
     step Impl::Register::remove -> any;\n\
     }";

fn key_of(unit: &Unit, key: &str) -> ObjectKey {
    ObjectKey {
        population: unit.concrete_key("regs"),
        key: key.to_owned(),
    }
}

/// FR-138 Layer 5 (TC-543): a step writes the receiver's history field only
/// and keeps every other value. `write(r, 0)` over registers `r` = 1 and `s` =
/// 0 sets `r`'s `last` to 1 and leaves `s`'s at 0.
#[trace("TC-543")]
#[test]
fn an_update_writes_the_receiver_only() {
    let unit = Unit::registers(&["r", "s"], &["r", "s"], Shape::Lifecycle);
    let world = unit.world(LIFE);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let pre = registers(&world, &[("r", 1), ("s", 0)]);
    let history = initial_history(&world.refinement(), &system, &pre, &ctx)
        .expect("the route is not stopped");
    let (written, reached) = transition(
        &world,
        &unit,
        &pre,
        "write",
        &registers(&world, &[("r", 0), ("s", 0)]),
    );
    let after = step_history(
        &world.refinement(),
        &system,
        &history,
        &pre,
        &written,
        &reached,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("defined");
    assert_eq!(integer(after.get(&key_of(&unit, "r"), "last")), "1");
    assert_eq!(integer(after.get(&key_of(&unit, "s"), "last")), "0");
}

/// FR-138 Layer 5 (TC-543): an object a step creates takes the initial
/// literal and keeps nobody else's value; an object it deletes loses its
/// values.
#[trace("TC-543")]
#[test]
fn a_created_object_starts_at_the_initial_literal_and_a_deleted_one_loses_its_values() {
    let unit = Unit::registers(&["r", "s"], &["r"], Shape::Lifecycle);
    let world = unit.world(LIFE);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let pre = registers(&world, &[("r", 1)]);
    let history = initial_history(&world.refinement(), &system, &pre, &ctx)
        .expect("the route is not stopped");
    let (written, reached) = transition(
        &world,
        &unit,
        &pre,
        "write",
        &registers(&world, &[("r", 0)]),
    );
    let history = step_history(
        &world.refinement(),
        &system,
        &history,
        &pre,
        &written,
        &reached,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("defined");
    assert_eq!(integer(history.get(&key_of(&unit, "r"), "last")), "1");

    let pre = reached.state().clone();
    let both = registers(&world, &[("r", 0), ("s", 0)]);
    let (spawned, reached) = transition(&world, &unit, &pre, "spawn", &both);
    let history = step_history(
        &world.refinement(),
        &system,
        &history,
        &pre,
        &spawned,
        &reached,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("defined");
    assert_eq!(integer(history.get(&key_of(&unit, "r"), "last")), "1");
    assert_eq!(integer(history.get(&key_of(&unit, "s"), "last")), "0");

    let pre = reached.state().clone();
    let (removed, reached) = transition(
        &world,
        &unit,
        &pre,
        "remove",
        &registers(&world, &[("r", 0)]),
    );
    let history = step_history(
        &world.refinement(),
        &system,
        &history,
        &pre,
        &removed,
        &reached,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("defined");
    assert_eq!(integer(history.get(&key_of(&unit, "r"), "last")), "1");
    assert!(history.get(&key_of(&unit, "s"), "last").is_none());
}

/// FR-138 S3 (TC-543): a history field named like a field a subtype declares
/// is refused, since it would shadow that field in every row.
#[trace("TC-543")]
#[test]
fn a_history_field_named_like_a_subtype_field_is_refused() {
    let unit = Unit::registers(&["r"], &["r"], Shape::Subtype);
    let found = unit.refused(&register_history(LAST));
    assert!(
        codes(&found).contains(&(Code::InvalidModelBinding, Some("conflicting-binding"))),
        "{:?}",
        codes(&found)
    );
}

/// FR-138-AC-9 (TC-543): a history row typed `Decimal[0, 100; 0, 2;
/// nearest-even]` with initial `decimal(0, 0)` checks, as does the same row
/// typed as an enum and typed `Option` of that enum; each initial value keys
/// in a product state by its canonical literal, and `Int[0, 1]`, a Boolean
/// and `Option<Int[0, 1]>` rows check.
#[trace("TC-543", "FR-138-AC-9")]
#[test]
fn decimal_and_enum_history_rows_check_and_key() {
    let unit = Unit::register();
    let mut keys = std::collections::BTreeMap::new();
    for (declared, initial) in [
        ("Int[0, 1]", "0"),
        ("Boolean", "false"),
        ("Option<Int[0, 1]>", "none"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(0, 0)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(150, 1)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(150, 1)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(15, 0)"),
        ("Phase", "Phase::SHUT"),
        ("Option<Phase>", "none"),
        ("Option<Phase>", "Phase::OPEN"),
    ] {
        let row = format!("history Impl::Register.d : {declared} = {initial} {{ }}");
        let world = unit.world(&format!(
            "enum Phase {{ OPEN, SHUT }}\n{}",
            register_history(&format!("{LAST}\n{row}"))
        ));
        let refinement = world.refinement();
        let checked: Vec<&str> = refinement.history().iter().map(|row| row.field()).collect();
        assert_eq!(checked, ["last", "d"], "{declared} = {initial}");
        let bounds = test_bounds();
        let mut ctx = route_ctx(&bounds, StorageLimits::default());
        let system = world.concrete_system(&mut ctx);
        let values = initial_history(
            &world.refinement(),
            &system,
            &world.concrete_state(&[("value", int(0))]),
            &ctx,
        )
        .expect("the route is not stopped");
        let held = values.get(&register(&unit), "d").expect("the row keys");
        assert!(
            system.value_key(held).is_ok(),
            "{declared} = {initial} keys"
        );
        let key = values.key(&system).expect("the history values key");
        // Equal literals key equally.
        if let Some(earlier) = keys.insert((declared, initial), key.clone()) {
            assert_eq!(earlier, key, "{declared} = {initial}");
        }
    }
    // A decimal key keeps its scale (FR-120-AC-16): 15.0 and 15 are two values.
    let decimal = "Decimal[0, 100; 0, 2; nearest-even]";
    assert_ne!(
        keys[&(decimal, "decimal(150, 1)")],
        keys[&(decimal, "decimal(15, 0)")]
    );
}

/// FR-138-AC-9, FR-138 "S3" (TC-543): a decimal or enum row whose initial
/// literal is not a member of the declared type refuses
/// `ill_typed`/`type-mismatch` at the literal, decided statically.
#[trace("TC-543", "FR-138-AC-9")]
#[test]
fn a_decimal_or_enum_initial_outside_the_value_set_is_refused_at_the_literal() {
    let unit = Unit::register();
    for (declared, initial) in [
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(101, 0)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "decimal(1, 3)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "rational(1, 2)"),
        ("Decimal[0, 100; 0, 2; nearest-even]", "0"),
        ("Phase", "Phase::MISSING"),
        ("Phase", "Other::OPEN"),
        ("Phase", "0"),
        ("Option<Phase>", "Other::OPEN"),
    ] {
        let row = format!("history Impl::Register.d : {declared} = {initial} {{ }}");
        let found = unit.refused(&format!(
            "enum Phase {{ OPEN, SHUT }}\nenum Other {{ OPEN }}\n{}",
            register_history(&format!("{LAST}\n{row}"))
        ));
        assert_eq!(
            codes(&found),
            [(Code::IllTyped, Some("type-mismatch"))],
            "{declared} = {initial}"
        );
        assert_eq!(found[0].at, initial);
    }
}

/// FR-138-AC-6 (TC-543): an update that reads its own field outside `pre(..)`
/// is admitted and reads the value the step started from, so along `write(r,
/// 1)`, `write(r, 0)` the field `last = self.last` stays 0, 0.
#[trace("TC-543", "FR-138-AC-6")]
#[test]
fn an_update_reads_a_history_field_outside_pre_as_the_value_the_step_started_from() {
    let unit = Unit::register();
    let row =
        "history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : self.last; }";
    let world = unit.world(&register_history(row));
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let lasts: Vec<String> = along(&world, &system, &[1, 0])
        .into_iter()
        .map(|history| integer(history.expect("defined").get(&register(&unit), "last")))
        .collect();
    assert_eq!(lasts, ["0", "0"]);
}

/// FR-138-AC-7 (TC-543): over the universe `{r, s}` with the fields `last`
/// and `writes`, the values are listed `r.last`, `r.writes`, `s.last`,
/// `s.writes`, and two states that differ in one value have different keys.
#[trace("TC-543", "FR-138-AC-7")]
#[test]
fn the_history_values_are_keyed_by_object_then_field() {
    let unit = Unit::registers(&["r", "s"], &["r", "s"], Shape::Lifecycle);
    let text = LIFE.replace(
        "step Impl::Register::write",
        "history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes); }\nstep Impl::Register::write",
    );
    let world = unit.world(&text);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let pre = registers(&world, &[("r", 1), ("s", 0)]);
    let history = initial_history(&world.refinement(), &system, &pre, &ctx)
        .expect("the route is not stopped");
    let listed: Vec<(String, String)> = history
        .iter()
        .map(|(object, field, _)| (object.key.clone(), field.to_owned()))
        .collect();
    let expected: Vec<(String, String)> = [
        ("r", "last"),
        ("r", "writes"),
        ("s", "last"),
        ("s", "writes"),
    ]
    .iter()
    .map(|(object, field)| ((*object).to_owned(), (*field).to_owned()))
    .collect();
    assert_eq!(listed, expected);
    let (written, reached) = transition(
        &world,
        &unit,
        &pre,
        "write",
        &registers(&world, &[("r", 0), ("s", 0)]),
    );
    let after = step_history(
        &world.refinement(),
        &system,
        &history,
        &pre,
        &written,
        &reached,
        &mut ctx,
    )
    .expect("the route is not stopped")
    .expect("defined");
    assert_ne!(
        history.key(&system).expect("a key"),
        after.key(&system).expect("a key")
    );
}

/// FR-138-AC-7 (TC-543): the key is, for each value in object-then-field
/// order, the population's package and node, the object key, the field and
/// the value's canonical bytes, each behind its big-endian `u64` length.
#[trace("TC-543", "FR-138-AC-7")]
#[test]
fn the_history_key_frames_each_value_by_length() {
    let unit = Unit::registers(&["r", "s"], &["r", "s"], Shape::Lifecycle);
    let text = LIFE.replace(
        "step Impl::Register::write",
        "history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes); }\nstep Impl::Register::write",
    );
    let world = unit.world(&text);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let pre = registers(&world, &[("r", 1), ("s", 0)]);
    let history = initial_history(&world.refinement(), &system, &pre, &ctx)
        .expect("the route is not stopped");

    let mut expected = Vec::new();
    let mut framed = 0;
    for (object, field, value) in history.iter() {
        let value = system.value_key(value).expect("a canonical value");
        for part in [
            object.population.package.as_bytes(),
            object.population.node.as_bytes(),
            object.key.as_bytes(),
            field.as_bytes(),
            value.as_slice(),
        ] {
            expected.extend_from_slice(&(part.len() as u64).to_be_bytes());
            expected.extend_from_slice(part);
        }
        framed += 1;
    }

    assert_eq!(framed, 4);
    assert_eq!(history.key(&system).expect("a key"), expected);
}

/// FR-138-AC-2 (TC-543): an invariant of another type that reads a field it
/// does not declare, whose name a history field has, refuses `missing-name`;
/// one that reads an undeclared name no history field has refuses
/// `ill_typed`/`type-mismatch`.
#[trace("TC-543", "FR-138-AC-2")]
#[test]
fn only_a_history_name_makes_an_unknown_field_a_missing_name() {
    let unit = Unit::register();
    let other = "invariant OtherLast using v on Impl::Other at current { self.last = 0 }\n";
    let found = unit.refused(&format!("{other}{}", register_history(LAST)));
    assert_eq!(
        codes(&found),
        [(Code::MissingDeclaration, Some("missing-name"))]
    );
    let zzz = "invariant Zzz using v on Impl::Register at current { self.zzz = 0 }\n";
    let found = unit.refused(&format!("{zzz}{}", register_history(LAST)));
    assert_eq!(codes(&found), [(Code::IllTyped, Some("type-mismatch"))]);
}

/// FR-141 (TC-554): an update with no value skips only the rows that read its
/// field. With `writes` out of type, a `value` row that is undefined at the
/// post-state is `Undefined` at that row: an undefined read anywhere in the
/// order wins over the update's `Undetermined`.
#[trace("TC-554")]
#[test]
fn an_undefined_row_that_does_not_read_the_failed_field_wins() {
    let unit = Unit::register();
    let text = "refinement RegisterHistory using inf abstract Spec concrete Impl {\n\
         population Spec::regs from Impl::regs;\n\
         object Spec::Register from Impl::Register { prev = self.last; value = if 1 mod (1 - self.value) = 0 then self.value else self.value; }\n\
         history Impl::Register.last : Int[0, 1] = 0 { on Impl::Register::write : pre(self.value); }\n\
         history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes) + 2; }\n\
         step Impl::Register::write -> Spec::Register::write(self, x);\n\
         }";
    let world = unit.world(text);
    let StepVerdict::Undefined(evaluation) = check_write(&world, &start(&world), 1, 1) else {
        panic!("the value row is undefined");
    };
    let fsl_replay::UndefinedLocus::Mapping(site) = evaluation.site.locus else {
        panic!("a mapping locus");
    };
    assert!(matches!(
        site.row,
        MappingRowRef::Field { field, .. } if field == unit.abstract_key("Register/value")
    ));
}

/// FR-141 (TC-554): a failed update skips the rows that read its field for
/// its own object only. `writes` leaves its type for `r` and not for `s`; the
/// `value` row reads `writes` and is undefined at `s`, so the step is
/// `Undefined` there, not `Undetermined` for the skipped row of `r`.
#[trace("TC-554")]
#[test]
fn a_failed_update_skips_the_rows_of_its_own_object_only() {
    let unit = Unit::registers(&["r", "s"], &["r", "s"], Shape::Lifecycle);
    let text = LIFE
        .replace(
            "{ value = self.value; }",
            "{ value = if 1 mod (self.value + self.writes - self.writes) = 0 then self.value else self.value; }",
        )
        .replace(
            "step Impl::Register::write",
            "history Impl::Register.writes : Int[0, 1] = 0 { on Impl::Register::write : pre(self.writes) + 2; }\nstep Impl::Register::write",
        );
    let world = unit.world(&text);
    let bounds = test_bounds();
    let mut ctx = route_ctx(&bounds, StorageLimits::default());
    let system = world.concrete_system(&mut ctx);
    let abstract_system = world.abstract_system(&mut ctx);
    let pre = registers(&world, &[("r", 0), ("s", 0)]);
    let position = RefinementPosition {
        concrete_protocol: None,
        history: initial_history(&world.refinement(), &system, &pre, &ctx)
            .expect("the route is not stopped"),
        concrete: pre.clone(),
        abstract_states: vec![world.abstract_state(&[("value", int(0)), ("prev", int(0))])],
        candidate_clock_blocks: vec![0],
        abstract_protocol_states: Vec::new(),
    };
    let (written, reached) = transition(
        &world,
        &unit,
        &pre,
        "write",
        &registers(&world, &[("r", 1), ("s", 0)]),
    );
    let verdict = check_step(
        &world.refinement(),
        &system,
        &abstract_system,
        &position,
        &ConcreteStep {
            position: 1,
            transition: Some(&fsl_replay::ConcreteTransition::Model(written.clone())),
            post: &reached,
        },
        &mut ctx,
    )
    .verdict;
    let StepVerdict::Undefined(evaluation) = verdict else {
        panic!("the row of s is undefined: {verdict:?}");
    };
    let fsl_replay::UndefinedLocus::Mapping(site) = evaluation.site.locus else {
        panic!("a mapping locus");
    };
    assert_eq!(site.object, Some(key_of(&unit, "s")));
}
