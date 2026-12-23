// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete native guarded-step copies under the caller's context.

use super::*;
use filament_exact::{CancelCause, Stop};
use filament_semantic_value::identity_limits::IdentityLimits;
use fsl_eval::simulation::model::{GuardedStep, ModelKeyError};

/// The stop a pre-cancelled route reports through a key construction.
fn deadline() -> ModelKeyError {
    ModelKeyError::Stopped(
        filament_exact::StopRecord::from_kernel(
            Stop::Cancelled {
                cause: CancelCause::Deadline,
            },
            fsl_foundation::Setting::StorageBuilderBytes.name(),
        )
        .expect("deadline is a portable stop"),
    )
}

fn with_rich_step(check: impl FnOnce(&ModelSystem<'_>, &TimedSystem<'_, '_>, &GuardedStep)) {
    let world = world(&rpc_unit(
        4,
        "pre ClockSend using v on M::Call::send { self.x >= 0 ms }\n\
         taskset Pair { task a periodic 4 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo; }\n\
         release Pair.a on M::Call::send;",
    ));
    let [release] = world.package.checked().task_sets().releases() else {
        panic!("one checked release");
    };
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .expect("one original worker");
    let timed = TimedSystem::new(&held, "M", &ctx)
        .unwrap()
        .with_task_releases(vec![TaskReleaseBinding::new(
            release.task_set().to_owned(),
            release.task().to_owned(),
            release.operation().key().clone(),
        )]);
    let initial = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs")
        .remove(0);
    let step = timed
        .guarded_steps(initial.discrete(), &mut ctx)
        .unwrap()
        .into_iter()
        .find(|step| step.operation().contains("Call/send"))
        .expect("the original send step");
    assert!(step.parts().iter().any(|part| !part.is_empty()));
    assert!(!step.guards().is_empty() && !step.resets().is_empty());
    assert_eq!(step.task_releases().len(), 1);
    check(&held, &timed, &step);
}

fn assert_same_step(system: &ModelSystem<'_>, original: &GuardedStep, copy: &GuardedStep) {
    let ctx = crate::ctx();
    assert_eq!(copy.transition(), original.transition());
    assert_eq!(copy.receiver(), original.receiver());
    assert_eq!(copy.operation(), original.operation());
    assert_eq!(
        crate::parts_view(copy.parts()),
        crate::parts_view(original.parts())
    );
    assert_eq!(copy.resets(), original.resets());
    assert_eq!(copy.carries(), original.carries());
    assert_eq!(copy.guards(), original.guards());
    assert_eq!(copy.task_releases(), original.task_releases());
    assert_eq!(copy.post().anchor(), original.post().anchor());
    assert_eq!(copy.post().reached_by(), original.post().reached_by());
    assert_eq!(
        system
            .state_key(copy.post(), IdentityLimits::default(), &ctx)
            .unwrap(),
        system
            .state_key(original.post(), IdentityLimits::default(), &ctx)
            .unwrap(),
        "the complete post-state is preserved"
    );
}

fn rich_transition(step: &GuardedStep) -> ModelTransition {
    let arguments = vec![
        json!({"opaque": ["x".repeat(8192), {"nested": [true, null, "clock"]}]}).to_string(),
        "{\"integer\":\"123456789012345678901234567890\"}".to_owned(),
    ];
    ModelTransition::new(
        step.transition().operation().to_owned(),
        step.transition().receiver().map(str::to_owned),
        arguments,
        filament_canonical::Limits::new(1 << 20),
    )
    .expect("complete native transition with opaque canonical arguments")
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_transition_copy_preserves_complete_native_identity_and_opaque_arguments() {
    with_rich_step(|system, _, step| {
        let original = rich_transition(step);
        assert!(original.receiver().is_some());
        assert!(original.arguments()[0].len() > 8192);
        let copy = system
            .clone_transition_with_budget(&original, IdentityLimits::default(), &crate::ctx())
            .unwrap();
        assert_eq!(copy, original);
        assert_eq!(copy.operation(), original.operation());
        assert_eq!(copy.receiver(), original.receiver());
        assert_eq!(copy.arguments(), original.arguments());
        assert_eq!(
            copy.canonical_bytes(filament_canonical::Limits::new(1 << 20))
                .unwrap(),
            original
                .canonical_bytes(filament_canonical::Limits::new(1 << 20))
                .unwrap(),
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_transition_copy_refuses_a_starved_builder_and_a_cancellation() {
    with_rich_step(|system, _, step| {
        let original = rich_transition(step);
        let first = original.clone();
        let bounds = crate::support::route::bounds();
        let refused = system.clone_transition_with_budget(
            &original,
            IdentityLimits::default(),
            &paid_initial::starved(&bounds),
        );
        assert!(
            matches!(&refused, Err(error) if paid_initial::workspace_refused(error)),
            "{refused:?}"
        );
        let bounds = crate::support::route::cancelled(CancelCause::Deadline);
        assert_eq!(
            system
                .clone_transition_with_budget(
                    &original,
                    IdentityLimits::default(),
                    &crate::support::route::root(&bounds),
                )
                .unwrap_err(),
            deadline()
        );
        assert_eq!(original, first, "a refusal leaves the source whole");
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_guarded_step_copy_preserves_all_original_fields() {
    with_rich_step(|system, timed, step| {
        let copy = timed
            .clone_guarded_step_with_budget(step, IdentityLimits::default(), &crate::ctx())
            .unwrap();
        assert_same_step(system, step, &copy);
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_step_copy_refuses_a_starved_builder_and_a_cancellation() {
    with_rich_step(|_, timed, step| {
        let bounds = crate::support::route::bounds();
        let refused = timed.clone_guarded_step_with_budget(
            step,
            IdentityLimits::default(),
            &paid_initial::starved(&bounds),
        );
        assert!(
            matches!(&refused, Err(error) if paid_initial::workspace_refused(error)),
            "{refused:?}"
        );
        let bounds = crate::support::route::cancelled(CancelCause::Deadline);
        assert_eq!(
            timed
                .clone_guarded_step_with_budget(
                    step,
                    IdentityLimits::default(),
                    &crate::support::route::root(&bounds),
                )
                .unwrap_err(),
            deadline()
        );
    });
}

#[trace("FR-204-AC-45")]
#[test]
fn paid_step_copy_keeps_opaque_transition_arguments_and_collection_carries() {
    let world = world_of(
        clock_parameter_document(&["x"]),
        "",
        &only(
            &["work"],
            "post Work using v on M::Call::work { c = 0 ms }\n",
        ),
        json!([{ "key": "c", "type": ident("Call"), "fields": initial_fields(json!({})) }]),
    );
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .unwrap();
    let timed = TimedSystem::new(&held, "M", &ctx).unwrap();
    let initial = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs")
        .remove(0);
    let step = timed
        .guarded_steps(initial.discrete(), &mut ctx)
        .unwrap()
        .remove(0);
    assert!(
        !step.transition().arguments().is_empty(),
        "actual opaque clock argument"
    );
    let copy = timed
        .clone_guarded_step_with_budget(&step, IdentityLimits::default(), &ctx)
        .unwrap();
    assert_same_step(&held, &step, &copy);

    let timer =
        |n: &str| json!({"record": {"type": ident("Timer"), "fields": {"n": {"integer": n}}}});
    let world = world_holding(
        timer_sequence_written_by_reply(),
        "",
        &only(
            &["reply"],
            "post Reply using v on M::Call::reply { self.ts = filter(e in pre(self.ts): e.n > 1) }\n",
        ),
        json!({"t": timer("0"), "ts": {"sequence": [timer("1"), timer("2")]}}),
    );
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .unwrap();
    let timed = TimedSystem::new(&held, "M", &ctx).unwrap();
    let initial = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs")
        .remove(0);
    let step = timed
        .guarded_steps(initial.discrete(), &mut ctx)
        .unwrap()
        .remove(0);
    assert!(
        !step.carries().is_empty(),
        "actual surviving collection element"
    );
    let copy = timed
        .clone_guarded_step_with_budget(&step, IdentityLimits::default(), &ctx)
        .unwrap();
    assert_same_step(&held, &step, &copy);
}

fn with_native_drawn_steps(
    random: bool,
    check: impl FnOnce(
        &ModelSystem<'_>,
        &TimedSystem<'_, '_>,
        &[GuardedStep],
        &[fsl_eval::simulation::model::Action],
    ),
) {
    let boolean = "ix://filament/native/Boolean";
    // Clock is deliberately declared BEFORE both data parameters. Native
    // invocation documents nevertheless put data first and selectors last.
    let mut document: Json = serde_json::from_slice(&clock_operation_document(
        &[("c", CLOCK), ("a", boolean), ("b", boolean)],
        &["x", "y"],
        &[],
        None,
    ))
    .unwrap();
    document["types"][1]["fields"]
        .as_array_mut()
        .unwrap()
        .push(wire_field("y", CLOCK));
    let random = if random {
        "random M::Call::work(a) ~ { true: 1, false: 1 };\n"
    } else {
        ""
    };
    let world = world_over(
        serde_json::to_vec(&document).unwrap(),
        "",
        &only(
            &["work"],
            &format!(
                "pre B using v on M::Call::work {{ b }}\n\
             post Work using v on M::Call::work {{ c = 0 ms }}\n{random}"
            ),
        ),
    );
    let mut ctx = crate::ctx();
    let held =
        ModelSystem::new_probability_worker(model_request(&world, &["c"], 1_000_000), &mut ctx)
            .unwrap();
    let timed = TimedSystem::new(&held, "M", &ctx).unwrap();
    let initial = timed
        .initial(&ctx)
        .expect("the fixture initial domain constructs")
        .remove(0);
    let steps = timed.guarded_steps(initial.discrete(), &mut ctx).unwrap();
    let actions = held.actions(initial.discrete(), &mut ctx).unwrap().unwrap();
    assert_eq!(
        steps.len(),
        4,
        "two native opaque selectors times two actual Boolean outcomes"
    );
    assert_eq!(timed.places().len(), 2);
    for step in &steps {
        assert_eq!(step.transition().arguments().len(), 3);
        assert!(step.transition().arguments()[2].contains("clock_place"));
        assert_eq!(step.resets().len(), 1);
    }
    check(&held, &timed, &steps, &actions);
}

fn native_draw_for_step<'a>(
    step: &GuardedStep,
    actions: &'a [fsl_eval::simulation::model::Action],
) -> &'a fsl_eval::simulation::model::Draw {
    actions
        .iter()
        .flat_map(|action| &action.draws)
        .find(|draw| {
            draw.transition.operation() == step.transition().operation()
                && draw.transition.receiver() == step.transition().receiver()
                && step
                    .transition()
                    .arguments()
                    .starts_with(draw.transition.arguments())
        })
        .expect("the same original native draw, before its opaque clock arguments were appended")
}

#[trace("FR-196-AC-25", "FR-204-AC-45", "FR-230-AC-13", "FR-230-AC-16")]
#[test]
fn paid_drawn_key_filters_random_data_before_opaque_selectors_and_matches_native_schedule_codec() {
    with_native_drawn_steps(true, |system, _, steps, actions| {
        let ctx = crate::ctx();
        let mut schedules = std::collections::BTreeSet::new();
        let mut keys = std::collections::BTreeSet::new();
        let mut selectors = std::collections::BTreeSet::new();
        let mut outcomes = [false, false];
        for step in steps {
            let actual = step.transition();
            let draw = native_draw_for_step(step, actions);
            assert_eq!(
                system
                    .random_parameter_positions(actual.operation())
                    .collect::<Vec<_>>(),
                [0],
                "the Clock declaration does not shift a random DATA index to syntactic position 1"
            );
            let [value] = draw.random.as_slice() else {
                panic!("one actual random Boolean")
            };
            match value {
                filament_exact::Value::Boolean(false) => outcomes[0] = true,
                filament_exact::Value::Boolean(true) => outcomes[1] = true,
                _ => panic!("the original Boolean support is retained"),
            }
            // This existing native constructor is an independent TEST oracle,
            // never part of the new admitted production path.
            let scheduled = system.scheduled_transition(actual).unwrap();
            assert_eq!(scheduled.arguments().len(), 2);
            assert_eq!(
                scheduled.arguments()[0],
                actual.arguments()[1],
                "nonrandom b survives"
            );
            assert_eq!(
                scheduled.arguments()[1],
                actual.arguments()[2],
                "the native opaque selector survives verbatim"
            );
            selectors.insert(actual.arguments()[2].clone());
            let schedule = system
                .scheduled_transition_key_bytes_with_budget(
                    &scheduled,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            let expected = system
                .pending_schedule_key_bytes_with_budget(
                    &schedule,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            let direct = system
                .pending_transition_key_bytes_with_budget(
                    &scheduled,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            assert_eq!(expected, direct);
            let actual_key = system
                .pending_drawn_transition_key_bytes_with_budget(
                    actual,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            assert_eq!(actual_key, expected);
            schedules.insert(schedule);
            keys.insert(actual_key);
        }
        assert_eq!(outcomes, [true, true]);
        assert_eq!(
            selectors.len(),
            2,
            "x and y were produced by native clock binding, not fabricated docs"
        );
        assert!(selectors.iter().any(|selector| selector.contains("Call/x")));
        assert!(selectors.iter().any(|selector| selector.contains("Call/y")));
        assert_eq!(
            schedules.len(),
            2,
            "random outcomes do not leak into the nonrandom Schedule"
        );
        assert_eq!(
            keys.len(),
            4,
            "both native selectors and both actual draws remain distinct"
        );
    });
}

#[trace("FR-196-AC-25", "FR-204-AC-45")]
#[test]
fn paid_drawn_key_preserves_present_empty_draw_and_existing_scheduled_input_bytes() {
    with_native_drawn_steps(false, |system, _, steps, actions| {
        let ctx = crate::ctx();
        for step in steps {
            let actual = step.transition();
            let draw = native_draw_for_step(step, actions);
            assert!(draw.random.is_empty());
            assert_eq!(
                system
                    .random_parameter_positions(actual.operation())
                    .count(),
                0
            );
            let schedule = system
                .scheduled_transition_key_bytes_with_budget(actual, IdentityLimits::default(), &ctx)
                .unwrap();
            let expected = system
                .pending_schedule_key_bytes_with_budget(
                    &schedule,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            let direct = system
                .pending_transition_key_bytes_with_budget(
                    actual,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            assert_eq!(
                direct, expected,
                "old scheduled-input wrappers retain their original bytes"
            );
            let actual_key = system
                .pending_drawn_transition_key_bytes_with_budget(
                    actual,
                    &draw.random,
                    IdentityLimits::default(),
                    &ctx,
                )
                .unwrap();
            assert_eq!(actual_key, expected);
            assert_ne!(
                actual_key, schedule,
                "an actual empty draw remains drawn control, never absent pending/Schedule alone"
            );
        }
    });
}

#[trace("FR-196-AC-25", "FR-204-AC-45")]
#[test]
fn paid_drawn_key_refuses_a_wrong_vector_a_starved_builder_and_a_cancellation() {
    with_native_drawn_steps(true, |system, _, steps, actions| {
        let actual = steps[0].transition();
        let random = &native_draw_for_step(&steps[0], actions).random;
        let before = actual
            .canonical_bytes(filament_canonical::Limits::new(1 << 20))
            .unwrap();
        assert_eq!(
            system
                .pending_drawn_transition_key_bytes_with_budget(
                    actual,
                    &[],
                    IdentityLimits::default(),
                    &crate::ctx(),
                )
                .unwrap_err(),
            ModelKeyError::Unsupported("original drawn parameter vector")
        );
        let bounds = crate::support::route::bounds();
        let refused = system.pending_drawn_transition_key_bytes_with_budget(
            actual,
            random,
            IdentityLimits::default(),
            &paid_initial::starved(&bounds),
        );
        assert!(
            matches!(&refused, Err(error) if paid_initial::workspace_refused(error)),
            "{refused:?}"
        );
        let bounds = crate::support::route::cancelled(CancelCause::Deadline);
        assert_eq!(
            system
                .pending_drawn_transition_key_bytes_with_budget(
                    actual,
                    random,
                    IdentityLimits::default(),
                    &crate::support::route::root(&bounds),
                )
                .unwrap_err(),
            deadline()
        );
        assert_eq!(
            actual
                .canonical_bytes(filament_canonical::Limits::new(1 << 20))
                .unwrap(),
            before
        );
    });
}
