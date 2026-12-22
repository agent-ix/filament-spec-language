// SPDX-License-Identifier: AGPL-3.0-or-later
//! Concrete task replay borrows original resources and checked bindings.

use super::*;
use crate::route::TestRoot;
use fsl_replay::outcome::TaskProductTraceReplayRefusal as Refused;
use fsl_replay::TaskReplayResources;

fn finite_payload(
    product: &TaskProductSystem<'_, '_>,
    trace: &TaskProductTrace,
    ctx: &mut fsl_eval::context::EvalContext<'_>,
) -> TemporalCounterexample<TaskProductTransition> {
    let states = product
        .replay_trace_states(trace, ctx)
        .expect("native finite prefix");
    TemporalCounterexample {
        initial_state: trace.initial_state,
        prefix: trace
            .steps
            .iter()
            .zip(states.iter().skip(1))
            .map(|(step, state)| ModelStep {
                transition: step.transition.clone(),
                post_state: fsl_eval::simulation::StateKey::from_canonical_bytes(
                    product.state_key(state, ctx).unwrap(),
                ),
                delay: Some((&*step.delay).fixture_copy()),
            })
            .collect(),
        over_binding: None,
        fairness: Vec::new(),
        kind: CounterexampleKind::Formula,
        lasso: None,
        blocked: Vec::new(),
        refinement: None,
        final_delay: None,
        closure_stutters: Vec::new(),
    }
}

pub(super) fn replay_finite(
    world: &crate::timed_world::World,
    product: &TaskProductSystem<'_, '_>,
    trace: &TaskProductTrace,
) {
    let root = TestRoot::new();
    let mut exec = root.exec();
    let payload = finite_payload(product, trace, &mut exec);
    let (subject, claim) = replay_inputs(world);
    fsl_replay::replay_task_product_trace(
        &subject,
        &claim,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        &payload,
        &mut TaskReplayResources {
            exec: &mut exec,
            identity: product.source().system().identity_limits(),
            storage: fsl_replay::checker_storage(1_073_741_824),
        },
    )
    .expect("independent replay accepts every native finite post-state");
}

#[trace("FR-237-AC-11", "FR-237-AC-12", "FR-237-AC-16")]
#[test]
fn task_mismatch_text_names_the_precise_original_diagnostic() {
    let first = "a".repeat(512);
    let second = "z".repeat(512);
    let world = world(
        &document(&[], &[("fire", &["phase"])]),
        "",
        &format!(
            "{DENSE}\
             pre Ready using v on M::Call::fire {{ self.phase = 0 }}\n\
             post Fired using v on M::Call::fire {{ self.phase = 1 }}\n\
             taskset S {{ task {first} sporadic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo;\n\
             task {second} sporadic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
             release S.{first} on M::Call::fire;\n\
             release S.{second} on M::Call::fire;\n\
             schedulable SFp on S under fixed_priority;\n"
        ),
    );
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap();
    let product = TaskProductSystem::new(timed, "SFp", &exec).unwrap();
    let initial = product.initial(&mut exec).unwrap().remove(0);
    let group = product.source_steps(&initial, &mut exec).unwrap().remove(0);
    let transitions = group.transitions();
    assert_eq!(transitions.len(), 2);
    let trace = TaskProductTrace {
        initial_state: 0,
        steps: transitions
            .into_iter()
            .map(|transition| TaskProductTraceStep {
                delay: fixture_boxed_rational(0, 1),
                transition,
            })
            .collect(),
        lasso_entry: None,
    };
    let honest = finite_payload(&product, &trace, &mut exec);
    let (subject, claim) = replay_inputs(&world);
    for case in 0..5 {
        let mut payload = honest
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("bounded counterexample copy");
        let (pointer, expected) = match case {
            0 => {
                let TaskProductTransition::Task(identity) = &payload.prefix[0].transition else {
                    panic!("native activation")
                };
                payload.prefix[0].transition =
                    TaskProductTransition::Source(identity.release.clone());
                (
                    "/prefix/0/transition/type",
                    format!("task-transition activate {first}#0"),
                )
            }
            1 => {
                payload.prefix.truncate(1);
                ("/prefix/1/transition", format!("activate {second}#0"))
            }
            2 => {
                let TaskProductTransition::Task(identity) = &payload.prefix[1].transition else {
                    panic!("native activation")
                };
                payload.prefix[1].transition =
                    TaskProductTransition::Source(identity.release.clone());
                ("/prefix/1/transition", format!("activate {second}#0"))
            }
            3 => {
                let TaskProductTransition::Task(identity) = &mut payload.prefix[1].transition
                else {
                    panic!("native activation")
                };
                identity.action = TaskTransitionAction::Dispatch;
                ("/prefix/1/transition", format!("activate {second}#0"))
            }
            _ => {
                let TaskProductTransition::Task(identity) = &mut payload.prefix[0].transition
                else {
                    panic!("native activation")
                };
                identity.action = TaskTransitionAction::BudgetChange;
                (
                    "/prefix/0/transition/task",
                    format!("{first} is not a hi task"),
                )
            }
        };
        let root = TestRoot::new();
        let mut exec = root.exec();
        let error = fsl_replay::replay_task_product_trace(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
                storage: fsl_replay::checker_storage(1_073_741_824),
            },
        )
        .expect_err("adequate resources retain the precise mismatch");
        assert!(
            matches!(error, Refused::InvalidRuntimeInput { pointer: ref actual, ref recomputed, .. }
            if actual == pointer && recomputed == &expected),
            "{error:?}"
        );
    }
}

#[trace("FR-237-AC-16")]
#[test]
fn source_and_scheduler_mismatches_retain_their_native_literals() {
    let world = world(
        &document(&[], &[("fire", &["phase"]), ("sleep", &["phase"])]),
        "",
        &format!(
            "{DENSE}\
             pre Ready using v on M::Call::fire {{ self.phase = 0 }}\n\
             post Fired using v on M::Call::fire {{ self.phase = 1 }}\n\
             pre Asleep using v on M::Call::sleep {{ self.phase = 1 }}\n\
             post Slept using v on M::Call::sleep {{ self.phase = 1 }}\n\
             taskset S {{ task a sporadic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
             release S.a on M::Call::fire;\n\
             schedulable SFp on S under fixed_priority;\n"
        ),
    );
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap();
    let product = TaskProductSystem::new(timed, "SFp", &exec).unwrap();
    let initial = product.initial(&mut exec).unwrap().remove(0);
    let activation = product
        .source_steps(&initial, &mut exec)
        .unwrap()
        .into_iter()
        .find(|step| !step.activations.is_empty())
        .unwrap();
    let sleep = product
        .source_steps(&activation.state, &mut exec)
        .unwrap()
        .into_iter()
        .find(|step| step.source.operation().contains("sleep"))
        .unwrap();
    let dispatch = product
        .scheduler_steps(&activation.state, &exec)
        .unwrap()
        .remove(0);
    assert_eq!(dispatch.identity.action, TaskTransitionAction::Dispatch);
    let trace = TaskProductTrace {
        initial_state: 0,
        steps: vec![
            TaskProductTraceStep {
                delay: fixture_boxed_rational(0, 1),
                transition: activation.transitions().remove(0),
            },
            TaskProductTraceStep {
                delay: fixture_boxed_rational(0, 1),
                transition: dispatch.transition(),
            },
        ],
        lasso_entry: None,
    };
    let honest = finite_payload(&product, &trace, &mut exec);
    let (subject, claim) = replay_inputs(&world);
    for source_mismatch in [true, false] {
        let mut payload = honest
            .copy_within(fixture_bounds(), fixture_storage())
            .expect("bounded counterexample copy");
        let (pointer, supplied, expected) = if source_mismatch {
            payload.prefix.truncate(1);
            payload.prefix[0].transition = sleep.transitions().remove(0);
            assert!(matches!(
                payload.prefix[0].transition,
                TaskProductTransition::Source(_)
            ));
            (
                "/prefix/0/transition",
                "transition",
                "no enabled source transition",
            )
        } else {
            let TaskProductTransition::Task(identity) = &mut payload.prefix[1].transition else {
                panic!("native scheduler action")
            };
            identity.action = TaskTransitionAction::Complete;
            (
                "/prefix/1/transition",
                "Complete",
                "no enabled step with this action",
            )
        };
        let root = TestRoot::new();
        let mut exec = root.exec();
        let error = fsl_replay::replay_task_product_trace(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
                storage: fsl_replay::checker_storage(1_073_741_824),
            },
        )
        .expect_err("adequate original resources retain the mismatch");
        assert!(
            matches!(error, Refused::InvalidRuntimeInput { pointer: ref actual, supplied: ref actual_supplied, ref recomputed, .. }
            if actual == pointer && actual_supplied == supplied && recomputed == expected),
            "{error:?}"
        );
    }
}

#[trace("FR-237-AC-16")]
#[test]
fn source_changes_and_reused_slots_keep_keys() {
    let world = world(
        &document(&[], &[("first", &["phase"]), ("second", &["phase"])]),
        "",
        &format!(
            "{DENSE}\
         pre First using v on M::Call::first {{ self.phase = 0 }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 }}\n\
         pre Second using v on M::Call::second {{ self.phase = 1 }}\n\
         post SecondDone using v on M::Call::second {{ self.phase = 0 }}\n\
         taskset Pair {{ task a periodic 4 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
         release Pair.a on M::Call::first;\nrelease Pair.a on M::Call::second;\n\
         schedulable PairFp on Pair under fixed_priority;\n"
        ),
    );
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap();
    let product = TaskProductSystem::new(timed, "PairFp", &exec).unwrap();
    let mut state = product.initial(&mut exec).unwrap().remove(0);
    let mut trace = TaskProductTrace {
        initial_state: 0,
        steps: Vec::new(),
        lasso_entry: None,
    };
    let mut releases = Vec::new();
    for cycle in 0..8 {
        let delay = crate::zone_support::exact(if cycle == 0 { 0 } else { 3 }, 1);
        state = product.delay(&state, &delay, &mut exec).unwrap().unwrap();
        let activation = product
            .source_steps(&state, &mut exec)
            .unwrap()
            .into_iter()
            .find(|step| !step.activations.is_empty())
            .unwrap();
        assert_eq!(activation.activations.len(), 1);
        assert_eq!(activation.activations[0].generation, cycle);
        assert_eq!(activation.activations[0].slot, 0);
        releases.push(activation.activations[0].release.clone());
        trace.steps.push(TaskProductTraceStep {
            delay: filament_exact::StorageBox::admitted(delay, fixture_bounds(), fixture_storage())
                .expect("bounded trace delay"),
            transition: activation.transitions().remove(0),
        });
        state = activation.state;
        let dispatch = product.scheduler_steps(&state, &exec).unwrap().remove(0);
        assert_eq!(dispatch.identity.action, TaskTransitionAction::Dispatch);
        trace.steps.push(TaskProductTraceStep {
            delay: fixture_boxed_rational(0, 1),
            transition: dispatch.transition(),
        });
        state = product
            .delay(
                &dispatch.state,
                &crate::zone_support::exact(1, 1),
                &mut exec,
            )
            .unwrap()
            .unwrap();
        let complete = product.scheduler_steps(&state, &exec).unwrap().remove(0);
        assert_eq!(complete.identity.action, TaskTransitionAction::Complete);
        trace.steps.push(TaskProductTraceStep {
            delay: fixture_boxed_rational(1, 1),
            transition: complete.transition(),
        });
        state = complete.state;
        assert!(state.jobs().is_empty());
        if [1, 3, 7].contains(&cycle) {
            replay_finite(&world, &product, &trace);
        }
    }
    assert_ne!(
        releases[0], releases[1],
        "slot reuse changes its native release encoding"
    );
    assert_eq!(releases[0], releases[2]);
}

#[trace("FR-237-AC-10", "FR-237-AC-16")]
#[test]
fn zero_elapsed_loop_mismatch_is_an_invalid_runtime_input() {
    let world = world(
        &document(&[], &[("fire", &["phase"]), ("spin", &["phase"])]), "",
        &format!("{DENSE}\
            pre Ready using v on M::Call::fire {{ self.phase = 0 }}\n\
            post Fired using v on M::Call::fire {{ self.phase = 1 }}\n\
            pre Spinning using v on M::Call::spin {{ self.phase = 1 }}\n\
            post Spun using v on M::Call::spin {{ self.phase = 1 }}\n\
            taskset S {{ task a sporadic 10 ms deadline 2 ms bcet 1 ms wcet 1 ms priority 1 lo; }}\n\
            release S.a on M::Call::fire;\n\
            schedulable SFp on S under fixed_priority;\n"),
    );
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap();
    let product = TaskProductSystem::new(timed, "SFp", &exec).unwrap();
    let initial = product.initial(&mut exec).unwrap().remove(0);
    let activation = product
        .source_steps(&initial, &mut exec)
        .unwrap()
        .into_iter()
        .find(|step| !step.activations.is_empty())
        .unwrap();
    let mut trace = TaskProductTrace {
        initial_state: 0,
        steps: vec![TaskProductTraceStep {
            delay: fixture_boxed_rational(0, 1),
            transition: activation.transitions()[0].clone(),
        }],
        lasso_entry: None,
    };
    let dispatch = product
        .scheduler_steps(&activation.state, &exec)
        .unwrap()
        .remove(0);
    assert_eq!(dispatch.identity.action, TaskTransitionAction::Dispatch);
    trace.steps.push(TaskProductTraceStep {
        delay: fixture_boxed_rational(0, 1),
        transition: dispatch.transition(),
    });
    let reached = product
        .delay(
            &dispatch.state,
            &crate::zone_support::exact(1, 1),
            &mut exec,
        )
        .unwrap()
        .unwrap();
    let complete = product.scheduler_steps(&reached, &exec).unwrap().remove(0);
    assert_eq!(complete.identity.action, TaskTransitionAction::Complete);
    trace.steps.push(TaskProductTraceStep {
        delay: fixture_boxed_rational(1, 1),
        transition: complete.transition(),
    });
    let entry = trace.steps.len();
    let spin = product
        .source_steps(&complete.state, &mut exec)
        .unwrap()
        .into_iter()
        .find(|step| step.source.operation().contains("spin"))
        .unwrap();
    trace.steps.push(TaskProductTraceStep {
        delay: fixture_boxed_rational(0, 1),
        transition: spin.transitions()[0].clone(),
    });
    let mut payload = finite_payload(&product, &trace, &mut exec);
    payload.lasso = Some(fsl_replay::Lasso {
        entry,
        terminal_stutter: false,
        terminal_stutter_delay: None,
    });
    let (subject, claim) = replay_inputs(&world);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let error = fsl_replay::replay_task_product_trace(
        &subject,
        &claim,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        &payload,
        &mut TaskReplayResources {
            exec: &mut exec,
            identity: system.identity_limits(),
            storage: fsl_replay::checker_storage(1_073_741_824),
        },
    )
    .unwrap_err();
    assert!(
        matches!(error, Refused::InvalidRuntimeInput { ref pointer, ref supplied, ref recomputed }
        if pointer == "/loop" && supplied == "loop elapsed 0/1" && recomputed == "a positive loop elapsed time"),
        "{error:?}"
    );
}

#[trace("FR-237-AC-16")]
#[test]
fn a_later_source_candidate_retains_its_native_refusal_before_selection() {
    let make = |jitter: &str| {
        world(
            &document(&[], &[("first", &["phase"]), ("later", &["phase"])]),
            "",
            &format!(
                "{DENSE}\
         post First using v on M::Call::first {{ self.phase = 1 }}\n\
         post Later using v on M::Call::later {{ self.phase = 2 }}\n\
         taskset Pair {{ task a sporadic 10 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 1 lo; \
         task b sporadic 10 ms deadline 3 ms bcet 1 ms wcet 1 ms priority 2{jitter} lo; }}\n\
         release Pair.a on M::Call::first;\nrelease Pair.b on M::Call::later;\n\
         schedulable PairFp on Pair under fixed_priority;\n"
            ),
        )
    };
    let control = make("");
    let root = TestRoot::new();
    let mut exec = root.exec();
    let system = control.system();
    let timed = TimedSystem::new(&system, "M", &exec).unwrap();
    let product = TaskProductSystem::new(timed, "PairFp", &exec).unwrap();
    let initial = product.initial(&mut exec).unwrap().remove(0);
    let candidates = product.source_steps(&initial, &mut exec).unwrap();
    let first = candidates
        .iter()
        .position(|step| step.activations.iter().any(|task| task.task == "a"))
        .unwrap();
    let later = candidates
        .iter()
        .position(|step| step.activations.iter().any(|task| task.task == "b"))
        .unwrap();
    assert!(
        first < later,
        "the valid selected candidate precedes the unresolved candidate"
    );
    let trace = TaskProductTrace {
        initial_state: 0,
        lasso_entry: None,
        steps: vec![TaskProductTraceStep {
            delay: fixture_boxed_rational(0, 1),
            transition: candidates[first].transitions().remove(0),
        }],
    };
    let payload = finite_payload(&product, &trace, &mut exec);
    replay_finite(&control, &product, &trace);
    // Only the other checked task's jitter changes. This genuine first-task
    // prefix remains selected, while a later candidate has a native refusal.
    let world = make(" jitter 1 ms");
    let system = world.system();
    let (subject, claim) = replay_inputs(&world);
    let root = TestRoot::new();
    let mut exec = root.exec();
    let result = fsl_replay::replay_task_product_trace(
        &subject,
        &claim,
        fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
        &payload,
        &mut TaskReplayResources {
            exec: &mut exec,
            identity: system.identity_limits(),
            storage: fsl_replay::checker_storage(1_073_741_824),
        },
    );
    assert!(
        matches!(
            result,
            Err(Refused::Product(
                fsl_eval::simulation::model::TaskProductReplayRefusal::UnresolvedChoice
            ))
        ),
        "{result:?}"
    );
}

#[trace("FR-237-AC-16")]
#[test]
fn public_task_replay_uses_the_original_cancel_context() {
    let world = tick_world(&["a", "b"]);
    let model_root = TestRoot::new();
    let model_exec = model_root.exec();
    let system = world.system();
    let timed = TimedSystem::new(&system, "M", &model_exec).unwrap();
    let product = TaskProductSystem::new(timed, "TwoFp", &model_exec).unwrap();
    let payload = refutation_of(&product);
    let (subject, claim) = replay_inputs(&world);
    for cancelled in [true, false] {
        let fixture = if cancelled {
            FixtureContext::new().with_deadline()
        } else {
            FixtureContext::new()
        };
        let root = TestRoot::with_cancel(fixture.bounds().cancel());
        let mut exec = root.exec();
        let _ =
            fsl_replay_certificate_check::measurement_support::take_retained_bytes_measurement();
        let result = fsl_replay::replay_task_product_counterexample(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                exec: &mut exec,
                identity: system.identity_limits(),
                storage: fsl_replay::checker_storage(1_073_741_824),
            },
        );
        if cancelled {
            assert!(
                matches!(&result, Err(Refused::Resources(fsl_replay::CheckerResourceRefusal::Stopped(record))) if record.cause == fsl_foundation::stop_record::StopCause::Deadline),
                "a cancelled context stops the replay, never a verdict: {result:?}"
            );
        } else {
            assert!(
                matches!(
                    result
                        .as_ref()
                        .map(fsl_replay::ModelTraceSettlement::observation),
                    Ok(fsl_replay::ModelTraceObservation::Reproduced { .. })
                ),
                "{result:?}"
            );
            let retained =
                fsl_replay_certificate_check::measurement_support::take_retained_bytes_measurement(
                );
            assert!(
                retained.total > 0,
                "successful replay should retain checker-owned bytes"
            );
            eprintln!(
                "QSL4938 storage-measure route=fsl-analyze owner=CheckerResources public_task_replay retained_bytes={} peak_bytes={} location=fsl-analyze/tests/it/task_product/replay_admission.rs::public_task_replay_uses_the_original_cancel_context",
                retained.total,
                retained.peak,
            );
        }
    }
}

fn alias_world(aliases: [&str; 2], foreign: bool) -> crate::timed_world::World {
    let [a, b] = aliases;
    let doc = document(&[], &[("tick", &["phase"])]);
    let other = crate::timed_world::renamed_package(&doc, "test/other");
    let identity = if foreign { "test/other" } else { "test/timed" };
    crate::timed_world::world_built_with_packages(
        &doc,
        &[&other],
        crate::zone_search::TIMED,
        &format!(
            "model N = \"{identity}\";\n{DENSE}\
         pre TickReady using v on M::Call::tick {{ self.phase = 0 }}\n\
         post TickFired using v on M::Call::tick {{ self.phase = 1 }}\n\
         taskset Two {{ task a sporadic 10 ms deadline 2 ms bcet 3 ms wcet 3 ms priority 1 lo; \
         task b sporadic 10 ms deadline 10 ms bcet 1 ms wcet 1 ms priority 2 lo; }}\n\
         release Two.a on {a}::Call::tick;\nrelease Two.b on {b}::Call::tick;\n\
         schedulable TwoFp on Two under fixed_priority;\n"
        ),
    )
}

/// Both units bind N. Only the unit with the releases owns the selected
/// operation, and its dense clock is declared through M.
fn colliding_alias_world(selected_first: bool) -> crate::timed_world::World {
    use crate::shared_world::{parse_unit, UnitSource};
    use filament_semantic_value::checking::{CheckMode, CheckingLimits};
    use fsl_semantics::check::{AssemblyLimits, PackageDeclarations};
    use fsl_semantics::model::accounting::ModelNormalizationLimits;
    use fsl_semantics::model::intake::admit_units;

    let mut world = alias_world(["N", "N"], false);
    let selected = std::str::from_utf8(&world.extra.unit).unwrap();
    let other = "language \"ix:native\" edition \"1-draft\";\n\
                 profile v = \"filament.model.complete/v1\";\n\
                 profile t = \"filament.temporal.complete/v1\";\n\
                 model N = \"test/other\";\n";
    let sources = if selected_first {
        [selected, other]
    } else {
        [other, selected]
    };
    let context = fsl_cst::ParserContext::new();
    let fixture = FixtureContext::new();
    let units = [("a", "a.native"), ("b", "b.native")]
        .into_iter()
        .zip(sources)
        .map(|((identity, path), text)| {
            let (parsed, unit) = parse_unit(
                &context,
                text,
                &UnitSource {
                    authority: "test",
                    identity,
                    path,
                },
            )
            .expect("each genuine source unit parses");
            (parsed.source().reference().clone(), unit)
        })
        .collect::<Vec<_>>();
    let selections = units
        .iter()
        .map(|(_, unit)| unit.selections().models.as_slice())
        .collect::<Vec<_>>();
    let models = admit_units(
        &selections,
        &world.documents.packages,
        ModelNormalizationLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("both declarations select their own model");
    let graph = PackageDeclarations::assemble_units(
        "package".to_owned(),
        units,
        models,
        Vec::new(),
        AssemblyLimits::default(),
        fixture.bounds(),
        fixture.storage(),
    )
    .expect("both source units assemble")
    .with_unwritten_timed_members()
    .check(
        CheckMode::Linked,
        CheckingLimits::default(),
        &fsl_eval::value::S6aRewardEvaluator,
    )
    .expect("the task unit and its sibling check together");
    world.package = std::sync::Arc::new(fsl_package::CheckedPackage::link(graph));
    world
}

#[trace("FR-249-AC-18")]
#[test]
fn concrete_replay_resolves_reused_alias_in_the_releasing_unit() {
    let original = tick_world(&["a", "b"]);
    let model_root = TestRoot::new();
    let model_exec = model_root.exec();
    let system = original.system();
    let timed = TimedSystem::new(&system, "M", &model_exec).unwrap();
    let product = TaskProductSystem::new(timed, "TwoFp", &model_exec).unwrap();
    let payload = refutation_of(&product);
    for selected_first in [true, false] {
        let world = colliding_alias_world(selected_first);
        let request = world.request();
        assert_eq!(request.input.model_identity("N"), None, "no global alias");
        let bindings = world.package.checked().task_sets().releases();
        assert_eq!(bindings.len(), 2);
        for binding in bindings {
            assert_eq!(binding.operation().model(), "N");
            assert_eq!(binding.operation().key().package, "test/timed");
        }
        let (subject, claim) = replay_inputs(&world);
        let root = TestRoot::new();
        let mut exec = root.exec();
        let result = fsl_replay::replay_task_product_trace(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                exec: &mut exec,
                identity: world.system().identity_limits(),
                storage: fsl_replay::checker_storage(1_073_741_824),
            },
        );
        assert!(
            result.is_ok(),
            "selected_first={selected_first}: {result:?}"
        );
    }
}

#[trace("FR-249-AC-18", "FR-237-AC-16")]
#[test]
fn concrete_replay_keeps_same_model_alias_releases_and_refuses_a_foreign_binding() {
    let original = tick_world(&["a", "b"]);
    let model_root = TestRoot::new();
    let model_exec = model_root.exec();
    let system = original.system();
    let timed = TimedSystem::new(&system, "M", &model_exec).unwrap();
    let product = TaskProductSystem::new(timed, "TwoFp", &model_exec).unwrap();
    let payload = refutation_of(&product);
    // Only M declares time. Even the first release can name N, and no
    // release needs to use the clock owner's spelling.
    for (aliases, foreign) in [
        (["M", "N"], false),
        (["N", "M"], false),
        (["N", "N"], false),
        (["M", "N"], true),
        (["N", "M"], true),
    ] {
        let world = alias_world(aliases, foreign);
        let (subject, claim) = replay_inputs(&world);
        let root = TestRoot::new();
        let mut exec = root.exec();
        let result = fsl_replay::replay_task_product_trace(
            &subject,
            &claim,
            fsl_eval::simulation::model::DEFAULT_MAX_CLOCKS,
            &payload,
            &mut TaskReplayResources {
                exec: &mut exec,
                identity: world.system().identity_limits(),
                storage: fsl_replay::checker_storage(1_073_741_824),
            },
        );
        if foreign {
            assert!(
                matches!(
                    result,
                    Err(Refused::Plan(
                        fsl_eval::simulation::model::TaskProductPlanRefusal::UnknownTimedOperation
                    ))
                ),
                "foreign binding under aliases {aliases:?}: {result:?}"
            );
        } else {
            assert!(
                result.is_ok(),
                "same checked model under aliases {aliases:?}: {result:?}"
            );
            // Observe the source plan separately. Replay above always uses
            // the original M-only counterexample, never this plan's output.
            let system = world.system();
            let timed = TimedSystem::new(&system, "M", &model_exec).unwrap();
            let plan =
                fsl_eval::simulation::model::TaskProductPlan::new(&timed, "TwoFp", &model_exec)
                    .expect("both checked aliases belong to M's timed model");
            assert_eq!(plan.releases.len(), 2);
            for (i, alias) in aliases.into_iter().enumerate() {
                let retained = &plan.releases[i];
                let original = &product.plan().releases[i];
                assert_eq!(retained.task.name(), ["a", "b"][i]);
                assert_eq!(retained.release.operation().model(), alias);
                assert_eq!(
                    retained.release.operation().key(),
                    original.release.operation().key()
                );
                assert_eq!(
                    retained.release.operation().declaring(),
                    original.release.operation().declaring()
                );
                assert_eq!(retained.operation, original.operation);
                assert_eq!(plan.tasks[i].releases, [i]);
            }
        }
    }
}
