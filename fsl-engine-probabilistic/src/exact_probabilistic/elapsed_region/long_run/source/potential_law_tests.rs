// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
type Admission<'a, O> = <O as ProbabilityOperations>::Admission<'a, 'static>;
use super::tests::{constants, funded, interrupted, storage_stop, storage_stop_at};
use crate::exact_probabilistic::item::fixture;
use filament_exact::CancelCause;
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

fn not_markov(error: Error) -> Box<fsl_eval::simulation::model::NotMarkov> {
    match error {
        Error::Product(error) => match *error {
            ProductRefusal::NotMarkov(cause) => cause,
            other => panic!("expected NotMarkov, got {other:?}"),
        },
        other => panic!("expected native NotMarkov, got {other:?}"),
    }
}

fn exercise<'model, S: Scenario<'model>>(scenario: &mut S, case: u8) {
    let (request, claim, _) = scenario.fixture(usize::from(case));
    let limits = ProbabilityDocumentLimits::for_exact(&scenario.exact_limits());
    let setup = funded(
        &scenario.exact_limits(),
        Cancel::new(),
        limits.storage_bytes,
        23,
    );
    let item = setup.item;
    let cancel = item.cancel();
    let system = ModelSystem::new_probability_worker(request, &mut item.ctx_mut()).unwrap();
    let ProbForm::LongRunFraction { predicate, .. } = &claim.form() else {
        panic!("long-run predicate");
    };
    let timed = TimedSystem::for_subject(&system, claim.subject(), &item.ctx()).unwrap();
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .unwrap();
    let keys = key::NativeKeys::new(
        &timed,
        (&grid.caps, grid.scale),
        None,
        None,
        IdentityLimits::default(),
        &mut admission,
    )
    .unwrap();
    let initial = timed
        .initial(&item.ctx())
        .expect("the fixture initial domain constructs")
        .remove(0);
    let ticks = if matches!(case, 1..=3) { 1 } else { 0 };
    let physical = timed
        .delay(
            &initial,
            &item.integer(i64::try_from(ticks).unwrap()).unwrap(),
            &mut item.ctx_mut(),
        )
        .unwrap()
        .unwrap();
    let places: Vec<_> = grid
        .caps
        .iter()
        .map(|cap| {
            if ticks >= *cap {
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated
            } else {
                fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(
                    ticks,
                )
            }
        })
        .collect();
    let region =
        super::super::super::super::super::region::Region::of(&grid.caps, &places).unwrap();
    let geometry = Geometry {
        live: (0..timed.places().len()).collect(),
        corner: grid.caps.iter().map(|cap| ticks.min(cap - 1)).collect(),
        region,
    };
    let source = Source {
        product: ProbProduct {
            states: Vec::new(),
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        },
        positions: Vec::new(),
        enabled: Vec::new(),
        observations: SourceSet::new(true),
        dead: Vec::new(),
        residual_choice: false,
        physical_locks: Vec::new(),
        continuation: None,
    };
    // PORT-JUDGEMENT: a view's leases are released when it drops. The setup's
    // spend is read while its view is open, and the case-5 view is opened over
    // an item already holding that prefix and bounded at it, so its first
    // growth is the denial the old per-view bound at `prefix` produced.
    let prefix = setup.live();
    drop(admission);
    let tight = funded(&scenario.exact_limits(), Cancel::new(), prefix, prefix);
    let view = if case == 5 { tight.item } else { item };
    if case == 6 {
        cancel.cancel(CancelCause::Requested);
    }
    if case == 7 {
        cancel.cancel(CancelCause::Deadline);
        cancel.cancel(CancelCause::Requested);
    }
    let admission = scenario.operations().admission(view);
    let opened = if case == 5 {
        tight.live()
    } else {
        setup.live()
    };
    let (one, zero, no_rewards) = constants(item);
    let mut builder = Builder {
        system: &system,
        timed: &timed,
        predicate,
        claim,
        activation: None,
        binding: None,
        instance: None,
        caps: &grid.caps,
        scale: grid.scale,
        limits,
        cancel,
        admission,
        key: |position: &Position, budget: &mut Admission<'_, S::Operations>| {
            keys.key(&timed, position, budget, cancel)
        },
        one,
        zero,
        no_rewards,
        source,
        known: SourceMap::new(true),
        pending: VecDeque::new(),
        windows: Vec::new(),
    };
    if (5..=7).contains(&case) {
        let mut entered = false;
        let potential = builder
            .potential_laws_in(physical.discrete(), &geometry, None, |_, _, _| {
                entered = true;
                Ok(())
            })
            .unwrap_err();
        assert!(
            !entered,
            "the scoped consumer never runs after query denial"
        );
        let current = builder
            .laws_in(physical.discrete(), &geometry, None)
            .err()
            .expect("Current shares original stop");
        let window = builder
            .window_laws_in(physical.discrete(), &geometry, None)
            .err()
            .expect("WindowInventory shares original stop");
        for error in [potential, current, window] {
            match (case, error) {
                (5, error) => assert!(storage_stop_at(&error, prefix), "{error:?}"),
                (6, error) => assert!(interrupted(&error, StopCause::Cancelled), "{error:?}"),
                (7, error) => assert!(interrupted(&error, StopCause::Deadline), "{error:?}"),
                (_, error) => panic!("original first stop changed: {error:?}"),
            }
        }
        let live = if case == 5 {
            tight.live()
        } else {
            setup.live()
        };
        drop(builder);
        assert_eq!(live, opened);
        return;
    }
    if case == 0 {
        let current = builder
            .laws_in(physical.discrete(), &geometry, None)
            .unwrap();
        let windows = builder
            .window_laws_in(physical.discrete(), &geometry, None)
            .unwrap();
        assert_eq!(
            current.len(),
            4,
            "two native Boolean identities times two Clock selectors"
        );
        let schedules: BTreeSet<_> = current
            .iter()
            .map(|law| law.schedule.as_bytes().to_vec())
            .collect();
        assert_eq!(
            schedules.len(),
            4,
            "every full native Schedule remains distinct"
        );
        for law in &current {
            assert_eq!(
                current
                    .iter()
                    .filter(|other| other.identity == law.identity)
                    .count(),
                2,
                "each nonrandom Boolean identity retains both original Clock selectors"
            );
        }
        builder
            .potential_laws_in(
                physical.discrete(),
                &geometry,
                None,
                |builder, physical, mut laws| {
                    assert_eq!(laws.len(), current.len());
                    for ((law, old), window) in laws.iter_mut().zip(&current).zip(&windows) {
                        assert_eq!(law.identity, old.identity);
                        assert_eq!(law.selected, old.selected);
                        assert_eq!(law.schedule, old.schedule);
                        assert_eq!(law.schedule, window.schedule);
                        assert_eq!(law.draws.len(), 2);
                        for ((draw, old), window) in
                            law.draws.iter().zip(&old.draws).zip(&window.draws)
                        {
                            assert_eq!(draw.transition, old.transition);
                            assert_eq!(draw.probability, old.probability);
                            assert_eq!(draw.probability, window.probability);
                            assert!(fsl_eval::simulation::model::same_values(
                                &draw.random,
                                &old.random
                            ));
                            assert!(
                                draw.transition.arguments().len() > draw.effect.0.arguments().len(),
                                "Clock selector is retained separately from kernel draw"
                            );
                            assert!(draw
                                .effect
                                .1
                                .iter()
                                .all(|step| step.transition() == &draw.transition));
                            assert_eq!(draw.effect.1.len(), 1);
                            assert_eq!(draw.posts.len(), old.posts.len());
                            for (post, old) in draw.posts.iter().zip(&old.posts) {
                                assert_eq!(
                                    (builder.key)(post, &mut builder.admission)?,
                                    (builder.key)(old, &mut builder.admission)?
                                );
                            }
                        }
                        builder.validate_current_law(physical, &geometry, law)?;
                    }
                    Ok(())
                },
            )
            .unwrap();
    } else if matches!(case, 1 | 2) {
        let old = not_markov(
            builder
                .laws_in(physical.discrete(), &geometry, None)
                .err()
                .expect("original Current refuses"),
        );
        let selected = builder
            .potential_laws_in(
                physical.discrete(),
                &geometry,
                None,
                |builder, physical, mut laws| {
                    assert_eq!(laws.len(), 4);
                    assert!(laws.iter().all(|law| law.draws.len() == 2));
                    let law = if case == 1 {
                        laws.iter_mut()
                            .find(|law| law.draws.iter().any(|draw| draw.posts.is_empty()))
                            .expect("native mixed selector")
                    } else {
                        &mut laws[0]
                    };
                    let draw = if case == 1 {
                        law.draws.iter().find(|draw| draw.posts.is_empty()).unwrap()
                    } else {
                        &law.draws[0]
                    };
                    let expected = if case == 1 {
                        &draw.transition
                    } else {
                        draw.effect.0
                    };
                    assert_ne!(&draw.transition, draw.effect.0);
                    assert_eq!(
                        &old.drawn_transition, expected,
                        "zero/full vs multi/kernel stage identity is preserved"
                    );
                    let error = builder
                        .validate_current_law(physical, &geometry, law)
                        .expect_err("selected whole law must refuse");
                    Ok(not_markov(error))
                },
            )
            .unwrap();
        assert_eq!(old, selected);
        assert_eq!(selected.post_states, if case == 1 { 0 } else { 2 });
    } else if case == 3 {
        let original = builder
            .laws_in(physical.discrete(), &geometry, None)
            .unwrap();
        let a = original
            .iter()
            .find(|law| law.identity.operation.contains("Call/a"))
            .unwrap();
        let after_a = &a.draws[0].posts[0];
        let after_c = builder
            .potential_laws_in(
                &after_a.model,
                &after_a.geometry,
                None,
                |builder, physical, mut laws| {
                    assert_eq!(laws.len(), 2);
                    let b = laws
                        .iter()
                        .find(|law| law.identity.operation.contains("Call/b"))
                        .unwrap();
                    assert_eq!(b.draws.len(), 2);
                    assert!(b.draws.iter().any(|draw| draw.posts.is_empty()));
                    assert!(b.draws.iter().any(|draw| !draw.posts.is_empty()));
                    let workload = system.input().probabilistic.workload("Quiet").unwrap();
                    let zero = builder.zero.clone();
                    let one = builder.one.clone();
                    let mut probabilities = vec![zero.clone(); laws.len()];
                    original_ready_probabilities(
                        builder,
                        &mut probabilities,
                        |builder, index| {
                            let law = &laws[index];
                            assert!(original.iter().any(|ready| ready.schedule == law.schedule));
                            let count = original
                                .iter()
                                .filter(|ready| ready.identity.operation == law.identity.operation)
                                .count();
                            for (operation, value) in workload.operations() {
                                builder.poll()?;
                                let system = builder.system;
                                let text = builder.keyed(|ctx| {
                                    system.operation_text_with_budget(
                                        operation.declaring(),
                                        operation.name(),
                                        IdentityLimits::default(),
                                        ctx,
                                    )
                                })?;
                                if text == Some(law.identity.operation.as_str()) {
                                    let value = builder.item().copy(value)?;
                                    return Ok(Some((value, count)));
                                }
                            }
                            Err(ProbabilityDocumentError::ObjectiveMismatch.into())
                        },
                        |builder, count| {
                            let count = Integer::from(
                                u64::try_from(count)
                                    .map_err(|_| ProbabilityDocumentError::KeySizeOverflow)?,
                            );
                            builder
                                .admission
                                .integer(&count)
                                .map_err(|_| Error::Document(builder.admission.denied()))?;
                            Ok(builder.item().from_integer(&count)?)
                        },
                        |builder, op| builder.arithmetic(op),
                        zero,
                        one,
                    )?;
                    let c = laws
                        .iter()
                        .position(|law| law.identity.operation.contains("Call/c"))
                        .unwrap();
                    for (index, mass) in probabilities.iter().enumerate() {
                        assert_eq!(
                            mass,
                            &if index == c {
                                builder.one.clone()
                            } else {
                                builder.zero.clone()
                            }
                        );
                    }
                    builder.validate_current_law(physical, &after_a.geometry, &mut laws[c])?;
                    Ok(laws[c].draws[0].posts.remove(0))
                },
            )
            .unwrap();
        builder
            .potential_laws_in(&after_c.model, &after_c.geometry, None, |_, _, laws| {
                assert!(
                    !laws
                        .iter()
                        .any(|law| law.identity.operation.contains("Call/b")),
                    "C's real post makes every B draw infeasible"
                );
                Ok(())
            })
            .unwrap();
    } else if case == 4 {
        for ticks in 0..=2 {
            let region = super::super::super::super::super::region::Region::of(
                    &grid.caps,
                    &[if ticks >= grid.caps[0] {
                        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Saturated
                    } else {
                        fsl_replay_base::probability_certificate::region_key::types::ClockPlace::Integer(ticks)
                    }],
                )
                .unwrap();
            let reached = Geometry {
                live: vec![0],
                corner: vec![ticks.min(grid.caps[0] - 1)],
                region,
            };
            builder.potential_laws_in(initial.discrete(), &reached, None, |builder, _, laws| {
                    let reset = laws.iter().find(|law| law.identity.operation.contains("Call/reset")).unwrap().draws[0].effect.1[0];
                    let noop = laws.iter().find(|law| law.identity.operation.contains("Call/noop")).unwrap().draws[0].effect.1[0];
                    let comparison = builder.physical_class_is_distinct(&reached, &[reset], noop);
                    match ticks {
                        0 => assert!(!comparison.unwrap(), "same native model and physical clock value"),
                        1 => assert!(comparison.unwrap(), "same model but reset0 differs from carried1"),
                        2 => assert!(matches!(comparison, Err(Error::Kernel(error)) if matches!(error.as_ref(), crate::exact_probabilistic::reset_long_run::BuildError::OutsideStage)), "saturation never invents clock equality"),
                        _ => unreachable!(),
                    }
                    Ok(())
                }).unwrap();
        }
    }
    if case == 8 {
        builder
            .potential_laws_in(
                physical.discrete(),
                &geometry,
                None,
                |builder, physical, mut laws| {
                    assert!(!laws.is_empty());
                    cancel.cancel(CancelCause::Deadline);
                    cancel.cancel(CancelCause::Requested);
                    assert!(matches!(
                        builder.validate_current_law(physical, &geometry, &mut laws[0]),
                        Err(ref error) if interrupted(error, StopCause::Deadline)
                    ));
                    Ok(())
                },
            )
            .unwrap();
    }
    assert!(
        builder.source.observations.is_empty(),
        "hypothetical law posts never read P"
    );
    assert!(builder.source.product.edges.is_empty());
    assert!(builder.source.positions.is_empty());
}

#[trace("FR-196-AC-25", "FR-196-AC-29", "FR-204-AC-43", "FR-204-AC-45")]
fn potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(scenario, 0);
}

#[trace("FR-187-AC-3", "FR-196-AC-25", "FR-204-AC-43")]
fn potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(scenario, 1);
    exercise(scenario, 2);
}

#[trace("FR-187-AC-3", "FR-204-AC-20")]
fn potential_native_weights_precede_selected_pm3_and_real_disabling_post<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(scenario, 3);
}

#[trace("FR-187-AC-3", "FSpec-FR-725-AC-16")]
fn potential_native_effect_comparator_retains_clock_and_unknown_distinctions<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    exercise(scenario, 4);
}

#[trace("FR-204-AC-45")]
fn potential_native_query_preserves_original_spent_prefix_and_first_stop<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for case in 5..=8 {
        exercise(scenario, case);
    }
}

type CopyKey<A> = fn(&Position, &mut A) -> Result<ProbabilityProductKey, ProbabilityDocumentError>;

fn owned_native_schedules<'model, S: Scenario<'model>>(scenario: &mut S) -> Vec<Schedule> {
    let (request, _, _) = scenario.fixture(0);
    let item = fixture::shared(Cancel::new());
    let system = ModelSystem::new_probability_worker(request, &mut item.ctx_mut()).unwrap();
    let timed = TimedSystem::new(&system, "M", &item.ctx()).unwrap();
    let initial = timed
        .initial_with_budget(IdentityLimits::default(), &item.ctx())
        .unwrap()
        .remove(0);
    let expansion = timed
        .guarded_expansion_with_budget(
            initial.discrete(),
            IdentityLimits::default(),
            &mut item.ctx_mut(),
        )
        .unwrap()
        .unwrap();
    assert!(expansion.undefined.is_none());
    assert!(expansion.refused.is_none());
    let mut schedules = std::collections::BTreeMap::new();
    for step in expansion.steps {
        let selected = system.scheduled_transition(step.transition()).unwrap();
        let bytes = system
            .scheduled_transition_key_bytes_with_budget(
                &selected,
                IdentityLimits::default(),
                &item.ctx(),
            )
            .unwrap();
        let schedule = Schedule::read_canonical_with_budget(
            &bytes,
            IdentityLimits::default(),
            item.bounds(),
            item.storage(),
        )
        .unwrap();
        schedules.entry(bytes).or_insert(schedule);
    }
    assert_eq!(
        schedules.len(),
        4,
        "two Clock selectors and two nonrandom Booleans"
    );
    schedules.into_values().collect()
}

fn encoded_schedule(schedule: &Schedule) -> Vec<u8> {
    filament_canonical::to_vec(
        schedule,
        filament_canonical::Limits::new(IdentityLimits::default().input_bytes),
    )
    .unwrap()
}

fn native_copy_history<'model, S: Scenario<'model>>(scenario: &mut S) -> Source {
    let (request, claim, reference) = scenario.fixture(0);
    let reference = reference.expect("the original source binding is supplied");
    let limits = ProbabilityDocumentLimits::for_exact(&scenario.exact_limits());
    let setup = funded(
        &scenario.exact_limits(),
        Cancel::new(),
        limits.storage_bytes,
        23,
    );
    let item = setup.item;
    let cancel = item.cancel();
    let system = ModelSystem::new_probability_worker(request, &mut item.ctx_mut()).unwrap();
    let timed = TimedSystem::new(&system, "M", &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let mut admission = scenario.operations().admission(item);
    let grid = super::super::grid::derive(&timed, claim, &scenario.exact_limits(), &mut admission)
        .unwrap();
    every_free_native(
        Subject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        limits,
        cancel,
        admission,
    )
    .expect("the original complete Given and tied source")
}

#[trace("FR-196-AC-25", "FR-196-AC-28", "FR-204-AC-45")]
fn native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let originals = owned_native_schedules(scenario);
    let expected = originals.iter().map(encoded_schedule).collect::<Vec<_>>();
    let exact = funded(&scenario.exact_limits(), Cancel::new(), 1 << 30, 31);
    let mut admission = scenario.operations().admission(exact.item);
    let copied = originals
            .iter()
            .map(|schedule| {
                Builder::<Admission<'_, S::Operations>, CopyKey<Admission<'_, S::Operations>>>::copy_schedule(
                    schedule,
                    &mut admission,
                )
                .unwrap()
            })
            .collect::<Vec<_>>();
    drop(originals);
    for (schedule, expected) in copied.iter().zip(&expected) {
        assert_eq!(schedule.as_bytes(), expected);
        assert_eq!(
            encoded_schedule(schedule),
            *expected,
            "the separately owned Document must encode the same complete payload"
        );
    }
    assert_eq!(
        copied
            .iter()
            .map(encoded_schedule)
            .collect::<BTreeSet<_>>()
            .len(),
        4,
        "opaque selectors must not collapse to the nonrandom Boolean identity"
    );
}

#[trace("FR-204-AC-45")]
fn native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let schedules = owned_native_schedules(scenario);
    let original = &schedules[0];
    let expected = encoded_schedule(original);
    let limits = scenario.exact_limits();
    // PORT-JUDGEMENT: the old counter kept the bytes a copy spent after its
    // view was gone. A copy's native work is leased from the item and the
    // leases of the view and of the work released with it, so `native_spent`
    // is read while the view and the copy are both open, and each later run
    // is a fresh item bounded at that allowance with the old prefix of 31.
    let native_spent = {
        let exact = funded(&limits, Cancel::new(), 1 << 30, 31);
        let mut admission = scenario.operations().admission(exact.item);
        let copied = Builder::<
                Admission<'_, S::Operations>,
                CopyKey<Admission<'_, S::Operations>>,
            >::copy_schedule(original, &mut admission)
            .unwrap();
        assert_eq!(encoded_schedule(&copied), expected);
        exact.live()
    };
    assert!(
        native_spent > 31 + u64::try_from(expected.len()).unwrap(),
        "the original reader owns temporary and retained Document/writer requests, not just bytes"
    );
    for short in [false, true] {
        let bound = native_spent - u64::from(short);
        let exact = funded(&limits, Cancel::new(), bound, 31);
        let mut admission = scenario.operations().admission(exact.item);
        match (
                short,
                Builder::<Admission<'_, S::Operations>, CopyKey<Admission<'_, S::Operations>>>::copy_schedule(
                    original,
                    &mut admission,
                ),
            ) {
                (false, Ok(copied)) => {
                    assert_eq!(copied.as_bytes(), expected);
                    assert_eq!(encoded_schedule(&copied), expected);
                    assert_eq!(exact.live(), native_spent);
                }
                (true, Err(error)) => {
                    assert!(storage_stop(&error, bound, native_spent), "{error:?}");
                    // PORT-JUDGEMENT: the old assertion kept the admitted
                    // partial work spent (`31 < storage < native_spent`); the
                    // failed copy's partial leases are released with it, so
                    // only the upper bound of that range is kept.
                    assert!(
                        exact.live() < native_spent,
                        "the refused copy leaves nothing beyond the allowance"
                    );
                }
                (_, other) => panic!("complete native copy disposition changed: {other:?}"),
            }
        drop(admission);
        assert_eq!(encoded_schedule(original), expected);
    }
}

#[trace("FR-204-AC-45")]
fn native_schedule_copy_first_work_and_original_deadline_precede_storage<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let schedules = owned_native_schedules(scenario);
    {
        let exact = funded(&scenario.exact_limits(), Cancel::new(), 31, 31);
        exact.item.cancel().cancel(CancelCause::Deadline);
        exact.item.cancel().cancel(CancelCause::Requested);
        let mut admission = scenario.operations().admission(exact.item);
        match (
                true,
                Builder::<Admission<'_, S::Operations>, CopyKey<Admission<'_, S::Operations>>>::copy_schedule(
                    &schedules[0],
                    &mut admission,
                ),
            ) {
                (true, Err(error)) if interrupted(&error, StopCause::Deadline) => {}
                (_, other) => panic!("the actual caller first stop changed: {other:?}"),
            }
        assert_eq!(exact.live(), 31);
        drop(admission);
        assert_eq!(exact.live(), 31);
    }
}

#[trace("FR-196-AC-28", "FR-196-AC-31", "FR-204-AC-45")]
fn native_copy_family_retains_full_given_fire_and_remaining_histories<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let source = native_copy_history(scenario);
    let fire = source
        .positions
        .iter()
        .find_map(|position| match &position.control {
            GeneralLongRunControl::Fire {
                ready, given, tie, ..
            } if given.len() == 3 && tie.len() == 3 => Some((ready, given, tie)),
            _ => None,
        })
        .expect("the complete original three-identity Given minimum tie exists");
    let GeneralLongRunControl::Given { given, .. } = &source.positions.iter()
            .find(|position| matches!(&position.control,
                GeneralLongRunControl::Given { ready, given, .. } if ready == fire.0 && given == fire.1))
            .expect("the immutable original public Given vector survives copying").control
        else { unreachable!() };
    assert!(given.iter().all(|(_, delay)| *delay == 1));
    assert_eq!(
        given
            .iter()
            .map(|(schedule, _)| encoded_schedule(schedule))
            .collect::<Vec<_>>(),
        fire.2.iter().map(encoded_schedule).collect::<Vec<_>>()
    );
    let remaining = source
        .positions
        .iter()
        .find_map(|position| match &position.control {
            GeneralLongRunControl::Tied { remaining, .. } if remaining.len() == 2 => {
                Some(remaining)
            }
            _ => None,
        })
        .expect("an actual first due post retains the other original identities");
    for schedule in remaining {
        assert!(fire
            .2
            .iter()
            .any(|original| encoded_schedule(original) == encoded_schedule(schedule)));
        assert_eq!(encoded_schedule(schedule), schedule.as_bytes());
    }
    assert!(
        source
            .positions
            .iter()
            .any(|position| matches!(position.control, GeneralLongRunControl::Wait { .. })),
        "the original Given wait control is materialized"
    );
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors" => {
            potential_native_laws_preserve_ordinary_rows_and_full_clock_selectors(scenario)
        }
        "potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics" => {
            potential_native_selected_zero_and_multiple_keep_original_stage_diagnostics(scenario)
        }
        "potential_native_weights_precede_selected_pm3_and_real_disabling_post" => {
            potential_native_weights_precede_selected_pm3_and_real_disabling_post(scenario)
        }
        "potential_native_effect_comparator_retains_clock_and_unknown_distinctions" => {
            potential_native_effect_comparator_retains_clock_and_unknown_distinctions(scenario)
        }
        "potential_native_query_preserves_original_spent_prefix_and_first_stop" => {
            potential_native_query_preserves_original_spent_prefix_and_first_stop(scenario)
        }
        "native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document" => {
            native_schedule_copy_preserves_full_opaque_selectors_and_encoded_document(scenario)
        }
        "native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result" => {
            native_schedule_copy_exact_and_short_original_prefix_stop_without_partial_result(
                scenario,
            )
        }
        "native_schedule_copy_first_work_and_original_deadline_precede_storage" => {
            native_schedule_copy_first_work_and_original_deadline_precede_storage(scenario)
        }
        "native_copy_family_retains_full_given_fire_and_remaining_histories" => {
            native_copy_family_retains_full_given_fire_and_remaining_histories(scenario)
        }
        _ => return false,
    }
    true
}
