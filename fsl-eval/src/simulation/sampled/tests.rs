// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-188 (TC-623): `sample_probabilistic` over the fixtures of
//! [`super::world`], with the digest count [`super::sample_counted`]
//! returns as the test-only digest counter.

use filament_exact::{Cancel, CancelCause, Integer, Value};
use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::trace;

use super::world::{self, field, initial, World};
use super::{
    replay_record, sample_counted, Draw, DrawValue, SampleStop, SampledBehaviour, SampledRecord,
    SampledReplay, Sampling,
};
use crate::simulation::choice::{DrawPreimage, TotalAboveDrawRange};
use crate::simulation::key::plain_digest;
use crate::simulation::model::probabilistic::same_values;
use crate::simulation::model::{ModelSimState, ModelSystem, TransitionId};

fn sampler() -> DefinitionRef {
    DefinitionRef::new("agent-ix", "filament.simulation.sampler/v1").expect("a valid DefinitionRef")
}

/// The canonical key of `state` under a fresh test route.
fn state_key(system: &ModelSystem<'_>, state: &ModelSimState) -> crate::simulation::StateKey {
    crate::simulation::test_route::with_ctx(|ctx| system.canonical_state_key(state, ctx))
        .expect("a state key")
}

/// Sample `world` under `workload` from its initial state, with the
/// digests computed.
fn sample(
    world: &World,
    workload: &str,
    sampler: &DefinitionRef,
    (seed, trace, positions): (u64, u64, u64),
    cancel: &Cancel,
) -> (Result<SampledBehaviour, SampleStop>, u64) {
    let system = world.system();
    let start = initial(&system);
    let bounds =
        filament_exact::Bounds::new(crate::simulation::test_route::limits(), cancel.clone());
    let mut ctx = crate::simulation::test_route::root(&bounds);
    sample_counted(
        &system,
        &Sampling {
            workload: world.workload(workload),
            start: &start,
            sampler,
            seed,
            trace,
            positions,
        },
        &mut ctx,
    )
}

/// FR-188-AC-1 (TC-623 step 1): a sampler `DefinitionRef` of another
/// identity is refused `GeneratorMismatch` with no digest computed.
#[trace("TC-623", "FR-188-AC-1")]
#[test]
fn another_generator_is_refused_before_any_draw() {
    let world = World::new(&world::coin());
    let other = DefinitionRef::new("agent-ix", "filament.simulation.other/v1").expect("valid");
    let (result, digests) = sample(&world, "Unit", &other, (424_242, 0, 3), &Cancel::new());
    assert_eq!(
        result,
        Err(SampleStop::GeneratorMismatch { supplied: other })
    );
    assert_eq!(digests, 0);
}

/// FR-188-AC-4 (TC-623 step 3): on `Lone` every choice is over one item,
/// so a step computes no digest and records no choice.
#[trace("TC-623", "FR-188-AC-4")]
#[test]
fn one_item_choices_draw_nothing() {
    let world = World::new(&world::lone());
    let (result, digests) = sample(&world, "Unit", &sampler(), (424_242, 0, 3), &Cancel::new());
    let behaviour = result.expect("Lone samples");
    assert_eq!(behaviour.steps.len(), 2);
    for step in &behaviour.steps {
        assert!(step.draws.is_empty());
        assert!(step.random.is_empty());
        assert!(matches!(step.transition, TransitionId::Operation(_)));
    }
    assert_eq!(digests, 0);
}

/// FR-188-AC-4 (TC-623 step 3, FSpec TC-354 SM-07): on `Coin` the operation
/// and identity choices are one-item, so `x`'s choice is choice index 0,
/// whose preimage is FSpec TC-210's step-0 one; its `v mod 4` is 2, below
/// the first weight 3 of `(3, 1)` in canonical value order, so it selects
/// index 0, `false`.
#[trace("TC-623", "FR-188-AC-4")]
#[test]
fn a_random_parameter_takes_the_first_choice_index() {
    let preimage = DrawPreimage::at(
        crate::simulation::ChoicePoint {
            seed: 424_242,
            trace: 0,
            step: 0,
            choice: 0,
        },
        0,
    );
    let bytes = filament_canonical::to_vec(&preimage, filament_canonical::Limits::new(u64::MAX))
        .expect("encodes");
    assert_eq!(
        bytes,
        br#"{"choice":"0","draw":"0","seed":"424242","step":"0","trace":"0"}"#
    );
    let digest = plain_digest(&preimage);
    assert_eq!(digest[31] % 4, 2, "v mod 4 is the last byte's");

    let world = World::new(&world::coin());
    let (result, digests) = sample(&world, "Unit", &sampler(), (424_242, 0, 2), &Cancel::new());
    let behaviour = result.expect("Coin samples");
    let [step] = &behaviour.steps[..] else {
        panic!("one step: {behaviour:?}");
    };
    assert_eq!(
        step.draws,
        [Draw {
            choice: Some(0),
            value: DrawValue::Item { selected: 0 },
        }]
    );
    assert!(same_values(&step.random, &[Value::Boolean(false)]));
    assert_eq!(digests, 1);
}

/// FR-188-AC-5 (TC-623 step 3): on `Wide`, `x`'s weights `(2^256, 1)` in
/// canonical value order stop the sample `TotalAboveDrawRange{2^256 + 1}`
/// at that choice, with no digest computed.
#[trace("TC-623", "FR-188-AC-5")]
#[test]
fn a_total_above_the_draw_range_stops_the_sample() {
    let world = World::new(&world::wide());
    let (result, digests) = sample(&world, "Unit", &sampler(), (424_242, 0, 2), &Cancel::new());
    assert_eq!(
        result,
        Err(SampleStop::TotalAboveDrawRange(TotalAboveDrawRange {
            total: {
                let (bounds, storage) = crate::test_support::context();
                // 2^256 + 1.
                let total = Integer::parse_canonical(
                    "115792089237316195423570985008687907853269984665640564039457584007913129639937",
                    &bounds,
                )
                .expect("2^256 + 1 parses");
                filament_exact::StorageBox::admitted(total, &bounds, &storage).expect("a small box")
            }
        }))
    );
    assert_eq!(digests, 0);
}

/// The state `step` of `behaviour` reaches from `state`, found among
/// FR-187's weighted steps, with that step's probability and rewards.
fn follow(
    system: &ModelSystem<'_>,
    world: &World,
    state: &ModelSimState,
    step: &super::SampledStep,
) -> ModelSimState {
    let weighted = crate::simulation::test_route::with_ctx(|ctx| {
        system.weighted_steps(state, world.workload("Steady"), ctx)
    })
    .expect("expands")
    .expect("Markov");
    let matched = weighted
        .into_iter()
        .find(|candidate| {
            candidate.transition == step.transition
                && state_key(system, &candidate.post) == step.post_state
        })
        .expect("the sampled step is one of FR-187's");
    assert_eq!(matched.probability, *step.probability);
    // The step lists the rewards its operation declares, each with FR-187's
    // value; every other reward is 0 on the step.
    for (name, value) in &matched.rewards {
        match step.rewards.iter().find(|(recorded, _)| recorded == name) {
            Some((_, recorded)) => assert!(same_values(
                std::slice::from_ref(recorded),
                std::slice::from_ref(value)
            )),
            None => assert!(same_values(
                std::slice::from_ref(value),
                &[Value::Integer(Integer::zero())]
            )),
        }
    }
    matched.post
}

fn integer_of(value: &Value) -> i64 {
    match value {
        Value::Integer(integer) => {
            let (bounds, storage) = crate::test_support::context();
            integer
                .to_decimal_text(&bounds, &storage)
                .expect("a small integer spells")
                .to_string()
                .parse()
                .expect("small")
        }
        other => panic!("not an integer: {other:?}"),
    }
}

#[test]
#[trace("FR-188-AC-4", "FR-193-AC-7", "FR-1097-AC-13")]
fn choice_source_reuses_recorded_draws_and_rejects_missing_extra_and_shifted_choices() {
    use super::{ChoicePoint, ChoiceSource, DrawError, Numbers, StepAt};
    crate::simulation::test_route::with_ctx(|ctx| {
        let numbers = Numbers::under(ctx.bounds(), ctx.builder());
        let weights = [
            numbers.rational(&Integer::one()).unwrap(),
            numbers.rational(&Integer::from(3_u64)).unwrap(),
        ];
        let mut source = ChoiceSource::seeded(StepAt {
            seed: 5,
            trace: 2,
            step: 7,
        });
        let selected = source.choose(&weights, ctx).unwrap();
        assert_eq!(selected, 1);
        assert_eq!(source.choose(&weights[..1], ctx).unwrap(), 0);
        let reversed = [
            numbers.rational(&Integer::from(3_u64)).unwrap(),
            numbers.rational(&Integer::one()).unwrap(),
        ];
        let next = source.choose(&reversed, ctx).unwrap();
        let draws = source.finish().unwrap();
        assert_eq!(draws.len(), 2);
        assert_eq!(draws[0].choice, Some(0));
        assert_eq!(draws[1].choice, Some(1));
        let at = ChoicePoint {
            seed: 5,
            trace: 2,
            step: 7,
            choice: 0,
        };
        let mut replay = ChoiceSource::recorded(at, &draws);
        for value in [0_i64, -1] {
            let invalid = numbers.rational(&Integer::from(value)).unwrap();
            assert!(replay.choose(&[invalid], ctx).is_err());
        }
        assert_eq!(replay.choose(&weights, ctx).unwrap(), selected);
        assert_eq!(replay.choose(&weights[..1], ctx).unwrap(), 0);
        assert_eq!(replay.choose(&reversed, ctx).unwrap(), next);
        assert!(replay.finish().unwrap().is_empty());
        assert!(matches!(
            ChoiceSource::recorded(at, &draws).choose(&reversed, ctx),
            Err(DrawError::Parity(super::SampledDisagreement::Draw {
                step: 7,
                choice: Some(0)
            }))
        ));
        let mut missing_second = ChoiceSource::recorded(at, &draws[..1]);
        assert_eq!(missing_second.choose(&weights, ctx).unwrap(), selected);
        assert_eq!(missing_second.choose(&weights[..1], ctx).unwrap(), 0);
        assert!(matches!(
            missing_second.choose(&reversed, ctx),
            Err(DrawError::Parity(super::SampledDisagreement::Draw {
                step: 7,
                choice: Some(1)
            }))
        ));
        assert!(matches!(
            ChoiceSource::recorded(at, &draws).finish(),
            Err(DrawError::Parity(_))
        ));
        assert!(matches!(
            ChoiceSource::recorded(at, &[]).choose(&weights, ctx),
            Err(DrawError::Parity(_))
        ));
        assert!(matches!(
            ChoiceSource::recorded(ChoicePoint { choice: 1, ..at }, &draws).choose(&weights, ctx),
            Err(DrawError::Parity(_))
        ));
    });
}

/// FR-188-AC-3 (TC-623 step 4): `Service` (`Phase` as `Int[0, 2]`,
/// `outcome` a `Boolean`, `d` typed `Millis`) under `Steady` from its initial
/// state, seed 7, trace 12, 11 positions, sampled twice, gives equal
/// behaviours; each step is one of FR-187's, with its probability and its
/// `duration` (`d` for `attempt`, else 0), its drawn values inside their
/// supports and one selection per choice that drew; the sample passes
/// `Done` and then `Idle` and continues.
#[trace("TC-623", "FR-188-AC-3")]
#[test]
fn service_samples_reproduce_and_follow_the_step_structure() {
    let world = World::new(&world::service(""));
    let (first, _) = sample(&world, "Steady", &sampler(), (7, 12, 11), &Cancel::new());
    let (second, _) = sample(&world, "Steady", &sampler(), (7, 12, 11), &Cancel::new());
    let behaviour = first.expect("Service samples");
    assert_eq!(Ok(behaviour.clone()), second);
    assert_eq!(behaviour.trace, 12);
    assert_eq!(behaviour.steps.len(), 10);

    let system = world.system();
    let mut state = initial(&system);
    assert_eq!(behaviour.start, state_key(&system, &state));
    let mut phases = Vec::new();
    for step in &behaviour.steps {
        let pre_phase = integer_of(&field(&state, "phase"));
        state = follow(&system, &world, &state, step);
        phases.push(integer_of(&field(&state, "phase")));
        // Only `attempt` declares `duration`: any other step lists none.
        let duration = step
            .rewards
            .first()
            .map_or(0, |(_, value)| integer_of(value));
        if pre_phase == 1 {
            // `attempt`: `d` then `ok` drawn, `d` from `{1, 3, 12}`.
            let [d, ok] = &step.random[..] else {
                panic!("two random values: {step:?}");
            };
            let d = integer_of(d);
            assert!([1, 3, 12].contains(&d));
            assert!(matches!(ok, Value::Boolean(_)));
            assert_eq!(duration, d);
            // One enabled operation and identity: the two draws only.
            let indices: Vec<_> = step.draws.iter().map(|draw| draw.choice).collect();
            assert_eq!(indices, [Some(0), Some(1)]);
        } else {
            assert!(step.random.is_empty());
            assert!(step.draws.is_empty());
            assert!(step.rewards.is_empty(), "{:?}", step.rewards);
            assert_eq!(duration, 0);
        }
    }
    let done = phases
        .iter()
        .position(|phase| *phase == 2)
        .expect("reaches Done");
    assert_eq!(phases.get(done + 1), Some(&0), "Done then Idle: {phases:?}");
    assert!(
        done + 1 < phases.len() - 1,
        "the sample continues: {phases:?}"
    );
}

/// FR-188-AC-3 (TC-623 step 4): the `Health` variant with two post-states
/// per draw stops with `SampleStop::NotMarkov`.
#[trace("TC-623", "FR-188-AC-3")]
#[test]
fn a_non_unique_post_state_stops_the_sample() {
    let world = World::new(&world::loose_health());
    let (result, _) = sample(&world, "Steady", &sampler(), (7, 12, 11), &Cancel::new());
    let Err(SampleStop::NotMarkov(not_markov)) = result else {
        panic!("NotMarkov: {result:?}");
    };
    assert_eq!(not_markov.post_states, 2);
    assert_drawn_identity(&world, &not_markov);
}

/// A terminal state continues on stutter steps (ADR-018 SM-4): `Link`
/// samples to a terminal state within its two attempts, then stutters with
/// probability 1 and no draw.
#[trace("TC-623")]
#[test]
fn a_terminal_state_continues_on_stutter_steps() {
    let world = World::new(&world::link());
    let (result, _) = sample(&world, "Even", &sampler(), (7, 0, 6), &Cancel::new());
    let behaviour = result.expect("Link samples");
    assert_eq!(behaviour.steps.len(), 5);
    let last = behaviour.steps.last().expect("a step");
    assert_eq!(last.transition, TransitionId::Stutter);
    assert!(last.draws.is_empty());
    assert_eq!(
        *last.probability,
        crate::simulation::test_route::with_ctx(|ctx| crate::temporal::Numbers::of(ctx).one())
            .expect("one fits the test limits")
    );
}

/// FR-187: beside a positive weight an operation of weight 0 takes no part.
/// `Link` with weights `(0, 1)` samples, and each step is one of the weighted
/// steps, which hold no step of the weight-0 `send_a`.
#[trace("TC-623", "FR-187-AC-3")]
#[test]
fn a_weight_zero_operation_takes_no_part_in_a_sample() {
    let mut model = world::link();
    let from = "weight Msg::send_a = 1; weight Msg::send_b = 1;";
    assert!(model.body.contains(from));
    model.body = model
        .body
        .replace(from, "weight Msg::send_a = 0; weight Msg::send_b = 1;");
    let world = World::new(&model);
    let (result, _) = sample(&world, "Even", &sampler(), (7, 0, 6), &Cancel::new());
    let behaviour = result.expect("Link samples");
    assert_eq!(behaviour.steps.len(), 5);

    let system = world.system();
    let mut state = initial(&system);
    for step in &behaviour.steps {
        let weighted = crate::simulation::test_route::with_ctx(|ctx| {
            system.weighted_steps(&state, world.workload("Even"), ctx)
        })
        .expect("expands")
        .expect("Markov");
        let matched = weighted
            .into_iter()
            .find(|candidate| {
                candidate.transition == step.transition
                    && state_key(&system, &candidate.post) == step.post_state
            })
            .expect("the sampled step is one of FR-187's");
        assert_eq!(matched.probability, *step.probability);
        state = matched.post;
    }
}

/// `Link` with a third operation `send_c` when `third`, under the weights
/// `weights` of `send_a`, `send_b` and `send_c`.
fn weighted_link(weights: [u8; 3], third: bool) -> World {
    let mut model = world::link();
    let from = "weight Msg::send_a = 1; weight Msg::send_b = 1;";
    assert!(model.body.contains(from));
    let [a, b, c] = weights;
    let mut to = format!("weight Msg::send_a = {a}; weight Msg::send_b = {b};");
    if third {
        let mut operation = model.operations[0].clone();
        operation.name = "send_c";
        model.operations.push(operation);
        to.push_str(&format!(" weight Msg::send_c = {c};"));
        model.body.push_str(
            "pre Ready_send_c using v on M::Msg::send_c { \
                not self.delivered and self.attempts < 2 }\n\
             post Sent_send_c using v on M::Msg::send_c { \
                self.attempts - pre(self.attempts) = 1 and self.delivered = (not lost) }\n\
             random Msg::send_c(lost) ~ { true: 1, false: 1 };\n",
        );
    }
    model.body = model.body.replace(from, &to);
    World::new(&model)
}

/// FR-193: a sample taken beside a weight-0 operation replays from its own
/// record, the replay drawing among the operations the sampler drew among.
#[trace("TC-623", "FR-187-AC-5", "FR-193-AC-2")]
#[test]
fn a_sample_beside_a_weight_zero_operation_replays() {
    let mut mismatches = Vec::new();
    for (weights, third) in [
        ([0, 1, 0], false),
        ([1, 1, 0], true),
        ([0, 0, 0], false),
    ] {
        let world = weighted_link(weights, third);
        for seed in 0..8 {
            let (result, _) = sample(&world, "Even", &sampler(), (seed, 0, 6), &Cancel::new());
            let behaviour = result.expect("Link samples");
            let system = world.system();
            let start = initial(&system);
            let replayed = crate::simulation::test_route::with_ctx(|ctx| {
                let numbers = crate::temporal::Numbers::of(ctx);
                let mut path = numbers.one().expect("one");
                for step in &behaviour.steps {
                    path = numbers.mul(&path, &step.probability).expect("multiplies");
                }
                replay_record(
                    &system,
                    world.workload("Even"),
                    &start,
                    &sampler(),
                    seed,
                    SampledRecord {
                        trace: 0,
                        steps: &behaviour.steps,
                        path_probability: &path,
                    },
                    ctx,
                )
            });
            if !matches!(replayed, Ok(SampledReplay::Reproduced(_))) {
                mismatches.push((weights, seed, replayed));
                break;
            }
        }
    }
    assert!(mismatches.is_empty(), "{mismatches:?}");
}

/// A cancelled handle stops the sample before its first step.
#[trace("TC-623")]
#[test]
fn a_cancelled_handle_stops_the_sample() {
    let world = World::new(&world::coin());
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    let (result, digests) = sample(&world, "Unit", &sampler(), (424_242, 0, 3), &cancel);
    assert_eq!(result, Err(SampleStop::Cancelled(CancelCause::Requested)));
    assert_eq!(digests, 0);
}

/// An enabled identity with no post-state for any draw stops the sample
/// with `NotMarkov` and 0 post-states at the drawn vector, not a stutter
/// step.
#[trace("TC-623")]
#[test]
fn an_identity_with_no_post_state_stops_the_sample() {
    let world = World::new(&world::gate("", "self.up = x and self.up = (not x)", ""));
    let (result, _) = sample(&world, "Unit", &sampler(), (7, 0, 3), &Cancel::new());
    let Err(SampleStop::NotMarkov(not_markov)) = result else {
        panic!("NotMarkov: {result:?}");
    };
    assert_eq!(not_markov.post_states, 0);
    assert_eq!(not_markov.random.len(), 1);
    assert_drawn_identity(&world, &not_markov);
}

/// Both one-parameter sampling refusal fixtures retain the actually drawn
/// operation, receiver and Boolean argument without requiring a successor.
fn assert_drawn_identity(world: &World, not_markov: &crate::simulation::model::NotMarkov) {
    let drawn = &not_markov.drawn_transition;
    assert_eq!(drawn.operation(), not_markov.transition.operation);
    let receiver =
        crate::simulation::model::reference_canonical_text(&not_markov.transition.receiver)
            .expect("the receiver has canonical text");
    assert_eq!(drawn.receiver(), Some(receiver.as_str()));
    let [Value::Boolean(random)] = not_markov.random.as_slice() else {
        panic!("one Boolean draw: {:?}", not_markov.random);
    };
    assert_eq!(
        drawn.arguments(),
        &[format!(r#"{{"type":"boolean","value":{random}}}"#)]
    );
    let system = world.system();
    let actions = crate::simulation::test_route::with_ctx(|ctx| {
        system.enabled_actions(&initial(&system), ctx)
    })
    .expect("expands")
    .expect("decided");
    let action = actions
        .iter()
        .find(|action| action.identity == not_markov.transition)
        .expect("the actually sampled scheduled identity");
    let draw = action
        .draws
        .iter()
        .find(|draw| same_values(&draw.random, &not_markov.random))
        .expect("the actual sampled draw");
    let expected = draw
        .successors
        .iter()
        .take(2)
        .map(|(_, post)| state_key(&system, post))
        .collect::<Vec<_>>();
    assert_eq!(not_markov.post_state_examples, expected);
    assert_eq!(
        not_markov.post_state_examples.len(),
        draw.successors.len().min(2)
    );
}

/// A terminal state's stutter step records no reward: every reward is 0 on
/// it (FR-187), and a step lists only the rewards its operation declares
/// (FR-188, FSpec FR-410).
#[trace("TC-623")]
#[test]
fn a_stutter_step_records_no_reward() {
    let world = World::new(&world::gate(
        "self.up",
        "self.up = x",
        "reward cost on Gate::step = 1;\n",
    ));
    let (result, _) = sample(&world, "Unit", &sampler(), (7, 0, 3), &Cancel::new());
    let behaviour = result.expect("Gate samples");
    assert_eq!(behaviour.steps.len(), 2);
    for step in &behaviour.steps {
        assert_eq!(step.transition, TransitionId::Stutter);
        assert!(step.rewards.is_empty(), "{:?}", step.rewards);
    }
}

/// FR-188-AC-6 (TC-623 step 3): `SampledStep`, `SampledBehaviour` and
/// `SampleStop` resolve at `fsl_eval::simulation` and are defined in
/// `fsl-eval`, so no `filament-semantic-value` item is one of them (that leaf
/// does not depend on `fsl-eval`).
#[trace("TC-623", "FR-188-AC-6")]
#[test]
fn the_sample_types_are_fsl_eval_simulation_items() {
    for name in [
        std::any::type_name::<crate::simulation::SampledStep>(),
        std::any::type_name::<crate::simulation::SampledBehaviour>(),
        std::any::type_name::<crate::simulation::SampleStop>(),
    ] {
        assert!(name.starts_with("fsl_eval::simulation::"), "{name}");
    }
}
