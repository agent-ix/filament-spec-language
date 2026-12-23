// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-38: what each step of a timed witness path records (its choice,
//! operation, transition, draw and post-state) is what the run does, with the
//! operations of one instant bounded by the choice that takes them.

#[cfg(feature = "test-support")]
use filament_exact::Cancel;
use filament_exact::Value;
use filament_semantic_value::identity_limits::IdentityLimits;
#[cfg(feature = "test-support")]
use fsl_analyze::analyze::{analyze_items, exact_probabilistic_item, Engines};
use fsl_eval::simulation::model::ModelSystem;
#[cfg(feature = "test-support")]
use fsl_foundation::RequestIndex;
#[cfg(feature = "test-support")]
use fsl_replay::{IncompleteCause, TerminalValue};
use fsl_replay::{
    ProbabilisticCounterexample, ProbabilityProductKey, ProbabilityWitnessStep, ProductAction,
};
use fsl_replay::{
    ProbabilisticSchedulerChoice, ProbabilityUndefinedWitness, ProbabilityWitnessPath,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::json;

#[cfg(feature = "test-support")]
use super::request;
use super::{is_refuted, ratio, settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

pub(super) fn copy_scheduler_choice(
    choice: &ProbabilisticSchedulerChoice,
) -> ProbabilisticSchedulerChoice {
    match choice {
        ProbabilisticSchedulerChoice::Deterministic(action) => {
            ProbabilisticSchedulerChoice::Deterministic(action.clone())
        }
        ProbabilisticSchedulerChoice::Randomized(distribution) => {
            ProbabilisticSchedulerChoice::Randomized(
                distribution
                    .iter()
                    .map(|(action, weight)| (action.clone(), weight.fixture_copy()))
                    .collect(),
            )
        }
    }
}

pub(super) fn copy_step(
    system: &ModelSystem<'_>,
    step: &ProbabilityWitnessStep,
) -> ProbabilityWitnessStep {
    let identity = IdentityLimits::default();
    let bounds = fixture_bounds();
    let storage = fixture_storage();
    ProbabilityWitnessStep {
        choice: step.choice.clone(),
        action: step.action.as_ref().map(|action| {
            system
                .clone_scheduled_identity_within(action, identity, bounds, storage)
                .unwrap_or_else(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        std::panic::panic_any(stop)
                    }
                    other => panic!("fixture scheduled identity copies: {other:?}"),
                })
        }),
        transition: step.transition.as_ref().map(|transition| {
            system
                .clone_transition_within(transition, identity, bounds, storage)
                .unwrap_or_else(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        std::panic::panic_any(stop)
                    }
                    other => panic!("fixture transition copies: {other:?}"),
                })
        }),
        draw: step.draw.as_ref().map(|draw| {
            draw.iter()
                .map(|value| {
                    value
                        .checked_copy(bounds, storage)
                        .unwrap_or_else(|stop| std::panic::panic_any(stop))
                })
                .collect()
        }),
        post: system
            .clone_state_within(&step.post, identity, bounds, storage)
            .unwrap_or_else(|error| match error {
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                    std::panic::panic_any(stop)
                }
                other => panic!("fixture state copies: {other:?}"),
            }),
        post_key: step.post_key.clone(),
        resolved: step.resolved.clone(),
        elapsed: step.elapsed.fixture_copy(),
    }
}

pub(super) fn copy_path(
    system: &ModelSystem<'_>,
    path: &ProbabilityWitnessPath,
) -> ProbabilityWitnessPath {
    ProbabilityWitnessPath {
        steps: path
            .steps
            .iter()
            .map(|step| copy_step(system, step))
            .collect(),
    }
}

pub(super) fn copy_witness(
    system: &ModelSystem<'_>,
    witness: &ProbabilisticCounterexample,
) -> ProbabilisticCounterexample {
    let copy_reference = |reference: &filament_exact::ObjectReference| {
        super::copy_object_reference(reference)
    };
    ProbabilisticCounterexample {
        item: witness.item.clone(),
        binding: witness.binding.as_ref().map(copy_reference),
        instance: witness.instance.as_ref().map(copy_reference),
        initial: system
            .clone_state_within(
                &witness.initial,
                IdentityLimits::default(),
                fixture_bounds(),
                fixture_storage(),
            )
            .unwrap_or_else(|error| match error {
                fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                    std::panic::panic_any(stop)
                }
                other => panic!("fixture initial state copies: {other:?}"),
            }),
        initial_key: witness.initial_key.clone(),
        scheduler: witness
            .scheduler
            .iter()
            .map(|(state, choice)| (state.clone(), copy_scheduler_choice(choice)))
            .collect(),
        paths: witness
            .paths
            .iter()
            .map(|path| copy_path(system, path))
            .collect(),
        subsystem: witness.subsystem.clone(),
    }
}

pub(super) fn copy_undefined_witness(
    system: &ModelSystem<'_>,
    witness: &ProbabilityUndefinedWitness,
) -> ProbabilityUndefinedWitness {
    ProbabilityUndefinedWitness {
        path: copy_witness(system, &witness.path),
        evaluation: witness
            .evaluation
            .copy_within(fixture_bounds(), fixture_storage())
            .unwrap_or_else(|stop| std::panic::panic_any(stop)),
        product_state: witness.product_state.clone(),
    }
}

/// `first` takes `phase` to 1 and resets `x`; `third` then takes it to 2 and
/// sets `late`. `Claim` is refuted by one path.
fn closed() -> World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post ThirdDone using v on M::Call::third {{ self.phase = 2 and self.late = true }}\n\
         probabilistic Claim using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(
            &["x", "y"],
            &[("first", &["phase", "x"]), ("third", &["phase", "late"])],
        ),
        PROFILES,
        &body,
    )
}

/// A subject no step of which is ever enabled, so it is quiescent from the
/// start: the failing path of `Never` idles past the window.
fn quiescent() -> World {
    let body = format!(
        "{}\
         pre Step using v on M::Call::step {{ self.late and self.x >= 1 ms }}\n\
         post Stepped using v on M::Call::step {{ self.late = true }}\n\
         probabilistic Never using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability >= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(&["x"], &[("step", &["late", "x"])]),
        PROFILES,
        &body,
    )
}

/// Five operations that a `discrete` delay of 1 ms ties under a workload, each
/// setting its own flag, and `Tie`, that all five have run.
fn five_tied() -> World {
    const OPERATIONS: [(&str, &str); 5] = [
        ("one", "inflight"),
        ("two", "late"),
        ("three", "retried"),
        ("four", "fourth"),
        ("five", "fifth"),
    ];
    let operations = OPERATIONS.map(|(name, field)| (name, [field]));
    let operations = operations
        .iter()
        .map(|(name, fields)| (*name, fields.as_slice()))
        .collect::<Vec<_>>();
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], &operations))
            .expect("the timed fixture is JSON");
    let fields = document["types"][1]["fields"]
        .as_array_mut()
        .expect("the object type has fields");
    for added in ["fourth", "fifth"] {
        fields.push(timed_world::wire_field(
            added,
            "ix://filament/native/Boolean",
        ));
    }
    let mut body = timed_world::DENSE.to_owned();
    for (name, field) in OPERATIONS {
        body.push_str(&format!(
            "pre Pre_{name} using v on M::Call::{name} {{ not self.{field} }}\n\
             post Post_{name} using v on M::Call::{name} {{ self.{field} = true }}\n\
             delay M::Call::{name} ~ discrete {{ 1 ms: 1 }};\n"
        ));
    }
    let weights = OPERATIONS
        .map(|(name, _)| format!("weight Call::{name} = 1;"))
        .join(" ");
    body.push_str(&format!(
        "workload All on M {{ {weights} }}\n\
         probabilistic Tie using ev on M over (c: M::Call) under All on origin \
         {{ probability <= 0.1 [ eventually[0 ms, 4 ms] holds(c.inflight and c.late and \
         c.retried and c.fourth and c.fifth) ] }}\n"
    ));
    timed_world::world_holding(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &body,
        &json!({"fourth": {"boolean": false}, "fifth": {"boolean": false}}),
    )
}

/// `send` reaches phase 1 at 2 ms; `retry` and `reply` then tie at that
/// timestamp. Both orders reach the same final model state, while retry then
/// reply takes one more discrete step.
fn steps_tied() -> World {
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ self.phase = 0 and self.x >= 2 ms }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
         pre Retry using v on M::Call::retry {{ self.phase = 1 and not self.retried }}\n\
         post Retried using v on M::Call::retry {{ self.phase = 1 and self.retried = true }}\n\
         delay M::Call::retry ~ discrete {{ 0 ms: 1 }};\n\
         pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 2 and self.retried = true }}\n\
         delay M::Call::reply ~ discrete {{ 0 ms: 1 }};\n\
         workload All on M {{ weight Call::send = 1; weight Call::retry = 1; weight Call::reply = 1; }}\n\
         probabilistic SchedulerMin using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 0) {{ probability >= 0.5 [ steps from \
           holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2 ] }}\n\
         probabilistic SchedulerMax using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 0) {{ probability <= 0.5 [ steps from \
           holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2 ] }}\n\
         probabilistic WorkloadMin using ev on M over (c: M::Call) under All \
           on each (q: M::Call) when (q.phase = 0) {{ probability >= 0.75 [ steps from \
           holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2 ] }}\n\
         probabilistic WorkloadMax using ev on M over (c: M::Call) under All \
           on each (q: M::Call) when (q.phase = 0) {{ probability <= 0.25 [ steps from \
           holds(c.phase = 0) until holds(c.phase = 2) within 5 ms <= 2 ] }}\n\
         probabilistic ZeroSteps using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 0) {{ probability <= 0.5 [ steps from \
           holds(c.phase = 0) until holds(c.phase = 0) within 5 ms <= 0 ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world(
        &timed_world::document(
            &["x"],
            &[
                ("send", &["phase"]),
                ("retry", &["retried"]),
                ("reply", &["phase", "retried"]),
            ],
        ),
        PROFILES,
        &body,
    )
}

/// The per-instance guard becomes true only after `arm`; the Steps window
/// must start there, then measure send and reply from that position.
fn steps_late_activation() -> World {
    let body = format!(
        "{}\
         pre Arm using v on M::Call::arm {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post Armed using v on M::Call::arm {{ self.phase = 1 }}\n\
         delay M::Call::arm ~ discrete {{ 1 ms: 1 }};\n\
         pre Send using v on M::Call::send {{ self.phase = 1 and self.x >= 2 ms }}\n\
         post Sent using v on M::Call::send {{ self.phase = 2 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
         pre Reply using v on M::Call::reply {{ self.phase = 2 }}\n\
         post Replied using v on M::Call::reply {{ self.phase = 3 }}\n\
         delay M::Call::reply ~ discrete {{ 0 ms: 1 }};\n\
         probabilistic LateActivation using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 1) {{ probability >= 0.5 [ steps from \
           holds(c.phase = 1) until holds(c.phase = 3) within 5 ms <= 1 ] }}\n\
         probabilistic LateActivationFits using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 1) {{ probability <= 0.5 [ steps from \
           holds(c.phase = 1) until holds(c.phase = 3) within 5 ms <= 2 ] }}\n\
         probabilistic LateActivationHolds using ev on M over (c: M::Call) under every scheduler \
           on each (q: M::Call) when (q.phase = 1) {{ probability >= 0.5 [ steps from \
           holds(c.phase = 1) until holds(c.phase = 3) within 5 ms <= 2 ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world_holding(
        &timed_world::document(
            &["x"],
            &[
                ("arm", &["phase"]),
                ("send", &["phase"]),
                ("reply", &["phase"]),
            ],
        ),
        PROFILES,
        &body,
        &json!({}),
    )
}

/// A random transition with a clocked guard: replay must keep its random draw
/// paired with the transition selected at that clock valuation.
fn clocked_random() -> World {
    let mut document: serde_json::Value =
        serde_json::from_slice(&timed_world::document(&["x"], &[("send", &["late", "x"])]))
            .expect("the timed fixture is JSON");
    let operation = document["types"]
        .as_array_mut()
        .expect("types")
        .iter_mut()
        .filter_map(|ty| {
            ty.get_mut("operations")
                .and_then(|operations| operations.as_array_mut())
        })
        .flatten()
        .find(|operation| operation["name"] == "send")
        .expect("the send operation");
    let parameter = timed_world::ident("Call/send/lost");
    operation["params"] = json!([{
        "identity": parameter, "name": "lost", "typeRef": "ix://filament/native/Boolean",
        "presence": "required", "nullable": false, "defaultKind": "none",
        "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": true},
        "origin": {"source": {"sourceIdentity": timed_world::ident("spec"),
            "path": "spec.fspec", "startLine": 1, "startColumn": 1}},
    }]);
    let body = format!(
        "{}\
         pre Send using v on M::Call::send {{ not self.late and self.x >= 1 ms }}\n\
         post Sent using v on M::Call::send {{ self.late = not lost }}\n\
         delay M::Call::send ~ discrete {{ 1 ms: 1 }};\n\
         random M::Call::send(lost) ~ {{ true: 1, false: 1 }};\n\
         probabilistic Claim using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability >= 0.9 [ eventually[0 ms, 3 ms] holds(c.late) ] }}\n",
        timed_world::DENSE,
    );
    timed_world::world_holding(
        &serde_json::to_vec(&document).expect("serializes"),
        PROFILES,
        &body,
        &json!({"late": {"boolean": false}}),
    )
}

fn witness(world: &World, claim: &str) -> ProbabilisticCounterexample {
    let record = settle(world, claim);
    assert!(is_refuted(&record), "{record:#?}");
    copy_witness(
        &world.system(),
        record
            .probabilistic_counterexample
            .expect("the refutation carries its witness")
            .evidence(),
    )
}

/// The exact event probability, derived from the independently replayed mass
/// of the paths that refute the claim's bound.
fn refuted_probability(
    world: &World,
    claim: &str,
    lower_bound: bool,
) -> (ProbabilisticCounterexample, filament_exact::Rational) {
    let record = settle(world, claim);
    assert!(is_refuted(&record), "{record:#?}");
    let witness = record
        .probabilistic_counterexample
        .expect("the refutation carries its witness");
    let mass = witness
        .mass()
        .expect("a path-set refutation has a mass")
        .fixture_copy();
    let event_probability = if lower_bound {
        fixture_sub(&ratio(1, 1), &mass)
    } else {
        mass
    };
    (
        copy_witness(&world.system(), witness.evidence()),
        event_probability,
    )
}

fn steps(witness: &ProbabilisticCounterexample) -> impl Iterator<Item = &ProbabilityWitnessStep> {
    witness.paths.iter().flat_map(|path| path.steps.iter())
}

fn has_operation(witness: &ProbabilisticCounterexample, name: &str) -> bool {
    steps(witness).any(|step| {
        let action_matches = step
            .action
            .as_ref()
            .is_some_and(|action| action.operation.contains(&format!("/Call/{name}\"")));
        let scheduled = match &step.choice {
            ProductAction::Identity(schedule) | ProductAction::WorkloadResolve { schedule, .. } => {
                Some(schedule)
            }
            _ => None,
        };
        let choice_matches = scheduled
            .and_then(|schedule| {
                serde_json::from_slice::<serde_json::Value>(schedule.as_bytes()).ok()
            })
            .and_then(|schedule| schedule.get(0).cloned())
            .and_then(|operation| {
                operation
                    .get("node")
                    .and_then(serde_json::Value::as_str)
                    .map(str::to_owned)
            })
            .is_some_and(|operation| operation.ends_with(&format!("/Call/{name}")));
        action_matches || choice_matches
    })
}

fn operation_count(witness: &ProbabilisticCounterexample) -> usize {
    let mut operations = Vec::new();
    for step in steps(witness) {
        if let Some(action) = &step.action {
            if let Ok(action) = serde_json::from_str::<serde_json::Value>(&action.operation) {
                if let Some(operation) = action.get("node").and_then(serde_json::Value::as_str) {
                    operations.push(operation.to_owned());
                }
            }
        }
        let schedule = match &step.choice {
            ProductAction::Identity(schedule) | ProductAction::WorkloadResolve { schedule, .. } => {
                Some(schedule)
            }
            _ => None,
        };
        if let Some(operation) = schedule
            .and_then(|schedule| {
                serde_json::from_slice::<serde_json::Value>(schedule.as_bytes()).ok()
            })
            .and_then(|schedule| schedule.get(0).cloned())
            .and_then(|operation| {
                operation
                    .get("node")
                    .and_then(serde_json::Value::as_str)
                    .map(str::to_owned)
            })
        {
            operations.push(operation);
        }
    }
    operations.sort();
    operations.dedup();
    operations.len()
}

#[derive(Debug, Eq, PartialEq)]
enum StepCountKey {
    Exact(u64),
    AboveBound,
}

fn measure_key(key: &fsl_replay::ProbabilityProductKey) -> (StepCountKey, String) {
    let value: serde_json::Value =
        serde_json::from_slice(key.as_bytes()).expect("a canonical product key");
    let count = match &value[6][2] {
        value if value.as_str().is_some() => StepCountKey::Exact(
            value
                .as_str()
                .expect("an exact step count")
                .parse()
                .expect("an integer step count"),
        ),
        value if value == &serde_json::json!(["above-bound"]) => StepCountKey::AboveBound,
        _ => panic!("a step-count accumulator: {}", value[6][2]),
    };
    let phase = value[5][2]
        .as_str()
        .expect("a measure monitor phase")
        .to_owned();
    (count, phase)
}

/// Tamper the first step of every path that `pick` selects, and assert that no
/// refutation is reported.
#[track_caller]
fn refused(
    world: &World,
    claim: &str,
    pick: fn(&ProbabilityWitnessStep) -> bool,
    tamper: impl Fn(&mut ProbabilityWitnessStep),
) {
    let honest = witness(world, claim);
    assert!(
        honest.paths.iter().all(|path| path.steps.iter().any(pick)),
        "every path has the step to tamper: {honest:#?}"
    );
    let record = settle_witness_tampered(world, claim, move |witness| {
        for path in &mut witness.paths {
            if let Some(step) = path.steps.iter_mut().find(|step| pick(step)) {
                tamper(step);
            }
        }
    });
    assert!(!is_refuted(&record), "{record:#?}");
    assert!(record.probabilistic_counterexample.is_none(), "{record:#?}");
}

fn operation(step: &ProbabilityWitnessStep) -> bool {
    step.action.is_some()
}

fn wait(step: &ProbabilityWitnessStep) -> bool {
    step.action.is_none() && step.elapsed != ratio(0, 1)
}

fn silence(step: &mut ProbabilityWitnessStep) {
    step.action = None;
    step.transition = None;
    step.draw = None;
}

/// A choice that takes no operation is not given one by the checker, a delay
/// choice records none and waits, and an identity choice with a free delay
/// takes no time.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn a_choice_takes_only_what_it_states() {
    let world = closed();
    refused(&world, "Claim", operation, |step| {
        step.choice = ProductAction::TerminalStutter;
        silence(step);
    });
    refused(&world, "Claim", operation, |step| {
        step.elapsed = ratio(1, 1);
    });
    refused(&world, "Claim", operation, |step| {
        step.choice = ProductAction::UnitDelay;
    });
    refused(&world, "Claim", wait, |step| {
        step.choice = ProductAction::TerminalStutter;
    });
    refused(&world, "Claim", wait, |step| {
        step.choice = ProductAction::IdleObserve;
    });
}

/// The post-state, draw, operation and transition a step records are the ones
/// the run takes.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn a_step_records_what_the_run_does() {
    let world = closed();
    let honest = witness(&world, "Claim");
    let initial = honest.initial.clone();
    let system = world.system();
    let last = steps(&honest)
        .filter(|step| operation(step))
        .last()
        .expect("the path runs operations");
    refused(&world, "Claim", operation, move |step| {
        step.post = initial.clone();
    });
    let post = last.post.clone();
    refused(&world, "Claim", wait, move |step| {
        step.post = post.clone();
    });
    refused(&world, "Claim", operation, |step| {
        step.draw = Some(vec![Value::Boolean(true)]);
    });
    refused(&world, "Claim", operation, |step| {
        step.action = last.action.as_ref().map(|action| {
            system
                .clone_scheduled_identity_within(
                    action,
                    IdentityLimits::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap_or_else(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        std::panic::panic_any(stop)
                    }
                    other => panic!("fixture scheduled identity copies: {other:?}"),
                })
        });
    });
    refused(&world, "Claim", operation, |step| {
        step.transition = last.transition.as_ref().map(|transition| {
            system
                .clone_transition_within(
                    transition,
                    IdentityLimits::default(),
                    fixture_bounds(),
                    fixture_storage(),
                )
                .unwrap_or_else(|error| match error {
                    fsl_eval::simulation::model::ModelKeyError::Stopped(stop) => {
                        std::panic::panic_any(stop)
                    }
                    other => panic!("fixture transition copies: {other:?}"),
                })
        });
    });
    refused(&world, "Claim", wait, |step| {
        step.draw = Some(Vec::new());
    });
}

/// Five identities tied at one delay run on one edge: the checker applies as
/// many as the instant ties, each once, and the recorded one first. A race's
/// delay is one the identity drew.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn a_tie_of_five_identities_replays() {
    let world = five_tied();
    let honest = witness(&world, "Tie");
    assert!(steps(&honest).any(operation), "{honest:#?}");
    refused(&world, "Tie", operation, |step| {
        step.elapsed = ratio(2, 1);
    });
    refused(&world, "Tie", operation, |step| {
        step.choice = ProductAction::WorkloadResolve {
            schedule: match &step.choice {
                ProductAction::Identity(schedule) => schedule.clone(),
                other => panic!("a race edge is an identity choice: {other:?}"),
            },
            delay: 0,
        };
    });
}

/// `key` with its tail member set to `tail`.
fn at_tail(key: &ProbabilityProductKey, tail: &str) -> ProbabilityProductKey {
    let mut key: serde_json::Value =
        serde_json::from_slice(key.as_bytes()).expect("a canonical key");
    key[4][1][6] = json!(tail);
    ProbabilityProductKey::from_canonical_bytes(serde_json::to_vec(&key).expect("bytes"))
}

/// The unit delays of `Never`'s witness rewritten as the same instants on the
/// idle tail: the first delay enters it, each later one is an idle delay, and
/// an observation follows each, except after the delay that decides the claim.
fn through_idle_delays(system: &ModelSystem<'_>, witness: &mut ProbabilisticCounterexample) {
    for path in &mut witness.paths {
        let delays = std::mem::take(&mut path.steps);
        let count = delays.len();
        for (index, mut delay) in delays.into_iter().enumerate() {
            let running = delay.post_key.clone();
            delay.choice = if index == 0 {
                ProductAction::EnterIdleDelay
            } else {
                ProductAction::IdleDelay
            };
            delay.post_key = at_tail(&running, "idle-delayed");
            let mut observe = copy_step(system, &delay);
            path.steps.push(delay);
            if index + 1 < count {
                observe.choice = ProductAction::IdleObserve;
                observe.elapsed = ratio(0, 1);
                observe.post_key = at_tail(&running, "idle-ready");
                path.steps.push(observe);
            }
        }
    }
    witness.scheduler.clear();
}

/// A quiescent subject's failing path may idle: the idle-tail path replays,
/// and each idle choice takes or takes no time as it says.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn an_idle_tail_replays_and_its_delays_are_checked() {
    let world = quiescent();
    let system = world.system();
    let record = settle_witness_tampered(&world, "Never", |witness| {
        through_idle_delays(&system, witness)
    });
    assert!(is_refuted(&record), "{record:#?}");
    let idle = record
        .probabilistic_counterexample
        .as_ref()
        .expect("the refutation carries its witness")
        .evidence();
    assert!(
        steps(idle).any(|step| matches!(step.choice, ProductAction::EnterIdleDelay)),
        "{idle:#?}"
    );
    assert!(
        steps(idle).any(|step| matches!(step.choice, ProductAction::IdleObserve)),
        "{idle:#?}"
    );
    type Pick = fn(&ProductAction) -> bool;
    type Break = fn(&mut ProbabilityWitnessStep);
    let breaks: [(Pick, Break); 3] = [
        (
            |choice| matches!(choice, ProductAction::EnterIdleDelay),
            |step| step.elapsed = ratio(0, 1),
        ),
        (
            |choice| matches!(choice, ProductAction::IdleDelay),
            |step| step.elapsed = ratio(0, 1),
        ),
        (
            |choice| matches!(choice, ProductAction::IdleObserve),
            |step| step.elapsed = ratio(1, 1),
        ),
    ];
    for (pick, broken) in breaks {
        let record = settle_witness_tampered(&world, "Never", |witness| {
            through_idle_delays(&system, witness);
            for path in &mut witness.paths {
                let step = path.steps.iter_mut().find(|step| pick(&step.choice));
                broken(step.expect("the idle path has the step"));
            }
        });
        assert!(!is_refuted(&record), "{record:#?}");
    }
}

/// The search for the five tied operations preserves a caller's requested stop.
#[cfg(feature = "test-support")]
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn the_search_of_a_tie_is_cancellable() {
    let world = five_tied();
    let engines = Engines::fsl().expect("the linked engines are admitted");
    let run = |fixture: &FixtureContext| {
        let analysis_request = request(&world, "Tie");
        let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
            fsl_analyze::analyze::DeadlineSupply::Unbounded,
        );
        let item = exact_probabilistic_item(
            RequestIndex::new(0),
            analysis_request,
            *fixture.bounds().limits(),
        );
        let mut output_admission =
            crate::analyze_cli_support::output_admission_for_limits(&output_limits);
        analyze_items(
            &engines,
            vec![item],
            fixture.bounds().cancel(),
            &fsl_replay_spine::route::route_ctx(fixture.bounds(), crate::route::storage()),
            fsl_replay::CertificationPolicy::AdmitAny,
            &mut output_admission,
        )
        .expect("the explicit analysis request admits its output")
        .remove(0)
    };

    let record = run(&FixtureContext::new());
    assert!(is_refuted(&record), "{record:#?}");
    let cause = filament_exact::CancelCause::Requested;
    let cancel = Cancel::new();
    cancel.cancel(cause);
    let fixture = FixtureContext::new().with_cancel(cancel);
    let record = run(&fixture);
    assert!(
        matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Incomplete(IncompleteCause::Stopped { stop }))
                if stop.cause == fsl_foundation::stop_record::StopCause::Cancelled
        ),
        "{record:#?}"
    );
}

/// Whether `step` is a delay whose post-key holds the claim clock at 3 ms with
/// the one model clock saturated.
fn to_three_with_a_saturated_clock(step: &ProbabilityWitnessStep) -> bool {
    let key: serde_json::Value =
        serde_json::from_slice(step.post_key.as_bytes()).expect("a canonical key");
    let clock = &key[4][1][4][0];
    step.elapsed != ratio(0, 1) && key[4][1][5][2] == json!("3") && clock[1] == clock[2]
}

/// A delay one millisecond longer leaves the saturated model clock where the
/// post-key holds it: only the claim clock is wrong.
#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn a_claim_clock_wrong_on_its_own_is_refused() {
    refused(
        &quiescent(),
        "Never",
        to_three_with_a_saturated_clock,
        |step| step.elapsed = fixture_add(&step.elapsed, &ratio(1, 1)),
    );
}

#[trace("FR-204-AC-52", "FR-875-AC-11")]
#[test]
fn timed_steps_accept_zero_and_boundary_counts_across_same_time_ties() {
    let world = steps_tied();

    let (scheduler_min, scheduler_min_value) = refuted_probability(&world, "SchedulerMin", true);
    assert_eq!(scheduler_min_value, ratio(0, 1));
    assert!(has_operation(&scheduler_min, "retry"));
    assert!(has_operation(&scheduler_min, "reply"));
    let scheduler_terminal = scheduler_min
        .paths
        .iter()
        .find_map(|path| path.steps.last().map(|step| &step.post_key))
        .expect("the three-step refutation has a terminal key");
    assert_eq!(
        measure_key(scheduler_terminal),
        (StepCountKey::AboveBound, "complete".to_owned())
    );
    assert_eq!(operation_count(&scheduler_min), 3);

    let (scheduler_boundary, scheduler_max_value) =
        refuted_probability(&world, "SchedulerMax", false);
    assert_eq!(scheduler_max_value, ratio(1, 1));
    assert!(!has_operation(&scheduler_boundary, "retry"));
    assert!(has_operation(&scheduler_boundary, "reply"));
    let boundary_terminal = scheduler_boundary
        .paths
        .iter()
        .find_map(|path| path.steps.last().map(|step| &step.post_key))
        .expect("the boundary refutation has a terminal key");
    assert_eq!(
        measure_key(boundary_terminal),
        (StepCountKey::Exact(2), "complete".to_owned())
    );

    let (workload_min, workload_min_value) = refuted_probability(&world, "WorkloadMin", true);
    assert_eq!(workload_min_value, ratio(1, 2));
    assert!(has_operation(&workload_min, "retry"));
    assert!(has_operation(&workload_min, "reply"));
    assert_eq!(operation_count(&workload_min), 3);
    let workload_terminal = workload_min
        .paths
        .iter()
        .find_map(|path| {
            path.steps
                .last()
                .filter(|step| {
                    measure_key(&step.post_key) == (StepCountKey::AboveBound, "complete".to_owned())
                })
                .map(|step| &step.post_key)
        })
        .expect("the workload's retry-first tie is a three-step refutation");
    assert_eq!(
        measure_key(workload_terminal),
        (StepCountKey::AboveBound, "complete".to_owned())
    );

    let (workload_boundary, workload_max_value) = refuted_probability(&world, "WorkloadMax", false);
    assert_eq!(workload_max_value, ratio(1, 2));
    assert!(has_operation(&workload_boundary, "reply"));
    let workload_boundary_key = workload_boundary
        .paths
        .iter()
        .find_map(|path| {
            path.steps
                .last()
                .filter(|step| {
                    measure_key(&step.post_key) == (StepCountKey::Exact(2), "complete".to_owned())
                })
                .map(|step| &step.post_key)
        })
        .expect("the workload's reply-first tie meets the two-step boundary");
    assert_eq!(
        measure_key(workload_boundary_key),
        (StepCountKey::Exact(2), "complete".to_owned())
    );

    let (zero, zero_value) = refuted_probability(&world, "ZeroSteps", false);
    assert_eq!(zero_value, ratio(1, 1));
    assert!(zero.paths.iter().all(|path| path.steps.is_empty()));
    assert_eq!(
        measure_key(&zero.initial_key),
        (StepCountKey::Exact(0), "complete".to_owned())
    );
}

#[trace("FR-204-AC-53", "FR-875-AC-11")]
#[test]
fn timed_steps_replay_rejects_a_tied_path_whose_concrete_count_is_shorter() {
    let world = steps_tied();
    let forged_from = witness(&world, "WorkloadMin");
    let reply_from_boundary = witness(&world, "WorkloadMax");
    let reply_step = reply_from_boundary
        .paths
        .iter()
        .flat_map(|path| path.steps.iter())
        .find(|step| {
            step.action
                .as_ref()
                .is_some_and(|action| action.operation.contains("/reply"))
        })
        .expect("the boundary witness records reply");
    let system = world.system();
    assert!(has_operation(&forged_from, "retry"));
    assert!(has_operation(&forged_from, "reply"));

    let record = settle_witness_tampered(&world, "WorkloadMin", move |witness| {
        for path in &mut witness.paths {
            let Some(retry) = path.steps.iter().position(|step| {
                step.action
                    .as_ref()
                    .is_some_and(|action| action.operation.contains("/retry"))
            }) else {
                continue;
            };
            if path.steps[retry + 1..].iter().any(|step| {
                step.action
                    .as_ref()
                    .is_some_and(|action| action.operation.contains("/reply"))
            }) {
                // Remove the concrete retry from the path, retaining the
                // terminal key that still states three measured operations.
                path.steps.remove(retry);
            } else {
                // A tied chain can be represented by one witness edge. Replace
                // its concrete run with the honest one-operation reply while
                // preserving that edge's three-step product key.
                let terminal_key = path.steps[retry].post_key.clone();
                let mut one_operation = copy_step(&system, reply_step);
                one_operation.post_key = terminal_key;
                path.steps[retry] = one_operation;
            }
        }
    });
    assert!(
        !matches!(
            record.terminal().map(|terminal| terminal.value()),
            Some(TerminalValue::Refuted)
        ),
        "a path with fewer actual steps than its measured key is refused: {record:#?}"
    );
    assert!(record.probabilistic_counterexample.is_none(), "{record:#?}");
}

#[trace("FR-204-AC-52", "FR-875-AC-11")]
#[test]
fn timed_steps_replay_starts_when_a_per_instance_guard_becomes_true() {
    let world = steps_late_activation();
    let (counterexample, probability) = refuted_probability(&world, "LateActivation", true);
    assert_eq!(probability, ratio(0, 1));
    assert!(has_operation(&counterexample, "arm"));
    assert!(has_operation(&counterexample, "send"));
    assert!(has_operation(&counterexample, "reply"));
    assert!(counterexample.paths.iter().all(|path| {
        path.steps.last().is_some_and(|step| {
            measure_key(&step.post_key) == (StepCountKey::AboveBound, "complete".to_owned())
        })
    }));
}

/// SR-002 FND-001: the step that activates the instance (`arm`) and the prefix
/// before it do not count toward the bounded Steps measure. `send` and `reply`
/// are the two counted steps, so the event `steps <= 2` has probability 1 and
/// the claim `probability <= 0.5` of it is refuted; were `arm` counted the
/// event would have probability 0 and the claim would not be refuted.
#[trace("FR-204-AC-52", "FR-875-AC-11")]
#[test]
fn timed_steps_do_not_count_the_steps_before_a_per_instance_activation() {
    let (counterexample, probability) =
        refuted_probability(&steps_late_activation(), "LateActivationFits", false);
    assert_eq!(probability, ratio(1, 1));
    assert!(has_operation(&counterexample, "arm"));
    assert!(has_operation(&counterexample, "reply"));
}

#[trace("TC-639", "FR-204-AC-38")]
#[test]
fn clocked_random_replay_rejects_a_draw_from_another_transition() {
    let world = clocked_random();
    let honest = witness(&world, "Claim");
    let draw = steps(&honest)
        .filter(|step| {
            step.action
                .as_ref()
                .is_some_and(|action| action.operation.contains("/send"))
        })
        .find_map(|step| step.draw.as_ref())
        .expect("the clocked random send records a draw");
    assert!(matches!(draw.as_slice(), [Value::Boolean(_)]));
    let record = settle_witness_tampered(&world, "Claim", move |witness| {
        for step in witness.paths.iter_mut().flat_map(|path| &mut path.steps) {
            if !step
                .action
                .as_ref()
                .is_some_and(|action| action.operation.contains("/send"))
            {
                continue;
            }
            if let Some([Value::Boolean(value)]) = step.draw.as_deref_mut() {
                *value = !*value;
            }
        }
    });
    assert!(!is_refuted(&record), "{record:#?}");
    assert!(record.probabilistic_counterexample.is_none(), "{record:#?}");
}

/// QSL-3838 stage 3a: a holding `on each` timed Steps claim would need a
/// Proved certificate, which is outside the supported subset (only replayable
/// Paths, that is refutations, are). It settles as the typed not-yet stop, not
/// as a failed run. Hand value: `arm` is uncounted, so `send` and `reply`
/// make 2 steps with probability 1 and `probability >= 0.5 [steps <= 2]` holds.
#[trace("FR-204-AC-57", "FR-875-AC-11")]
#[test]
fn timed_steps_on_each_holding_claim_stops_as_not_yet() {
    let record = settle(&steps_late_activation(), "LateActivationHolds");
    let fsl_analyze::analyze::AnalysisSettlement::Disposed(disposed) = &record.settlement else {
        panic!("a typed stop, not a terminal record: {record:#?}");
    };
    let cause = disposed
        .diagnostic
        .as_ref()
        .map(|diagnostic| diagnostic.code.cause().to_owned())
        .unwrap_or_default();
    assert_eq!(cause, "not-yet-implemented", "{record:#?}");
}
