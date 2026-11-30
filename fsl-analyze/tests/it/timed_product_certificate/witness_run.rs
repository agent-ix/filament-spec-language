// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-204-AC-36: what each step of a timed witness path records (its choice,
//! operation, transition, draw and post-state) is what the run does, with the
//! operations of one instant bounded by the choice that takes them.

use filament_exact::{Cancel, Value};
use fsl_analyze::analyze::claim_identity;
use fsl_analyze::exact_probabilistic::ExactProbLimits;
use fsl_replay::{
    ProbabilisticCounterexample, ProbabilityProductKey, ProbabilityWitnessReplay,
    ProbabilityWitnessStep, ProductAction,
};
use ix_trace_rs::trace;
use serde_json::json;

use super::{is_refuted, ratio, settle, settle_witness_tampered, PROFILES};
use crate::timed_world::{self, World};

/// `first` takes `phase` to 1 and resets `x`; `third` then takes it to 2 and
/// sets `late`. `Claim` is refuted by one path; `Fraction` is a measure claim
/// over the same timed subject.
fn closed() -> World {
    let body = format!(
        "{}\
         pre First using v on M::Call::first {{ self.phase = 0 and self.x >= 1 ms }}\n\
         post FirstDone using v on M::Call::first {{ self.phase = 1 and self.x = 0 ms }}\n\
         pre Third using v on M::Call::third {{ self.phase = 1 and self.x >= 1 ms }}\n\
         post ThirdDone using v on M::Call::third {{ self.phase = 2 and self.late = true }}\n\
         probabilistic Claim using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability <= 0.5 [ eventually[0 ms, 4 ms] holds(c.late) ] }}\n\
         probabilistic Fraction using ev on M over (c: M::Call) under every scheduler on origin \
         {{ probability >= 0.5 [ fraction holds(c.late) over [0, 5 ms] weighted by delay \
         <= rational(1, 2) ] }}\n",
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

fn witness(world: &World, claim: &str) -> ProbabilisticCounterexample {
    let record = settle(world, claim);
    assert!(is_refuted(&record), "{record:#?}");
    record
        .probabilistic_counterexample
        .expect("the refutation carries its witness")
        .evidence()
        .clone()
}

fn steps(witness: &ProbabilisticCounterexample) -> impl Iterator<Item = &ProbabilityWitnessStep> {
    witness.paths.iter().flat_map(|path| path.steps.iter())
}

/// Tamper the first step of every path that `pick` selects, and assert that no
/// refutation is reported.
#[track_caller]
fn refused(
    world: &World,
    claim: &str,
    pick: fn(&ProbabilityWitnessStep) -> bool,
    tamper: impl Fn(&mut ProbabilityWitnessStep) + 'static,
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
#[trace("TC-639", "FR-204-AC-36")]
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
#[trace("TC-639", "FR-204-AC-36")]
#[test]
fn a_step_records_what_the_run_does() {
    let world = closed();
    let honest = witness(&world, "Claim");
    let initial = honest.initial.clone();
    let last = steps(&honest)
        .filter(|step| operation(step))
        .last()
        .expect("the path runs operations")
        .clone();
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
    let action = last.action.clone();
    refused(&world, "Claim", operation, move |step| {
        step.action = action.clone();
    });
    let transition = last.transition.clone();
    refused(&world, "Claim", operation, move |step| {
        step.transition = transition.clone();
    });
    refused(&world, "Claim", wait, |step| {
        step.draw = Some(Vec::new());
    });
}

/// Five identities tied at one delay run on one edge: the checker applies as
/// many as the instant ties, each once, and the recorded one first. A race's
/// delay is one the identity drew.
#[trace("TC-639", "FR-204-AC-36")]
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
fn through_idle_delays(witness: &mut ProbabilisticCounterexample) {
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
            let mut observe = delay.clone();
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
#[trace("TC-639", "FR-204-AC-36")]
#[test]
fn an_idle_tail_replays_and_its_delays_are_checked() {
    let world = quiescent();
    let record = settle_witness_tampered(&world, "Never", through_idle_delays);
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
    type Break = fn(&mut ProbabilityWitnessStep);
    let breaks: [(fn(&ProductAction) -> bool, Break); 3] = [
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
        let record = settle_witness_tampered(&world, "Never", move |witness| {
            through_idle_delays(witness);
            for path in &mut witness.paths {
                let step = path.steps.iter_mut().find(|step| pick(&step.choice));
                broken(step.expect("the idle path has the step"));
            }
        });
        assert!(!is_refuted(&record), "{record:#?}");
    }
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
#[trace("TC-639", "FR-204-AC-36")]
#[test]
fn a_claim_clock_wrong_on_its_own_is_refused() {
    refused(
        &quiescent(),
        "Never",
        to_three_with_a_saturated_clock,
        |step| step.elapsed = step.elapsed.add(&ratio(1, 1)),
    );
}

/// A measure claim over a timed subject has no timed witness: the checker
/// reproduces no path witness offered for it.
#[trace("TC-639", "FR-204-AC-36")]
#[test]
fn a_measure_claim_over_a_timed_subject_reproduces_no_witness() {
    let world = closed();
    let mut offered = witness(&world, "Claim");
    let claim = world
        .package
        .graph()
        .probabilistic_model()
        .claim("Fraction")
        .expect("the claim checks");
    offered.item = claim_identity(claim).expect("the claim has an identity");
    let replayed = world.checker().replay_witness(
        &offered.item,
        &offered,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(
        !matches!(replayed, Ok(ProbabilityWitnessReplay::Reproduced(_))),
        "{replayed:?}"
    );
}
