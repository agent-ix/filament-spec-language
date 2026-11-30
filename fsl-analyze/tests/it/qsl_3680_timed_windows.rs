// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-3680's focused exact `on each` time-window acceptance check.

use base64::engine::general_purpose::URL_SAFE_NO_PAD;
use base64::Engine as _;
use filament_exact::{Cancel, Integer, Rational};
use fsl_analyze::analyze::AnalyzeRecord;
use fsl_eval::model_subject::ModelSubject;
use ix_trace_rs::trace;
use serde_json::Value as Json;

#[path = "timed_world.rs"]
mod timed_world;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator)).expect("nonzero")
}

fn timed_world_with(operations: &[(&str, &[&str])], declarations: &str) -> timed_world::World {
    let body = format!("{}\n{declarations}", timed_world::DENSE);
    timed_world::world(
        &timed_world::document(&["x"], operations),
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    )
}

fn on_each_window_world(claim: &str) -> timed_world::World {
    timed_world_with(
        &[("send", &["phase"]), ("reply", &["phase"])],
        &format!(
            "pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
             post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
             delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
             pre Reply using v on M::Call::reply {{ self.phase = 1 }}\n\
             post Replied using v on M::Call::reply {{ self.phase = 2 }}\n\
             delay M::Call::reply ~ discrete {{ 10 ms: 1 }};\n\
             reward cost on M::Call::send = 1;\n\
             reward cost on M::Call::reply = 3;\n\
             workload Even on M {{ weight Call::send = 1; weight Call::reply = 1; }}\n\
             probabilistic Probe using ev on M under Even on each (c: M::Call) when (c.phase = 1)\n\
                 with alpha 0.4, beta 0.4, indifference 0.05 {{ {claim} }}\n"
        ),
    )
}

fn on_each_fork_window_world() -> timed_world::World {
    timed_world_with(
        &[("activate", &["phase"]), ("skip", &["phase"]), ("reply", &["phase"])],
        "pre Activate using v on M::Call::activate { self.phase = 0 }\n\
         post Activated using v on M::Call::activate { self.phase = 1 }\n\
         delay M::Call::activate ~ discrete { 1 ms: 1 };\n\
         pre Skip using v on M::Call::skip { self.phase = 0 }\n\
         post Skipped using v on M::Call::skip { self.phase = 2 }\n\
         delay M::Call::skip ~ discrete { 1 ms: 1 };\n\
         pre Reply using v on M::Call::reply { self.phase = 1 }\n\
         post Replied using v on M::Call::reply { self.phase = 2 }\n\
         delay M::Call::reply ~ discrete { 1 ms: 1 };\n\
         workload Even on M { weight Call::activate = 1; weight Call::skip = 1; weight Call::reply = 1; }\n\
         probabilistic Probe using ev on M under Even on each (c: M::Call) when (c.phase = 1)\n\
             with alpha 0.4, beta 0.4, indifference 0.05 { probability >= 0.75 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1] }\n",
    )
}

fn settle(world: &timed_world::World) -> AnalyzeRecord {
    let request = fsl_analyze::exact_probabilistic::ProductRequest {
        subject: ModelSubject {
            simulation: world.request(),
            proof_bounds: Vec::new(),
        },
        claim: world
            .package
            .graph()
            .probabilistic_model()
            .claim("Probe")
            .expect("the claim checks"),
        limits: fsl_analyze::exact_probabilistic::ExactProbLimits::default(),
    };
    let engines = fsl_analyze::analyze::Engines::fsl().expect("the linked engines are admitted");
    fsl_analyze::analyze::analyze_items(
        &engines,
        vec![fsl_analyze::analyze::exact_probabilistic_item(
            fsl_foundation::RequestIndex::new(0),
            request,
        )],
        &Cancel::new(),
        fsl_replay::CertificationPolicy::AdmitAny,
    )
    .remove(0)
}

fn subsystem_value(record: &AnalyzeRecord) -> Option<Rational> {
    let witness = record.probabilistic_counterexample.as_ref()?;
    let evidence = witness.evidence();
    let envelope: Json = serde_json::from_slice(evidence.subsystem.as_ref()?.as_bytes()).ok()?;
    let initial = URL_SAFE_NO_PAD.encode(evidence.initial_key.as_bytes());
    let root = envelope["roots"]
        .as_array()?
        .iter()
        .find(|root| root["initial"] == initial)?;
    let activation = root["activations"].as_array()?.first()?;
    let window_initial = activation["window_initial"].as_str()?;
    let inner_bytes = URL_SAFE_NO_PAD
        .decode(activation["document"].as_str()?)
        .ok()?;
    let document: Json = serde_json::from_slice(&inner_bytes).ok()?;
    let row = document["values"]
        .as_array()?
        .iter()
        .find(|row| row["state"] == window_initial)?;
    let integer = |name: &str| -> Option<Integer> {
        Some(Integer::from(
            row["value"][name].as_str()?.parse::<i64>().ok()?,
        ))
    };
    Rational::new(integer("numerator")?, integer("denominator")?).ok()
}

fn exact_settled(world: &timed_world::World) -> (String, Option<Rational>) {
    let record = settle(world);
    let Some(terminal) = record.terminal() else {
        panic!("expected a terminal result for this exact route: {record:#?}");
    };
    let outcome = serde_json::to_value(fsl_replay::OutcomeItem::from_terminal(terminal))
        .expect("the outcome serializes");
    let word = outcome["result"]
        .as_str()
        .expect("a result word")
        .to_owned();
    if word != "proved" && word != "refuted" {
        panic!("unexpected exact result {word}: {record:#?}");
    }
    let value = if let Some(evidence) = record.exact_probabilistic.as_ref() {
        Some(evidence.value.clone())
    } else if let Some(value) = subsystem_value(&record) {
        Some(value)
    } else {
        record
            .probabilistic_counterexample
            .as_ref()
            .map(|witness| ratio(1, 1).sub(witness.mass()))
    };
    (word, value)
}

fn proved(value: Rational) -> (String, Option<Rational>) {
    ("proved".to_owned(), Some(value))
}

fn refuted(value: Rational) -> (String, Option<Rational>) {
    ("refuted".to_owned(), Some(value))
}

#[trace("TC-709", "FR-204-AC-39")]
#[test]
fn exact_on_each_windows_reset_and_condition_on_activation() {
    for (claim, expected) in [
        (
            "mean of (fraction holds(c.phase = 1) over [0, 5 ms] weighted by cost) <= 0.25",
            refuted(ratio(1, 1)),
        ),
        (
            "probability >= 0.5 [steps from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 1]",
            proved(ratio(1, 1)),
        ),
        (
            "probability >= 0.5 [accumulate cost from holds(c.phase = 1) until holds(c.phase = 2) within 10 ms <= 3]",
            proved(ratio(1, 1)),
        ),
    ] {
        assert_eq!(exact_settled(&on_each_window_world(claim)), expected, "{claim}");
    }
    assert_eq!(
        exact_settled(&on_each_fork_window_world()),
        proved(ratio(1, 1)),
        "the non-activating half is excluded from the conditional value"
    );
}
