// SPDX-License-Identifier: AGPL-3.0-or-later
//! The sampled witnesses a `measured` item writes (FSpec FR-410 "Sampled
//! witness"; FSL FR-193 "Keeping witnesses"; FSL FR-621 "Item notes").

use filament_exact::Rational;
use fsl_analyze::statistical::provider::{serve_items, RoutedItem};
use fsl_analyze::statistical::StatisticalRequest;
use fsl_eval::model_subject::ModelSubject;
use fsl_replay::statistical::{
    read_statistical_verdict, BoundComparison, ClaimForm, Decision, StatisticalLimits,
    StatisticalMethod, TimedSampling, VerdictBound,
};
use fsl_replay::OutcomeItem;
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage, prelude::*};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::prob_world::{self, Model, Operation, World, BOOLEAN};
use crate::provider_schema_support::{assert_valid, provider_definition};

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/statistical_witness_wire_fixtures.rs"]
mod statistical_witness_wire_fixtures;
pub(crate) use statistical_witness_wire_fixtures::assert_schema_admits;

/// The outcome item of `claim` of `world` decided by Okamoto at seed 7.
fn item(world: &World, claim: &str, max_witnesses: u32) -> Value {
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = serve_items(
        vec![RoutedItem {
            index: fsl_foundation::RequestIndex::new(0),
            request: StatisticalRequest {
                workers: 1,
                audit_samples: None,
                subject: world.subject(),
                claim: world.claim(claim),
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: crate::statistical_witness_support::sampler(),
                limits: StatisticalLimits::default(),
                max_witnesses,
                symmetry: Vec::new(),
                timed_sampling: TimedSampling::default(),
            },
        }],
        &mut crate::route::TestRoot::new().exec(),
    )
    .remove(0)
    .expect("the item settles a record");
    OutcomeItem::wire_from_terminal_using(
        &record,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
        .expect("the item serializes")
}

fn timed_item(world: &crate::timed_world::World, claim_name: &str, max_witnesses: u32) -> Value {
    let claim = crate::claims::claim_ref(world.package.checker_record(), claim_name);
    let output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut output_admission =
        crate::analyze_cli_support::output_admission_for_limits(&output_limits);
    let record = serve_items(
        vec![RoutedItem {
            index: fsl_foundation::RequestIndex::new(0),
            request: StatisticalRequest {
                workers: 1,
                audit_samples: None,
                subject: ModelSubject {
                    simulation: world.request(),
                    proof_bounds: Vec::new(),
                },
                claim,
                method: StatisticalMethod::Okamoto,
                seed: 7,
                sampler: crate::statistical_witness_support::sampler(),
                limits: StatisticalLimits::default(),
                max_witnesses,
                symmetry: Vec::new(),
                timed_sampling: TimedSampling::default(),
            },
        }],
        &mut crate::route::TestRoot::new().exec(),
    )
    .remove(0)
    .expect("the item settles a record");
    OutcomeItem::wire_from_terminal_using(
        &record,
        &mut output_admission,
        &fsl_foundation::identity_text::WireLimits::new(fixture_bounds(), fixture_storage()),
    )
        .expect("the item serializes")
}

/// The FSpec FR-181 reference of the object whose identity bytes are `hex` and
/// whose type is `object` of `package`, a type with no supertype.
fn reference(package: &str, object: &str, hex: &str) -> Value {
    let name = format!("ix://{package}/{object}");
    json!({"type": "reference",
        "universe": {"package": package, "ordinal": 0,
            "path": ["model", "object_type", name]},
        "object_type": {"original": {"package": package, "node": name},
            "owner_effective_type": null},
        "identity": hex})
}

fn integer(value: &str) -> Value {
    json!({"type": "integer", "value": value})
}

fn boolean(value: bool) -> Value {
    json!({"type": "boolean", "value": value})
}

fn ratio(numerator: i64, denominator: i64) -> Rational {
    fixture_rational(numerator, denominator)
}

fn rational_of(value: &Value) -> Rational {
    let part = |member: &str| -> i64 {
        value[member]
            .as_str()
            .expect("a decimal")
            .parse()
            .expect("a small integer")
    };
    ratio(part("numerator"), part("denominator"))
}

fn trace_index(witness: &Value) -> u64 {
    witness["trace_index"]
        .as_str()
        .expect("a decimal")
        .parse()
        .expect("a trace index")
}

/// ADR-024 §7.2's `Service` claim `latency <= 2 ms` with seed 7 and
/// `max_witnesses` 3. `attempt` draws `d` (1: 90, 3: 7, 12: 3) and `ok`
/// (true: 98, false: 2) and both are random, so its scheduled identity has no
/// argument; the only enabled operation at each state is one, so a step's
/// probability is the product of the two draws', and `request`'s is 1.
#[trace(
    "TC-628",
    "FSpec-TC-359",
    "FR-193-AC-1",
    "FSpec-FR-410-AC-3",
    "FSpec-FR-410-AC-6",
    "FR-621-AC-15"
)]
#[test]
fn a_verdict_writes_its_retained_witnesses() {
    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (accumulate duration from holds(s.phase = 1) \
         until holds(s.phase = 2) within 10) <= 2 }\n";
    let world = World::new(&prob_world::service(claim));
    let item = item(&world, "Two", 3);
    assert_eq!(item["result"], "measured", "{item}");
    let note = &item["notes"][0];
    assert_eq!(note["code"], "witnesses-beyond-limit", "{item}");
    assert_eq!(note["details"]["kept"], "3", "{item}");
    let found: u64 = note["details"]["found"]
        .as_str()
        .expect("decimal witness count")
        .parse()
        .expect("valid witness count");
    assert!(found > 3, "{item}");
    let verdict = &item["verdict"];
    let witnesses = verdict["witnesses"].as_array().expect("witnesses");
    assert_eq!(witnesses.len(), 3, "{verdict}");
    assert!(
        witnesses
            .windows(2)
            .all(|pair| trace_index(&pair[0]) < trace_index(&pair[1])),
        "trace-index order: {verdict}"
    );
    let bound = VerdictBound {
        form: ClaimForm::Quantile,
        comparison: BoundComparison::LessOrEqual,
        threshold: ratio(2, 1),
        level: Some(ratio(19, 20)),
    };
    assert_valid(
        &provider_definition("StatisticalVerdict"),
        verdict,
        "the written verdict",
    );
    let read = read_statistical_verdict(verdict, &bound, fixture_bounds(), fixture_storage())
        .expect("the strict reader admits it");
    assert_eq!(read.decision(), Decision::Rejected);

    // The one object, `s`, is the `over` binding and every step's receiver.
    let server = reference("test/service", "Server", "73");
    assert_eq!(
        verdict["provenance"]["tests"][0]["binding"], server,
        "{verdict}"
    );
    for witness in witnesses {
        assert_schema_admits(witness);
        assert!(witness.get("end").is_none(), "untimed: {witness}");
        for step in witness["steps"].as_array().expect("steps") {
            assert_eq!(step["transition"]["receiver"], server, "{step}");
            assert_eq!(step["scheduled"]["receiver"], server, "{step}");
        }
        let mut path = ratio(1, 1);
        let mut latency = 0_i64;
        for step in witness["steps"].as_array().expect("steps") {
            let random = step["random"].as_array().expect("random");
            assert_eq!(step["scheduled"]["arguments"], json!([]), "{step}");
            assert_eq!(
                step["scheduled"]["operation"], step["transition"]["operation"],
                "{step}"
            );
            assert_eq!(
                step["transition"]["arguments"], step["random"],
                "every argument of `attempt` is random: {step}"
            );
            if random.is_empty() {
                assert_eq!(step["rewards"], json!([]), "{step}");
                continue;
            }
            let (d, d_weight) = [("1", 90), ("3", 7), ("12", 3)]
                .into_iter()
                .find(|(d, _)| random[0] == integer(d))
                .expect("`d` is in its support");
            let ok_weight = if random[1] == boolean(true) { 98 } else { 2 };
            assert_eq!(random[1], boolean(ok_weight == 98), "{step}");
            path = fixture_mul(&path, &ratio(d_weight * ok_weight, 10_000));
            latency += d.parse::<i64>().expect("a number");
            assert_eq!(
                step["rewards"],
                json!([{"name": "duration", "value": integer(d)}]),
                "{step}"
            );
        }
        assert_eq!(rational_of(&witness["probability"]), path, "{witness}");
        assert_eq!(witness["value"]["type"], "measure", "{witness}");
        assert_eq!(
            rational_of(&witness["value"]["value"]["value"]),
            ratio(latency, 1),
            "{witness}"
        );
        assert!(latency > 2, "violating side: {witness}");
    }
}

/// FR-621-AC-15: exactly five samples violate the event claim; the note
/// counts witnesses beyond the caller's retained limit.
#[trace("TC-3136", "FR-621-AC-15")]
#[test]
fn a_verdict_notes_witnesses_dropped_by_the_limit() {
    let claim = "probabilistic Two using ev on M over (s: M::Server) under Steady on origin \
         with alpha 0.49, beta 0.49, indifference 0.27 \
         { probability >= 0.5 [ eventually[0,1] holds(false) ] }\n";
    let world = World::new(&prob_world::service(claim));

    let limited = item(&world, "Two", 2);
    assert_eq!(limited["result"], "measured", "{limited}");
    assert_eq!(limited["verdict"]["witnesses"].as_array().unwrap().len(), 2);
    assert_eq!(
        limited["notes"],
        json!([{"code": "witnesses-beyond-limit",
            "details": {"kept": "2", "found": "5"}}]),
        "{limited}"
    );

    let unlimited = item(&world, "Two", 8);
    assert_eq!(
        unlimited["verdict"]["witnesses"].as_array().unwrap().len(),
        5
    );
    assert!(unlimited.get("notes").is_none(), "{unlimited}");
}

/// `send(x, r)` with `r` random: `x` is the scheduler's choice, `r` a draw of
/// 1 or 3, each one half, and `v` takes `r`.
fn sender(claim: &str) -> Model {
    let level = "ix://test/send/Level".to_owned();
    Model {
        package: "test/send",
        object: "Cell",
        population: "cells",
        key: "c",
        integers: vec![("Level", 0, 3)],
        fields: vec![("v", level.clone())],
        operations: vec![Operation {
            name: "send",
            parameters: vec![("x", BOOLEAN.to_owned()), ("r", level)],
            modifies: vec!["v"],
            deletes: false,
        }],
        body: format!(
            "post Sent using v on M::Cell::send {{ self.v = r }}\n\
             random Cell::send(r) ~ {{ 1: 1, 3: 1 }};\n\
             workload Steady on M {{ weight Cell::send = 1; }}\n{claim}"
        ),
        initial: json!({"v": {"integer": "0"}}),
    }
}

/// FSpec FR-410-AC-6: `scheduled` holds `x` only and `random` holds the drawn
/// `r`. The claim is false on a sample exactly when its first draw is 3, so
/// a witness is one step: probability `1/2` (the draw) times `1/2` (the
/// choice of `x`).
#[trace("FSpec-TC-359", "FSpec-FR-410-AC-6")]
#[test]
fn a_witness_step_separates_the_scheduled_identity_from_the_random_arguments() {
    let claim = "probabilistic One using ev on M over (c: M::Cell) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.05 \
         { probability >= 0.9 [ eventually[0,1] holds(c.v = 1) ] }\n";
    let world = World::new(&sender(claim));
    let item = item(&world, "One", 2);
    let witnesses = item["verdict"]["witnesses"].as_array().expect("witnesses");
    assert_eq!(witnesses.len(), 2, "{item}");
    for witness in witnesses {
        assert_schema_admits(witness);
        assert_eq!(witness["value"], json!({"type": "event", "value": false}));
        assert_eq!(rational_of(&witness["probability"]), ratio(1, 4));
        let steps = witness["steps"].as_array().expect("steps");
        assert_eq!(steps.len(), 1, "{witness}");
        let step = &steps[0];
        let arguments = step["transition"]["arguments"]
            .as_array()
            .expect("arguments");
        assert_eq!(arguments.len(), 2, "{step}");
        assert_eq!(arguments[1], integer("3"), "{step}");
        assert_eq!(
            step["scheduled"]["arguments"],
            json!([arguments[0]]),
            "{step}"
        );
        assert_eq!(step["random"], json!([integer("3")]), "{step}");
    }
}

/// FSpec FR-410 admits the censored step measure's Rational Quantity horizon
/// both on each sampled witness and on the quantile estimate.
#[trace(
    "TC-3136",
    "FR-193-AC-1",
    "FR-192-AC-9",
    "FSpec-FR-410-AC-7",
    "FSpec-FR-410-AC-14"
)]
#[test]
fn a_censored_quantile_witness_writes_its_step_horizon() {
    let claim = "probabilistic Late using ev on M over (c: M::Cell) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         { quantile 0.95 of (steps from holds(c.v = 0) until holds(c.v = 1) within 1) <= 1 }\n";
    let world = World::new(&sender(claim));
    let item = item(&world, "Late", 3);
    assert_eq!(item["result"], "measured", "{item}");
    let verdict = &item["verdict"];
    assert_valid(
        &provider_definition("StatisticalVerdict"),
        verdict,
        "the verdict with a censored quantile",
    );
    let censored = json!({"type": "censored", "horizon": {
        "value": {"numerator": "1", "denominator": "1"}
    }});
    assert_eq!(verdict["estimate"]["quantile"], censored, "{verdict}");
    let witnesses = verdict["witnesses"].as_array().expect("witnesses");
    assert_eq!(witnesses.len(), 3, "{verdict}");
    for witness in witnesses {
        assert_schema_admits(witness);
        assert_eq!(witness["value"], censored, "{witness}");
    }
    assert_eq!(item["notes"][0]["code"], "witnesses-beyond-limit", "{item}");
    assert!(
        item["notes"][0]["details"]["found"]
            .as_str()
            .expect("count")
            .parse::<u64>()
            .expect("decimal count")
            > 3,
        "{item}"
    );
}

/// FSpec FR-410 admits a timed censored horizon as a Rational Quantity in
/// both the estimate's quantile and each sampled witness.
#[trace("TC-3136", "FR-193-AC-1", "FSpec-FR-410-AC-7", "FSpec-FR-410-AC-14")]
#[test]
fn a_censored_quantile_witness_writes_its_rational_time_horizon() {
    let document = crate::timed_world::document(&["x"], &[("send", &["phase"])]);
    let body = format!(
        "{}pre Send using v on M::Call::send {{ self.phase = 0 }}\n\
         post Sent using v on M::Call::send {{ self.phase = 1 }}\n\
         delay M::Call::send ~ discrete {{ 2 ms: 1 }};\n\
         workload Steady on M {{ weight Call::send = 1; }}\n\
         probabilistic Late using ev on M over (c: M::Call) under Steady on origin \
         with alpha 0.01, beta 0.01, indifference 0.01 \
         {{ quantile 0.95 of (elapsed from holds(c.phase = 0) until holds(c.phase = 2) \
         within rational(3, 2) ms) <= 1 ms }}\n",
        crate::timed_world::DENSE
    );
    let world = crate::timed_world::world(
        &document,
        "profile ev = \"filament.temporal.timed/v1\";\n",
        &body,
    );
    let item = timed_item(&world, "Late", 3);
    assert_eq!(item["result"], "measured", "{item}");
    let verdict = &item["verdict"];
    assert_valid(
        &provider_definition("StatisticalVerdict"),
        verdict,
        "the verdict with a censored timed quantile",
    );
    let censored = json!({"type": "censored", "horizon": {
        "value": {"numerator": "3", "denominator": "2"}, "unit": "ms"
    }});
    assert_eq!(verdict["estimate"]["quantile"], censored, "{verdict}");
    let witnesses = verdict["witnesses"].as_array().expect("witnesses");
    assert_eq!(witnesses.len(), 3, "{verdict}");
    for witness in witnesses {
        assert_schema_admits(witness);
        assert_eq!(witness["value"], censored, "{witness}");
    }
    assert_eq!(item["notes"][0]["code"], "witnesses-beyond-limit", "{item}");
    assert!(
        item["notes"][0]["details"]["found"]
            .as_str()
            .expect("count")
            .parse::<u64>()
            .expect("decimal count")
            > 3,
        "{item}"
    );
}

/// A reader admits a witnessed verdict written by hand from FSpec FR-410:
/// a step with a scheduled identity that lacks the drawn argument, its random
/// value, its item draw and its reward, and a stutter step.
#[trace("TC-627", "FSpec-TC-359", "FR-192-AC-9", "FSpec-FR-410-AC-6")]
#[test]
fn the_verdict_reader_admits_a_hand_built_witnessed_payload() {
    let half = json!({"numerator": "1", "denominator": "2"});
    let cell = reference("test/send", "Cell", "63");
    let state = json!({"key": "WzAsW11d"});
    let verdict = json!({
        "decision": {"type": "rejected"},
        "bound": {"type": "probability", "comparison": "greater-or-equal", "threshold": half},
        "estimate": {"value": half},
        "basis": {
            "method": {"type": "okamoto"},
            "confidence": {"alpha": half, "beta": half, "iota": half},
            "samples": 1, "draws": 1,
            "tests": {"m": 1, "alpha": half, "beta": half},
            "coverage": "finite-sample"
        },
        "provenance": {
            "seed": "7",
            "sampler": "filament.simulation.sampler/v1",
            "tests": [{"index": 0, "initial_state": 0, "binding": cell, "instance": null,
                "first_trace_index": "0", "last_trace_index": "0"}]
        },
        "tests": [{"index": 0, "decision": {"type": "rejected"},
            "estimate": {"value": half}, "samples": 1, "draws": 1}],
        "witnesses": [{
            "test": 0,
            "trace_index": "0",
            "steps": [
                {
                    "transition": {"type": "transition", "operation": "send", "receiver": cell,
                        "arguments": [integer("2"), integer("3")]},
                    "post_state": state,
                    "scheduled": {"type": "transition", "operation": "send", "receiver": cell,
                        "arguments": [integer("2")]},
                    "random": [integer("3")],
                    "draws": [{"choice": 0, "item": 1}],
                    "rewards": [{"name": "cost", "value": integer("1")}]
                },
                {
                    "transition": {"type": "stutter"},
                    "post_state": state,
                    "scheduled": {"type": "stutter"},
                    "random": [],
                    "draws": [],
                    "rewards": []
                }
            ],
            "probability": half,
            "value": {"type": "event", "value": false}
        }]
    });
    let bound = VerdictBound {
        form: ClaimForm::Probability,
        comparison: BoundComparison::GreaterOrEqual,
        threshold: ratio(1, 2),
        level: None,
    };
    let read = read_statistical_verdict(&verdict, &bound, fixture_bounds(), fixture_storage())
        .expect("the reader admits it");
    assert_eq!(read.decision(), Decision::Rejected);
}
