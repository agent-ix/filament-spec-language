// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-1879 coverage for the QSL-owned planner request/result envelope.

use fsl_replay::planner::{PairFreshness, PlannerResultPair, PAIR_FORMAT};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[path = "../../examples/planner_result_v1.rs"]
#[allow(dead_code, reason = "the example's producer is exercised directly")]
mod runtime_example;

fn pair_document() -> Value {
    json!({
        "format": PAIR_FORMAT,
        "request": {
            "format": "filament.planner-settlement/v1",
            "package": "consumer@1",
            "item": {"role": "composition", "node": {}},
            "slots": [],
            "guarantees": [{"request": {}, "result": {"value": "proved"}}],
            "discharges": [{"slot": 4, "guarantee": 0}]
        },
        "result": {
            "format": "filament.planner-result/v1",
            "value": "proved",
            "certification": "trusted",
            "discharge": {
                "discharges": [{"slot": 4, "by": {"guarantee": 0}, "extent": "bounded", "bounds": [{"max": 5}]}]
            }
        }
    })
}

#[trace("FR-530-AC-14", "FR-530-AC-18")]
#[test]
fn real_producer_consumer_path_emits_a_readable_pair_without_a_result_fixture() {
    let document = runtime_example::produce().expect("the planner settles the real composition");
    let pair = PlannerResultPair::read(document.clone()).expect("the emitted pair is admitted");
    assert_eq!(document["format"], PAIR_FORMAT);
    assert_eq!(pair.request()["format"], "filament.planner-settlement/v1");
    assert_eq!(pair.result()["format"], "filament.planner-result/v1");
    assert!(pair.result()["value"].is_string());
}

#[trace("FR-530-AC-15")]
#[test]
fn pair_shape_and_request_identity_use_the_complete_canonical_value() {
    let pair = PlannerResultPair::read(pair_document()).expect("the pair is valid");
    let reordered = json!({
        "discharges": [{"guarantee": 0, "slot": 4}],
        "guarantees": [{"result": {"value": "proved"}, "request": {}}],
        "slots": [],
        "item": {"node": {}, "role": "composition"},
        "package": "consumer@1",
        "format": "filament.planner-settlement/v1"
    });
    assert!(pair
        .same_request(&reordered)
        .expect("canonical bytes encode"));
    assert_eq!(
        pair.freshness(Some(&reordered)).expect("compares"),
        PairFreshness::Current
    );

    let mut changed = reordered.clone();
    changed["package"] = json!("consumer@2");
    assert!(!pair.same_request(&changed).expect("canonical bytes encode"));
    assert_eq!(
        pair.freshness(Some(&changed)).expect("compares"),
        PairFreshness::Stale
    );
    assert_eq!(
        pair.freshness(None).expect("unavailable is explicit"),
        PairFreshness::Unavailable
    );

    let mut extra = pair_document();
    extra["extra"] = json!(true);
    assert!(PlannerResultPair::read(extra).is_err());
    let mut wrong_request = pair_document();
    wrong_request["request"]["format"] = json!("other");
    assert!(PlannerResultPair::read(wrong_request).is_err());
    let mut wrong_result = pair_document();
    wrong_result["result"]["format"] = json!("other");
    assert!(PlannerResultPair::read(wrong_result).is_err());
}

#[trace("FR-530-AC-16")]
#[test]
fn guarantee_references_must_resolve_to_the_exact_unique_request_discharge() {
    let valid = pair_document();
    assert!(PlannerResultPair::read(valid.clone()).is_ok());

    let mut missing = valid.clone();
    missing["request"]["discharges"] = json!([]);
    assert!(PlannerResultPair::read(missing).is_err());

    let mut out_of_range = valid.clone();
    out_of_range["result"]["discharge"]["discharges"][0]["by"]["guarantee"] = json!(1);
    assert!(PlannerResultPair::read(out_of_range).is_err());

    let mut duplicate_slot = valid.clone();
    duplicate_slot["request"]["discharges"] = json!([
        {"slot": 4, "guarantee": 0},
        {"slot": 4, "guarantee": 0}
    ]);
    assert!(PlannerResultPair::read(duplicate_slot).is_err());

    let mut wrong_slot = valid;
    wrong_slot["request"]["discharges"][0]["slot"] = json!(3);
    assert!(PlannerResultPair::read(wrong_slot).is_err());
}

#[trace("FR-530-AC-17", "FR-530-AC-18")]
#[test]
fn stale_classification_never_rewrites_the_retained_result() {
    let document = pair_document();
    let pair = PlannerResultPair::read(document.clone()).expect("the pair is valid");
    let result = pair.result().clone();
    let changed = json!({
        "format": "filament.planner-settlement/v1",
        "package": "consumer@changed",
        "item": {"role": "composition", "node": {}},
        "slots": [],
        "guarantees": [{"request": {}, "result": {"value": "proved"}}],
        "discharges": [{"slot": 4, "guarantee": 0}]
    });
    assert_eq!(
        pair.freshness(Some(&changed)).expect("comparison"),
        PairFreshness::Stale
    );
    assert_eq!(pair.result(), &result);
    assert_eq!(pair.result()["value"], "proved");
    assert_eq!(pair.result()["certification"], "trusted");
    assert_eq!(
        pair.result()["discharge"]["discharges"][0]["bounds"][0]["max"],
        5
    );

    for value in [
        "proved",
        "refuted",
        "unsupported",
        "incomplete",
        "inconclusive",
        "failed",
    ] {
        let mut document = pair_document();
        document["result"]["value"] = json!(value);
        document["result"]["cause"] = json!({"code": format!("{value}-cause")});
        let original = document["result"].clone();
        let retained = PlannerResultPair::read(document).expect("result is preserved");
        assert_eq!(retained.result(), &original);
    }
}
