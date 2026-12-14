// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-896, FR-990, FR-991 and FR-992 (TC-2532, TC-2800 to TC-2804): a
//! `global-conformance` claim over a protocol is decided by a real engine,
//! reports per-obligation and global results beside an independent
//! complete-global-conformance closure record, and its counterexample
//! replays in process. Driven through the in-process command adapter.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, litmus_request, order_protocol, request_over, Run, Workspace,
};

#[allow(
    dead_code,
    reason = "the fixtures are shared by split integration test binaries that each use part of them"
)]
#[path = "../support/protocol_conformance_fixtures.rs"]
mod protocol_conformance_fixtures;
pub(crate) use protocol_conformance_fixtures::{order_premises, order_recording, recording_member};

/// The order protocol with a second channel `Tell` from `Seller` to `Buyer`,
/// on which `Seller` sends `Told` only after `Ship`.
fn told_protocol() -> String {
    order_protocol(true)
        .replace(
            "run sequence Main {",
            "channel Tell from Seller to Buyer carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\nrun sequence Main {",
        )
        .replace(
            "sequence Ship { }",
            "sequence Ship { send Told via Tell as (told: Ack) { true }; }",
        )
}

/// One `global-conformance` item over `unit`, with `members` merged into the
/// item and `documents` written beside the request.
fn conformance(name: &str, unit: &str, members: Value, documents: &[(&str, Value)]) -> Value {
    let ws = Workspace::new(name);
    let mut item = json!({"claim": "Flow", "kind": "global-conformance"});
    for (key, value) in members.as_object().expect("item members") {
        item[key] = value.clone();
    }
    if item["recording"].is_object() {
        let object_type = if unit.contains("over (k: M::Cell)") {
            ("Cell", "cells", "x")
        } else {
            ("Core", "cores", "core")
        };
        let root = crate::recording_fixture::litmus_root(
            unit,
            "Flow",
            object_type.0,
            object_type.1,
            object_type.2,
        );
        item = crate::recording_fixture::complete_item(
            item,
            root,
            crate::recording_fixture::workflow_instance(),
            Some(crate::recording_fixture::litmus_subject(
                unit,
                "Flow",
                object_type.1,
                object_type.2,
            )),
        );
    }
    let files: Vec<Value> = documents
        .iter()
        .map(|(file, document)| {
            let document = if item["recording"].is_object()
                && *file == "recording.json"
                && document.get("observations").is_some()
            {
                let (population, key) = if unit.contains("over (k: M::Cell)") {
                    ("cells", "x")
                } else {
                    ("cores", "core")
                };
                crate::recording_fixture::complete_litmus_origin_document(
                    document.clone(),
                    unit,
                    "Flow",
                    population,
                    key,
                    crate::recording_fixture::workflow_instance(),
                    &[],
                )
                .unwrap_or_else(|none| {
                    // Only a recording the model cannot cover is assessed raw, and
                    // it is declined `incomplete-input` with its rows kept.
                    assert!(
                        matches!(none, crate::recording_fixture::NoPrefix::Exhausted { .. }),
                        "{name}: no covering native prefix: {none:?}"
                    );
                    crate::recording_fixture::complete_origin_document(
                        document.clone(),
                        crate::recording_fixture::workflow_instance(),
                        &[],
                    )
                })
            } else {
                document.clone()
            };
            ws.write(file, document.to_string().as_bytes());
            json!({"file": file})
        })
        .collect();
    let extra = json!({"items": [item]});
    let request = litmus_request(&ws, unit, extra);
    if !files.is_empty() {
        let mut document: Value =
            serde_json::from_slice(&std::fs::read(&request).expect("the analyzer request exists"))
                .expect("the analyzer request is JSON");
        document["request"]["documents"]
            .as_array_mut()
            .expect("the request retains the model snapshots")
            .extend(files);
        std::fs::write(
            &request,
            serde_json::to_vec(&document).expect("the analyzer request serializes"),
        )
        .expect("the analyzer request keeps snapshots and recording");
    }
    analyze(&request).item(0)
}

fn obligations(item: &Value) -> &Vec<Value> {
    item["obligations"]
        .as_array()
        .unwrap_or_else(|| panic!("one result per obligation: {item}"))
}

/// QSL-2209 AC-1; FR-896-AC-1, FR-990-AC-1: role implementations that run
/// the protocol settle `proved`, every obligation `satisfied`, closure
/// `closed` by the engine, and complete global success.
#[trace(
    "TC-2532",
    "TC-2800",
    "FR-896-AC-1",
    "FR-990-AC-1",
    "FSpec-FR-059-AC-1",
    "FR-990-AC-12",
    "FR-990-AC-14"
)]
#[test]
fn matching_implementations_conform_globally() {
    let item = conformance("gc-match", &order_protocol(true), json!({}), &[]);
    assert_eq!(label(&item), "proved", "{item}");
    for entry in obligations(&item) {
        assert_eq!(entry["verdict"], "satisfied", "{entry}");
        let kind = entry["obligation"]["kind"].as_str().expect("a kind");
        let basis = if matches!(kind, "causal-order" | "enabledness" | "channel-premise") {
            "by-construction"
        } else {
            "explored"
        };
        assert_eq!(entry["basis"], basis, "{entry}");
    }
    assert_eq!(item["closure"]["state"], "closed");
    assert_eq!(item["closure"]["producer"], "engine");
    let premises = item["closure"]["premises"].as_array().expect("premises");
    assert_eq!(
        premises.iter().filter(|p| p["kind"] == "execution").count(),
        1
    );
    assert_eq!(premises.iter().filter(|p| p["kind"] == "branch").count(), 2);
    assert_eq!(
        item["global"],
        json!({"label": "proved", "basis": "closed-scope", "complete": true})
    );
    let roles: Vec<&str> = item["projections"]
        .as_array()
        .expect("projections beside the verdict")
        .iter()
        .filter_map(|p| p["role"].as_str())
        .collect();
    assert_eq!(roles, ["Buyer", "Seller"]);
    let rows = obligations(&item);
    assert_eq!(
        rows.first().expect("channel obligation")["obligation"]["kind"],
        "channel-premise"
    );
    assert_eq!(
        rows.last().expect("instance closure")["obligation"]["kind"],
        "closure"
    );
    assert_eq!(item["record"]["obligations"], item["obligations"]);
}

/// FR-990-AC-1: the shared full-document reader admits the item an
/// exploration settles, which carries no `recording` member.
#[trace("TC-2800", "FR-990-AC-1")]
#[test]
fn exploration_conformance_document_reads_back() {
    let ws = Workspace::new("gc-read-back");
    let request = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
    );
    let run = analyze(&request);
    let item = run.item(0);
    assert_eq!(item["closure"]["producer"], "engine", "{item}");
    assert!(item.get("recording").is_none(), "{item}");
    let read = fsl_replay::read_outcome_document(&run.stdout)
        .unwrap_or_else(|error| panic!("the written document reads: {error}"));
    assert_eq!(read.items()[0], item);

    // A recording-only member, or a recording closure, still needs the
    // recording contract.
    let document: Value = serde_json::from_slice(&run.stdout).expect("the document is JSON");
    let mut recording_closure = document.clone();
    recording_closure["items"][0]["closure"]["producer"] = json!("recording");
    let mut summaries = document.clone();
    summaries["items"][0]["instance_recovery"] = json!([]);
    let mut prefixes = document;
    prefixes["items"][0]["prefixes"] = json!([]);
    for changed in [recording_closure, summaries, prefixes] {
        let bytes = serde_json::to_vec(&changed).expect("the changed document encodes");
        assert!(
            fsl_replay::read_outcome_document(&bytes).is_err(),
            "{}",
            changed["items"][0]
        );
    }
}

/// FR-125-AC-13 and FR-990: global conformance over a bounded subject with no
/// admitted key is inconclusive with `no-instance`; an admitted-key source
/// control still runs the engine to completion.
#[trace("TC-2800", "FR-125-AC-13", "FR-896-AC-1", "FR-990-AC-11")]
#[test]
fn global_conformance_classifies_empty_over_as_no_instance() {
    let ws = Workspace::new("gc-no-instance");
    let mut snapshots: Vec<Vec<u8>> = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .collect();
    let mut snapshot: Value =
        serde_json::from_slice(snapshots.first().expect("one initial snapshot"))
            .expect("snapshot JSON");
    let populations = snapshot["populations"]
        .as_array_mut()
        .expect("snapshot populations");
    populations[2]["objects"] = json!([]);
    snapshots[0] = serde_json::to_vec(&snapshot).expect("snapshot JSON");
    let request = request_over(
        &ws,
        &crate::litmus::unit_text(&order_protocol(true)),
        &crate::litmus::resulting_document(),
        &snapshots,
        json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
    );
    let item = analyze(&request).item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "no-instance", "{item}");
    for member in [
        "obligations",
        "closure",
        "global",
        "projections",
        "counterexample",
    ] {
        assert!(item[member].is_null(), "NoInstance omits {member}: {item}");
    }

    let admitted = conformance(
        "gc-no-instance-control",
        &order_protocol(true),
        json!({}),
        &[],
    );
    assert_eq!(label(&admitted), "proved", "{admitted}");

    let every_key = order_protocol(true)
        .replace("over (k: M::Core)", "over (k: M::Cell)")
        .replace(
            "finish Done as (zz: Boolean) { true };",
            "finish Done as (zz: Boolean) { k.id = 0 };",
        );
    let later_instance = conformance("gc-every-key", &every_key, json!({}), &[]);
    assert_eq!(
        label(&later_instance),
        "refuted",
        "the first canonical key x satisfies the finish predicate, but y does not: {later_instance}"
    );
    assert_eq!(later_instance["counterexample"]["kind"], "deadlock");
    assert_eq!(later_instance["replay"]["reproduced"], true);
}

/// QSL-2209 AC-2; FR-896-AC-3, FR-991-AC-4: over a recording, a send on
/// `Tell` where the protocol enables none gives an `unexpected` enabledness
/// violation; no native prefix covers that send (FR-895 Covering prefix), so
/// the item is declined `incomplete-input` with the row kept, and it publishes
/// no replay claim for the supplied bytes.
#[trace(
    "TC-2532",
    "TC-2803",
    "FR-896-AC-3",
    "FR-991-AC-4",
    "FSpec-FR-059-AC-2"
)]
#[test]
#[ignore = "QSL-4360: rebuild out-of-protocol recording fixture with qualified native lifecycle"]
fn an_out_of_protocol_send_declines_conformance() {
    let mut recording = order_recording(json!({"state": "closed", "premises": order_premises()}));
    recording["observations"]
        .as_array_mut()
        .expect("observations")
        .insert(
            0,
            json!({"kind": "send", "node": "Flow::Main::Decide::yes::Ship::Told", "role": "Seller",
                   "instance": crate::recording_fixture::observation_instance(), "keys": {"message": "m-0", "delivery": "d-0"},
                   "record": {"ok": true}}),
        );
    recording["local_order"] = json!({"Buyer": [1], "Seller": [0, 2, 3, 4]});
    recording["correlations"] = json!([{"send": 1, "receive": 2}]);
    let item = conformance(
        "gc-unexpected",
        &told_protocol(),
        recording_member(),
        &[("recording.json", recording)],
    );
    assert_eq!(label(&item), "declined", "{item}");
    assert!(
        obligations(&item).iter().any(|entry| {
            entry["obligation"]["kind"] == "enabledness"
                && entry["verdict"] == "violated"
                && entry["cause"] == "unexpected"
                && entry["witness"] == json!([0])
        }),
        "{item}"
    );
    assert_eq!(item["global"]["complete"], false);
    assert!(item["replay"].is_null(), "{item}");
}

/// V1-PROT-017: real recordings report open and closed delivery-premise
/// outcomes through the public `global-conformance` route, retaining witness order.
#[trace("FSpec-FR-059-AC-8", "FSpec-FR-059-AC-13")]
#[test]
fn v1_protocol_017_global_conformance_reports_delivery_premises_and_witness_order() {
    let duplicate = || {
        json!({
            "format": "filament.protocol-recording/1",
            "identity": {"authority": "test", "identity": "recording"},
            "protocol": "Flow",
            "observations": [
                {"kind":"send", "node":"Flow::Main::Placed", "role":"Buyer", "instance":crate::recording_fixture::observation_instance(), "keys":{"message":"m-1","delivery":"d-0"}, "record":{"ok":true}},
                {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance":crate::recording_fixture::observation_instance(), "keys":{"message":"m-1","delivery":"d-0"}, "record":{"ok":true}},
                {"kind":"receive", "node":"Flow::Main::Got", "role":"Seller", "instance":crate::recording_fixture::observation_instance(), "keys":{"message":"m-1","delivery":"d-1"}, "record":{"ok":true}},
                {"kind":"case", "node":"Flow::Main::Decide::yes", "role":"Seller", "instance":crate::recording_fixture::observation_instance(), "keys":{}},
                {"kind":"finish", "node":"Flow::Done", "role":"Seller", "instance":crate::recording_fixture::observation_instance(), "keys":{}, "record":{"zz":true}}
            ],
            "local_order": {"Buyer":[0], "Seller":[1,2,3,4]},
            "correlations": [{"send":0,"receive":1}, {"send":0,"receive":2}],
            "closure": {"state":"closed", "premises":[
                {"kind":"execution", "node":"Flow::Done"},
                {"kind":"branch", "node":"Flow::Main::Decide::no"},
                {"kind":"branch", "node":"Flow::Main::Decide::yes"}
            ]}
        })
    };

    for (delivery, closure, expected_verdict, expected_cause, expected_witness) in [
        (
            "at-least-once-open",
            "open",
            "pending",
            None,
            Some(json!([])),
        ),
        (
            "at-least-once-closed",
            "closed",
            "satisfied",
            None,
            Some(json!([])),
        ),
        (
            "exactly-once-premise",
            "closed",
            "violated",
            Some("duplicated"),
            Some(json!([1, 2, 0])),
        ),
    ] {
        let delivery_premise = if delivery == "exactly-once-premise" {
            delivery
        } else {
            "at-least-once"
        };
        let unit = order_protocol(true).replace(
            "delivery exactly-once-premise",
            &format!("delivery {delivery_premise}"),
        );
        let mut recorded = duplicate();
        if closure == "open" {
            recorded["closure"] = json!({"state":"open", "premises":[]});
        }
        let item = conformance(
            &format!("v1-prot-017-{delivery}"),
            &unit,
            recording_member(),
            &[("recording.json", recorded)],
        );
        let row = obligations(&item)
            .iter()
            .find(|entry| entry["obligation"]["kind"] == "channel-premise")
            .unwrap_or_else(|| panic!("Order premise is reported: {item}"));
        assert_eq!(row["obligation"]["node"], "Order", "{item}");
        assert_eq!(row["verdict"], expected_verdict, "{item}");
        if let Some(expected_cause) = expected_cause {
            assert_eq!(row["cause"], expected_cause, "{item}");
        } else {
            assert!(row.get("cause").is_none(), "{item}");
        }
        if let Some(expected_witness) = expected_witness {
            assert_eq!(row["witness"], expected_witness, "{item}");
        }
    }

    let fifo =
        order_protocol(true).replace("ordering unordered", "ordering fifo by (m: Ack) { m.ok }");
    let reversed = json!({
        "format":"filament.protocol-recording/1",
        "identity":{"authority":"test","identity":"recording"},
        "protocol":"Flow",
        "observations":[
            {"kind":"send","node":"Flow::Main::Placed","role":"Buyer","instance":crate::recording_fixture::observation_instance(),"keys":{"message":"m-1","delivery":"d-1"},"record":{"ok":true}},
            {"kind":"send","node":"Flow::Main::Placed","role":"Buyer","instance":crate::recording_fixture::observation_instance(),"keys":{"message":"m-2","delivery":"d-2"},"record":{"ok":true}},
            {"kind":"receive","node":"Flow::Main::Got","role":"Seller","instance":crate::recording_fixture::observation_instance(),"keys":{"message":"m-2","delivery":"d-2"},"record":{"ok":true}},
            {"kind":"receive","node":"Flow::Main::Got","role":"Seller","instance":crate::recording_fixture::observation_instance(),"keys":{"message":"m-1","delivery":"d-1"},"record":{"ok":true}}
        ],
        "local_order":{"Buyer":[0,1],"Seller":[2,3]},
        "correlations":[{"send":0,"receive":3},{"send":1,"receive":2}],
        "closure":{"state":"open","premises":[]}
    });
    let item = conformance(
        "v1-prot-017-reversed-fifo",
        &fifo,
        recording_member(),
        &[("recording.json", reversed)],
    );
    let row = obligations(&item)
        .iter()
        .find(|entry| entry["obligation"]["kind"] == "channel-premise")
        .unwrap_or_else(|| panic!("FIFO Order premise is reported: {item}"));
    assert_eq!(row["obligation"]["node"], "Order", "{item}");
    assert_eq!(row["verdict"], "violated", "{item}");
    assert_eq!(row["cause"], "misordered", "{item}");
    assert_eq!(row["witness"], json!([2, 3, 0, 1]), "{item}");
}

/// QSL-2209 AC-3; FR-990-AC-2, FR-991-AC-2: the refutation without the
/// `receive` is written in the protocol-analysis record form: the closure
/// obligation violated with a witness into the counterexample, closure
/// `open`, and an item `replay` that reproduced.
#[trace("TC-2800", "TC-2802", "FR-990-AC-2", "FR-991-AC-2", "FR-896-AC-2")]
#[test]
fn conformance_writes_the_analysis_record() {
    let item = conformance("gc-record", &order_protocol(false), json!({}), &[]);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["global"]["label"], "refuted");
    assert_eq!(item["global"]["complete"], false);
    let closure = obligations(&item)
        .iter()
        .find(|entry| entry["obligation"]["kind"] == "closure")
        .expect("a closure obligation");
    assert_eq!(closure["verdict"], "violated");
    assert_eq!(closure["cause"], "counterexample");
    assert_eq!(closure["witness"], 0);
    assert_eq!(item["counterexample"]["kind"], "deadlock");
    assert_eq!(item["closure"]["state"], "open");
    assert_eq!(item["closure"]["producer"], "engine");
    assert_eq!(item["replay"]["reproduced"], true);
}

/// FR-896-AC-2: a selected lock with a request the holder cannot hear retains
/// its concrete deadlock witness when replayed from the initialized model.
#[trace("FR-896-AC-2", "FR-990-AC-2")]
#[test]
fn selected_lock_handover_unheard_replays_its_deadlock() {
    const HANDOVER: &str = r#"language "ix:native" edition "1-draft";
profile pp = "filament.protocol.finite-global/v1";
model L = "example/lock";

record Request { granted: Boolean; }
protocol Handover using pp over (lock: L::Lock) on origin {
  role Asker on L::Lock;
  role Holder on L::Lock;
  channel Ask from Asker to Holder carries Request
    ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
  run sequence Main {
    send Asked via Ask as (asked: Request) { true };
    receive Heard via Ask of Asked as (heard: Request) { false };
  }
  finish Done as (done: Boolean) { true };
}
"#;
    let ws = Workspace::new("gc-handover-unheard");
    let item = json!({
        "claim": "Handover",
        "kind": "global-conformance",
        "temporal": {
            "item_kind": "deadlock-freedom",
            "subject": {
                "protocol": {
                    "protocol": "Handover",
                    "over": {"reference": {"population": "ix://example/lock/locks", "key": "m"}},
                    "roles": {
                        "Asker": {"type": "model-binding", "selection": "example/lock"},
                        "Holder": {"type": "model-binding", "selection": "example/lock"}
                    }
                }
            }
        }
    });
    let request = request_over(
        &ws,
        HANDOVER,
        include_bytes!("../fixtures/hidden-choice-source/model/lock.semantic-ir.json"),
        &[include_bytes!("../fixtures/hidden-choice-source/data/lock-free.json").to_vec()],
        json!({"items": [item]}),
    );
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&request).expect("the request was written"))
            .expect("the native request is JSON");
    let request_body = &mut document["request"];
    request_body["invocation"] = json!({
        "authority": "example",
        "identity": "example:lock/handover-unheard-run",
        "revision_namespace": "example",
        "revision": "1"
    });
    request_body["models"][0]["source"] = json!({
        "file": "model.json",
        "authority": "example",
        "identity": "example:lock/model",
        "document": "model",
        "formal_revision": 1
    });
    request_body["program"]["source"] = json!({
        "file": "program.fsl",
        "authority": "example",
        "identity": "example:lock/handover-unheard",
        "document": "handoverunheard",
        "formal_revision": 1
    });
    ws.write("analyze.json", document.to_string().as_bytes());

    let item = analyze(&request).item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["counterexample"]["kind"], "deadlock", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");
}

/// FSpec-FR-059-AC-17 (analogous to FR-895-AC-5, which specifies a send):
/// a recorded run whose seller hears an order that was never placed keeps its
/// raw deviation, the receive's enabledness row `violated`, cause
/// `unexpected`. No native prefix covers it, so FSpec-FR-737-AC-12 declines the
/// item `incomplete-input` with its rows and recording identity kept and no
/// counterexample, global proof or instance recovery (QSL-4376).
#[trace("FSpec-FR-059-AC-17", "FSpec-FR-737-AC-12")]
#[test]
fn a_receive_with_no_send_is_declined_with_its_rows_kept() {
    let item = conformance(
        "gc-unasked-receive",
        &order_protocol(true),
        recording_member(),
        &[(
            "recording.json",
            json!({
                "format": "filament.protocol-recording/1",
                "identity": crate::recording_fixture::recording_identity(),
                "protocol": "Flow",
                "observations": [
                    {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(),
                     "keys": {"message": "m-1", "delivery": "d-1"}, "record": {"ok": true}},
                    {"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(), "keys": {}},
                    {"kind": "finish", "node": "Flow::Done", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(),
                     "keys": {}, "record": {"zz": true}}
                ],
                "local_order": {"Seller": [0, 1, 2]},
                "correlations": [],
                "closure": {"state": "closed", "premises": order_premises()}
            }),
        )],
    );
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "incomplete-input", "{item}");
    let unexpected = obligations(&item).iter().any(|row| {
        row["obligation"]["kind"] == "enabledness"
            && row["obligation"]["node"] == "Flow::Main::Got"
            && row["verdict"] == "violated"
            && row["cause"] == "unexpected"
            && row["witness"] == json!([0])
    });
    assert!(unexpected, "the unasked receive keeps its violated row: {item}");
    assert_no_authority(&item, &json!({"authority": "test", "identity": "recording"}));
}

/// A declined recording item keeps its recording identity and claims no
/// counterexample, global proof or instance recovery (FSpec-FR-737-AC-12).
fn assert_no_authority(item: &Value, identity: &Value) {
    assert_eq!(&item["recording"], identity, "{item}");
    for member in ["counterexample", "global", "instance_recovery"] {
        assert!(item.get(member).is_none(), "declined item omits {member}: {item}");
    }
}

/// FSpec-FR-059-AC-17 positive control: the same order recording with its
/// send `Placed` correlated before the receive `Got` gives `Got`'s
/// enabledness row `satisfied`, where the unasked receive gives `violated`.
/// The closed-success outcome stays with the ignored QSL-4360 fixture.
#[trace("FSpec-FR-059-AC-17")]
#[test]
fn a_receive_after_its_correlated_send_is_enabled() {
    let item = conformance(
        "gc-asked-receive",
        &order_protocol(true),
        recording_member(),
        &[(
            "recording.json",
            json!({
                "format": "filament.protocol-recording/1",
                "identity": crate::recording_fixture::recording_identity(),
                "protocol": "Flow",
                "observations": [
                    {"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer",
                     "instance": crate::recording_fixture::observation_instance(),
                     "keys": {"message": "m-1", "delivery": "d-1"}, "record": {"ok": true}},
                    {"kind": "receive", "node": "Flow::Main::Got", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(),
                     "keys": {"message": "m-1", "delivery": "d-1"}, "record": {"ok": true}},
                    {"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(), "keys": {}},
                    {"kind": "finish", "node": "Flow::Done", "role": "Seller",
                     "instance": crate::recording_fixture::observation_instance(),
                     "keys": {}, "record": {"zz": true}}
                ],
                "local_order": {"Buyer": [0], "Seller": [1, 2, 3]},
                "correlations": [{"send": 0, "receive": 1}],
                "closure": {"state": "closed", "premises": order_premises()}
            }),
        )],
    );
    let got = obligations(&item).iter().find(|row| {
        row["obligation"]["kind"] == "enabledness" && row["obligation"]["node"] == "Flow::Main::Got"
    });
    assert_eq!(got.map(|row| &row["verdict"]), Some(&json!("satisfied")), "{item}");
}

/// FSpec-FR-059-AC-17 (analogous to FR-895-AC-5): the lock
/// `protocol-recording-unasked` example, whose holder hears a request that was
/// never sent, settles declined `incomplete-input` with its violated row and
/// no proof or counterexample, never an internal failure (QSL-4376).
#[trace("FSpec-FR-059-AC-17", "FSpec-FR-737-AC-12")]
#[test]
fn the_lock_unasked_recording_settles_with_a_typed_outcome() {
    const HANDOVER: &str = r#"language "ix:native" edition "1-draft";
profile pp = "filament.protocol.finite-global/v1";
model L = "example/lock";

record Request { granted: Boolean; }

protocol Handover using pp over (lock: L::Lock) on origin {
  role Asker on L::Lock;
  role Holder on L::Lock;
  channel Ask from Asker to Holder carries Request
    ordering unordered delivery exactly-once-premise capacity 4 overflow reject;
  run sequence Main {
    send Asked via Ask as (asked: Request) { true };
    receive Heard via Ask of Asked as (heard: Request) { true };
  }
  finish Done as (done: Boolean) { true };
}
"#;
    let ws = Workspace::new("gc-lock-unasked");
    let instance = crate::recording_fixture::observation_instance();
    let recording = json!({
        "format": "filament.protocol-recording/1",
        "identity": {"authority": "example", "identity": "example:lock/handover-unasked"},
        "protocol": "Handover",
        "execution_instance": instance,
        "observations": [
            {"kind": "receive", "node": "Handover::Main::Heard", "role": "Holder",
             "instance": instance, "keys": {"message": "m-1", "delivery": "d-1"},
             "record": {"granted": true}},
            {"kind": "finish", "node": "Handover::Done", "role": "Holder",
             "instance": instance, "keys": {}, "record": {"done": true}}
        ],
        "local_order": {"Holder": [0, 1]},
        "correlations": [],
        "closure": {"state": "closed",
                    "premises": [{"kind": "execution", "node": "Handover::Done"}]}
    });
    let request = request_over(
        &ws,
        HANDOVER,
        include_bytes!("../fixtures/hidden-choice-source/model/lock.semantic-ir.json"),
        &[
            include_bytes!("../fixtures/hidden-choice-source/data/lock-free.json").to_vec(),
            recording.to_string().into_bytes(),
        ],
        json!({"items": [{
            "claim": "Handover",
            "kind": "global-conformance",
            "execution_instance": instance,
            "recording": {"authority": "example", "identity": "example:lock/handover-unasked"},
            "assessed_root": {
                "observation": {"authority": "test", "identity": "selected-origin-claim"},
                "subject": {
                    "object_identity": "m",
                    "tag": "object",
                    "type": "[{\"node\":\"ix://example/lock/Lock\",\"package\":\"example/lock\"}]",
                    "universe": "{\"ordinal\":0,\"package\":\"example/lock\",\"path\":[\"model\",\"object_type\",\"ix://example/lock/Lock\"]}"
                }
            },
            "temporal": {"subject": {
                "initial_states": [{"authority": "example", "identity": "example:lock/lock-free"}],
                "proof_bounds": [],
                "protocol": {
                    "protocol": "Handover",
                    "over": {"reference": {"population": "ix://example/lock/locks", "key": "m"}},
                    "roles": {
                        "Asker": {"type": "model-binding", "selection": "example/lock"},
                        "Holder": {"type": "model-binding", "selection": "example/lock"}
                    }
                },
                "universes": [{"authority": "example", "identity": "example:lock/lock-free"}]
            }}
        }]}),
    );
    let run = analyze(&request);
    let item = run.item(0);
    assert_eq!(run.exit, 20, "declined, never an internal failure: {item}");
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "incomplete-input", "{item}");
    let unexpected = obligations(&item).iter().any(|row| {
        row["obligation"]["kind"] == "enabledness"
            && row["obligation"]["node"] == "Handover::Main::Heard"
            && row["verdict"] == "violated"
            && row["cause"] == "unexpected"
            && row["witness"] == json!([0])
    });
    assert!(unexpected, "the unasked receive keeps its violated row: {item}");
    assert_no_authority(
        &item,
        &json!({"authority": "example", "identity": "example:lock/handover-unasked"}),
    );
}

/// FR-990-AC-5: a run stopped by `max_states` leaves its undecided
/// obligations `pending` and the closure `incomplete`, never `proved`.
#[trace("TC-2800", "FR-990-AC-5", "FSpec-FR-059-AC-3")]
#[test]
fn a_limited_run_leaves_obligations_pending_and_closure_incomplete() {
    let item = conformance(
        "gc-limit",
        &order_protocol(true),
        json!({"temporal": {"limits": {"max_states": 1}}}),
        &[],
    );
    let global = &item["global"];
    assert_eq!(global["label"], "incomplete", "{item}");
    assert_eq!(global["cause"], "limit-reached");
    assert_eq!(global["basis"], "unavailable");
    assert!(
        item.to_string().contains("max_states"),
        "names the limit: {item}"
    );
    assert!(obligations(&item)
        .iter()
        .any(|entry| entry["verdict"] == "pending"));
    assert_eq!(item["closure"]["state"], "incomplete");
    assert_eq!(item["global"]["complete"], false);
}

/// FR-896-AC-15: a state that several initial snapshots reach is searched
/// once, so `max_states` 4, which covers the protocol system, still finds the
/// pending delivery over four snapshots of equal content.
#[trace("TC-2532", "FR-896-AC-15")]
#[test]
fn equal_initial_states_are_searched_once_for_a_pending_delivery() {
    let base = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .next()
        .expect("the litmus snapshot");
    let snapshots: Vec<Vec<u8>> = (0..4)
        .map(|copy| {
            let mut snapshot: Value = serde_json::from_slice(&base).expect("a JSON snapshot");
            snapshot["identity"]["identity"] = json!(format!("copy-{copy}"));
            snapshot.to_string().into_bytes()
        })
        .collect();
    let item = |name: &str, temporal: Value| {
        let mut item = json!({"claim": "Flow", "kind": "global-conformance"});
        if !temporal.is_null() {
            item["temporal"] = temporal;
        }
        analyze(&request_over(
            &Workspace::new(name),
            &crate::litmus::unit_text(&order_protocol(false)),
            &crate::litmus::resulting_document(),
            &snapshots,
            json!({"items": [item]}),
        ))
        .item(0)
    };
    let unbounded = item("gc-pending-all", Value::Null);
    assert_eq!(label(&unbounded), "refuted", "{unbounded}");
    assert!(unbounded["counterexample"].is_object(), "{unbounded}");
    let bounded = item("gc-pending-four", json!({"limits": {"max_states": 4}}));
    assert_eq!(label(&bounded), "refuted", "{bounded}");
    assert_eq!(
        bounded["counterexample"], unbounded["counterexample"],
        "{bounded}"
    );
}

/// The AC-4 request: `Courier` is implemented on `N::Core`, a model no
/// population of the subject covers, and `subject` is the request's subject.
fn missing_role_run(name: &str, protocol: &str, subject: Option<Value>) -> Run {
    let protocol = protocol.replace(
        "role Seller on M::Cell;",
        "role Seller on M::Cell;\nrole Courier on N::Core;",
    );
    two_model_run(name, &protocol, subject)
}

/// `protocol` over a request that selects two models, `M` and a second `N`.
fn two_model_run(name: &str, protocol: &str, subject: Option<Value>) -> Run {
    let ws = Workspace::new(name);
    let extra = match subject {
        Some(subject) => json!({"items": [
            {"claim": "Flow", "kind": "global-conformance"}
        ], "subject": subject}),
        None => json!({"items": [
            {"claim": "Flow", "kind": "global-conformance"}
        ]}),
    };
    let request_path = litmus_request(&ws, protocol, extra);
    let source = crate::litmus::unit_text(protocol).replace(
        "model M = \"test/litmus\";",
        "model M = \"test/litmus\";\nmodel N = \"test/second\";",
    );
    ws.write("program.fsl", source.as_bytes());
    let second_model = String::from_utf8(crate::litmus::document())
        .expect("litmus model is UTF-8")
        .replace("test/litmus", "test/second");
    ws.write("second-model.json", second_model.as_bytes());

    let request_bytes = std::fs::read(&request_path).expect("analyze request is readable");
    let mut request: Value = serde_json::from_slice(&request_bytes).expect("request is JSON");
    request["request"]["models"]
        .as_array_mut()
        .expect("model selections")
        .push(json!({
            "format": "semantic-ir/2.0.0",
            "source": {"file": "second-model.json", "authority": "test",
                "identity": "second-model", "document": "Second", "formal_revision": 1}
        }));
    ws.write("analyze.json", request.to_string().as_bytes());
    analyze(&request_path)
}

/// FR-882-AC-3: a scalar `over` is observed through one model selection, so a
/// request selecting two models is refused `unsupported` (exit 21), not
/// failed with an internal fault.
#[trace("TC-2532", "FR-882-AC-3")]
#[test]
fn a_scalar_over_with_two_model_selections_is_unsupported() {
    let protocol = order_protocol(true).replace("over (k: M::Core)", "over (n: Boolean)");
    let run = two_model_run("gc-scalar-two-models", &protocol, None);
    let item = run.item(0);
    assert_eq!(item["record"]["result"], "unsupported", "{item}");
    assert_eq!(run.exit, 21, "{}", run.document());
}

fn assert_role_declined(run: &Run, role: &str) {
    let item = run.item(0);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(
        diagnostic["code"],
        "missing_declaration",
        "item={item}; document={}",
        run.document()
    );
    assert_eq!(diagnostic["cause"], "missing-name");
    assert!(diagnostic.to_string().contains(role), "{item}");
    assert_eq!(item["record"]["result"], "declined", "{item}");
    assert!(item["obligations"].is_null(), "{item}");
    assert!(item["closure"].is_null(), "{item}");
    assert!(item["global"].is_null(), "{item}");
}

/// QSL-2209 AC-4; FR-896-AC-4: a role whose model the package does not
/// select is refused naming the role, and nothing is settled.
#[trace("TC-2532", "FR-896-AC-4")]
#[test]
fn a_missing_role_implementation_refuses() {
    assert_role_declined(
        &missing_role_run("gc-missing", &order_protocol(true), None),
        "Courier",
    );
}

/// FR-896-AC-4: with an explicit empty `universes` list no role has a model
/// the subject reads, so the first role (`Buyer`) is declined `missing-name`
/// instead of the run settling a verdict.
#[trace("TC-2532", "FR-896-AC-4")]
#[test]
fn a_missing_role_is_declined_with_empty_universes() {
    assert_role_declined(
        &missing_role_run(
            "gc-missing-empty-universes",
            &order_protocol(true),
            Some(json!({
                "initial_states": [{"authority": "test", "identity": "s0"}],
                "universes": []
            })),
        ),
        "Buyer",
    );
}

/// FR-990-AC-3: over a recording the closure record is the recording's, and
/// only `closed` gives complete global success; `open` and `contradicted`
/// withhold it without changing a decided verdict.
#[trace("TC-2801", "FR-990-AC-3", "FSpec-FR-059-AC-5", "FSpec-FR-247-AC-5")]
#[test]
#[ignore = "QSL-4360: rebuild closure recording fixture with qualified native lifecycle"]
fn only_a_closed_recording_closure_gives_complete_success() {
    let run = |state: &str| {
        conformance(
            &format!("gc-closure-{state}"),
            &order_protocol(true),
            recording_member(),
            &[(
                "recording.json",
                order_recording(json!({"state": state, "premises": order_premises()})),
            )],
        )
    };
    let closed = run("closed");
    assert_eq!(closed["closure"]["state"], "closed", "{closed}");
    assert_eq!(closed["closure"]["producer"], "recording");
    assert_eq!(closed["global"]["complete"], true);
    let open = run("open");
    assert_eq!(label(&open), "inconclusive");
    assert_eq!(open["global"]["cause"], "open-history");
    assert_eq!(open["global"]["complete"], false);
    let decided = |item: &Value| -> Vec<Value> {
        obligations(item)
            .iter()
            .filter(|entry| entry["verdict"] != "pending")
            .filter(|entry| entry["obligation"]["kind"] != "closure")
            .filter(|entry| entry["obligation"]["kind"] != "channel-premise")
            .cloned()
            .collect()
    };
    assert_eq!(decided(&open), decided(&closed));
    // A channel premise is never satisfied by the absence of a violation: it
    // is `pending` while the closure is open and `satisfied` once closed.
    let premise = |item: &Value| {
        obligations(item)
            .iter()
            .find(|entry| entry["obligation"]["kind"] == "channel-premise")
            .map(|entry| entry["verdict"].clone())
    };
    assert_eq!(premise(&open), Some(json!("pending")));
    assert_eq!(premise(&closed), Some(json!("satisfied")));
    let contradicted = run("contradicted");
    assert_eq!(label(&contradicted), "inconclusive");
    assert_eq!(contradicted["global"]["cause"], "open-history");
    assert_eq!(contradicted["closure"]["state"], "contradicted");
    assert_eq!(contradicted["global"]["complete"], false);
}

/// FR-990-AC-4: an omitted, duplicated or cross-wired premise refuses the
/// recording naming it, and an observed `finish` never upgrades `open`.
#[trace("TC-2801", "FR-990-AC-4", "FSpec-FR-059-AC-5", "FSpec-FR-247-AC-3")]
#[test]
#[ignore = "QSL-4360: rebuild malformed recording fixtures with qualified native lifecycle"]
fn a_malformed_closure_premise_set_refuses_the_recording() {
    let premises = order_premises();
    let all = premises.as_array().expect("premises").clone();
    let omitted: Vec<Value> = all
        .iter()
        .filter(|p| p["node"] != "Flow::Main::Decide::yes")
        .cloned()
        .collect();
    let mut duplicated = all.clone();
    duplicated.push(all[0].clone());
    let mut crossed = all.clone();
    crossed[0] = json!({"kind": "execution", "node": "Flow::Main::Decide::yes"});
    for (name, set) in [
        ("omitted", omitted),
        ("duplicated", duplicated),
        ("crossed", crossed),
    ] {
        let item = conformance(
            &format!("gc-premise-{name}"),
            &order_protocol(true),
            recording_member(),
            &[(
                "recording.json",
                order_recording(json!({"state": "closed", "premises": set})),
            )],
        );
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{name}: {item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "invalid-value",
            "{name}: {item}"
        );
        assert!(item["obligations"].is_null(), "{name}: {item}");
    }
    let open = conformance(
        "gc-premise-open",
        &order_protocol(true),
        recording_member(),
        &[(
            "recording.json",
            order_recording(json!({"state": "open", "premises": premises})),
        )],
    );
    assert_eq!(open["closure"]["state"], "open", "{open}");
}

/// The text of a sibling crate's source file.
fn crate_source(path: &str) -> String {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    std::fs::read_to_string(root.join(path)).unwrap_or_default()
}

/// FR-991-AC-1, AC-3: the in-process replay is published with its coded
/// refusal. The coder replaces this surface check with a direct call that
/// replays the FR-896-AC-2 counterexample, a tampered step (refused
/// `invalid_runtime_input`/`invalid-value` at its index) and an appended
/// enabled step (`ReplayParity`).
#[trace("TC-2802", "FR-991-AC-1", "FR-991-AC-3")]
#[test]
fn conformance_replay_is_published_with_coded_refusals() {
    let module = crate_source("fsl-analyze/src/protocol_analysis/mod.rs");
    assert!(module.contains("pub mod conformance"), "module not public");
    let source = crate_source("fsl-analyze/src/protocol_analysis/conformance.rs");
    for item in [
        "pub fn replay_counterexample(",
        "pub enum ConformanceCounterexample",
        "pub enum ConformanceReplay",
        "pub struct ConformanceReplayRefusal",
        "pub fn code(&self)",
        "pub fn cause(&self)",
        "pub fn position(&self)",
    ] {
        assert!(source.contains(item), "missing `{item}`");
    }
}

fn keyed_core_snapshots(q_r1: &str) -> Vec<Vec<u8>> {
    crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .map(|bytes| {
            let mut snapshot: Value = serde_json::from_slice(&bytes).expect("snapshot JSON");
            for population in snapshot["populations"]
                .as_array_mut()
                .expect("snapshot populations")
            {
                if population["population"].to_string().contains("cores") {
                    let core = |key: &str, r1: &str| {
                        json!({"key": key, "type": "ix://test/litmus/Core", "fields": {
                            "r1": {"integer": r1}, "r2": {"integer": "0"},
                            "r3": {"integer": "0"}, "r4": {"integer": "0"}}})
                    };
                    population["objects"] = json!([core("p", "0"), core("q", q_r1)]);
                }
            }
            serde_json::to_vec(&snapshot).expect("snapshot JSON")
        })
        .collect()
}

fn bound_protocol_subject(key: &str) -> Value {
    let model = json!({"type": "model-binding", "selection": "test/litmus"});
    json!({"protocol": {"protocol": "Flow",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": key}},
        "roles": {"Buyer": model, "Seller": model}}})
}

/// FR-896-AC-7/8: no binding checks every admitted key; a subject binding
/// checks exactly its selected object, with the expected result computed
/// from p.r1 = 0 and q.r1 = 1 in the supplied initial state.
#[trace("TC-2800", "FR-896-AC-7", "FR-896-AC-8")]
#[test]
fn global_conformance_checks_every_key_and_honors_bound_over() {
    // FR-896-AC-7: the constraint of `send Placed`, the first control of `Main`,
    // is `{ k.r1 = 0 }`.
    let protocol = order_protocol(true).replace(
        "send Placed via Order as (placed: Ack) { true }",
        "send Placed via Order as (placed: Ack) { k.r1 = 0 }",
    );
    let snapshots = keyed_core_snapshots("1");
    let items = json!([{"claim": "Flow", "kind": "global-conformance"}]);
    let ws = Workspace::new("gc-every-key-ac8");
    let request = request_over(
        &ws,
        &crate::litmus::unit_text(&protocol),
        &crate::litmus::resulting_document(),
        &snapshots,
        json!({"items": items.clone()}),
    );
    let every_key = analyze(&request).item(0);
    assert_eq!(
        label(&every_key),
        "refuted",
        "q does not satisfy Ready: {every_key}"
    );
    assert_eq!(every_key["counterexample"]["kind"], "deadlock");
    // FR-896-AC-7: the counterexample's subject names q (hex `71`), it replays, the
    // closure stays open and the `send Placed` constraint blocks the wait.
    assert_eq!(
        every_key["counterexample"]["subject"]["over"]["identity"], "71",
        "{every_key}"
    );
    assert_eq!(every_key["replay"]["reproduced"], true, "{every_key}");
    assert_eq!(every_key["closure"]["state"], "open", "{every_key}");
    let blocked = &every_key["counterexample"]["blocked"][0];
    assert_eq!(blocked["cause"]["type"], "constraint", "{every_key}");
    assert_eq!(blocked["rest"]["node"], "Main/Placed", "{every_key}");

    // FR-896-AC-7: with q.r1 = 0 every key satisfies the constraint, so the
    // item settles proved with the closure closed.
    let ws = Workspace::new("gc-every-key-proved");
    let request = request_over(
        &ws,
        &crate::litmus::unit_text(&protocol),
        &crate::litmus::resulting_document(),
        &keyed_core_snapshots("0"),
        json!({"items": items.clone()}),
    );
    let proved = analyze(&request).item(0);
    assert_eq!(label(&proved), "proved", "{proved}");
    assert_eq!(proved["closure"]["state"], "closed", "{proved}");

    for (key, expected) in [("p", "proved"), ("q", "refuted")] {
        let ws = Workspace::new(&format!("gc-bound-{key}"));
        let request = request_over(
            &ws,
            &crate::litmus::unit_text(&protocol),
            &crate::litmus::resulting_document(),
            &snapshots,
            json!({"subject": bound_protocol_subject(key), "items": items.clone()}),
        );
        let item = analyze(&request).item(0);
        assert_eq!(label(&item), expected, "subject binds {key}: {item}");
    }
}

/// FR-896-AC-9: over AC-7's fixture with a second protocol `Other`, a request
/// whose `subject.protocol` binds `Other` holds two `global-conformance` items
/// claiming `Flow`: the first inherits that subject and settles declined
/// `invalid_runtime_input`/`invalid-value` naming `temporal.subject.protocol`
/// with no analysis members; the second, whose `temporal.subject` binds `Flow`
/// to `p`, settles proved.
#[trace("TC-2532", "FR-896-AC-9")]
#[test]
fn global_conformance_declines_a_binding_to_another_protocol() {
    let flow = order_protocol(true).replace(
        "send Placed via Order as (placed: Ack) { true }",
        "send Placed via Order as (placed: Ack) { k.r1 = 0 }",
    );
    let (_, other) = flow.split_once("protocol Flow").expect("Flow declaration");
    let unit = format!("{flow}\nprotocol Other{other}");
    let mut subject = bound_protocol_subject("p");
    subject["protocol"]["protocol"] = json!("Other");
    let ws = Workspace::new("gc-other-protocol");
    let request = request_over(
        &ws,
        &crate::litmus::unit_text(&unit),
        &crate::litmus::resulting_document(),
        &keyed_core_snapshots("1"),
        json!({"subject": subject, "items": [
            {"claim": "Flow", "kind": "global-conformance"},
            {"claim": "Flow", "kind": "global-conformance",
                "temporal": {"subject": bound_protocol_subject("p")}}
        ]}),
    );
    let run = analyze(&request);
    assert_other_protocol_declined(&run.item(0));
    assert_eq!(label(&run.item(1)), "proved", "{}", run.document());
}

/// The AC-9 decline: `invalid-value` naming `temporal.subject.protocol`.
pub(crate) fn assert_other_protocol_declined(item: &Value) {
    assert_eq!(item["record"]["result"], "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["member"], "temporal.subject.protocol",
        "{item}"
    );
    for member in [
        "obligations",
        "closure",
        "global",
        "projections",
        "counterexample",
    ] {
        assert!(
            item[member].is_null(),
            "declined item omits {member}: {item}"
        );
    }
}

/// FR-896-AC-10: protocol deadlock analysis requires an explicit protocol
/// subject, both as the plain deadlock-freedom item and as the
/// `global-conformance` kind carrying that item kind.
#[trace("TC-2532", "FR-896-AC-10")]
#[test]
fn protocol_deadlock_item_declines_without_subject_protocol() {
    for (name, item) in deadlock_items() {
        let ws = Workspace::new(name);
        let request = request_over(
            &ws,
            &crate::litmus::unit_text(&order_protocol(true)),
            &crate::litmus::resulting_document(),
            &[],
            json!({"items": [item]}),
        );
        assert_deadlock_declined(name, &analyze(&request).item(0));
    }
}

/// The two request forms of FR-896-AC-10's protocol deadlock item.
pub(crate) fn deadlock_items() -> [(&'static str, Value); 2] {
    [
        (
            "plain",
            json!({"claim": "Flow", "kind": "temporal-satisfaction",
                "temporal": {"item_kind": "deadlock-freedom"}}),
        ),
        (
            "global",
            json!({"claim": "Flow", "kind": "global-conformance",
                "temporal": {"item_kind": "deadlock-freedom"}}),
        ),
    ]
}

/// FR-896-AC-10: declined `invalid-value` naming `temporal.subject.protocol`.
pub(crate) fn assert_deadlock_declined(name: &str, item: &Value) {
    assert_eq!(item["record"]["result"], "declined", "{name}: {item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{name}: {item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{name}: {item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["member"], "temporal.subject.protocol",
        "{name}: {item}"
    );
    for member in [
        "obligations",
        "closure",
        "global",
        "projections",
        "counterexample",
    ] {
        assert!(
            item[member].is_null(),
            "{name}: declined item omits {member}: {item}"
        );
    }
}

/// FR-992-AC-1 to AC-3: a compiled handoff publishes source bytes by label,
/// and analyze admits that provision but refuses one without its unit.
#[trace("TC-2804", "FR-992-AC-1", "FR-992-AC-2", "FR-992-AC-3")]
#[test]
fn a_compiled_handoff_publishes_its_source_provision() {
    use fsl_analyze::analyze::document::SubjectSelection;
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::{
        analyze, AnalyzeLimits, AnalyzeRefusal, AnalyzeRequest, Engines, SourceProvision,
    };
    use fsl_command::checked_handoff::{compile, write, CheckedHandoffRequest, Corpus};
    use fsl_command::package_inputs::Request;
    use fsl_foundation::source::provenance::RawSourceRef;

    let workspace = Workspace::new("gc-source-provision");
    let library_bytes = b"language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function helper using v(): Boolean pure { true }\n";
    let source = crate::litmus::unit_text(&order_protocol(true)).replace(
        "model M = \"test/litmus\";",
        "import \"test/protocol-helper\" as g;\nmodel M = \"test/litmus\";",
    );
    let source_path = workspace.write("program.fsl", source.as_bytes());
    let model_path = workspace.write("model.json", &crate::litmus::document());
    let library_path = workspace.write("library.fsl", library_bytes);
    let handoff_path = source_path
        .parent()
        .expect("workspace source has a parent")
        .join("compiled-handoff");
    let request = CheckedHandoffRequest {
        emit: Request {
            source: source_path.clone(),
            package_name: "qsl-2209-source-provision".to_owned(),
            models: vec![model_path],
            libraries: vec![("test/protocol-helper".to_owned(), library_path.clone())],
            execution_points: None,
            temporal_selections: Vec::new(),
            out: None,
        },
        corpus: Corpus::None,
        native_join: fsl_package::NativeJoinLimits::new(1_000_000, 1_000_000),
    };
    write(&request, &handoff_path).expect("the checked handoff is written");
    let handoff = compile(&handoff_path).expect("the handoff compiles in process");

    let unit_source = handoff.checked().checker_record().source();
    let library_source = RawSourceRef::new("local", format!("library:{}", library_path.display()))
        .expect("the library source label is valid");
    assert_eq!(handoff.sources().get(unit_source), Some(source.as_bytes()));
    assert_eq!(
        handoff.sources().get(&library_source),
        Some(library_bytes.as_slice())
    );
    let entries: Vec<_> = handoff.sources().entries().collect();
    assert_eq!(entries.len(), 2, "both unit and library bytes are present");
    assert!(entries.iter().any(|(authority, identity, bytes)| {
        *authority == unit_source.authority()
            && *identity == unit_source.identity()
            && *bytes == source.as_bytes()
    }));
    assert!(entries.iter().any(|(authority, identity, bytes)| {
        *authority == library_source.authority()
            && *identity == library_source.identity()
            && *bytes == library_bytes.as_slice()
    }));

    let world = crate::litmus::Documents::new();
    let selection = SubjectSelection::default_over(&world.snapshots);
    let binding = selection.binding(handoff.packages(), &world.snapshots);
    let limits = AnalyzeLimits::published(DeadlineSupply::Unbounded);
    let engines = Engines::fsl().expect("FSL engines are registered");
    let cancel = filament_exact::Cancel::new();
    let complete = AnalyzeRequest {
        binding: binding.clone(),
        items: Vec::new(),
        provision: handoff.sources().clone(),
        certification: Default::default(),
        invocation: None,
    };
    assert!(
        analyze(handoff.checked(), &complete, &engines, &limits, &cancel).is_ok(),
        "the complete handoff provision admits"
    );

    let mut without_unit = SourceProvision::default();
    for (authority, identity, bytes) in handoff.sources().entries() {
        if (authority, identity) != (unit_source.authority(), unit_source.identity()) {
            let source = RawSourceRef::new(authority, identity).expect("valid source label");
            without_unit.insert(&source, bytes.to_vec());
        }
    }
    let incomplete = AnalyzeRequest {
        binding,
        items: Vec::new(),
        provision: without_unit,
        certification: Default::default(),
        invocation: None,
    };
    let refusal = analyze(handoff.checked(), &incomplete, &engines, &limits, &cancel)
        .expect_err("analyze refuses a provision without the unit source")
        .into_refused()
        .expect("missing source is a refusal");
    let AnalyzeRefusal::Provision(refusal) = refusal else {
        panic!("expected a missing source refusal, got {refusal:?}");
    };
    assert_eq!(refusal.authority, unit_source.authority());
    assert_eq!(refusal.identity, unit_source.identity());
}

/// FR-990-AC-6 (TC-2831): each closure premise is `{kind, instance, node}`
/// read from the checked protocol, and a recording premise differing in any
/// one component is refused before any verdict.
#[trace("TC-2831", "FR-990-AC-6", "FSpec-FR-247-AC-3")]
#[test]
fn closure_premises_carry_their_componentwise_identity() {
    let engine = conformance("gc-premise-identity", &order_protocol(true), json!({}), &[]);
    assert_eq!(engine["closure"]["premises"], order_premises(), "{engine}");
    let admitted = conformance(
        "gc-premise-identity-recorded",
        &order_protocol(true),
        recording_member(),
        &[(
            "recording.json",
            order_recording(json!({"state": "closed", "premises": order_premises()})),
        )],
    );
    assert_eq!(admitted["closure"]["state"], "closed", "{admitted}");
    let all = order_premises().as_array().expect("premises").clone();
    let mut instanced = all.clone();
    instanced[0]["instance"] = json!("w-1");
    let mut wrong_node = all.clone();
    wrong_node[0]["node"] = json!("Flow::Main::Decide::yes");
    let mut wrong_kind = all.clone();
    wrong_kind[1]["kind"] = json!("workflow");
    wrong_kind[2]["kind"] = json!("workflow");
    for (name, set) in [
        ("instanced", instanced),
        ("wrong-node", wrong_node),
        ("wrong-kind", wrong_kind),
    ] {
        let item = conformance(
            &format!("gc-premise-identity-{name}"),
            &order_protocol(true),
            recording_member(),
            &[(
                "recording.json",
                order_recording(json!({"state": "closed", "premises": set})),
            )],
        );
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{name}: {item}"
        );
        assert!(item["obligations"].is_null(), "{name}: {item}");
    }
}

/// FR-896-AC-11: the behaviour route runs the closure check alone, so a
/// requirement it never evaluates stays `pending`, not `satisfied`. The
/// order fixture's `Order` channel is `exactly-once-premise`, so under the
/// default policy the protocol, which closes, settles `proved`,
/// `uncertified`; the requirement is not a reason to refuse the proof.
#[trace("TC-2532", "FR-896-AC-11")]
#[test]
fn a_requirement_no_check_evaluates_stays_pending_beside_an_uncertified_proof() {
    let unit = format!(
        "temporal Never using t0 over (k: M::Core) clock \"model-steps\" on origin \
         {{ always holds(false) }}\n{}",
        order_protocol(true).replacen(
            "run sequence Main {",
            "requires temporal Never;\nrun sequence Main {",
            1,
        )
    );
    let ws = Workspace::new("gc-requirement");
    let item = analyze(&litmus_request(
        &ws,
        &unit,
        json!({"items": [{"claim": "Flow", "kind": "global-conformance"}]}),
    ))
    .item(0);
    let requirement = obligations(&item)
        .iter()
        .find(|entry| entry["obligation"]["kind"] == "requirement")
        .unwrap_or_else(|| panic!("a requirement obligation: {item}"));
    assert_eq!(requirement["verdict"], "pending", "{item}");
    assert_eq!(item["record"]["certification"], "uncertified", "{item}");
    assert_eq!(item["global"]["label"], "proved", "{item}");
    assert_eq!(label(&item), "proved", "{item}");
}
