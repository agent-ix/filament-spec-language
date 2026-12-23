// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::Cancel;
use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

#[path = "../support/related_fixture.rs"]
mod fixture;

fn compare_package(dir: &Path, expected: &Value, exit: u8) {
    let (_handoff, path) = fixture::compile(dir);
    let replay = command::analyze(&path, &mut crate::negotiation::Fr290, &Cancel::new())
        .expect("package replay");
    assert_eq!(replay.exit_code, exit, "{}", replay.value.as_value());
    assert_eq!(&replay.value.as_value()["items"][0]["record"], expected);
    let bytes = replay.value.to_bytes().unwrap();
    let decoded = fsl_replay::read_outcome_document(&bytes).expect("read replay diagnostic");
    assert_eq!(decoded.to_bytes().unwrap(), bytes);
}

/// Each extent has its own post-state key. For the empty extent use the
/// unguarded run's actual send witness in both replays, changing only the
/// annotation. That excludes a stale key as an explanation of the refusal.
#[test]
#[trace("FSpec-FR-051-AC-9")]
fn prot_007_observed_send_requires_the_declared_relationship() {
    for related in [true, false] {
        let (dir, plain, guarded) = fixture::prepare(related, &mut crate::negotiation::Fr290);
        for program in if related {
            vec![&guarded]
        } else {
            vec![&plain, &guarded]
        } {
            let admitted = related || program == &plain;
            std::fs::write(dir.path().join("order.native"), program).unwrap();
            let result = command::analyze(
                &dir.path().join("positive.json"),
                &mut crate::negotiation::Fr290,
                &Cancel::new(),
            )
            .expect("the supplied trace reaches replay");
            let item = &result.value.as_value()["items"][0];
            let record = &item["record"];
            if admitted {
                assert_eq!(result.exit_code, 0, "related={related} {item}");
                assert_eq!(record["result"], "proved", "{item}");
                assert_eq!(record["steps"], 1, "{item}");
            } else {
                assert_eq!(result.exit_code, 20, "{item}");
                assert_eq!(record["result"], "declined", "{item}");
                assert_eq!(record["cause"]["kind"], "invalid-input", "{item}");
                let diagnostic = &record["diagnostic"];
                assert_eq!(diagnostic["code"], "invalid_runtime_input", "{item}");
                assert_eq!(diagnostic["cause"], "invalid-value", "{item}");
                assert_eq!(
                    diagnostic["detail"],
                    json!({"position":0,"node":"Main/Placed","relationship":"Owns"}),
                    "{item}"
                );
            }
            compare_package(dir.path(), record, result.exit_code);
        }
        if !related {
            stale_and_order_controls(dir.path(), &guarded);
        }
    }
}

fn stale_and_order_controls(dir: &Path, guarded: &str) {
    let path = dir.join("trace.json");
    let trace: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let check = |source: &str, input: &Value, detail: Value| {
        std::fs::write(dir.join("order.native"), source).unwrap();
        std::fs::write(&path, serde_json::to_vec(input).unwrap()).unwrap();
        let result = command::analyze(
            &dir.join("positive.json"),
            &mut crate::negotiation::Fr290,
            &Cancel::new(),
        )
        .expect("negative control");
        let record = &result.value.as_value()["items"][0]["record"];
        assert_eq!(result.exit_code, 20, "{record}");
        assert_eq!(
            record["diagnostic"],
            json!({"code":"invalid_runtime_input","cause":"invalid-value","detail":detail}),
            "{record}"
        );
        compare_package(dir, record, 20);
    };
    let mut stale = trace.clone();
    stale["prefix"][0]["post_state"]["key"] = json!("AA");
    check(guarded, &stale, json!({"position":0}));
    let mut wrong = trace.clone();
    wrong["prefix"][0]["transition"]["node"] = json!("Main/Got");
    check(guarded, &wrong, json!({"position":0}));
    check(
        &guarded.replace("{ placed.ok }", "{ false }"),
        &trace,
        json!({"position":0}),
    );
    let aliases = guarded.replace(
        "relationship Owns = M::owns;",
        "relationship Owns = M::owns; relationship Also = M::owns;",
    );
    for (first, second) in [("Owns", "Also"), ("Also", "Owns")] {
        let source = aliases.replace(
            "related by Owns (k, k)",
            &format!("related by {first} (k, k) related by {second} (k, k)"),
        );
        check(
            &source,
            &trace,
            json!({"position":0,"node":"Main/Placed","relationship":first}),
        );
    }
}

#[test]
#[trace("FSpec-FR-051-AC-9")]
fn awaited_receive_uses_the_matched_node_and_excludes_timeout() {
    let (dir, plain, _) = fixture::prepare(false, &mut crate::negotiation::Fr290);
    let dir = dir.path();
    let prefix = plain.split_once("  receive Got").unwrap().0.replace(
        "model M =",
        "profile t1 = \"filament.temporal.event-position.false-extension/v1\";\nmodel M =",
    );
    for name in ["search.json", "positive.json"] {
        let path = dir.join(name);
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        request["request"]["clocks"] =
            json!({"line-clock":{"kind":"event_position","sequence_authority":"caller-events"}});
        std::fs::write(path, serde_json::to_vec(&request).unwrap()).unwrap();
    }
    let source = format!(
        r#"{prefix}  await Wait after Placed using t1 clock "line-clock" within [0,1]
       match receive Got via Order of Placed as (got: Ack) {{ true }};
       then sequence Accepted {{ event Block by Seller as (stuck: Boolean) {{ false }}; }}
       timeout sequence Late {{ }}
 }}
 finish Done as (zz: Boolean) {{ true }};
}}
"#
    );
    let guarded = source.replace("as (got: Ack)", "as (got: Ack) related by Owns (k, k)");
    let witness = |program: &str, step: &str| {
        std::fs::write(dir.join("order.native"), program).unwrap();
        let run = command::analyze(
            &dir.join("search.json"),
            &mut crate::negotiation::Fr290,
            &Cancel::new(),
        )
        .expect("await witness");
        let item = &run.value.as_value()["items"][0];
        assert_eq!(run.exit_code, 10, "{item}");
        let prefix = &item["counterexample"]["prefix"];
        assert_eq!(prefix[1]["transition"]["step"], step, "{item}");
        let mut trace: Value =
            serde_json::from_slice(&std::fs::read(dir.join("trace.json")).unwrap()).unwrap();
        trace["prefix"] = json!([prefix[0], prefix[1]]);
        trace
    };
    let replay = |program: &str, trace: &Value, refusal: Option<Value>| {
        std::fs::write(dir.join("order.native"), program).unwrap();
        std::fs::write(dir.join("trace.json"), serde_json::to_vec(trace).unwrap()).unwrap();
        let run = command::analyze(
            &dir.join("positive.json"),
            &mut crate::negotiation::Fr290,
            &Cancel::new(),
        )
        .expect("await replay");
        let record = &run.value.as_value()["items"][0]["record"];
        if let Some(detail) = refusal {
            assert_eq!(run.exit_code, 20, "{record}");
            assert_eq!(
                record["diagnostic"],
                json!({"code":"invalid_runtime_input","cause":"invalid-value","detail":detail}),
                "{record}"
            );
        } else {
            assert_eq!(run.exit_code, 0, "{record}");
            assert_eq!(record["steps"], 2, "{record}");
            assert_eq!(record["result"], "proved", "{record}");
        }
        compare_package(dir, record, run.exit_code);
    };
    let mut matched = witness(&source, "receive");
    let node = &matched["prefix"][1]["transition"]["node"];
    assert!(node.as_str().unwrap().ends_with("/Got"), "{node}");
    replay(&source, &matched, None);
    replay(
        &guarded,
        &matched,
        Some(json!({"position":1,"node":node,"relationship":"Owns"})),
    );
    matched["prefix"][1]["post_state"]["key"] = json!("AA");
    replay(&guarded, &matched, Some(json!({"position":1})));
    let late = guarded.replace(
        "sequence Late { }",
        "sequence Late { receive Never via Order of Placed as (late: Ack) { false }; }",
    );
    let timeout = witness(&late, "timeout");
    replay(&late, &timeout, None);
}
