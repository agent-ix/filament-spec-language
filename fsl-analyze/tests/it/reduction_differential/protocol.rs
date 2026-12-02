// SPDX-License-Identifier: AGPL-3.0-or-later
//! Partial protocol evidence: a refusal cannot stand in for a reduced proof.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, label, litmus_request, order_protocol, package_selection, Workspace,
};
use crate::litmus::{sb_run, sb_unit};

struct ProtocolCase {
    name: &'static str,
    body: String,
    subject: Value,
    item: Value,
    memory: Value,
    expected: &'static str,
}

fn corpus() -> [ProtocolCase; 3] {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    let over = json!({"reference": {"population": "ix://test/litmus/cores", "key": "core"}});
    let sb_subject = json!({"protocol": {"protocol": "SB", "over": over,
        "roles": {"w": binding, "c": binding}}});
    [
        ProtocolCase {
            name: "safe-sb",
            body: sb_unit(&sb_run("", "release", "acquire")),
            subject: sb_subject.clone(),
            item: json!({"claim": "NoBothZero"}),
            memory: json!([]),
            expected: "proved",
        },
        ProtocolCase {
            name: "violated-sb",
            body: sb_unit(&sb_run("", "release", "acquire")),
            subject: sb_subject,
            item: json!({"claim": "NoBothZero"}),
            memory: json!([{"parallel": "SB::Both", "model": "tso"}]),
            expected: "refuted",
        },
        ProtocolCase {
            name: "deadlocked-order",
            body: order_protocol(false)
                .replace("capacity 4 overflow reject", "capacity 1 overflow block")
                .replace(
                    "send Placed via Order as (placed: Ack) { true };",
                    "send Placed via Order as (placed: Ack) { true };\n\
                     send Blocked via Order as (blocked: Ack) { true };",
                ),
            subject: json!({"protocol": {"protocol": "Flow", "over": over,
                "roles": {"Buyer": binding, "Seller": binding}}}),
            item: json!({"claim": "Flow", "kind": "temporal-satisfaction",
                "temporal": {"item_kind": "deadlock-freedom"}}),
            memory: json!([]),
            expected: "refuted",
        },
    ]
}

fn assert_results(document: &Value, case: &ProtocolCase, route: &str) {
    let items = document["items"].as_array().expect("item records");
    assert_eq!(items.len(), 4, "{} {route}: {document}", case.name);
    assert_eq!(
        label(&items[0]),
        case.expected,
        "{} {route}: {document}",
        case.name
    );
    if case.expected == "refuted" {
        assert!(items[0].get("counterexample").is_some(), "{document}");
        assert_eq!(items[0]["replay"]["reproduced"], true, "{document}");
        if case.item["temporal"]["item_kind"] == "deadlock-freedom" {
            assert_eq!(
                items[0]["counterexample"]["kind"]["type"], "deadlock",
                "{document}"
            );
            assert!(
                items[0]["counterexample"]
                    .to_string()
                    .contains("full-queue"),
                "{document}"
            );
        }
    }
    for refused in &items[1..] {
        assert_eq!(
            label(refused),
            "declined",
            "{} {route}: {document}",
            case.name
        );
        assert_eq!(refused["category"], "refusal", "{refused}");
        assert_eq!(
            refused["record"]["cause"]["kind"], "invalid-input",
            "{refused}"
        );
        assert_eq!(
            refused["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{refused}"
        );
        assert_eq!(
            refused["record"]["diagnostic"]["cause"], "invalid-value",
            "{refused}"
        );
        assert_eq!(
            refused["record"]["diagnostic"]["detail"]["member"], "reductions",
            "{refused}"
        );
        assert!(
            refused.get("exploration").is_none(),
            "refusal explored states: {refused}"
        );
        assert!(
            refused.get("counterexample").is_none(),
            "refusal fabricated a counterexample: {refused}"
        );
    }
}

/// Keep every subject and selection visible while protocol reductions are
/// unavailable. These are refusal controls, not successful differential pairs
/// or proof of replay against a reduced result's concretisation (AC-6).
#[trace("TC-886", "FR-160-AC-8")]
#[test]
fn protocol_corpus_keeps_unavailable_reductions_as_typed_refusals() {
    for case in corpus() {
        let ws = Workspace::new(&format!("protocol-reductions-{}", case.name));
        let symmetry = json!([{"population": "cells", "classes": [["x", "y"]]}]);
        let mut items = vec![case.item.clone()];
        for reductions in [
            json!({"symmetry": symmetry}),
            json!({"partial_order": true}),
            json!({"symmetry": symmetry, "partial_order": true}),
        ] {
            let mut selected = case.item.clone();
            selected["reductions"] = reductions;
            items.push(selected);
        }
        let request = litmus_request(
            &ws,
            &case.body,
            json!({
                "subject": case.subject, "memory": case.memory, "items": items,
            }),
        );
        let source = analyze(&request);
        assert_results(&source.document(), &case, "source");
        let document: Value =
            serde_json::from_slice(&std::fs::read(&request).expect("source request"))
                .expect("request JSON");
        let (members, _) = package_selection(&ws, &document["request"]);
        let package_request = ws.write(
            "analyze-package.json",
            json!({
                "format": "native-analyze/1", "request": members,
            })
            .to_string()
            .as_bytes(),
        );
        std::fs::remove_file(ws.path("program.fsl")).expect("package route runs without source");
        let packaged = analyze(&package_request);
        assert_results(&packaged.document(), &case, "package");
    }
}
