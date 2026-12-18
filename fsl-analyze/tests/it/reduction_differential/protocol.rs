// SPDX-License-Identifier: AGPL-3.0-or-later
//! Protocol partial-order verdicts and typed symmetry refusal controls.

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
    assert_eq!(items.len(), 2, "{} {route}: {document}", case.name);
    assert_eq!(
        label(&items[0]),
        case.expected,
        "{} {route}: {document}",
        case.name
    );
    let package_limit = route == "package"
        && matches!(case.name, "safe-sb" | "violated-sb")
        && label(&items[1]) == "incomplete";
    if package_limit {
        assert_eq!(
            items[1]["record"]["cause"]["kind"], "limit-reached",
            "{}",
            items[1]
        );
        assert_eq!(
            items[1]["record"]["diagnostic"]["code"], "stage_limit_exceeded",
            "{}",
            items[1]
        );
        assert_eq!(
            items[1]["record"]["diagnostic"]["cause"], "exhausted_work",
            "{}",
            items[1]
        );
        assert_eq!(
            items[1]["record"]["diagnostic"]["detail"]["pointer"],
            "/checked_term_data/use_locations",
            "{}",
            items[1]
        );
        assert!(
            items[1].get("counterexample").is_none(),
            "an incomplete package run has no verdict: {}",
            items[1]
        );
    } else {
        assert_eq!(
            label(&items[1]),
            label(&items[0]),
            "{} {route}: partial-order verdict differs from unreduced: {}",
            case.name,
            items[1]
        );
    }
    if case.expected == "refuted" {
        for result in [&items[0], &items[1]] {
            if result["record"]["result"] == "incomplete" {
                continue;
            }
            assert!(result.get("counterexample").is_some(), "{document}");
            assert_eq!(result["replay"]["reproduced"], true, "{document}");
            assert_eq!(
                result["axes"]["settlement"], "decisive-counterexample",
                "counterexample must be concretised before replay: {result}"
            );
        }
        if case.item["temporal"]["item_kind"] == "deadlock-freedom" {
            assert_eq!(items[0]["counterexample"]["kind"], "deadlock", "{document}");
            if !package_limit {
                assert_eq!(items[1]["counterexample"]["kind"], "deadlock", "{document}");
            }
            assert!(
                items[0]["counterexample"]
                    .to_string()
                    .contains("full-queue"),
                "{document}"
            );
            if !package_limit {
                assert!(
                    items[1]["counterexample"]
                        .to_string()
                        .contains("full-queue"),
                    "{document}"
                );
            }
        }
    }
}

fn assert_symmetry_refusals(document: &Value, case: &ProtocolCase, route: &str) {
    let items = document["items"].as_array().expect("item records");
    assert_eq!(items.len(), 2, "{} {route}: {document}", case.name);
    for refused in items {
        assert_eq!(
            label(refused),
            "unsupported",
            "{} {route}: {document}",
            case.name
        );
        assert_eq!(
            refused["record"]["cause"]["kind"], "unsupported-requested-capability",
            "{refused}"
        );
        assert_eq!(
            refused["record"]["cause"]["reduction"], "symmetry",
            "{refused}"
        );
        assert_eq!(
            refused["record"]["cause"]["code"], "unsupported_projection",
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

fn assert_package_deadlock_symmetry_admitted(document: &Value, baseline: &Value) {
    let items = document["items"].as_array().expect("item records");
    let baseline_items = baseline["items"].as_array().expect("baseline records");
    assert_eq!(items.len(), 2, "{document}");
    assert_eq!(baseline_items.len(), 2, "{baseline}");
    for (index, result) in items.iter().enumerate() {
        assert_eq!(label(result), "refuted", "{document}");
        assert_eq!(
            label(result),
            label(&baseline_items[0]),
            "package deadlock symmetry changed the unreduced verdict: {document}"
        );
        assert_eq!(result["record"]["cause"], Value::Null, "{result}");
        assert!(result.get("exploration").is_some(), "{result}");
        assert_eq!(result["counterexample"]["kind"], "deadlock", "{result}");
        assert!(
            result["counterexample"].to_string().contains("full-queue"),
            "{result}"
        );
        assert_eq!(result["replay"]["reproduced"], true, "{result}");
        assert_eq!(
            result["axes"]["settlement"], "decisive-counterexample",
            "package deadlock symmetry result {index} must replay its concrete deadlock: {result}"
        );
    }
}

/// Compare source and package protocol runs for safe, violated, and deadlocked
/// subjects. Partial-order runs must agree with their unreduced baseline and
/// replay each refutation after concretising it. All three subjects retain
/// typed symmetry and combined-reduction refusal coverage on both routes
/// where the selected route does not admit symmetry (FR-160-AC-8). The
/// package-derived deadlock route admits these selections and must preserve
/// its unreduced, concretely replayed deadlock verdict.
#[trace("TC-886", "FR-160-AC-6", "FR-160-AC-8")]
#[test]
#[ignore = "QSL-4351: post-alpha protocol reduction parity qualification remains deferred"]
fn protocol_corpus_matches_unreduced_verdicts_and_replays_reduced_refutations() {
    for case in corpus() {
        let ws = Workspace::new(&format!("protocol-reductions-{}", case.name));
        let symmetry = json!([{"population": "cells", "classes": [["x", "y"]]}]);
        let mut partial_order = case.item.clone();
        partial_order["reductions"] = json!({"partial_order": true});
        let request = litmus_request(
            &ws,
            &case.body,
            json!({
                "subject": case.subject, "memory": case.memory,
                "items": [case.item.clone(), partial_order],
            }),
        );
        let source = analyze(&request);
        assert_results(&source.document(), &case, "source");
        let document: Value =
            serde_json::from_slice(&std::fs::read(&request).expect("source request"))
                .expect("request JSON");
        let (members, _) = package_selection(&ws, &document["request"]);
        let mut symmetry_item = case.item.clone();
        symmetry_item["reductions"] = json!({"symmetry": symmetry.clone()});
        let mut combined_item = case.item.clone();
        combined_item["reductions"] = json!({
            "symmetry": symmetry,
            "partial_order": true,
        });
        let mut source_symmetry_request = document["request"].clone();
        source_symmetry_request["items"] = json!([symmetry_item.clone(), combined_item.clone(),]);
        let source_symmetry = analyze(
            &ws.write(
                "analyze-symmetry.json",
                json!({
                    "format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2",
                    "request": source_symmetry_request,
                })
                .to_string()
                .as_bytes(),
            ),
        );
        assert_symmetry_refusals(&source_symmetry.document(), &case, "source");
        let symmetry_items = vec![symmetry_item, combined_item];

        std::fs::remove_file(ws.path("program.fsl")).expect("package route runs without source");
        let package_request = |name: &str, items: Vec<Value>| {
            let mut selected = members.clone();
            selected["items"] = json!(items);
            ws.write(
                name,
                json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2", "request": selected})
                    .to_string()
                    .as_bytes(),
            )
        };
        let packaged = analyze(&package_request(
            "analyze-package.json",
            vec![case.item.clone(), partial_order],
        ));
        assert_results(&packaged.document(), &case, "package");

        let package_symmetry = analyze(&package_request(
            "analyze-package-symmetry.json",
            symmetry_items,
        ));
        if case.name == "deadlocked-order" {
            assert_package_deadlock_symmetry_admitted(
                &package_symmetry.document(),
                &packaged.document(),
            );
        } else {
            assert_symmetry_refusals(&package_symmetry.document(), &case, "package");
        }
    }
}
