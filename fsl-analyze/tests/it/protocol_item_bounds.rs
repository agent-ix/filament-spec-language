// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-636-AC-5 to AC-11: native projection and realizability bounds and
//! premise options retain their presence, keys and refusal layers.

use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{
    analyze, bounded, counter_request, label, litmus_request, order_protocol, Run, Workspace,
};

fn root() -> Value {
    let universe = crate::fixture_ids::universe_id("u");
    let effective = crate::fixture_ids::effective_id("e");
    let universe = fsl_foundation::node_wire::node_key_to_text(
        &universe.root_type(),
        fsl_replay_base::test_support::fixture_bounds(),
        fsl_replay_base::test_support::fixture_storage(),
    )
    .expect("universe identity encodes");
    let effective = Value::Array(
        effective
            .owner_chain()
            .iter()
            .map(|original| json!({"package": original.package(), "node": original.node()}))
            .collect(),
    );
    json!({"observation": {"authority": "test", "identity": "protocol-claim"},
        "subject": {"tag": "object", "universe": universe.to_string(), "type": effective.to_string(), "object_identity": "flow-1"}})
}

fn subject() -> Value {
    let binding = json!({"type": "model-binding", "selection": "test/litmus"});
    json!({"protocol": {"protocol": "Flow",
        "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
        "roles": {"Buyer": binding, "Seller": binding}}})
}

pub(crate) fn realizability(mut temporal: Value) -> Value {
    temporal["subject"] = subject();
    json!({"claim": "Flow", "kind": "realizability", "assessed_root": root(),
        "options": {"role_knowledge": "[]", "environment": "[]"}, "temporal": temporal})
}

fn projection(mut temporal: Value) -> Value {
    temporal["subject"] = subject();
    json!({"claim": "Flow", "kind": "local-projection", "assessed_root": root(),
        "options": {"role": "Seller"}, "temporal": temporal})
}

pub(crate) fn run_items(name: &str, items: Vec<Value>) -> Run {
    let ws = Workspace::new(name);
    analyze(&litmus_request(
        &ws,
        &order_protocol(true),
        json!({ "items": items }),
    ))
}

fn run_items_with_raw_bounds(name: &str, items: Vec<Value>) -> Run {
    let ws = Workspace::new(name);
    let path = litmus_request(&ws, &order_protocol(true), json!({"items": items}));
    replace_number(&path, "max_depth", 123456789, "18446744073709551616");
    replace_number(&path, "max_history", 123456789, "18446744073709551616");
    analyze(&path)
}

fn replace_number(path: &std::path::Path, member: &str, placeholder: u64, replacement: &str) {
    let source = std::fs::read_to_string(path).expect("request text");
    let token = format!("\"{member}\":{placeholder}");
    assert!(source.contains(&token), "request includes {token}");
    std::fs::write(
        path,
        source.replacen(&token, &format!("\"{member}\":{replacement}"), 1),
    )
    .expect("request text is rewritten");
}

fn assert_refused(item: &Value, cause: &str, member: &str) {
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(item["record"]["diagnostic"]["cause"], cause, "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["member"], member,
        "{item}"
    );
}

fn premise_item() -> Value {
    let mut item = realizability(json!({"profile": "bounded", "max_depth": 16, "max_history": 16}));
    item["backend"] = json!("protocol-analysis");
    item
}

fn premise_routes(name: &str, items: Vec<Value>, check: impl Fn(&Run)) {
    let ws = Workspace::new(name);
    let path = litmus_request(&ws, &order_protocol(true), json!({"items": items}));
    check(&analyze(&path));
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    let (selected, _) = crate::analyze_cli_support::package_selection(&ws, &request["request"]);
    let packaged = ws.write(
        "packaged.json",
        json!({"format": "native-analyze/1", "request": selected})
            .to_string()
            .as_bytes(),
    );
    std::fs::remove_file(ws.path("program.fsl"))
        .expect("source is removed before package analysis");
    check(&analyze(&packaged));
}

#[trace("FR-636-AC-8")]
#[test]
fn premise_options_preserve_unstated_and_empty_on_both_routes() {
    let empty = premise_item();
    let mut knowledge = empty.clone();
    knowledge["options"]["role_knowledge"] = json!(" \n null \t");
    let mut environment = empty.clone();
    environment["options"]["environment"] = json!("null");
    premise_routes(
        "premise-presence",
        vec![empty, knowledge, environment],
        |run| {
            assert_eq!(run.exit, 22, "{}", run.document());
            assert_eq!(label(&run.item(0)), "proved", "{}", run.document());
            for index in [1, 2] {
                assert_eq!(
                    label(&run.item(index)),
                    "inconclusive",
                    "{}",
                    run.document()
                );
                assert_eq!(
                    run.item(index)["record"]["cause"],
                    json!({"kind": "premise-not-stated"})
                );
                assert_ne!(
                    run.item(0)["request"]["options"],
                    run.item(index)["request"]["options"]
                );
            }
        },
    );
}

#[trace("FR-636-AC-8")]
#[test]
fn native_premise_presence_reaches_structural_keys() {
    use fsl_analyze::analyze::document::{resolve_items, settle_run, AnalyzeRun};
    use fsl_analyze::analyze::Engines;
    use fsl_replay::protocol_analysis::ProtocolAnalysisKey;

    let ws = Workspace::new("premise-native-keys");
    let mut knowledge = premise_item();
    knowledge["options"]["role_knowledge"] = json!("null");
    let mut environment = premise_item();
    environment["options"]["environment"] = json!("null");
    let mut both = knowledge.clone();
    both["options"]["environment"] = json!("null");
    let path = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [premise_item(), knowledge, environment, both]}),
    );
    let input = fsl_command::command::prepare_analyze(&path, Default::default())
        .expect("native request intake")
        .into_input();
    let request: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("JSON");
    crate::analyze_cli_support::package_selection(&ws, &request["request"]);
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(crate::analyze_cli_support::HANDOFF))
            .expect("source handoff compiles");
    let package = compiled.checked();
    let binding = input.subject.binding(compiled.packages(), &input.documents);
    let engines = Engines::fsl().expect("native engines register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("unique backend");
    }
    let selections = input.items.expect("explicit items");
    let limits = input.limits;
    let root = crate::route::TestRoot::new();
    let items = resolve_items(
        package,
        &input.subject,
        Some(&selections),
        &registry,
        &[package.checker_record().source().clone()],
        &binding,
        &limits,
        &mut root.exec(),
    );
    let settled = crate::analyze_cli_support::settle_run_for_test(
        AnalyzeRun {
            source_observation: None,
            package,
            binding,
            provision: compiled.sources().clone(),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: None,
            selections: &selections,
        },
        &mut crate::analyze_cli_support::Fr290,
        root.bounds().cancel(),
    )
    .expect("native selections settle");
    let keys: Vec<_> = settled
        .records
        .iter()
        .map(|record| {
            let Some(ProtocolAnalysisKey::Realizability(key)) = record.protocol_analysis_key()
            else {
                panic!("native realizability key is retained")
            };
            key
        })
        .collect();
    assert_eq!(keys.len(), 4);
    assert_eq!(keys[0].premises.role_knowledge, Some(Default::default()));
    assert_eq!(keys[0].premises.environment, Some(Default::default()));
    assert_eq!(keys[1].premises.role_knowledge, None);
    assert_eq!(keys[1].premises.environment, Some(Default::default()));
    assert_eq!(keys[2].premises.role_knowledge, Some(Default::default()));
    assert_eq!(keys[2].premises.environment, None);
    assert_eq!(keys[3].premises.role_knowledge, None);
    assert_eq!(keys[3].premises.environment, None);
    assert_ne!(keys[0], keys[1]);
    assert_ne!(keys[0], keys[2]);
    for (index, member) in [
        (1, "role_knowledge"),
        (2, "environment"),
        (3, "role_knowledge"),
    ] {
        let record = &settled.records[index];
        let is_expected_cause = |value: &fsl_replay::TerminalValue| {
            matches!(
                value,
                fsl_replay::TerminalValue::Inconclusive(
                    fsl_replay::InconclusiveCause::ProtocolAnalysis(
                        fsl_replay::protocol_analysis::InconclusiveCause::PremiseNotStated {
                            member: actual,
                        }
                    )
                ) if actual == &member
            )
        };
        assert!(is_expected_cause(record.value()));
        let fsl_replay::TerminalValue::Inconclusive(
            fsl_replay::InconclusiveCause::ProtocolAnalysis(cause),
        ) = record.value()
        else {
            panic!("typed protocol inconclusive cause is retained")
        };
        // This is an observational wire view of the actual settled record,
        // not another native completion or a result-to-terminal conversion.
        let settlement = fsl_replay::spine::ProtocolAnalysisSettlement {
            value: fsl_replay::TerminalValue::Inconclusive(
                fsl_replay::InconclusiveCause::ProtocolAnalysis(cause.clone()),
            ),
            label: fsl_replay_base::proof_result::verdict_label::ResultLabel::Inconclusive,
            basis: fsl_replay::SettlementBasis::Unsettled,
            execution: fsl_replay_base::proof_result::verdict_label::Execution::Completed,
            truth: fsl_replay_base::proof_result::verdict_label::Truth::Pending,
        };
        assert!(is_expected_cause(&settlement.value));
        let wire = fsl_replay::spine::ProtocolAnalysisRecord::new(
            record.protocol_analysis_key().expect("native key").clone(),
            &settlement,
            None,
            root.bounds(),
            root.exec().builder(),
        )
        .expect("native key and settlement have a protocol wire record")
        .to_bytes()
        .expect("protocol record encodes");
        let wire: Value = serde_json::from_slice(&wire).expect("protocol wire JSON");
        assert_eq!(
            wire["analysis"]["settlement"]["cause"],
            json!({"type": "premise-not-stated"})
        );
    }
}

#[trace("FR-636-AC-9")]
#[test]
fn encoded_premise_refusals_are_item_local_on_both_routes() {
    let mut items = Vec::new();
    let invalid = [
        "",
        "[",
        "true",
        "4",
        "{}",
        "\"fact\"",
        "[null]",
        "[\"x\",\"x\"]",
        "[] false",
    ];
    for key in ["role_knowledge", "environment"] {
        let mut missing = premise_item();
        missing["options"]
            .as_object_mut()
            .expect("options")
            .remove(key);
        items.push(missing);
        for encoded in invalid {
            let mut item = premise_item();
            item["options"][key] = json!(encoded);
            items.push(item);
        }
        let mut nonempty = premise_item();
        nonempty["options"][key] = json!("[\"fact\"]");
        items.push(nonempty);
    }
    let mut both = premise_item();
    both["options"] = json!({"role_knowledge": "[", "environment": "["});
    items.push(both);
    items.push(premise_item());
    premise_routes("premise-refusals", items, |run| {
        assert_eq!(run.exit, 20, "{}", run.document());
        for (group, key) in ["role_knowledge", "environment"].into_iter().enumerate() {
            let base = group * (invalid.len() + 2);
            let member = format!("options.{key}");
            assert_refused(&run.item(base), "missing-member", &member);
            for offset in 1..=invalid.len() {
                let item = run.item(base + offset);
                assert_refused(&item, "invalid-value", &member);
                assert!(item["record"].get("result").is_none());
                assert!(item["record"].get("cause").is_none());
            }
            let item = run.item(base + invalid.len() + 1);
            assert_eq!(item["record"]["result"], "declined", "{item}");
            assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
            assert_eq!(
                item["record"]["cause"]["code"], "invalid_runtime_input",
                "{item}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["cause"], "invalid-value",
                "{item}"
            );
            assert_eq!(
                item["record"]["diagnostic"]["detail"]["member"], member,
                "{item}"
            );
        }
        assert_refused(
            &run.item(2 * (invalid.len() + 2)),
            "invalid-value",
            "options.role_knowledge",
        );
        assert_eq!(
            label(&run.item(2 * (invalid.len() + 2) + 1)),
            "proved",
            "{}",
            run.document()
        );
    });
}

#[trace("FR-636-AC-10", "FR-636-AC-11")]
#[test]
fn outer_premise_forms_refuse_whole_request_on_both_routes() {
    for key in ["role_knowledge", "environment"] {
        for outer in [Value::Null, json!([]), json!(false), json!(4), json!({})] {
            let mut item = premise_item();
            item["options"][key] = outer;
            premise_routes("premise-outer", vec![premise_item(), item], |run| {
                assert_eq!(run.exit, 20, "{}", run.document());
                assert_eq!(run.document()["items"], json!([]), "{}", run.document());
                assert_eq!(
                    run.document()["diagnostics"][0]["code"],
                    "invalid-request",
                    "{}",
                    run.document()
                );
                assert!(
                    run.document()
                        .to_string()
                        .contains(&format!("/items/1/options/{key}")),
                    "{}",
                    run.document()
                );
            });
        }
    }
    for member in ["premises", "assumptions"] {
        for value in [Value::Null, json!([]), json!({})] {
            let mut item = premise_item();
            item[member] = value;
            premise_routes(
                "premise-composition-member",
                vec![premise_item(), item],
                |run| {
                    assert_eq!(run.exit, 20, "{}", run.document());
                    assert_eq!(run.document()["items"], json!([]), "{}", run.document());
                    assert_eq!(
                        run.document()["diagnostics"][0]["code"],
                        "invalid-request",
                        "{}",
                        run.document()
                    );
                    assert!(
                        run.document()
                            .to_string()
                            .contains(&format!("/items/1/{member}")),
                        "{}",
                        run.document()
                    );
                },
            );
        }
    }
}

#[trace("FR-636-AC-10")]
#[test]
fn projection_refuses_realizability_options_per_item() {
    let mut items = Vec::new();
    for key in ["role_knowledge", "environment"] {
        let mut item = projection(json!({"profile": "bounded", "max_depth": 16}));
        item["options"][key] = json!("[]");
        items.push(item);
    }
    items.push(premise_item());
    premise_routes("projection-premise", items, |run| {
        assert_eq!(run.exit, 20, "{}", run.document());
        assert_refused(&run.item(0), "unknown-member", "options.role_knowledge");
        assert_refused(&run.item(1), "unknown-member", "options.environment");
        assert_eq!(label(&run.item(2)), "proved", "{}", run.document());
    });
}

fn assert_invalid_role(item: &Value) {
    assert_eq!(item["category"], "refusal", "{item}");
    assert_eq!(item["record"]["backend"], "protocol-analysis", "{item}");
    assert_eq!(item["record"]["result"], "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["cause"]["code"], "invalid_runtime_input",
        "{item}"
    );
}

/// FR-636-AC-5: complete items settle under both profile words.
#[trace("TC-2988", "FR-636-AC-5")]
#[test]
fn complete_protocol_items_settle_under_both_profiles() {
    for profile in ["bounded-static", "bounded"] {
        let run = run_items(
            &format!("protocol-bounds-{profile}"),
            vec![
                realizability(json!({"profile": profile, "max_depth": 16, "max_history": 16})),
                projection(json!({"profile": profile, "max_depth": 16})),
            ],
        );
        assert_eq!(run.exit, 0, "{}", run.document());
        assert_eq!(label(&run.item(0)), "proved", "{}", run.item(0));
        assert_eq!(label(&run.item(1)), "proved", "{}", run.item(1));
    }
}

/// FR-636-AC-6: an absent key member settles its item `missing-member`; the
/// other items still run.
#[trace("TC-2988", "FR-636-AC-6")]
#[test]
fn an_absent_profile_or_bound_settles_missing_member() {
    let run = run_items(
        "protocol-bounds-absent",
        vec![
            realizability(json!({"profile": "bounded-static", "max_depth": 16})),
            realizability(json!({"max_depth": 16, "max_history": 16})),
            realizability(json!({"profile": "bounded-static", "max_history": 16})),
            projection(json!({"max_depth": 16})),
            realizability(json!({"profile": "bounded-static", "max_depth": 16, "max_history": 16})),
        ],
    );
    assert_eq!(run.exit, 20, "{}", run.document());
    for (index, member) in [
        (0, "temporal.max_history"),
        (1, "temporal.profile"),
        (2, "temporal.max_depth"),
        (3, "temporal.profile"),
    ] {
        assert_refused(&run.item(index), "missing-member", member);
    }
    assert_eq!(label(&run.item(4)), "proved", "{}", run.item(4));
}

/// FR-636-AC-7: an out-of-range profile or bound settles `invalid-value`,
/// and `max_history` on a projection settles `unknown-member`.
#[trace("TC-2988", "FR-636-AC-7")]
#[test]
fn an_out_of_range_profile_or_bound_is_refused_naming_it() {
    let run = run_items(
        "protocol-bounds-range",
        vec![
            realizability(json!({"profile": "static", "max_depth": 16, "max_history": 16})),
            realizability(json!({"profile": "bounded-static", "max_depth": 16, "max_history": 0})),
            realizability(json!({"profile": "bounded-static", "max_depth": 0, "max_history": 16})),
            projection(json!({"profile": "bounded-static", "max_depth": 16, "max_history": 16})),
        ],
    );
    assert_eq!(run.exit, 20, "{}", run.document());
    assert_refused(&run.item(0), "invalid-value", "temporal.profile");
    assert_refused(&run.item(1), "invalid-value", "temporal.max_history");
    assert_refused(&run.item(2), "invalid-value", "temporal.max_depth");
    assert_refused(&run.item(3), "unknown-member", "temporal.max_history");
}

/// FR-636's upper-bound range settles only the affected items; an unresolved
/// role uses projection's invalid-role refusal instead of an unsupported route.
#[trace("TC-2988", "FR-636-AC-7")]
#[test]
fn upper_bound_and_unknown_role_refusals_are_item_local() {
    const ABOVE_SAFE_INTEGER: u64 = 9_007_199_254_740_992;

    let mut unknown_role = projection(json!({"profile": "bounded-static", "max_depth": 16}));
    unknown_role["options"]["role"] = json!("NotARole");
    let run = run_items(
        "protocol-bounds-upper-and-role",
        vec![
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": 16,
                "max_history": ABOVE_SAFE_INTEGER
            })),
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": ABOVE_SAFE_INTEGER,
                "max_history": 16
            })),
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": 16,
                "max_history": 16
            })),
            unknown_role,
        ],
    );
    assert_eq!(run.exit, 20, "{}", run.document());
    assert_refused(&run.item(0), "invalid-value", "temporal.max_history");
    assert_refused(&run.item(1), "invalid-value", "temporal.max_depth");
    assert_eq!(label(&run.item(2)), "proved", "{}", run.item(2));
    assert_invalid_role(&run.item(3));
}

/// FR-636: an integer beyond `u64` still refuses only its protocol item.
#[trace("TC-2988", "FR-636-AC-7")]
#[test]
fn integers_above_u64_settle_per_protocol_item() {
    let run = run_items_with_raw_bounds(
        "protocol-bounds-above-u64",
        vec![
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": 16,
                "max_history": 123456789
            })),
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": 123456789,
                "max_history": 16
            })),
            realizability(json!({
                "profile": "bounded-static",
                "max_depth": 16,
                "max_history": 16
            })),
        ],
    );
    assert_eq!(run.exit, 20, "{}", run.document());
    assert_refused(&run.item(0), "invalid-value", "temporal.max_history");
    assert_refused(&run.item(1), "invalid-value", "temporal.max_depth");
    assert_eq!(label(&run.item(2)), "proved", "{}", run.item(2));
}

/// non-protocol temporal bounds keep the shared safe-count rejection.
#[test]
fn oversized_nonprotocol_depth_refuses_the_request() {
    let ws = Workspace::new("nonprotocol-depth-over-safe-count");
    let path = counter_request(
        &ws,
        &bounded(),
        json!([{"claim": "Bounded", "temporal": {"max_depth": 123456789}}]),
    );
    replace_number(&path, "max_depth", 123456789, "9007199254740992");
    let run = analyze(&path);
    assert_eq!(run.exit, 20, "{}", run.document());
    assert_eq!(run.document()["category"], "refusal", "{}", run.document());
}
