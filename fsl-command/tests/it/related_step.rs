// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::Cancel;
use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

fn compare_package(dir: &Path, expected: &Value, exit: u8) {
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(dir.join("positive.json")).unwrap()).unwrap();
    let handoff = tempfile::tempdir_in(dir).unwrap();
    let directory = handoff
        .path()
        .file_name()
        .unwrap()
        .to_str()
        .unwrap()
        .to_owned()
        + "/compiled";
    let selection = json!({"directory":directory});
    let mut compile = json!({
        "models":request["request"]["models"], "program":request["request"]["program"],
        "handoff":{"directory":directory,"package_name":request["request"]["program"]["source"]["identity"],
            "native_join":{"work_units":1_u64 << 40,"storage":1_u64 << 24}}
    });
    if let Some(clocks) = request["request"].get("clocks") {
        compile["clocks"] = clocks.clone();
    }
    let path = dir.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format":"native-compile/1","request":compile})).unwrap(),
    )
    .unwrap();
    command::compile(&command::CompileRequest::new(&path)).expect("checked package");
    let selection_members = request["request"].as_object_mut().unwrap();
    selection_members.remove("program");
    selection_members.remove("clocks");
    request["request"]["package"] = selection;
    let path = dir.join("package.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let replay = command::analyze(&path, &crate::negotiation::Fr290, &Cancel::new())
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
#[trace("FR-731-AC-3", "FSpec-FR-051-AC-9")]
fn prot_007_observed_send_requires_the_declared_relationship() {
    let file = |name: &str| {
        filament_specification::published_file(&format!(
            "proposals/conformance-corpus-v1/fixtures/inputs/prot-025/{name}"
        ))
        .unwrap_or_else(|| panic!("missing {name}"))
    };
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(dir.path().join("positive.json"), file("positive.json")).unwrap();
    let source = std::str::from_utf8(file("order.native")).unwrap();
    let with_relationship = source
        .replace("as (got: Ack) { true }", "as (got: Ack) { false }")
        .replace(
            "channel Order",
            "relationship Owns = M::owns;\n channel Order",
        );
    let guarded = with_relationship.replace(
        "as (placed: Ack) { placed.ok }",
        "as (placed: Ack) related by Owns (k, k) { placed.ok }",
    );
    assert_ne!(source, with_relationship);
    assert_ne!(with_relationship, guarded);

    let mut model: Value = serde_json::from_slice(file("run-012-model.json")).unwrap();
    let cell = model["types"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|ty| ty["identity"] == "ix://test/fill/Cell")
        .unwrap();
    let many = json!({"lower":0,"upper":2,"ordered":false,"unique":true});
    let relationship = "ix://test/fill/relationship/Cell-owns-Cell";
    cell["relationships"] = json!([{
        "identity":relationship,"category":"structural","composite":false,"direction":"source-to-target",
        "origin":{"source":{"sourceIdentity":"ix://test/fill/spec","path":"model.fspec","startLine":1,"startColumn":1}},
        "sourceEnd":{"type":"ix://test/fill/Cell","role":"owner","multiplicity":many},
        "targetEnd":{"type":"ix://test/fill/Cell","role":"owned","multiplicity":many}
    }]);
    std::fs::write(
        dir.path().join("run-012-model.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    let point = json!({"population":"ix://test/fill/cells","key":"c"});
    for (program, related, admitted) in [
        (&guarded, true, true),
        (&with_relationship, false, true),
        (&guarded, false, false),
    ] {
        std::fs::write(dir.path().join("order.native"), program).unwrap();
        let mut start: Value = serde_json::from_slice(file("run-012-start.json")).unwrap();
        let instances = if related {
            vec![json!({"source":point,"target":point})]
        } else {
            Vec::new()
        };
        start["relationships"] =
            json!([{"relationship":relationship,"complete":true,"instances":instances}]);
        std::fs::write(
            dir.path().join("run-012-start.json"),
            serde_json::to_vec(&start).unwrap(),
        )
        .unwrap();
        if admitted {
            let mut search: Value = serde_json::from_slice(file("positive.json")).unwrap();
            search["request"]["documents"] = json!([{"file":"run-012-start.json"}]);
            search["request"]["items"] = json!([{"claim":"Flow","kind":"temporal-satisfaction","temporal":{"item_kind":"deadlock-freedom"}}]);
            let path = dir.path().join("search.json");
            std::fs::write(&path, serde_json::to_vec(&search).unwrap()).unwrap();
            let run = command::analyze(&path, &crate::negotiation::Fr290, &Cancel::new())
                .expect("public send witness");
            let witness = &run.value.as_value()["items"][0];
            assert_eq!(run.exit_code, 10, "{witness}");
            let prefix = &witness["counterexample"]["prefix"];
            assert_eq!(prefix[0]["transition"]["node"], "Main/Placed", "{witness}");
            let mut trace: Value = serde_json::from_slice(file("trace.json")).unwrap();
            trace["prefix"] = json!([prefix[0]]);
            std::fs::write(
                dir.path().join("trace.json"),
                serde_json::to_vec(&trace).unwrap(),
            )
            .unwrap();
        }
        let result = command::analyze(
            &dir.path().join("positive.json"),
            &crate::negotiation::Fr290,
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
    stale_and_order_controls(dir.path(), &guarded);
}

fn stale_and_order_controls(dir: &Path, guarded: &str) {
    let path = dir.join("trace.json");
    let trace: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let check = |source: &str, input: &Value, detail: Value| {
        std::fs::write(dir.join("order.native"), source).unwrap();
        std::fs::write(&path, serde_json::to_vec(input).unwrap()).unwrap();
        let result = command::analyze(
            &dir.join("positive.json"),
            &crate::negotiation::Fr290,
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
