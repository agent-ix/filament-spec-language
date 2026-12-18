// SPDX-License-Identifier: AGPL-3.0-or-later
use filament_exact::Cancel;
use fsl_command::command;
use serde_json::{json, Value};
use std::path::Path;

pub(super) fn compile(dir: &Path) -> (tempfile::TempDir, std::path::PathBuf) {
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
        serde_json::to_vec(&json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2","request":compile})).unwrap(),
    )
    .unwrap();
    command::compile(&command::CompileRequest::new(&path)).expect("checked package");
    let selection_members = request["request"].as_object_mut().unwrap();
    selection_members.remove("program");
    selection_members.remove("clocks");
    request["request"]["package"] = selection;
    let path = dir.join("package.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    (handoff, path)
}

pub(super) fn prepare(
    related: bool,
    negotiate: &dyn fsl_analyze::analyze::document::Negotiate,
) -> (tempfile::TempDir, String, String) {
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
    let mut search: Value = serde_json::from_slice(file("positive.json")).unwrap();
    search["request"]["documents"] = json!([{"file":"run-012-start.json"}]);
    search["request"]["items"] = json!([{"claim":"Flow","kind":"temporal-satisfaction","temporal":{"item_kind":"deadlock-freedom"}}]);
    let path = dir.path().join("search.json");
    std::fs::write(&path, serde_json::to_vec(&search).unwrap()).unwrap();
    std::fs::write(
        dir.path().join("order.native"),
        if related {
            &guarded
        } else {
            &with_relationship
        },
    )
    .unwrap();
    let run = command::analyze(&path, negotiate, &Cancel::new()).expect("public send witness");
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
    (dir, with_relationship, guarded)
}
