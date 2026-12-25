// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-651 and FR-652: several selections, population expansions, contexts
//! and value invariants in one `run` request, and FR-650's Reference
//! argument over a call snapshot, through `command`'s `run`.
//!
//! The fixtures are FR-108's ConfigVersion spine files.

use crate::command_harness::{run_file, Output};
use crate::support::config_version_spine::{spine, Case};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::Path;

#[path = "../support/config_version_context.rs"]
mod config_version_context;

fn source(file: &str, document: &str) -> Value {
    json!({
        "file": file,
        "authority": "agent-ix", "identity": format!("test:fr-651:{file}"),
        "document": document, "formal_revision": 1
    })
}

fn population() -> String {
    format!("ix://{}/config_history", spine::PACKAGE_IDENTITY)
}

/// Write the healthy case's spine files into `directory`, plus the
/// violating case's snapshot as `violating-snapshot.json`.
fn write_cases(directory: &Path) {
    spine::write(directory, Case::Healthy).unwrap();
    add_value_invariant(directory);
    let snapshot_path = directory.join("spine-snapshot.json");
    let mut snapshot: Value =
        serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
    snapshot["populations"].as_array_mut().unwrap().push(json!({
        "population": format!("ix://{}/unrelated_history", spine::PACKAGE_IDENTITY),
        "complete": false,
        "objects": [],
    }));
    std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    let violating = directory.join("violating");
    spine::write(&violating, Case::Violating).unwrap();
    std::fs::copy(
        violating.join("spine-snapshot.json"),
        directory.join("violating-snapshot.json"),
    )
    .unwrap();
}

fn add_value_invariant(directory: &Path) {
    let path = directory.join("spine-model.semantic-ir.json");
    let mut model: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let object_type = model["types"]
        .as_array_mut()
        .and_then(|types| {
            types.iter_mut().find(|record| {
                record["identity"] == format!("ix://{}/ConfigVersion", spine::PACKAGE_IDENTITY)
            })
        })
        .expect("ConfigVersion model type");
    object_type["clauses"] = json!([{
        "identity": format!("ix://{}/ConfigVersion/PositiveVersion", spine::PACKAGE_IDENTITY),
        "language": "filament",
        "clauseId": "PositiveVersion",
        "text": "self.versionNumber > 1",
        "origin": {"generated": {
            "generatorIdentity": format!("ix://{}/ConfigVersion/PositiveVersion", spine::PACKAGE_IDENTITY),
            "generatorVersion": "1.0.0",
            "inputIdentities": [format!("ix://{}/ConfigVersion/PositiveVersion", spine::PACKAGE_IDENTITY)],
        }},
    }]);
    let unrelated_type_identity = format!("ix://{}/ArchiveEntry", spine::PACKAGE_IDENTITY);
    let mut unrelated_type = object_type.clone();
    unrelated_type["identity"] = json!(unrelated_type_identity);
    unrelated_type["displayName"] = json!("ArchiveEntry");
    unrelated_type["fields"] = json!([]);
    unrelated_type["operations"] = json!([]);
    unrelated_type["clauses"] = json!([]);
    unrelated_type["origin"]["generated"]["generatorIdentity"] = json!(unrelated_type_identity);
    unrelated_type["origin"]["generated"]["inputIdentities"] = json!([unrelated_type_identity]);
    model["types"].as_array_mut().unwrap().push(unrelated_type);
    let mut unrelated = model["populations"][0].clone();
    unrelated["identity"] = json!(format!(
        "ix://{}/unrelated_history",
        spine::PACKAGE_IDENTITY
    ));
    unrelated["displayName"] = unrelated["identity"].clone();
    unrelated["members"] = json!([unrelated_type_identity]);
    unrelated["origin"]["generated"]["generatorIdentity"] = unrelated["identity"].clone();
    unrelated["origin"]["generated"]["inputIdentities"] = json!([unrelated["identity"]]);
    model["populations"].as_array_mut().unwrap().push(unrelated);
    std::fs::write(&path, serde_json::to_vec(&model).unwrap()).unwrap();
}

/// Add TC-1045's small state machine alongside the shared ConfigVersion
/// package and write an invocation whose post context can violate its frame.
/// The `ParentOrder` clause selection over observation `observation` with
/// `self` `self_value`.
fn parent_order(observation: &str, self_value: Value) -> Value {
    json!({"clause": {"name": "ParentOrder", "observation": observation,
        "self": self_value, "anchor": {"kind": "handler", "name": "validate"}}})
}

fn child() -> Value {
    json!({"population": population(), "key": "child"})
}

fn canonical_child() -> Value {
    crate::support::canonical_reference::config_version("child")
}

/// A native-run/1 request over the spine files carrying `body` as its
/// selection member (`call`, `clause` or `items`).
fn request(directory: &Path, member: &str, body: Value) -> Output {
    request_with_supplied(directory, member, body, None)
}

fn request_with_supplied(
    directory: &Path,
    member: &str,
    body: Value,
    supplied: Option<Value>,
) -> Output {
    let mut inner = json!({
        "models": [{"format":"semantic-ir/2.0.0", "source":
            source("spine-model.semantic-ir.json", "SpineModel")}],
        "program": {"source": source("spine-unit.native", "SpineUnit")},
    });
    inner[member] = body;
    if let Some(supplied) = supplied {
        inner["limits"] = json!({"supplied": supplied});
    }
    let request = json!({"format": "native-run/1", "request": inner});
    std::fs::write(
        directory.join("request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    run_file(&directory.join("request.json"))
}

fn observations() -> Value {
    json!({"current": "spine-snapshot.json", "violating": "violating-snapshot.json"})
}

fn items_document(output: &Output) -> Value {
    let document: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|_| {
        panic!(
            "no items document: {}",
            String::from_utf8_lossy(&output.stderr)
        )
    });
    assert_eq!(document["format"], "native-run-items/1", "{document}");
    document
}

/// FR-651 permits a population expansion at a temporal `over` position.
#[test]
#[trace("TC-1709", "FR-651-AC-2")]
fn temporal_over_population_selector_expands_one_item_per_object() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let unit_path = directory.path().join("spine-unit.native");
    let unit = std::fs::read_to_string(&unit_path).unwrap();
    let unit = unit.replace(
        "profile v = \"filament.model.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";\nprofile f = \"filament.temporal.infinite-trace/v1\";",
    );
    std::fs::write(
        unit_path,
        format!("{unit}\ntemporal Reaches using f over (r: Config::ConfigVersion) clock \"model-steps\" on origin {{ eventually holds(r.versionNumber > 1) }}\n"),
    )
    .unwrap();
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(),
            "selections": [{"temporal": {"name": "Reaches",
                "trace": {"finite": ["current"]},
                "over": {"reference": {"each": {"population": population()}}}}}]}),
    );
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    let document = items_document(&output);
    assert_eq!(document["selections"], json!([{"index": 0, "expanded": 2}]));
    assert_eq!(document["items"][0]["object"]["key"], "root");
    assert_eq!(document["items"][1]["object"]["key"], "child");
}

/// FR-651-AC-2: a function selection expands its Reference argument over the
/// selected snapshot, preserving the snapshot lookup for every item.
#[test]
#[trace("TC-1709", "FR-651-AC-2")]
fn function_argument_population_selector_expands_one_item_per_object() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function itemReferenceIsSelf using v(r: Config::ConfigVersion): Boolean pure { r = r }\n",
    );
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"function": {"name": "itemReferenceIsSelf", "snapshot": "current", "arguments": [
                {"parameter": "r", "value": {"each": {"population": population()}}}
            ]}}
        ]}),
    );
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stdout)
    );
    let document = items_document(&output);
    assert_eq!(document["selections"], json!([{"index": 0, "expanded": 2}]));
    assert_eq!(document["items"][0]["object"]["key"], "root");
    assert_eq!(document["items"][1]["object"]["key"], "child");
    for item in document["items"].as_array().unwrap() {
        assert_eq!(item["result"]["format"], "native-run-result/2", "{item}");
        assert_eq!(
            item["result"]["disposition"]["category"], "success",
            "{item}"
        );
    }
}

/// FR-651-AC-1: a scalar function item settles independently against the
/// shared program compilation.
#[test]
#[trace("TC-1708", "FR-651-AC-1")]
fn scalar_function_selection_reports_one_successful_item() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function scalarItem using v(): Boolean pure { true }\n",
    );
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"function": {"name": "scalarItem", "snapshot": "current", "arguments": []}}
        ]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document = items_document(&output);
    assert_eq!(document["items"].as_array().unwrap().len(), 1, "{document}");
    assert_eq!(
        document["items"][0]["result"]["format"],
        "native-run-result/2"
    );
    assert_eq!(
        document["items"][0]["result"]["disposition"]["category"],
        "success"
    );
}

/// FR-651-AC-1: a frame item reads its invocation and settles through the
/// frame evaluator.
#[test]
#[trace("TC-1708", "FR-651-AC-1")]
fn frame_selection_reports_one_successful_item() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Unchanged).unwrap();
    let output = request(
        directory.path(),
        "items",
        json!({"observations": {"invocation": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"},
            "selections": [{"frame": {"operation": "Config::ConfigVersion::attemptUpdate",
                "invocation": "invocation"}}]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document = items_document(&output);
    assert_eq!(document["items"].as_array().unwrap().len(), 1, "{document}");
    assert_eq!(
        document["items"][0]["result"]["format"],
        "native-run-result/2"
    );
    assert_eq!(
        document["items"][0]["result"]["disposition"]["category"],
        "success"
    );
}

fn assert_request_refusal(output: &Output, member: &str) {
    assert_eq!(output.status.code(), Some(20), "{member}: {output:?}");
    assert!(output.stdout.is_empty(), "{member}");
    let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(failure["code"], "invalid-request", "{member}: {failure}");
    assert_eq!(failure["stage"], "request", "{member}: {failure}");
    assert!(failure.to_string().contains(member), "{member}: {failure}");
}

#[test]
#[trace("TC-1708", "FR-651-AC-1")]
fn two_clause_selections_report_two_items() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", child()),
            parent_order("violating", child()),
        ]}),
    );
    assert_eq!(output.status.code(), Some(10), "{output:?}");
    let document = items_document(&output);
    assert_eq!(
        document["selections"],
        json!([{"index": 0, "expanded": 1}, {"index": 1, "expanded": 1}])
    );
    assert_eq!(
        document["items"][0]["result"]["disposition"]["category"],
        "success"
    );
    assert_eq!(
        document["items"][1]["result"]["disposition"]["category"],
        "violation"
    );
    assert_eq!(document["category"], "violation");
}

#[test]
#[trace("TC-1709", "FR-651-AC-2")]
fn population_selector_expands_one_item_per_object() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", json!({"each": {"population": population()}})),
        ]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document = items_document(&output);
    assert_eq!(document["selections"], json!([{"index": 0, "expanded": 2}]));
    assert_eq!(document["items"][0]["object"]["key"], "root");
    assert_eq!(document["items"][1]["object"]["key"], "child");
}

/// Negative: one refused item leaves the others unchanged.
#[test]
#[trace("TC-1710", "FR-651-AC-3")]
fn one_refused_item_leaves_the_others_unchanged() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", child()),
            parent_order("current", json!({"population": population(), "key": "ghost"})),
            parent_order("violating", child()),
        ]}),
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let document = items_document(&output);
    assert_eq!(
        document["items"][0]["result"]["disposition"]["category"],
        "success"
    );
    assert_eq!(
        document["items"][1]["result"]["disposition"]["category"],
        "refusal"
    );
    assert_eq!(
        document["items"][2]["result"]["disposition"]["category"],
        "violation"
    );
    assert_eq!(document["category"], "refusal");
}

/// Negative: malformed items requests refuse at the request stage.
#[test]
#[trace("TC-1712", "FR-651-AC-5")]
fn malformed_items_requests_refuse_at_the_request_stage() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let each = json!({"each": {"population": population()}});
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": []}),
    );
    assert_request_refusal(&output, "selections");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"clause": parent_order("current", child())["clause"].clone(),
             "frame": {"operation": "x", "invocation": "current"}}
        ]}),
    );
    assert_request_refusal(&output, "selections");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"clause": {"name": "ParentOrder", "observation": "current",
                "unexpected": true}},
        ]}),
    );
    assert_request_refusal(&output, "selections");
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection": parent_order("current", each)}),
    );
    assert_request_refusal(&output, "each");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("missing", child()),
        ]}),
    );
    assert_request_refusal(&output, "missing");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"value_invariants": {"snapshot": "current", "extra": true}},
        ]}),
    );
    assert_request_refusal(&output, "value_invariants");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"value_invariants": {"snapshot": "missing"}},
        ]}),
    );
    assert_request_refusal(&output, "missing");
}

/// FR-651-AC-5: program syntax refusal belongs to the request and emits no
/// partial items result.
#[test]
#[trace("TC-1712", "FR-651-AC-5")]
fn items_program_syntax_error_refuses_without_an_items_document() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    std::fs::write(
        directory.path().join("spine-unit.native"),
        "language \"ix:native\" edition \"1-draft\";\nfunction broken {",
    )
    .unwrap();
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", child()),
        ]}),
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let refusal: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(refusal["stage"], "source", "{refusal}");
    assert!(
        !String::from_utf8_lossy(&output.stderr).contains("native-run-items/1"),
        "{output:?}"
    );
}

/// FR-651 Behavior: a check refusal is the whole request's refusal at its
/// refusing stage and never becomes an item result. No acceptance criterion
/// states the check-stage case yet, so this test carries no trace tag.
#[test]
fn items_compile_refusal_has_no_items_document() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let source = directory.path().join("spine-unit.native");
    let mut text = std::fs::read_to_string(&source).unwrap();
    text.push_str("function invalid using v(): Boolean pure { 1 + true }\n");
    std::fs::write(source, text).unwrap();
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", child())
        ]}),
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    assert!(output.stdout.is_empty(), "{output:?}");
    let refusal: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(refusal["stage"], "check", "{refusal}");
    assert_eq!(refusal["code"], "ill_typed", "{refusal}");
}

/// FR-651: a program that fails checking refuses the whole request at its
/// checking stage, and `fsl run` names each check refusal in words (code,
/// location and message), never as a Rust structure.
#[test]
fn items_check_refusal_message_carries_no_debug_structure() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let unit = directory.path().join("spine-unit.native");
    let mut text = std::fs::read_to_string(&unit).unwrap();
    let mut expected = Vec::new();
    for (name, body, operator) in [
        ("addsBoolean", "1 + true", "+"),
        ("subtractsBoolean", "2 - false", "-"),
    ] {
        let prefix = format!("function {name} using v(): Integer pure {{ ");
        let line = text.lines().count() + 1;
        let column = prefix.chars().count() + 1;
        expected.push((
            format!("spine-unit.native:{line}:{column}: ill_typed: "),
            operator,
        ));
        text.push_str(&format!("{prefix}{body} }}\n"));
    }
    std::fs::write(unit, text).unwrap();
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format":"semantic-ir/2.0.0", "source":
            source("spine-model.semantic-ir.json", "SpineModel")}],
        "program": {"source": source("spine-unit.native", "SpineUnit")},
        "items": {"observations": observations(), "selections": [
            parent_order("current", child())
        ]},
    }});
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let error = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    ))
    .err()
    .expect("a program that fails checking refuses the items request");
    let envelope = error.value().unwrap().to_string();
    let render_context = fsl_replay::test_support::FixtureContext::new();
    let rendered = fsl_inspect::render_outcome(
        &error.outcome_document(),
        fsl_inspect::RenderForm::Text,
        &fsl_command::render_sources(error.sources()),
        fsl_replay::RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("the refusal renders")
    .value()
    .as_str()
    .to_owned();
    for written in [&envelope, &rendered] {
        for debug in ["Compile(", "Check {", "refusals:"] {
            assert!(!written.contains(debug), "{debug} in {written}");
        }
    }
    for (location, operator) in expected {
        assert!(
            rendered.lines().any(|line| line.starts_with(&location)
                && line.contains(&format!("operator `{operator}` has operands of types"))),
            "{location} {operator}: {rendered}"
        );
    }
}

#[test]
#[trace("TC-1713", "FR-651-AC-6", "FR-267-AC-41")]
fn unheld_population_selector_gives_one_refused_item() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", json!({"each": {"population": "ix://example/config-version/nowhere"}})),
            parent_order("current", child()),
        ]}),
    );
    let document = items_document(&output);
    assert_eq!(
        document["items"][0]["result"]["disposition"]["category"], "refusal",
        "{document}"
    );
    assert!(document["items"][0]["result"]
        .to_string()
        .contains("nowhere"));
    // FR-267: the population-not-held item names no package and no claim.
    assert!(document["items"][0]["result"].get("package_id").is_none());
    assert!(document["items"][0]["result"].get("claim").is_none());
    assert!(document["items"][0].get("object").is_none());
    assert_eq!(
        document["items"][1]["result"]["disposition"]["category"],
        "success"
    );
}

/// Negative: FR-652 selections with malformed members refuse.
#[test]
#[trace("TC-1715", "FR-652-AC-2")]
fn malformed_context_and_value_invariant_selections_refuse() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection":
            {"context": {"name": "ParentOrder", "invocation": "current", "side": "mid"}}}),
    );
    assert_request_refusal(&output, "side");
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection":
            {"value_invariants": {"snapshot": "current"}}}),
    );
    assert_request_refusal(&output, "value_invariants");
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection":
            {"context": {"name": "ParentOrder", "invocation": "i", "side": "pre", "self": {}}}}),
    );
    assert_request_refusal(&output, "self");
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection":
            {"context": {"name": "ParentOrder", "invocation": "current", "side": "pre"}}}),
    );
    assert_request_refusal(&output, "invocation");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"value_invariants": {"snapshot": "current", "invocation": "current"}},
        ]}),
    );
    assert_request_refusal(&output, "invocation");
}

/// FR-312's `parameters` member is accepted for a pre-snapshot selection.
#[test]
#[trace("TC-1908", "FR-312-AC-5")]
fn parameters_member_accepted_for_pre_snapshot() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Unchanged).unwrap();
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": {"pre": "spine-pre-snapshot.json"}, "selection":
            {"clause": {"name": "ParentOrder", "observation": "pre",
                "self": child(), "parameters": {}}}}),
    );
    let decoded =
        fsl_command::command::read_clause_run_request(&directory.path().join("request.json"))
            .expect("parameters are admitted for a pre snapshot");
    let fsl_replay_spine::spine::ClauseRunSelection::Clause(clause) = decoded.selection else {
        panic!("the request selects one clause");
    };
    assert!(matches!(
        clause.input,
        fsl_semantics::model::observation::ClauseSelectionInput::PreCall { .. }
    ));
    assert!(!output.stdout.is_empty(), "{output:?}");
    assert!(output.stderr.is_empty(), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["disposition"]["stage"], "admit");
    assert_eq!(document["disposition"]["refusal"]["code"], "wrong_snapshot");
}

/// FR-652-AC-3: a value_invariants selection is reachable from an items
/// request and lists one item per evaluated invariant and value.
#[test]
#[trace("TC-1716", "FR-652-AC-3")]
fn value_invariants_selection_is_an_items_selection() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"value_invariants": {"snapshot": "current"}}
        ]}),
    );
    let document = items_document(&output);
    assert!(
        !document["items"].as_array().unwrap().is_empty(),
        "{document}"
    );
    assert_eq!(output.status.code(), Some(10), "{output:?}");
    assert_eq!(document["category"], "violation", "{document}");
    assert_eq!(document["items"].as_array().unwrap().len(), 2, "{document}");
    assert_eq!(
        document["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| item["path"]["root"]["subject"]["object_identity"].clone())
            .collect::<Vec<_>>(),
        vec![json!("child"), json!("root")],
        "FR-366 path order: {document}"
    );
    for item in document["items"].as_array().unwrap() {
        assert!(item.get("invariant").is_some(), "{item}");
        assert!(item.get("path").is_some(), "{item}");
        assert_eq!(item["result"]["format"], "native-run-result/2", "{item}");
        let key = item["path"]["root"]["subject"]["object_identity"]
            .as_str()
            .unwrap_or_else(|| panic!("missing path object: {item}"));
        assert_eq!(
            item["result"]["disposition"]["category"],
            if key == "root" {
                "violation"
            } else {
                "success"
            },
            "{item}"
        );
        assert_eq!(item["result"]["disposition"]["stage"], "evaluate");
        assert!(item["result"].get("usage").is_some());
        assert!(item["result"].get("axes").is_some());
        fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&item["result"]).unwrap())
            .unwrap_or_else(|error| panic!("invalid native-run-result/2 item {item}: {error}"));
    }
}

/// Negative: FR-650-AC-4's Reference argument with no call snapshot.
#[test]
#[trace("TC-1703", "FR-650-AC-4")]
fn reference_argument_without_a_snapshot_refuses() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    let call = |snapshot: Option<&str>| {
        let mut call = json!({"function": "same", "arguments": [
            {"parameter": "r", "value": canonical_child()}]});
        if let Some(snapshot) = snapshot {
            call["snapshot"] = json!(snapshot);
        }
        call
    };
    let output = request(directory.path(), "call", call(Some("spine-snapshot.json")));
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert!(document["outcome"]["value"]["identity"].is_string());
    let output = request(directory.path(), "call", call(None));
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let failure: Value = serde_json::from_slice(&output.stderr).unwrap();
    assert_eq!(failure["code"], "invalid_runtime_input", "{failure}");
    assert_eq!(failure["cause"], "missing-member", "{failure}");
    assert_eq!(failure["stage"], "call", "{failure}");
    assert_eq!(
        failure["details"],
        json!({"position": 0, "path": "/call/snapshot"}),
        "{failure}"
    );
}

/// FR-650: an `items` `call` selection reads a deeply nested argument, and
/// refuses one without recursing over it.
#[test]
#[trace("TC-2374", "FR-650-AC-13")]
fn a_deeply_nested_call_item_is_read_and_refused_without_recursion() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "record Link { head: Int[0,9]; tail: Option<Link>; }\n\
         function chain using v(n: Int[0,100000]): Option<Link> pure decreases(n) \
         { if n = 0 then none else Some(Link { head: 7, tail: chain(n - 1) }) }\n\
         function keep using v(c: Option<Link>): Boolean pure { true }\n",
    );
    let path = directory.path().to_owned();
    std::thread::Builder::new()
        // The default test-thread size: the items route's checker frames alone
        // exceed 512 KiB, and recursion over 100000 levels still overflows it.
        .stack_size(2 * 1024 * 1024)
        .spawn(move || deep_call_items(&path))
        .expect("the thread starts")
        .join()
        .expect("every request is read and released without recursion");
}

fn deep_call_items(directory: &Path) {
    // The argument is written as text: a tree writer recurses once per level.
    let run = |member: &str, body: Value, argument: &str| {
        let mut inner = json!({
            "models": [{"format":"semantic-ir/2.0.0", "source":
                source("spine-model.semantic-ir.json", "SpineModel")}],
            "program": {"source": source("spine-unit.native", "SpineUnit")},
        });
        inner[member] = body;
        let request = json!({"format": "native-run/1", "request": inner}).to_string();
        let path = directory.join("request.json");
        std::fs::write(&path, request.replace("\"DEEP\"", argument)).unwrap();
        let mut negotiation = crate::negotiation::Fr290;
        fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &path,
            &mut negotiation,
        ))
        .map(|result| {
            let bytes = result.value.to_bytes().expect("the result encodes");
            (result.exit_code, bytes)
        })
        .map_err(|error| error.to_string())
    };
    let count = json!({"type": "integer", "value": DEEP_LINKS.to_string()});
    let (code, bytes) = run(
        "call",
        json!({"function": "chain", "arguments": [{"parameter": "n", "value": count}]}),
        "",
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(code, 0);
    let document = fsl_foundation::unique_json::read(&bytes).expect("canonical JSON");
    let chain = fsl_foundation::unique_json::Deep::text_of(&document["outcome"]["value"])
        .expect("the chain is written");
    let chain = String::from_utf8(chain).expect("canonical JSON is UTF-8");

    let arguments = json!([{"parameter": "c", "value": "DEEP"}]);
    let call = json!({"function": "keep", "arguments": arguments});
    let (code, bytes) = run(
        "items",
        json!({"observations": observations(), "selections": [{"call": call}]}),
        &chain,
    )
    .unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(code, 0, "{}", String::from_utf8_lossy(&bytes));

    let depth = 100_000;
    let nested = format!("{}{}", "[".repeat(depth), "]".repeat(depth));
    let unnamed = json!({"function": "keep", "snapshot": "k", "arguments": arguments});
    let error = run(
        "items",
        json!({"observations": {"k": 5}, "selections": [{"call": unnamed}]}),
        &nested,
    )
    .expect_err("an observation key that names no file is refused");
    assert!(error.contains("observation key is not present"), "{error}");
    let error = run(
        "items",
        json!({"observations": observations(), "selections": [{"call": "DEEP"}]}),
        &nested,
    )
    .expect_err("a call that is not an object is refused");
    assert!(error.contains("request member selections"), "{error}");
}

/// FR-651: the items document echoes only the string members of the program
/// source, so a deeply nested member of it is not copied by recursion.
#[test]
#[trace("FR-650-AC-13", "FR-651-AC-6")]
fn a_deeply_nested_program_source_member_is_not_echoed() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let path = directory.path().to_owned();
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(move || {
            let mut program = source("spine-unit.native", "SpineUnit");
            program["authority"] = json!("DEEP");
            let depth = 100_000;
            let request = json!({"format": "native-run/1", "request": {
                "models": [{"format":"semantic-ir/2.0.0", "source":
                    source("spine-model.semantic-ir.json", "SpineModel")}],
                "program": {"source": program},
                "items": {"observations": observations(), "selections": [parent_order(
                    "current",
                    json!({"each": {"population": "ix://example/config-version/nowhere"}}),
                )]},
            }})
            .to_string()
            .replace(
                "\"DEEP\"",
                &format!("{}{}", "[".repeat(depth), "]".repeat(depth)),
            );
            let request_path = path.join("request.json");
            std::fs::write(&request_path, request).unwrap();
            let mut negotiation = crate::negotiation::Fr290;
            let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
                &request_path,
                &mut negotiation,
            ))
            .unwrap_or_else(|error| panic!("{error}"));
            assert_eq!(result.exit_code, 20);
            let bytes = result.value.to_bytes().expect("the result encodes");
            let document: Value = serde_json::from_slice(&bytes).unwrap();
            assert_eq!(document["source"]["authority"], Value::Null, "{document}");
            assert_eq!(
                document["source"]["identity"], "test:fr-651:spine-unit.native",
                "{document}"
            );
        })
        .expect("the thread starts")
        .join()
        .expect("the request is read and released on the small stack");
}

/// FR-651: an items request is read with repeated member names refused, at
/// the request level as well as inside an argument.
#[test]
#[trace("FR-651-AC-5")]
fn a_repeated_member_anywhere_in_an_items_request_is_refused() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let request = json!({"format": "native-run/1", "request": {
        "models": [{"format":"semantic-ir/2.0.0", "source":
            source("spine-model.semantic-ir.json", "SpineModel")}],
        "program": {"source": source("spine-unit.native", "SpineUnit")},
        "items": {"observations": observations(), "selections": [
            parent_order("current", child())]},
    }})
    .to_string()
    .replacen("\"models\":", "\"models\":[],\"models\":", 1);
    std::fs::write(directory.path().join("request.json"), request).unwrap();
    let output = run_file(&directory.path().join("request.json"));
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    assert!(
        String::from_utf8_lossy(&output.stderr).contains("duplicate object key"),
        "{output:?}"
    );
}

/// The links of the argument's record chain: far past a tree reader's depth.
const DEEP_LINKS: usize = 1000;

/// FR-650: an argument is read at any nesting depth, by a `call`, a `function`
/// selection and an items request, on a small stack.
#[test]
#[trace("TC-2374", "FR-650-AC-13")]
fn a_deeply_nested_argument_is_read_on_every_route() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "record Link { head: Int[0,9]; tail: Option<Link>; }\n\
         function chain using v(n: Int[0,100000]): Option<Link> pure decreases(n) \
         { if n = 0 then none else Some(Link { head: 7, tail: chain(n - 1) }) }\n\
         function keep using v(c: Option<Link>): Boolean pure { true }\n",
    );
    let path = directory.path().to_owned();
    // The clause route's compile needs a fixed stack over 512 KiB in a debug
    // build, whatever the argument's depth. A walk that recursed once per
    // link would still overflow this.
    std::thread::Builder::new()
        .stack_size(640 * 1024)
        .spawn(move || deep_argument_routes(&path))
        .expect("the thread starts")
        .join()
        .expect("every route reads and releases the argument on the small stack");
}

fn deep_argument_routes(directory: &Path) {
    // The argument is written as text: a tree writer recurses once per level.
    let run = |member: &str, body: Value, argument: &str| {
        let mut inner = json!({
            "models": [{"format":"semantic-ir/2.0.0", "source":
                source("spine-model.semantic-ir.json", "SpineModel")}],
            "program": {"source": source("spine-unit.native", "SpineUnit")},
        });
        inner[member] = body;
        let request = json!({"format": "native-run/1", "request": inner}).to_string();
        let path = directory.join("request.json");
        std::fs::write(&path, request.replace("\"DEEP\"", argument)).unwrap();
        let mut negotiation = crate::negotiation::Fr290;
        let result = fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
            &path,
            &mut negotiation,
        ))
        .unwrap_or_else(|error| panic!("{member}: {error}"));
        let bytes = result.value.to_bytes().expect("the result encodes");
        (result.exit_code, bytes)
    };
    let count = |value: usize| json!({"type": "integer", "value": value.to_string()});
    let (code, bytes) = run(
        "call",
        json!({"function": "chain", "arguments": [{"parameter": "n", "value": count(DEEP_LINKS)}]}),
        "",
    );
    assert_eq!(code, 0);
    let document = fsl_foundation::unique_json::read(&bytes).expect("canonical JSON");
    let chain = fsl_foundation::unique_json::Deep::text_of(&document["outcome"]["value"])
        .expect("the chain is written");
    let chain = String::from_utf8(chain).expect("canonical JSON is UTF-8");
    assert_eq!(chain.matches("\"head\"").count(), DEEP_LINKS);

    let arguments = json!([{"parameter": "c", "value": "DEEP"}]);
    let call = json!({"function": "keep", "arguments": arguments});
    let function = json!({"name": "keep", "snapshot": "current", "arguments": arguments});
    for (member, body) in [
        ("call", call.clone()),
        (
            "clause",
            json!({"observations": observations(), "selection": {"function": function}}),
        ),
        (
            "items",
            json!({"observations": observations(), "selections": [
                {"call": call}, {"function": function}]}),
        ),
    ] {
        let (code, bytes) = run(member, body, &chain);
        assert_eq!(code, 0, "{member}: {}", String::from_utf8_lossy(&bytes));
    }
}

/// Append `functions` to the written spine unit.
fn extend_unit(directory: &Path, functions: &str) {
    let unit = std::fs::read_to_string(directory.join("spine-unit.native")).unwrap();
    std::fs::write(
        directory.join("spine-unit.native"),
        format!("{unit}{functions}"),
    )
    .unwrap();
}

const SAME: &str = "function same using v(r: Config::ConfigVersion): \
                    Config::ConfigVersion pure { r }\n";

/// Call `same` with `value` over the healthy snapshot and return the
/// completed value.
fn same_of(directory: &Path, value: Value) -> Value {
    let output = request(
        directory,
        "call",
        json!({"function": "same", "snapshot": "spine-snapshot.json",
            "arguments": [{"parameter": "r", "value": value}]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["outcome"]["kind"], "completed", "{document}");
    document["outcome"]["value"].clone()
}

/// FR-650-AC-5: a Reference result is its identity triple and passes back
/// unchanged as an argument.
#[test]
#[trace("TC-1704", "FR-650-AC-5")]
#[trace("FSpec-FR-181-AC-21")]
fn reference_result_passes_back_as_an_argument() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    let first = same_of(directory.path(), canonical_child());
    let triple = &first;
    assert!(triple["universe"]["package"].is_string(), "{first}");
    assert!(triple["universe"]["path"].is_array(), "{first}");
    assert!(triple["universe"]["ordinal"].is_u64(), "{first}");
    assert_eq!(
        triple["object_type"],
        json!({
            "owner_effective_type": null, "original": {
                "package": spine::PACKAGE_IDENTITY,
                "node": format!("ix://{}/ConfigVersion", spine::PACKAGE_IDENTITY)
            }
        }),
        "{first}"
    );
    assert!(triple["identity"].is_string(), "{first}");
    assert_eq!(triple["identity"], "6368696c64");
    assert_eq!(same_of(directory.path(), first.clone()), first);
}

/// FR-650-AC-7: an FR-312 `function` selection admits the run value form.
#[test]
#[trace("TC-1706", "FR-650-AC-7")]
fn function_selection_admits_an_identity_reference() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    let identity = same_of(directory.path(), canonical_child());
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": observations(), "selection": {"function": {
            "name": "sameIdentity", "snapshot": "current", "arguments": [
                {"parameter": "a", "value": identity},
                {"parameter": "b", "value": canonical_child()}]}}}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["disposition"]["truth"], true, "{document}");
}

const POPULATION_CLAIMS: &str =
    "function nonempty using v(p: Population<Config::ConfigVersion>[4]): \
    Boolean pure { size(allInstances<Config::ConfigVersion>(p)) > 0 }\n";

fn function_claim(directory: &Path, name: &str, arguments: Value) -> Output {
    canonical_function_claim(directory, name, arguments, None)
}

fn claim_document(output: &Output, exit: i32) -> Value {
    assert_eq!(output.status.code(), Some(exit), "{output:?}");
    serde_json::from_slice(&output.stdout).unwrap()
}

/// The report of the request the CLI just ran, rebuilt as the admitted
/// `ClauseRunRequest` and run in process: its exit and truth.
fn direct_report(directory: &Path) -> (i32, Option<bool>) {
    let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        ..fsl_command::command::RunRequest::new(
            &directory.join("request.json"),
            &mut crate::negotiation::Fr290,
        )
    })
    .unwrap();
    let fsl_command::command::PreparedRun::Clause(prepared) = prepared else {
        panic!("a clause request");
    };
    let report = fsl_replay::spine::run_clause(*prepared.into_request()).unwrap();
    (
        report.disposition.category().exit_code() as i32,
        report.disposition.truth(),
    )
}

/// FR-312-AC-11: a `function` selection accepts FR-181's tagged canonical
/// `reference` form for each Reference argument.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn function_selection_admits_canonical_reference_arguments() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    let same = json!([
        {"parameter": "a", "value": crate::support::canonical_reference::config_version("child")},
        {"parameter": "b", "value": crate::support::canonical_reference::config_version("child")}]);
    let document = claim_document(&function_claim(directory.path(), "sameIdentity", same), 0);
    assert_eq!(document["disposition"]["category"], "success", "{document}");
    assert_eq!(document["disposition"]["truth"], true, "{document}");
    assert_eq!(direct_report(directory.path()), (0, Some(true)));

    let distinct = json!([
        {"parameter": "a", "value": crate::support::canonical_reference::config_version("root")},
        {"parameter": "b", "value": crate::support::canonical_reference::config_version("child")}]);
    let document = claim_document(
        &function_claim(directory.path(), "sameIdentity", distinct),
        10,
    );
    assert_eq!(
        document["disposition"]["category"], "violation",
        "{document}"
    );
    assert_eq!(document["disposition"]["truth"], false, "{document}");
    assert_eq!(direct_report(directory.path()), (10, Some(false)));
}

/// FR-312-AC-11: a Population parameter takes `{"population": P}`
/// resolved in the selected snapshot.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn function_selection_admits_a_population_argument() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), POPULATION_CLAIMS);
    let held = json!([{"parameter": "p", "value": {"population": population()}}]);
    let document = claim_document(&function_claim(directory.path(), "nonempty", held), 0);
    assert_eq!(document["disposition"]["category"], "success", "{document}");
    assert_eq!(document["disposition"]["truth"], true, "{document}");
    assert_eq!(direct_report(directory.path()), (0, Some(true)));
}

/// FR-312-AC-11: a Population the snapshot does not hold refuses at stage
/// `admit` as `invalid_runtime_input`/`wrong-role-mapping`.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn function_selection_refuses_a_population_the_snapshot_does_not_hold() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), POPULATION_CLAIMS);
    let absent = json!([{"parameter": "p", "value": {
        "population": format!("ix://{}/no_such_history", spine::PACKAGE_IDENTITY)}}]);
    let document = claim_document(&function_claim(directory.path(), "nonempty", absent), 20);
    assert_eq!(document["disposition"]["stage"], "admit", "{document}");
    assert_eq!(
        document["disposition"]["refusal"]["code"], "invalid_runtime_input",
        "{document}"
    );
    assert_eq!(
        document["disposition"]["refusal"]["cause"], "wrong-role-mapping",
        "{document}"
    );
    assert!(document["disposition"]["truth"].is_null(), "{document}");
    assert_eq!(direct_report(directory.path()), (20, None));
}

/// FR-312-AC-11: a canonical reference whose identity names no object of
/// the selected snapshot refuses as FR-100's dangling reference.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn function_selection_refuses_a_reference_the_snapshot_does_not_hold() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    let ghost = json!([
        {"parameter": "a", "value": crate::support::canonical_reference::config_version("child")},
        {"parameter": "b", "value": crate::support::canonical_reference::config_version("ghost")}]);
    let document = claim_document(&function_claim(directory.path(), "sameIdentity", ghost), 20);
    assert_eq!(document["disposition"]["stage"], "admit", "{document}");
    assert_eq!(
        document["disposition"]["refusal"]["code"], "dangling_reference",
        "{document}"
    );
    assert_eq!(
        document["disposition"]["refusal"]["cause"], "absent-target-in-complete-population",
        "{document}"
    );
    assert!(document["disposition"]["truth"].is_null(), "{document}");
    assert_eq!(direct_report(directory.path()), (20, None));
}

/// FR-312-AC-11, FR-650 (run request defects): an argument of the wrong kind
/// for its parameter, a reference naming an undeclared type, and a malformed
/// Population selection each refuse with the cause FR-650's defect table
/// names, never a fault.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn function_selection_refuses_mistyped_and_untagged_arguments() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), SAME);
    extend_unit(directory.path(), POPULATION_CLAIMS);
    let mut unknown_type = canonical_child();
    unknown_type["object_type"]["original"]["node"] = json!("ix://elsewhere/Nothing");
    let held = json!({"population": population()});
    let same = |a: Value| {
        json!([
        {"parameter": "a", "value": a}, {"parameter": "b", "value": canonical_child()}])
    };
    let nonempty = |p: Value| json!([{"parameter": "p", "value": p}]);
    for (name, arguments, code, cause) in [
        (
            "sameIdentity",
            same(held.clone()),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "sameIdentity",
            same(json!({"type": "text", "value": "ab"})),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "sameIdentity",
            same(json!({"reference": child()})),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "sameIdentity",
            same(unknown_type),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "nonempty",
            nonempty(canonical_child()),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "nonempty",
            nonempty(json!({"type": "text", "value": "ab"})),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "nonempty",
            nonempty(json!({"type": "population", "population": population()})),
            "invalid_runtime_input",
            "wrong-value-kind",
        ),
        (
            "nonempty",
            nonempty(json!({"populaton": population()})),
            "invalid_runtime_input",
            "unknown-member",
        ),
        (
            "nonempty",
            nonempty(json!({})),
            "invalid_runtime_input",
            "missing-member",
        ),
    ] {
        let document = claim_document(
            &function_claim(directory.path(), name, arguments.clone()),
            20,
        );
        let refusal = &document["disposition"]["refusal"];
        assert_eq!(
            document["disposition"]["stage"], "admit",
            "{arguments}: {document}"
        );
        assert!(
            document["disposition"]["truth"].is_null(),
            "{arguments}: {document}"
        );
        assert_eq!(refusal["code"], code, "{arguments}: {document}");
        assert_eq!(refusal["cause"], cause, "{arguments}: {document}");
    }
}

/// FSpec FR-181's tagged canonical reference to the shop `Order` `key`.
fn shop_reference(key: &str) -> Value {
    let order = json!({
        "package": "example/shop-outcomes",
        "path": ["model", "object_type", "ix://example/shop-outcomes/Order"],
        "ordinal": 0
    });
    let identity: String = key.bytes().map(|byte| format!("{byte:02x}")).collect();
    json!({"type": "reference", "universe": order,
        "object_type": {"owner_effective_type": null, "original": {
            "package": "example/shop-outcomes", "node": "ix://example/shop-outcomes/Order"}},
        "identity": identity})
}

/// Write the shop-outcomes model, rules and snapshot of filament-examples'
/// shop/claim-function-undefined and shop/outcomes-undefined-call into
/// `directory`.
fn write_shop_outcomes(directory: &Path) {
    let order = "ix://example/shop-outcomes/Order";
    let population = |name: &str| {
        json!({
        "identity": format!("ix://example/shop-outcomes/{name}"), "displayName": name,
        "kind": {"module": "example/shop-outcomes", "name": "population"},
        "members": [order], "extent": "closed",
        "origin": {"generated": {"generatorVersion": "1.0.0",
            "generatorIdentity": format!("ix://example/shop-outcomes/{name}"),
            "inputIdentities": [format!("ix://example/shop-outcomes/{name}")]}}})
    };
    let construct = |name: &str, meaning: &str| {
        json!({
        "kind": {"module": "example/shop-outcomes", "name": name},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {}, "meaning": meaning}})
    };
    let model = json!({
        "contractVersion": "2.0.0", "canonicalization": {"algorithm": "rfc8785-v1"},
        "source": {"identity": "ix://example/shop-outcomes/spec", "version": "1.0.0",
            "dialect": "spec-bundle"},
        "package": {"identity": "example/shop-outcomes", "version": "1.0.0",
            "mappingVersions": [], "profileVersions": []},
        "occurrences": [], "extensions": [],
        "constructs": [
            construct("object_type", "filament.meaning.model.object-type/v1"),
            construct("population", "filament.meaning.model.population/v1")],
        "types": [{"identity": order, "displayName": "Order",
            "kind": {"module": "example/shop-outcomes", "name": "object_type"},
            "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
            "supertypes": [], "fields": [], "operations": [],
            "origin": {"generated": {"generatorIdentity": order, "generatorVersion": "1.0.0",
                "inputIdentities": [order]}}}],
        "populations": [population("orders"), population("lookupTargets")]});
    let snapshot = json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "example",
            "identity": "ix://example/shop-outcomes/data/outcomes-undefined-call"},
        "model": {"identity": "example/shop-outcomes"},
        "observation": "current", "anchor": {"kind": "handler", "name": "query"},
        "populations": [
            {"population": "ix://example/shop-outcomes/orders", "complete": true, "objects": []},
            {"population": "ix://example/shop-outcomes/lookupTargets", "complete": true,
                "objects": [{"key": "target", "type": order, "fields": {}}]}]});
    let rules = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model Shop = \"example/shop-outcomes\";\n\
        function undefinedClaim using v(p: Population<Shop::Order>[0], r: Shop::Order): \
        Boolean pure { lookup<Shop::Order>(p, r) absent undefined = r }\n\
        function missingOrder using v(p: Population<Shop::Order>[0], r: Shop::Order): \
        Shop::Order pure { lookup<Shop::Order>(p, r) absent undefined }\n";
    std::fs::write(
        directory.join("model.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    std::fs::write(
        directory.join("data.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    std::fs::write(directory.join("rules.fsl"), rules).unwrap();
}

fn shop_request(directory: &Path, member: &str, body: Value) -> Output {
    let source = |file: &str, identity: &str| {
        json!({"file": file, "authority": "example",
        "identity": identity, "document": "shop", "formal_revision": 1})
    };
    let mut inner = json!({
        "models": [{"format": "semantic-ir/2.0.0",
            "source": source("model.json", "example/shop-outcomes/model")}],
        "program": {"source": source("rules.fsl", "example:shop/claim-functions")}});
    inner[member] = body;
    std::fs::write(
        directory.join("request.json"),
        serde_json::to_vec(&json!({"format": "native-run/1", "request": inner})).unwrap(),
    )
    .unwrap();
    run_file(&directory.join("request.json"))
}

/// QSL-2882: filament-examples' shop/claim-function-undefined and
/// shop/outcomes-undefined-call with their Population and Reference
/// arguments in the typed forms. `lookup` finds `target` in no member of the
/// selected empty population, so the claim is refuted (exit 10) and the call
/// refuses nothing.
#[test]
#[trace("TC-1706", "FR-312-AC-11")]
fn shop_undefined_lookup_requests_run_with_typed_arguments() {
    let directory = tempfile::tempdir().unwrap();
    write_shop_outcomes(directory.path());
    let arguments = json!([
        {"parameter": "p", "value": {"population": "ix://example/shop-outcomes/orders"}},
        {"parameter": "r", "value": shop_reference("target")}]);
    let output = shop_request(
        directory.path(),
        "clause",
        json!({
        "selection": {"function": {"name": "undefinedClaim", "arguments": arguments,
            "snapshot": "current"}},
        "observations": {"current": "data.json"}}),
    );
    let document = claim_document(&output, 10);
    assert_eq!(
        document["disposition"]["category"], "violation",
        "{document}"
    );
    assert_eq!(document["disposition"]["truth"], false, "{document}");
    assert_eq!(direct_report(directory.path()), (10, Some(false)));

    let output = shop_request(
        directory.path(),
        "call",
        json!({
        "function": "missingOrder", "snapshot": "data.json", "arguments": arguments}),
    );
    assert_eq!(output.status.code(), Some(10), "{output:?}");
}

/// Function selections still require a current snapshot; FR-652's item
/// admission of pre/post snapshots does not change FR-312's function reader.
#[test]
#[trace("FR-312-AC-4")]
fn function_selection_requires_a_current_snapshot() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    spine::write(directory.path(), Case::Unchanged).unwrap();
    extend_unit(
        directory.path(),
        "function snapshotControl using v(): Boolean pure { true }\n",
    );
    for (key, file) in [
        ("current", "spine-snapshot.json"),
        ("pre", "spine-pre-snapshot.json"),
        ("post", "spine-post-snapshot.json"),
        ("invocation", "spine-invocation.json"),
    ] {
        let output = request(
            directory.path(),
            "clause",
            json!({"observations": {key: file}, "selection": {"function": {
                "name": "snapshotControl", "snapshot": key, "arguments": []}}}),
        );
        if key == "current" {
            assert_eq!(output.status.code(), Some(0), "{output:?}");
            let document: Value = serde_json::from_slice(&output.stdout).unwrap();
            assert_eq!(document["disposition"]["truth"], true, "{document}");
        } else {
            assert_request_refusal(&output, "snapshot");
        }
    }
}

fn canonical_function_claim(
    directory: &Path,
    name: &str,
    arguments: Value,
    supplied: Option<Value>,
) -> Output {
    request_with_supplied(
        directory,
        "clause",
        json!({
            "observations": observations(), "selection": {"function": {
                "name": name, "snapshot": "current", "arguments": arguments
            }}
        }),
        supplied,
    )
}

const CANONICAL_CLAIMS: &str = "function short using v(t: Text[0, 8; nfc]): Boolean pure { size(t) < 3 }\n\
    function bothShort using v(a: Text[0, 8; nfc], b: Text[0, 8; nfc]): Boolean pure { size(a) < 3 and size(b) < 3 }\n\
    function positive using v(n: Integer): Boolean pure { n > 0 }\n";

#[test]
#[trace("FR-650-AC-7", "FR-650-AC-9", "FR-650-AC-15")]
fn canonical_function_selection_authenticates_references_and_scalar_kinds() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), CANONICAL_CLAIMS);
    let good = canonical_function_claim(
        directory.path(),
        "short",
        json!([
            {"parameter": "t", "value": {"type": "text", "value": "ab"}}
        ]),
        None,
    );
    assert_eq!(good.status.code(), Some(0), "{good:?}");
    let document: Value = serde_json::from_slice(&good.stdout).unwrap();
    assert_eq!(document["disposition"]["truth"], true, "{document}");

    let mut foreign = canonical_child();
    foreign["universe"] =
        json!({"package": "other/package", "path": ["ConfigVersion"], "ordinal": 0});
    let mut malformed = canonical_child();
    malformed["universe"] = json!("0".repeat(64));
    for (name, arguments, code, cause, path) in [
        (
            "sameIdentity",
            json!([
                {"parameter": "a", "value": foreign}, {"parameter": "b", "value": canonical_child()}
            ]),
            "foreign_reference",
            "foreign-universe",
            "/universe",
        ),
        (
            "sameIdentity",
            json!([
                {"parameter": "a", "value": malformed}, {"parameter": "b", "value": canonical_child()}
            ]),
            "invalid_runtime_input",
            "wrong-value-kind",
            "/universe",
        ),
        (
            "short",
            json!([
                {"parameter": "t", "value": {"type": "integer", "value": "1"}}
            ]),
            "invalid_runtime_input",
            "wrong-value-kind",
            "",
        ),
    ] {
        let output = canonical_function_claim(directory.path(), name, arguments, None);
        assert_eq!(output.status.code(), Some(20), "{output:?}");
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert!(document["disposition"]["truth"].is_null(), "{document}");
        let refusal = &document["disposition"]["refusal"];
        assert_eq!(refusal["code"], code, "{document}");
        assert_eq!(refusal["cause"], cause, "{document}");
        assert_eq!(refusal["fields"]["path"], path, "{document}");
    }
}

#[test]
#[trace("FR-650-AC-7", "FR-650-AC-19")]
fn canonical_function_selection_refuses_native_argument_shortcuts() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), CANONICAL_CLAIMS);
    let bare = canonical_function_claim(
        directory.path(),
        "positive",
        json!([
            {"parameter": "n", "value": 1}
        ]),
        None,
    );
    assert_eq!(bare.status.code(), Some(20), "{bare:?}");
    assert!(bare.stdout.is_empty());
    let failure: Value = serde_json::from_slice(&bare.stderr).unwrap();
    assert_eq!(failure["code"], "invalid-request", "{failure}");
    assert_eq!(failure["stage"], "request", "{failure}");
    for (name, arguments) in [
        (
            "positive",
            json!([{"parameter": "n", "value": {"integer": "1"}}]),
        ),
        (
            "sameIdentity",
            json!([
                {"parameter": "a", "value": {"reference": child()}},
                {"parameter": "b", "value": canonical_child()}
            ]),
        ),
    ] {
        let output = canonical_function_claim(directory.path(), name, arguments, None);
        assert_eq!(output.status.code(), Some(20), "{output:?}");
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            document["disposition"]["refusal"]["code"], "invalid_runtime_input",
            "{document}"
        );
        assert_eq!(
            document["disposition"]["refusal"]["cause"], "wrong-value-kind",
            "{document}"
        );
        assert!(document["disposition"]["truth"].is_null(), "{document}");
    }
    let canonical = canonical_function_claim(
        directory.path(),
        "positive",
        json!([
            {"parameter": "n", "value": {"type": "integer", "value": "1"}}
        ]),
        None,
    );
    assert_eq!(canonical.status.code(), Some(0), "{canonical:?}");
}

#[test]
#[trace("FR-650-AC-7")]
fn canonical_function_selection_retains_the_prepared_cancellation_handle() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(directory.path(), CANONICAL_CLAIMS);
    let output = canonical_function_claim(
        directory.path(),
        "short",
        json!([
            {"parameter": "t", "value": {"type": "text", "value": "ab"}}
        ]),
        None,
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        ..fsl_command::command::RunRequest::new(
            &directory.path().join("request.json"),
            &mut crate::negotiation::Fr290,
        )
    })
    .unwrap();
    let fsl_command::command::PreparedRun::Clause(prepared) = prepared else {
        panic!("a clause request");
    };
    let request = *prepared.into_request();
    assert!(matches!(
        &request.selection,
        fsl_replay_spine::spine::ClauseRunSelection::CanonicalFunction { .. }
    ));
    request
        .cancel
        .cancel(filament_exact::CancelCause::Requested);
    let report = fsl_replay::spine::run_clause(request).unwrap();
    assert_eq!(report.disposition.category().exit_code(), 22);
    assert!(report.disposition.truth().is_none());
    let fsl_replay::spine::ClauseDisposition::ArgumentRefusal(refusal) = &report.disposition else {
        panic!("original cancellation refusal");
    };
    assert_eq!(
        refusal.cancel_cause(),
        Some(filament_exact::CancelCause::Requested)
    );
}
/// FR-651-AC-4: the most severe item decides the exit, and each item's
/// live-occurrence bound is applied to that item.
#[test]
#[trace("TC-1711", "FR-651-AC-4")]
fn items_take_the_most_severe_exit_and_their_own_live_occurrence_bounds() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function seven using v(): Int[0, 9] pure { 7 }\n",
    );
    let seven_stopped = json!({"call": {"function": "seven", "arguments": [],
        "evaluation": {"live_occurrences": 0}}});
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(),
            "selections": [parent_order("violating", child()), seven_stopped]}),
    );
    assert_eq!(output.status.code(), Some(22), "{output:?}");
    let document = items_document(&output);
    assert_eq!(
        document["items"][1]["result"]["outcome"]["kind"],
        "incomplete"
    );
    assert_eq!(document["category"], "incomplete");
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(),
        "selections": [
            {"call": {"function": "seven", "arguments": [],
                "evaluation": {"live_occurrences": 1000}}},
            {"call": {"function": "seven", "arguments": [],
                "evaluation": {"live_occurrences": 1000}}}
        ]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document = items_document(&output);
    for item in document["items"].as_array().unwrap() {
        assert_eq!(item["result"]["outcome"]["kind"], "completed", "{item}");
    }
}

/// FR-651-AC-4: the exact per-item live-occurrence limit completes `seven`
/// in two identical items, and one occurrence fewer stops each item. The
/// threshold is found by bisecting requests containing one item.
#[test]
#[trace("TC-1711", "FR-651-AC-4")]
fn items_complete_with_exactly_the_per_item_live_occurrence_limit() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function seven using v(): Int[0, 9] pure { 7 }\n",
    );
    let seven = |live_occurrences| {
        json!({"call": {"function": "seven", "arguments": [],
        "evaluation": {"live_occurrences": live_occurrences}}})
    };
    let kinds = |selections: Vec<Value>| {
        let output = request(
            directory.path(),
            "items",
            json!({"observations": observations(), "selections": selections}),
        );
        let document = items_document(&output);
        document["items"]
            .as_array()
            .unwrap()
            .iter()
            .map(|item| {
                item["result"]["outcome"]["kind"]
                    .as_str()
                    .unwrap()
                    .to_owned()
            })
            .collect::<Vec<_>>()
    };
    let one_completes = |bound: u64| kinds(vec![seven(bound)]) == ["completed"];
    let (mut stops, mut completes_at) = (0_u64, 1000_u64);
    assert!(!one_completes(stops), "zero live occurrences stop the call");
    assert!(
        one_completes(completes_at),
        "a thousand live occurrences complete it"
    );
    while completes_at - stops > 1 {
        let middle = stops + (completes_at - stops) / 2;
        if one_completes(middle) {
            completes_at = middle;
        } else {
            stops = middle;
        }
    }
    let just_enough = completes_at;
    assert!(just_enough > 0);
    let twice = vec![seven(just_enough), seven(just_enough)];
    assert_eq!(
        kinds(twice.clone()),
        ["completed", "completed"],
        "each item has its own live-occurrence bound of {just_enough}"
    );
    let short = kinds(vec![seven(just_enough - 1), seven(just_enough - 1)]);
    assert_eq!(short[0], "incomplete", "{short:?}");
    assert_eq!(short[1], "incomplete", "{short:?}");
}

/// FR-652-AC-1: a `context` selection is read and reaches FR-106 admission,
/// which refuses an object invariant selected by `Context` (FR-106-AC-46).
#[test]
#[trace("TC-1714", "FR-652-AC-1")]
fn context_selection_matches_in_process_for_pre_and_post() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::ForbiddenParent).unwrap();
    for side in ["pre", "post"] {
        let output = request(
            directory.path(),
            "clause",
            json!({"observations": {"i": "spine-invocation.json",
                "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}, "selection":
                {"context": {"name": "ParentOrder", "invocation": "i", "side": side}}}),
        );
        let in_process_request =
            fsl_command::command::read_clause_run_request(&directory.path().join("request.json"))
                .expect("context request decodes for in-process parity");
        let cancel = in_process_request.cancel.clone();
        let (report, selection) = fsl_replay_clause::spine::clause::run_clause_retaining_selection(
            in_process_request,
            &cancel,
        )
        .expect("context request is non-empty");
        let in_process = fsl_replay::spine::write_clause_run_result_for(&report, Some(&selection))
            .expect("in-process result serializes");
        let command_document: Value = serde_json::from_slice(&output.stdout).unwrap();
        let direct_document: Value = serde_json::from_slice(&in_process).unwrap();
        assert_eq!(
            command_document, direct_document,
            "{side}: command/direct parity"
        );
        assert_eq!(output.status.code(), Some(20), "{side}: {output:?}");
        let document: Value = serde_json::from_slice(&output.stdout).unwrap_or_else(|_| {
            panic!(
                "{side}: no clause-run document: {}",
                String::from_utf8_lossy(&output.stderr)
            )
        });
        assert_eq!(document["format"], "native-run-result/2", "{document}");
        assert_eq!(document["disposition"]["stage"], "admit", "{document}");
        assert!(
            document.to_string().contains("wrong-observation"),
            "{document}"
        );
    }
}

/// FR-652-AC-1: state-machine context succeeds on both invocation sides and
/// refuses a post-side change outside the operation frame.
#[test]
#[trace("TC-1045", "FR-652-AC-1", "FR-106-AC-46")]
fn state_machine_context_runs_pre_post_and_checks_post_frame() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Unchanged).unwrap();
    config_version_context::add_context_fixture(
        directory.path(),
        "spine-unit.native",
        spine::PACKAGE_IDENTITY,
    );
    for side in ["pre", "post"] {
        let output = request(
            directory.path(),
            "clause",
            json!({"observations": {"i": "spine-invocation.json",
                "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}, "selection":
                {"context": {"name": "Consistent", "invocation": "i", "side": side}}}),
        );
        assert_eq!(output.status.code(), Some(0), "{side}: {output:?}");
        let document: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(document["format"], "native-run-result/2", "{document}");
        assert_eq!(
            document["disposition"]["category"], "success",
            "{side}: {document}"
        );
        assert_eq!(document["disposition"]["truth"], true, "{side}: {document}");
        let in_process_request =
            fsl_command::command::read_clause_run_request(&directory.path().join("request.json"))
                .expect("the state-machine context request decodes");
        let cancel = in_process_request.cancel.clone();
        let (report, selection) = fsl_replay_clause::spine::clause::run_clause_retaining_selection(
            in_process_request,
            &cancel,
        )
        .expect("the context run is non-empty");
        let in_process = fsl_replay::spine::write_clause_run_result_for(&report, Some(&selection))
            .expect("the in-process context result serializes");
        let direct: Value = serde_json::from_slice(&in_process).unwrap();
        assert_eq!(document, direct, "{side}: command/direct parity");
    }

    let post_path = directory.path().join("spine-post-snapshot.json");
    let mut post: Value = serde_json::from_slice(&std::fs::read(&post_path).unwrap()).unwrap();
    post["contexts"][0]["fields"]["cancelled"] = json!({"boolean": true});
    std::fs::write(&post_path, serde_json::to_vec(&post).unwrap()).unwrap();
    let output = request(
        directory.path(),
        "clause",
        json!({"observations": {"i": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}, "selection":
            {"context": {"name": "Consistent", "invocation": "i", "side": "post"}}}),
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let document: Value = serde_json::from_slice(&output.stdout).unwrap();
    assert_eq!(document["disposition"]["stage"], "admit", "{document}");
    assert_eq!(
        document["disposition"]["refusal"]["code"], "frame_violation",
        "{document}"
    );
    assert_eq!(
        document["disposition"]["refusal"]["cause"], "unauthorized-change",
        "{document}"
    );
}

/// FR-106-AC-48: `ValueInvariants` admits one current snapshot, reachable
/// through FR-652's `value_invariants` selection.
#[test]
#[trace("TC-1051", "FR-106-AC-48")]
fn value_invariants_admits_a_current_snapshot() {
    let directory = tempfile::tempdir().unwrap();
    let output = crate::value_invariants_run::invocation_selection(directory.path(), 7, false);
    let document = items_document(&output);
    assert_eq!(output.status.code(), Some(10), "{output:?}");
    assert_eq!(document["category"], "violation", "{document}");
}

/// FR-651-AC-1 and FR-652-AC-3: calls and value invariants use the same
/// admitted program compilation in one mixed request.
#[test]
#[trace("TC-1708", "FR-651-AC-1", "FR-652-AC-3")]
fn mixed_call_and_value_invariants_share_one_items_request() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function scalarItem using v(): Boolean pure { true }\n",
    );
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"call": {"function": "scalarItem", "arguments": []}},
            {"value_invariants": {"snapshot": "current"}}
        ]}),
    );
    assert_eq!(output.status.code(), Some(10), "{output:?}");
    let document = items_document(&output);
    assert_eq!(document["items"].as_array().unwrap().len(), 3, "{document}");
    assert_eq!(
        document["items"][0]["result"]["format"],
        "spine-run-result/1"
    );
    assert_eq!(
        document["items"][0]["result"]["outcome"]["kind"],
        "completed"
    );
    assert_eq!(document["items"][1]["selection"], 1);
    assert_eq!(document["items"][2]["selection"], 1);
    let mut categories = Vec::new();
    for item in document["items"].as_array().unwrap().iter().skip(1) {
        assert_eq!(item["result"]["format"], "native-run-result/2", "{item}");
        categories.push(item["result"]["disposition"]["category"].as_str().unwrap());
    }
    assert_eq!(categories, ["success", "violation"]);
    assert_eq!(document["category"], "violation");
}

/// FR-960-AC-1: a call item retains and settles its requirements selection
/// after the shared compilation used by the items request.
#[test]
#[trace("TC-2700", "FR-960-AC-1")]
fn call_item_settles_requirements_from_its_shared_compilation() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    extend_unit(
        directory.path(),
        "function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }\n",
    );
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            {"call": {"function": "sq", "arguments": [
                {"parameter": "x", "value": {"type": "integer", "value": "3"}}
            ], "requirements": {}}}
        ]}),
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let document = items_document(&output);
    let result = &document["items"][0]["result"];
    assert_eq!(result["outcome"]["kind"], "completed", "{result}");
    assert_eq!(
        result["requirements"].as_array().unwrap().len(),
        3,
        "{result}"
    );
    assert!(result["registry"].is_array(), "{result}");
}

/// FSpec FR-550-AC-3: items settle independently and the overall category
/// is the most severe.
#[test]
#[trace("FSpec-TC-1202", "FSpec-FR-550-AC-3")]
fn fspec_items_settle_independently() {
    let directory = tempfile::tempdir().unwrap();
    write_cases(directory.path());
    let output = request(
        directory.path(),
        "items",
        json!({"observations": observations(), "selections": [
            parent_order("current", child()),
            parent_order("current", json!({"population": population(), "key": "ghost"})),
            parent_order("current", child()),
        ]}),
    );
    let document = items_document(&output);
    assert_eq!(
        document["items"][0]["result"],
        document["items"][2]["result"]
    );
    assert_eq!(
        document["items"][1]["result"]["disposition"]["category"],
        "refusal"
    );
    assert_eq!(document["category"], "refusal");
}
