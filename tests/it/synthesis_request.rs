// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1036 (TC-3016) and FR-1037 (TC-3017): a `synthesis` declaration is
//! emitted as one `claim`/`synthesis_request` node (FSpec FR-322
//! "Synthesis-request nodes"), and the run request's one `synthesis` member
//! selects a declaration by its declared name and runs a value synthesis,
//! writing the `filament.synthesis-outcome/v1` document (FSpec FR-823).

use std::collections::BTreeMap;

use fsl_command::command::RequestOverrides;
use fsl_foundation::{AccountingSetting, Setting, SourceIdentity};
use fsl_replay::spine::DependencyInput;
use ix_trace_rs::trace;
use serde_json::value::RawValue;
use serde_json::{json, Value};

use crate::support::config_version_spine::{spine, Case};
use crate::support::front_end::emitted;

const VALUE_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n";

const MODEL_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.model.complete/v1\";\n\
     model Config = \"example/config-version\";\n";

fn pick(block: &str, objective: &str) -> String {
    format!(
        "{VALUE_HEADER}type Digit = Int[0, 9];\n\
         synthesis Pick using v grammar Digit domain Digit {objective} satisfies {{ {block} }};\n"
    )
}

/// The emitted package of `unit` as JSON.
fn package(unit: &str, packages: &fsl_semantics::model::intake::ModelPackageInput) -> Value {
    let emission = emitted(
        SourceIdentity::new("test", "synthesis-request"),
        "unit.native",
        unit.as_bytes(),
        packages,
        &DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("the unit compiles and emits: {refusal:?}"));
    serde_json::from_slice(emission.package().bytes()).expect("a JSON package")
}

/// The emitted package bytes of `unit`.
fn package_bytes(
    unit: &str,
    packages: &fsl_semantics::model::intake::ModelPackageInput,
) -> Vec<u8> {
    emitted(
        SourceIdentity::new("test", "synthesis-request"),
        "unit.native",
        unit.as_bytes(),
        packages,
        &DependencyInput::default(),
    )
    .unwrap_or_else(|refusal| panic!("the unit compiles and emits: {refusal:?}"))
    .package()
    .bytes()
    .to_vec()
}

/// The package's `claim`/`synthesis_request` nodes.
fn synthesis_nodes(wire: &Value) -> Vec<&Value> {
    wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("a node list")
        .iter()
        .filter(|node| node["node_tag"] == "claim" && node["semantic_form"] == "synthesis_request")
        .collect()
}

/// The body binding names of `node`, in order.
fn binding_names(node: &Value) -> Vec<&str> {
    node["body"]["members"]
        .as_array()
        .expect("an aggregate body")
        .iter()
        .filter_map(|member| member["name"].as_str())
        .collect()
}

fn binding<'a>(node: &'a Value, name: &str) -> &'a Value {
    node["body"]["members"]
        .as_array()
        .expect("an aggregate body")
        .iter()
        .find(|member| member["name"] == name)
        .unwrap_or_else(|| panic!("binding {name}: {node}"))
}

/// FR-1036-AC-1, FSpec FR-322-AC-467: `Pick` is one declared
/// `synthesis_request` node with the six bindings and one `claim_names` row.
#[test]
#[trace("TC-3016", "FR-1036-AC-1")]
#[trace("FSpec-TC-2037", "FSpec-FR-322-AC-467")]
fn a_value_synthesis_is_one_synthesis_request_node() {
    let wire = package(&pick("Pick * Pick = 49", ""), &Default::default());
    let nodes = synthesis_nodes(&wire);
    assert_eq!(nodes.len(), 1, "{wire}");
    let node = nodes[0];
    assert_eq!(node["node_id"]["path"], json!(["Pick"]), "{node}");
    assert_eq!(
        binding_names(node),
        [
            "grammar",
            "domain",
            "candidate",
            "objective",
            "satisfies",
            "symmetry"
        ],
        "{node}"
    );
    assert_eq!(
        binding(node, "grammar")["value"],
        binding(node, "domain")["value"],
        "{node}"
    );
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let target = |name: &str| {
        let reference = &binding(node, name)["value"]["target"];
        nodes
            .iter()
            .find(|candidate| &candidate["node_id"] == reference)
            .unwrap_or_else(|| panic!("{name} resolves: {node}"))
    };
    // `Digit` is `Int[0, 9]`: both names are the one integer-range node S3
    // resolved, not a node minted for the declaration.
    for name in ["grammar", "domain"] {
        assert_eq!(target(name)["node_tag"], "bounded_domain", "{node}");
        assert_eq!(target(name)["semantic_form"], "integer_range", "{node}");
    }
    // The candidate is the `value`/`parameter` node of the declaration's own
    // name; a binder is referenced by its id and is not a graph node.
    assert!(
        binding(node, "candidate")["value"]["target"]["path"]
            .as_array()
            .is_some_and(|path| path.contains(&json!("parameter"))
                && path.contains(&json!("Pick"))),
        "the candidate parameter is named for the declaration: {node}"
    );
    assert_eq!(
        binding(node, "objective")["value"]["members"],
        json!([]),
        "{node}"
    );
    assert_eq!(
        binding(node, "symmetry")["value"]["value"],
        "identity",
        "{node}"
    );
    let rows = wire["claim_names"].as_array().expect("claim_names rows");
    assert_eq!(
        rows.iter().filter(|row| row["name"] == "Pick").count(),
        1,
        "{wire}"
    );
    let objective = package(&pick("Pick >= 3", "minimize Pick"), &Default::default());
    let node = synthesis_nodes(&objective)[0];
    let members = &binding(node, "objective")["value"]["members"];
    assert_eq!(members[0]["value"]["value"], "minimize", "{node}");
    assert_eq!(members[2]["value"]["value"], "Pick", "{node}");
}

/// FR-1036-AC-2: a plan synthesis's node names the object type as `grammar`
/// and the length range as `domain`, types its candidate by the generated plan record,
/// and the strict reader reads the declaration back as a plan synthesis.
#[test]
#[trace("TC-3016", "FR-1036-AC-2")]
fn a_plan_synthesis_node_names_the_object_type_and_the_lengths() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let document = std::fs::read(directory.path().join("spine-model.semantic-ir.json")).unwrap();
    let packages =
        fsl_model_intake::package_input([document.as_slice()]).expect("the spine model admits");
    let unit = format!(
        "{}type Lengths = Int[0, 3];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         satisfies {{ Reach.length >= 0 }};\n",
        MODEL_HEADER.replace(
            "filament.model.complete/v1",
            "filament.temporal.infinite-trace/v1"
        )
    );
    let bytes = package_bytes(&unit, &packages);
    let mut wire: Value = serde_json::from_slice(&bytes).expect("a JSON package");
    fsl_package::wire_id::resolve_operand_slots(&mut wire).expect("operand slots resolve");
    let node = synthesis_nodes(&wire)[0];
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let target = |name: &str| {
        let reference = &binding(node, name)["value"]["target"];
        nodes
            .iter()
            .find(|candidate| &candidate["node_id"] == reference)
            .unwrap_or_else(|| panic!("{name} resolves: {node}"))
    };
    assert_eq!(target("grammar")["node_tag"], "model", "{node}");
    assert_eq!(target("grammar")["semantic_form"], "object_type", "{node}");
    assert_eq!(target("domain")["semantic_form"], "integer_range", "{node}");
    // The binder is referenced by id, not a graph node: it is a
    // `value`/`parameter` named for the declaration.
    let candidate = &binding(node, "candidate")["value"]["target"];
    let path = candidate["path"].as_array().expect("a path");
    assert!(
        path.contains(&json!("parameter")) && path.contains(&json!("Reach")),
        "the candidate is the declaration's own parameter: {candidate}"
    );
    assert!(
        !binding(node, "satisfies")["value"].is_null(),
        "the block is a node: {node}"
    );
    assert_eq!(
        binding(node, "objective")["value"]["members"],
        json!([]),
        "{node}"
    );

    let admitted = fsl_package::admit_checked_package(
        &bytes,
        &packages,
        fsl_package::V2ReadLimits::bounded(fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT),
    )
    .expect("the reader admits the package");
    let row = admitted
        .claim_names()
        .unwrap_or_default()
        .iter()
        .find(|row| row.name.as_ref() == "Reach")
        .expect("Reach has a claim-name row");
    assert!(
        fsl_package::is_plan_synthesis(&admitted, &row.declaration),
        "the reader reads the object type as the grammar"
    );
}

/// FR-1036-AC-1/2: the candidate reference names the declaration's own
/// parameter key. It is a structural binder key, not a graph row; for the
/// plan form the admitted reader classifies it as a plan synthesis.
#[test]
#[trace("TC-3016", "FR-1036-AC-1", "FR-1036-AC-2")]
fn the_candidate_reference_names_its_typed_parameter_key() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let document = std::fs::read(directory.path().join("spine-model.semantic-ir.json")).unwrap();
    let packages =
        fsl_model_intake::package_input([document.as_slice()]).expect("the spine model admits");
    let plan = format!(
        "{MODEL_HEADER}type Lengths = Int[0, 3];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         satisfies {{ Reach = Reach }};\n"
    );
    for (unit, packages, name, plan_synthesis) in [
        (
            pick("Pick * Pick = 49", ""),
            Default::default(),
            "Pick",
            false,
        ),
        (plan, packages, "Reach", true),
    ] {
        let wire = package(&unit, &packages);
        let node = synthesis_nodes(&wire)[0];
        let candidate = &binding(node, "candidate")["value"]["target"];
        let path = candidate["path"].as_array().expect("a candidate key path");
        assert!(
            path.contains(&json!("parameter")) && path.contains(&json!(name)),
            "the candidate names its declaration's parameter: {candidate}"
        );
        if plan_synthesis {
            let bytes = serde_json::to_vec(&wire).unwrap();
            let admitted = fsl_package::admit_checked_package(
                &bytes,
                &packages,
                fsl_package::V2ReadLimits::bounded(
                    fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT,
                ),
            )
            .expect("the plan package admits");
            let row = admitted
                .claim_names()
                .unwrap_or_default()
                .iter()
                .find(|row| row.name.as_ref() == name)
                .expect("the claim name resolves");
            assert!(
                fsl_package::is_plan_synthesis(&admitted, &row.declaration),
                "the candidate is read with the generated plan-record type"
            );
        }
    }
}

// ---- FR-1037: the run request's `synthesis` member ----------------------

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:w60:{file}"),
        "document": "W60", "formal_revision": 1})
}

/// Runs `unit` through the command adapter with `synthesis` as the
/// request's `synthesis` member, returning its exit code and document.
fn run(unit: &str, synthesis: Value) -> (u8, Value) {
    run_with(unit, json!({"synthesis": synthesis}))
}

/// Runs `unit` with `members` added to the request beside its program.
fn run_with(unit: &str, members: Value) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let mut request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [], "program": {"source": source("unit.native")}}});
    for (name, member) in members.as_object().unwrap() {
        request["request"][name] = member.clone();
    }
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

/// Read the public lifecycle refusal rather than the helper's legacy bare cause value.
fn synthesis_refusal_document(unit: Option<&str>, member: Value, package: bool) -> (u8, Value) {
    let directory = tempfile::tempdir().expect("request directory");
    let mut request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [], "synthesis": member,
    }});
    if package {
        std::fs::write(
            directory.path().join("unit.native"),
            unit.expect("package source"),
        )
        .expect("program file");
        let compile = json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
            "models": [], "program": {"source": source("unit.native")},
            "output": {"package": "package.json"},
            "handoff": {"directory": "handoff", "package_name": "w60-unit",
                "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}
        }});
        let path = directory.path().join("compile.json");
        std::fs::write(&path, serde_json::to_vec(&compile).expect("compile JSON"))
            .expect("compile request file");
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .expect("the original equality handoff compiles");
        std::fs::remove_file(directory.path().join("unit.native")).expect("remove source");
        request["request"]["package"] =
            json!({"file": "package.json", "equality": "handoff/equality.json"});
    } else {
        if let Some(unit) = unit {
            std::fs::write(directory.path().join("unit.native"), unit).expect("program file");
        }
        request["request"]["program"] = json!({"source": source("unit.native")});
    }
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).expect("request JSON"))
        .expect("request file");
    let error = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .expect_err("the request is refused");
    let document = error.outcome_document();
    (
        error.category().exit_code(),
        serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document)
                .expect("native outcome bytes"),
        )
        .expect("native outcome JSON"),
    )
}

#[test]
#[trace("FR-1037-AC-3")]
fn native_synthesis_selection_refusal_retains_completed_package_stage() {
    let unit = pick("Pick * Pick = 49", "");
    let expected = json!({
        "format": "filament-outcome/2","accounting_policy":"filament.value.accounting/v2", "operation": "execute", "last_stage": "S5",
        "category": "refusal", "items": [], "artifacts": [], "result": null,
        "diagnostics": [{
            "cause": "missing-name", "code": "missing_declaration",
            "details": {"path": "/request/synthesis/declaration"},
            "hint": "Declare the name or import the package that declares it.",
            "locus": null,
            "message": "invalid synthesis request member /request/synthesis/declaration: missing-name: no synthesis declaration has this name"
        }]
    });
    for package in [false, true] {
        let (exit, document) =
            synthesis_refusal_document(Some(&unit), json!({"declaration": "Nope"}), package);
        assert_eq!(exit, 20, "package={package}: {document}");
        assert_eq!(document, expected, "package={package}");
    }
}

#[test]
#[trace("FR-1037-AC-3")]
fn v1_run_019_refusal_packet_matches_the_native_outcome() {
    let directory = tempfile::tempdir().expect("request directory");
    for (name, bytes) in [
        (
            "run-019.native",
            include_bytes!(
                "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019.native"
            )
            .as_slice(),
        ),
        (
            "run-019-refusal-run.json",
            include_bytes!(
                "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019-refusal-run.json"
            )
            .as_slice(),
        ),
    ] {
        std::fs::write(directory.path().join(name), bytes)
            .unwrap_or_else(|error| panic!("write packet file {name}: {error}"));
    }
    let expected_packet: Value = serde_json::from_slice(include_bytes!(
        "../../fsl-conformance/tests/fixtures/specialized_runtime/run-019-expected.json"
    ))
    .expect("the packet expected document is JSON");
    let request = directory.path().join("run-019-refusal-run.json");
    let error = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &request,
        &crate::negotiation::Fr290,
    ))
    .expect_err("V1-RUN-019 selects an undeclared synthesis declaration");
    let actual = error.outcome_document();
    let actual: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&actual)
            .expect("native outcome serializes"),
    )
    .expect("native outcome is JSON");
    assert_eq!(error.category().exit_code(), 20, "{actual}");
    assert_eq!(actual, expected_packet["refusal"]["value"]);
}

#[test]
#[trace("FR-1037-AC-3", "FR-1037-AC-4")]
fn early_synthesis_decoder_refusal_keeps_no_reached_stage() {
    let (exit, document) = synthesis_refusal_document(
        None,
        json!({"declaration": "Nope", "limits": {"max_candidates": 0}}),
        false,
    );
    assert_eq!(exit, 20, "{document}");
    assert_eq!(document["last_stage"], Value::Null);
    assert_eq!(document["operation"], "execute");
    assert_eq!(document["category"], "refusal");
    assert_eq!(document["items"], json!([]));
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid_runtime_input");
    assert_eq!(diagnostic["cause"], "invalid-value");
    assert_eq!(
        diagnostic["details"]["path"],
        "/request/synthesis/limits/max_candidates"
    );
    assert_eq!(diagnostic["message"], "invalid synthesis request member /request/synthesis/limits/max_candidates: invalid-value: expected a positive integer");
    assert_eq!(diagnostic["locus"], Value::Null);
}

#[test]
#[trace("FR-1037-AC-2", "FR-1037-AC-4")]
fn native_value_synthesis_late_member_refusal_retains_package_stage() {
    let unit = pick("Pick * Pick = 49", "");
    let expected = json!({
        "format": "filament-outcome/2","accounting_policy":"filament.value.accounting/v2", "operation": "execute", "last_stage": "S5",
        "category": "refusal", "items": [], "artifacts": [], "result": null,
        "diagnostics": [{
            "cause": "unknown-member", "code": "invalid_runtime_input",
            "details": {"path": "/request/synthesis/initial"},
            "hint": "Remove the member that this request format does not define.",
            "locus": null,
            "message": "invalid synthesis request member /request/synthesis/initial: unknown-member: the member is not admitted here"
        }]
    });
    for package in [false, true] {
        let (exit, document) = synthesis_refusal_document(
            Some(&unit),
            json!({"declaration": "Pick", "initial": "must-not-be-read.json"}),
            package,
        );
        assert_eq!(exit, 20, "package={package}: {document}");
        assert_eq!(document, expected, "package={package}");
    }
}

fn names(value: &Value, text: &str) {
    assert!(value.to_string().contains(text), "names {text}: {value}");
}

const OUTCOME_MEMBERS: [&str; 13] = [
    "format",
    "package",
    "declaration",
    "status",
    "check",
    "candidate",
    "objective",
    "optimal",
    "explored",
    "lineage",
    "counterexample",
    "limits",
    "cause",
];

/// FR-1037-AC-1, FSpec FR-823-AC-1/AC-2: the outcome document for a
/// validated, an exhausted, an optimal and a limited run.
#[test]
#[trace("TC-3017", "FR-1037-AC-1")]
#[trace("TC-2104", "FR-754-AC-3")]
#[trace("FSpec-TC-2038", "FSpec-FR-823-AC-1")]
#[trace("FSpec-TC-2038", "FSpec-FR-823-AC-2")]
fn the_synthesis_member_writes_the_synthesis_outcome() {
    let (exit, found) = run(
        &pick("Pick * Pick = 49", ""),
        json!({"declaration": "Pick"}),
    );
    let outcome = &found["synthesis"];
    assert_eq!(exit, 0, "{found}");
    assert_eq!(
        outcome["format"], "filament.synthesis-outcome/v1",
        "{found}"
    );
    for member in OUTCOME_MEMBERS {
        assert!(outcome.get(member).is_some(), "{member}: {found}");
    }
    assert_eq!(outcome["status"], "candidate", "{found}");
    assert_eq!(outcome["check"], "validated", "{found}");
    assert_eq!(
        outcome["candidate"],
        json!({"type": "integer", "value": "7"}),
        "{found}"
    );
    assert_eq!(outcome["explored"]["visited"], 8, "{found}");
    assert_eq!(outcome["explored"]["work"], 8, "{found}");
    assert_eq!(outcome["lineage"]["index"], 7, "{found}");
    let (exit, none) = run(
        &pick("Pick * Pick = 50", ""),
        json!({"declaration": "Pick"}),
    );
    assert_eq!(exit, 10, "{none}");
    assert_eq!(none["synthesis"]["status"], "no-candidate", "{none}");
    assert_eq!(none["synthesis"]["explored"]["visited"], 10, "{none}");
    assert_eq!(none["synthesis"]["candidate"], Value::Null, "{none}");
    let (_, optimal) = run(
        &pick("Pick >= 3", "minimize Pick"),
        json!({"declaration": "Pick"}),
    );
    assert_eq!(
        optimal["synthesis"]["candidate"],
        json!({"type": "integer", "value": "3"}),
        "{optimal}"
    );
    assert_eq!(optimal["synthesis"]["optimal"], true, "{optimal}");
    assert_eq!(optimal["synthesis"]["explored"]["work"], 4, "{optimal}");
    assert_eq!(
        optimal["synthesis"]["objective"]["direction"], "minimize",
        "{optimal}"
    );
    assert_eq!(optimal["synthesis"]["explored"]["visited"], 4, "{optimal}");
    assert_eq!(
        optimal["synthesis"]["objective"]["expression"], "Pick",
        "{optimal}"
    );
    assert_eq!(
        optimal["synthesis"]["objective"]["value"],
        json!({"type": "integer", "value": "3"}),
        "{optimal}"
    );
    let (exit, maximum) = run(
        &pick("Pick >= 3", "maximize Pick"),
        json!({"declaration": "Pick"}),
    );
    assert_eq!(exit, 0, "{maximum}");
    assert_eq!(
        maximum["synthesis"]["candidate"],
        json!({"type": "integer", "value": "9"}),
        "{maximum}"
    );
    assert_eq!(maximum["synthesis"]["optimal"], true, "{maximum}");
    assert_eq!(maximum["synthesis"]["explored"]["visited"], 1, "{maximum}");
    assert_eq!(maximum["synthesis"]["lineage"]["index"], 0, "{maximum}");
    let (exit, last_unit) = run(
        &pick("Pick >= 3", "minimize Pick"),
        json!({"declaration": "Pick", "limits": {"max_work": 4}}),
    );
    assert_eq!(exit, 0, "the check is not charged to max_work: {last_unit}");
    assert_eq!(last_unit["synthesis"]["check"], "validated", "{last_unit}");
    assert_eq!(last_unit["synthesis"]["explored"]["work"], 4, "{last_unit}");
    let (exit, limited_objective) = run(
        &pick("Pick >= 3", "minimize Pick"),
        json!({"declaration": "Pick", "limits": {"max_work": 3}}),
    );
    assert_eq!(exit, 22, "{limited_objective}");
    assert_eq!(limited_objective["synthesis"]["status"], "incomplete");
    assert_eq!(limited_objective["synthesis"]["candidate"], Value::Null);
    assert_eq!(limited_objective["synthesis"]["explored"]["work"], 3);
    names(
        &limited_objective["synthesis"]["cause"],
        "synthesis.max_work",
    );
    let (exit, limited) = run(
        &pick("Pick * Pick = 50", ""),
        json!({"declaration": "Pick", "limits": {"max_candidates": 3}}),
    );
    assert_eq!(exit, 22, "{limited}");
    assert_eq!(limited["synthesis"]["status"], "incomplete", "{limited}");
    names(&limited["synthesis"]["cause"], "synthesis.max_candidates");
    let (exit, deadline) = run(
        &pick("Pick = 7", ""),
        json!({"declaration": "Pick", "accounting": {}, "deadline_ms": 0}),
    );
    assert_eq!(exit, 22, "{deadline}");
    assert_eq!(deadline["synthesis"]["status"], "incomplete", "{deadline}");
    assert_eq!(
        deadline["synthesis"]["explored"]["visited"], 0,
        "{deadline}"
    );
    assert_eq!(deadline["synthesis"]["explored"]["work"], 0, "{deadline}");
    assert_eq!(
        deadline["synthesis"]["cause"]["kind"], "deadline",
        "{deadline}"
    );
}

/// FR-1037-AC-2, FSpec FR-823-AC-3/AC-4: selection by declared name, an
/// omitted name over one and two declarations, and kind-closed members.
#[test]
#[trace("TC-3017", "FR-1037-AC-2")]
#[trace("FSpec-TC-2038", "FSpec-FR-823-AC-3")]
#[trace("FSpec-TC-2038", "FSpec-FR-823-AC-4")]
fn the_synthesis_member_selects_one_declaration_or_refuses() {
    let only = pick("Pick * Pick = 49", "");
    let (exit, value) = run(&only, json!({}));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["synthesis"]["declaration"], "Pick", "{value}");
    let two = format!(
        "{only}synthesis Other using v grammar Digit domain Digit satisfies {{ Other = 1 }};\n"
    );
    let with_predicate =
        format!("{only}predicate Positive using v (x: Digit): Boolean {{ x >= 0 }}\n");
    for (unit, synthesis, code, cause, pointer) in [
        (
            two.clone(),
            json!({}),
            "invalid_runtime_input",
            "missing-member",
            "/request/synthesis/declaration",
        ),
        (
            only.clone(),
            json!({"declaration": "Nope"}),
            "missing_declaration",
            "missing-name",
            "/request/synthesis/declaration",
        ),
        (
            with_predicate,
            json!({"declaration": "Positive"}),
            "missing_declaration",
            "missing-name",
            "/request/synthesis/declaration",
        ),
        (
            only.clone(),
            json!({"declaration": "Pick", "initial": "snapshot.json"}),
            "invalid_runtime_input",
            "unknown-member",
            "/request/synthesis/initial",
        ),
        (
            only.clone(),
            json!({"declaration": "Pick", "limits": {"work": 1}}),
            "invalid_runtime_input",
            "unknown-member",
            "/request/synthesis/limits/work",
        ),
        (
            only.clone(),
            json!({"declaration": "Pick", "limits": {"max_work": 0}}),
            "invalid_runtime_input",
            "invalid-value",
            "/request/synthesis/limits/max_work",
        ),
        (
            only.clone(),
            json!({"declaration": "Pick", "engines": []}),
            "invalid_runtime_input",
            "unknown-member",
            "/request/synthesis/engines",
        ),
    ] {
        let (exit, value) = run(&unit, synthesis);
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["code"], code, "{value}");
        assert_eq!(value["cause"], cause, "{value}");
        assert_eq!(value["details"]["path"], pointer, "{value}");
        assert!(value["synthesis"].get("status").is_none(), "{value}");
    }
}

/// FR-1037: the `synthesis` member is the request's only run member, so a
/// `tl_lowering` beside it refuses instead of being ignored.
#[test]
#[trace("TC-3017", "FR-1037-AC-2")]
fn a_synthesis_beside_another_run_member_refuses() {
    let (exit, value) = run_with(
        &pick("Pick * Pick = 49", ""),
        json!({"synthesis": {"declaration": "Pick"}, "tl_lowering": {}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    names(&value, "mutually exclusive");
    assert!(value["synthesis"].get("status").is_none(), "{value}");
    let (exit, value) = run_with(
        &pick("Pick * Pick = 49", ""),
        json!({"synthesis": {"declaration": "Pick"}, "verification_plan": {"plan": "Release"}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    names(&value, "mutually exclusive");
    assert!(value["synthesis"].get("status").is_none(), "{value}");
}

/// The plan candidate projects generated records rooted at the authored
/// synthesis span, and the strict reader admits every declaration's region.
#[test]
#[trace("FR-1036-AC-2")]
fn a_source_plan_candidate_emits_its_record_types_and_source_regions() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let document = std::fs::read(directory.path().join("spine-model.semantic-ir.json")).unwrap();
    let packages =
        fsl_model_intake::package_input([document.as_slice()]).expect("the spine model admits");
    let unit = format!(
        "{}type Lengths = Int[0, 3];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths \
         minimize Reach.length satisfies {{ Reach.length >= 1 and Reach.final.versionNumber >= 0 }};\n",
        MODEL_HEADER.replace(
            "filament.model.complete/v1",
            "filament.temporal.infinite-trace/v1"
        ),
    );
    let emitted = emitted(
        SourceIdentity::new("test", "synthesis-request"),
        "unit.native",
        unit.as_bytes(),
        &packages,
        &DependencyInput::default(),
    )
    .expect("the source plan emits with its generated type declarations");
    let records = emitted.emission().selected_source_record_rows();
    assert!(
        records.iter().any(|row| row
            .members
            .iter()
            .map(|field| field.admitted_name.as_ref())
            .eq(["length", "final", "initial", "steps"])),
        "the plan record has a producer identity row"
    );
    assert!(
        records
            .iter()
            .all(|row| row.source_authority.as_ref() == "test"
                && row.source_identity.as_ref() == "synthesis-request"),
        "generated records retain the authored source identity"
    );
    let operation = emitted
        .emission()
        .selected_enum_declaration_rows()
        .iter()
        .find(|row| {
            row.qualified_declaration
                .iter()
                .map(|segment| segment.as_ref())
                .eq(["Reach", "Config", "Op"])
        })
        .expect("the plan operation enum has its producer identity row");
    assert_eq!(
        (
            operation.source_authority.as_ref(),
            operation.source_identity.as_ref()
        ),
        ("test", "synthesis-request")
    );
    let bytes = emitted.package().bytes();
    fsl_package::admit_checked_package(
        bytes,
        &packages,
        fsl_package::V2ReadLimits::bounded(fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT),
    )
    .expect("all generated plan declarations and occurrences admit");
    // Operand slots belong to their holder's row; resolve them before
    // comparing the claim's reference to the parameter's own node id.
    let mut wire: Value = serde_json::from_slice(bytes).expect("a JSON package");
    fsl_package::wire_id::resolve_operand_slots(&mut wire)
        .expect("every operand slot names its holder's row entry");
    let claim = synthesis_nodes(&wire)[0];
    let nodes = wire["semantic_graph"]["nodes"]
        .as_array()
        .expect("graph nodes");
    let candidates = nodes
        .iter()
        .filter(|node| node["node_id"] == binding(claim, "candidate")["value"]["target"])
        .collect::<Vec<_>>();
    let [candidate] = candidates.as_slice() else {
        panic!("the plan candidate resolves to exactly one parameter node: {candidates:?}");
    };
    assert_eq!(candidate["node_tag"], "value", "{candidate}");
    assert_eq!(candidate["semantic_form"], "parameter", "{candidate}");
    let plan_types = nodes
        .iter()
        .filter(|node| node["node_id"] == candidate["semantic_type"])
        .collect::<Vec<_>>();
    let [plan_type] = plan_types.as_slice() else {
        panic!("the parameter is typed by exactly one emitted plan record: {plan_types:?}");
    };
    assert_eq!(plan_type["semantic_form"], "record", "{plan_type}");
    assert_eq!(
        records
            .iter()
            .filter(
                |row| serde_json::to_value(&row.structural_node).expect("a node id serializes")
                    == plan_type["node_id"]
            )
            .count(),
        1,
        "the exact plan record has one producer identity row"
    );
    assert_eq!(
        binding_names(plan_type),
        ["length", "final", "initial", "steps"]
    );
}

/// A structurally valid plan package cannot retype its candidate as the
/// grammar object; the FSL reader locates that defect at the candidate binding.
#[test]
#[trace("TC-3016", "FR-1036-AC-2")]
fn a_grammar_retyped_plan_candidate_refuses_at_its_binding() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let document = std::fs::read(directory.path().join("spine-model.semantic-ir.json")).unwrap();
    let packages = fsl_model_intake::package_input([document.as_slice()])
        .expect("the actual spine model admits");
    let unit = format!(
        "{}type Lengths = Int[0, 1];\n\
         synthesis Reach using v grammar Config::ConfigVersion domain Lengths satisfies {{ true }};\n",
        MODEL_HEADER.replace("filament.model.complete/v1", "filament.temporal.infinite-trace/v1"),
    );
    let bytes = package_bytes(&unit, &packages);
    let limits =
        fsl_package::V2ReadLimits::bounded(fsl_replay::spine::I2_NATIVE_JOIN_STORAGE_DEFAULT);
    fsl_package::admit_checked_package(&bytes, &packages, limits)
        .expect("the original generated plan-record candidate admits");
    let mut wire: Value = serde_json::from_slice(&bytes).unwrap();
    fsl_package::wire_id::resolve_operand_slots(&mut wire).unwrap();
    let claim = synthesis_nodes(&wire)[0];
    let grammar = binding(claim, "grammar")["value"]["target"].clone();
    let old_candidate = binding(claim, "candidate")["value"]["target"].clone();
    let nodes = wire["semantic_graph"]["nodes"].as_array().unwrap();
    let claim_at = nodes
        .iter()
        .position(|node| node["node_id"] == claim["node_id"])
        .unwrap();
    let grammar_at = nodes
        .iter()
        .position(|node| node["node_id"] == grammar)
        .unwrap();
    let candidate_at = nodes
        .iter()
        .position(|node| node["node_id"] == old_candidate)
        .unwrap();
    let plan_type = nodes[candidate_at]["semantic_type"].clone();
    let plan_at = nodes
        .iter()
        .position(|node| node["node_id"] == plan_type)
        .unwrap();
    assert_eq!(nodes[plan_at]["node_tag"], "composite_type");
    assert_eq!(nodes[plan_at]["semantic_form"], "record");
    assert_eq!(nodes[grammar_at]["node_tag"], "model");
    assert_eq!(nodes[grammar_at]["semantic_form"], "object_type");
    assert_eq!(nodes[candidate_at]["dependencies"], json!([]));
    // FR092 includes semantic_type as the parameter key's last operand.
    // Retarget that operand and every exact reference/source-map join, so
    // the negative vector is not merely a stale-key or dangling-reference error.
    let mut candidate = old_candidate.clone();
    let path = candidate["path"].as_array_mut().unwrap();
    assert_eq!(path.last(), Some(&json!({"node":plan_at})));
    *path.last_mut().unwrap() = json!({"node":grammar_at});
    wire["semantic_graph"]["nodes"][candidate_at]["semantic_type"] = grammar;
    fn replace(value: &mut Value, old: &Value, new: &Value) {
        if value == old {
            *value = new.clone();
            return;
        }
        match value {
            Value::Object(members) => {
                for member in members.values_mut() {
                    replace(member, old, new);
                }
            }
            Value::Array(members) => {
                for member in members {
                    replace(member, old, new);
                }
            }
            _ => {}
        }
    }
    replace(&mut wire, &old_candidate, &candidate);
    fsl_package::wire_id::write_operand_rows(&mut wire);
    let mutated = serde_json::to_vec(&wire).unwrap();
    let evidence = fsl_package::checked_package_evidence(&packages, &Default::default()).unwrap();
    let generic =
        filament_contract_model::read_checked_package(&mutated, limits.for_ir(), &evidence);
    let filament_contract_model::CheckedPackageDispatchResult::Refused(generic) = generic else {
        panic!("the generic reader must identify the parameter type defect");
    };
    assert_eq!(
        generic.code,
        filament_contract_model::CheckedPackageRefusalCode::InvalidSemanticGraph,
        "{generic:?}"
    );
    assert_eq!(
        generic.loci[0].path.as_ref().unwrap().as_str(),
        format!("/semantic_graph/nodes/{candidate_at}/semantic_type"),
        "identity/source-map defects must not preempt the intended type refusal: {generic:?}"
    );
    let refusal = fsl_package::admit_checked_package(&mutated, &packages, limits)
        .expect_err("a plan parameter must keep its generated record type");
    assert_eq!(
        refusal.code,
        fsl_foundation::Code::InvalidPackage,
        "{refusal:?}"
    );
    assert_eq!(refusal.catalog_cause(), "invalid-value", "{refusal:?}");
    let expected = format!("/semantic_graph/nodes/{claim_at}/body/members/2/value");
    assert_eq!(
        refusal.pointer.as_deref(),
        Some(expected.as_str()),
        "{refusal:?}"
    );
    assert_eq!(
        wire.pointer(expected.strip_suffix("/value").unwrap())
            .unwrap()["name"],
        "candidate"
    );
}

// ---- FR-255 Behavior 15: caller overrides on a synthesis run -----------

/// Runs `request`'s members over `unit.native` (and `package.json` when
/// `package` is given) with the caller's `overrides`.
fn run_overridden(
    unit: &str,
    package: bool,
    members: Value,
    overrides: &RequestOverrides<'_>,
) -> (u8, Value) {
    let directory = tempfile::tempdir().unwrap();
    let mut request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {"models": []}});
    if package {
        std::fs::write(
            directory.path().join("package.json"),
            package_bytes(unit, &Default::default()),
        )
        .unwrap();
        request["request"]["package"] = json!({"file": "package.json"});
    } else {
        std::fs::write(directory.path().join("unit.native"), unit).unwrap();
        request["request"]["program"] = json!({"source": source("unit.native")});
    }
    for (name, member) in members.as_object().unwrap() {
        request["request"][name] = member.clone();
    }
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest {
        overrides: *overrides,
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    }) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).expect("a JSON document"),
        ),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn work_stop() -> Value {
    json!({"kind": "limit-reached", "limit": "work_units", "value": 0,
        "setting": "accounting.work_units"})
}

/// FR-255-AC-32: the caller's `accounting.work_units` at 0 replaces the
/// request's 1000000 on the source and the package route. A counter the
/// caller does not name keeps the request's value.
#[test]
#[trace("FR-255-AC-32")]
fn a_synthesis_run_applies_the_callers_accounting_counters() {
    // No equality application, so the package needs no equality file.
    let unit = pick("Pick * Pick > 48", "");
    let no_work = BTreeMap::from([(AccountingSetting::WorkUnits, 0)]);
    let other = BTreeMap::from([(AccountingSetting::ResultUnits, 1_000_000)]);
    for package in [false, true] {
        let (exit, found) = run_overridden(
            &unit,
            package,
            json!({"synthesis": {"declaration": "Pick", "accounting": {"work_units": 1_000_000}}}),
            &RequestOverrides {
                accounting: Some(&no_work),
                ..Default::default()
            },
        );
        assert_eq!(exit, 22, "{package}: {found}");
        assert_eq!(found["synthesis"]["status"], "incomplete", "{found}");
        assert_eq!(found["synthesis"]["cause"], work_stop(), "{found}");

        let (exit, kept) = run_overridden(
            &unit,
            package,
            json!({"synthesis": {"declaration": "Pick", "accounting": {"work_units": 1}}}),
            &RequestOverrides {
                accounting: Some(&other),
                ..Default::default()
            },
        );
        assert_eq!(exit, 22, "{package}: {kept}");
        assert_eq!(
            kept["synthesis"]["cause"],
            json!({"kind": "limit-reached", "limit": "work_units", "value": 1,
                "setting": "accounting.work_units"}),
            "{kept}"
        );
    }
}

/// FR-255-AC-34: a request whose accounting gives `work_units` 0 runs under
/// the caller's 1000000; a caller naming only another counter keeps the 0.
#[test]
#[trace("FR-255-AC-34")]
fn a_callers_counter_replaces_the_requests_only_when_named() {
    let unit = pick("Pick * Pick > 48", "");
    let member = json!({"synthesis": {"declaration": "Pick", "accounting": {"work_units": 1}}});
    let more = BTreeMap::from([(AccountingSetting::WorkUnits, 1_000_000)]);
    let other = BTreeMap::from([(AccountingSetting::ValueOccurrences, 1_000_000)]);
    // The request reader takes no zero bound, so the request states 1.
    let kept_stop = json!({"kind": "limit-reached", "limit": "work_units", "value": 1,
        "setting": "accounting.work_units"});
    for package in [false, true] {
        let (_, replaced) = run_overridden(
            &unit,
            package,
            member.clone(),
            &RequestOverrides {
                accounting: Some(&more),
                ..Default::default()
            },
        );
        assert_ne!(replaced["synthesis"]["cause"], kept_stop, "{replaced}");
        assert_ne!(replaced["synthesis"]["status"], "incomplete", "{replaced}");

        let (exit, kept) = run_overridden(
            &unit,
            package,
            member.clone(),
            &RequestOverrides {
                accounting: Some(&other),
                ..Default::default()
            },
        );
        assert_eq!(exit, 22, "{package}: {kept}");
        assert_eq!(kept["synthesis"]["cause"], kept_stop, "{kept}");
    }
}

/// FR-255-AC-33: a clocks override beside the request's own `clocks` is
/// refused on both routes.
#[test]
#[trace("FR-255-AC-33", "FR-640-AC-14")]
fn a_synthesis_run_refuses_clocks_given_twice() {
    let supplied = RawValue::from_string("{}".to_owned()).unwrap();
    for package in [false, true] {
        let (exit, found) = run_overridden(
            &pick("Pick = 7", ""),
            package,
            json!({"synthesis": {"declaration": "Pick"}, "clocks": {}}),
            &RequestOverrides {
                clocks: Some(&supplied),
                ..Default::default()
            },
        );
        assert_eq!(exit, 20, "{package}: {found}");
        assert_eq!(found["code"], "invalid-request", "{found}");
        names(&found["message"], "--clocks");
    }
}

/// FR-255 Behavior 15: the source synthesis run compiles under the caller's
/// stage limits; `1 + 1 + 1` is five expression nodes.
#[test]
#[trace("FR-255-AC-32")]
fn a_source_synthesis_run_applies_the_callers_stage_limit() {
    let limits = std::collections::BTreeMap::from([(Setting::S3Nodes, 4)]);
    let (exit, found) = run_overridden(
        &format!(
            "{}function f using v(): Integer pure {{ 1 + 1 + 1 }}\n",
            pick("Pick = 7", "")
        ),
        false,
        json!({"synthesis": {"declaration": "Pick"}}),
        &RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
    );
    assert_eq!(exit, 22, "{found}");
    assert_eq!(found["code"], "stage_limit_exceeded", "{found}");
    names(&found, "S3 node limit 4 reached (5)");
}

/// FR-255 Behavior 15: a synthesis run refuses, naming it, an override it
/// cannot apply: clocks, an output file, observation limits on a value
/// synthesis, and a stage setting on a package, which compiles nothing.
#[test]
fn a_synthesis_run_refuses_an_override_it_cannot_apply() {
    let supplied = RawValue::from_string("{}".to_owned()).unwrap();
    let output = std::path::PathBuf::from("synthesis-output.json");
    let observation =
        std::collections::BTreeMap::from([(Setting::ObservationInputBytes, 1_048_576)]);
    let limits = std::collections::BTreeMap::from([(Setting::S3Nodes, 4)]);
    let clocks = RequestOverrides {
        clocks: Some(&supplied),
        ..Default::default()
    };
    let written = RequestOverrides {
        output: Some(&output),
        ..Default::default()
    };
    let observed = RequestOverrides {
        limits: Some(&observation),
        ..Default::default()
    };
    let staged = RequestOverrides {
        limits: Some(&limits),
        ..Default::default()
    };
    for (package, overrides, member) in [
        (false, clocks, "clocks"),
        (true, clocks, "clocks"),
        (false, written, "output"),
        (true, written, "output"),
        (false, observed, "observation.input_bytes"),
        (true, observed, "observation.input_bytes"),
        (true, staged, "s3.nodes"),
    ] {
        let (exit, found) = run_overridden(
            &pick("Pick = 7", ""),
            package,
            json!({"synthesis": {"declaration": "Pick"}}),
            &overrides,
        );
        assert_eq!(exit, 20, "{package} {member}: {found}");
        assert_eq!(found["code"], "invalid-request", "{found}");
        names(&found["message"], &format!("{member} override"));
    }
}

/// FR-255 Behavior 15: a synthesis compile reads no clocks selection, so one
/// the request states is refused rather than ignored, for a source and for a
/// package synthesis.
#[test]
fn a_synthesis_run_refuses_the_requests_clocks() {
    let clocks = json!({"spare": {"kind": "event_position", "sequence_authority": "spare"}});
    let (exit, found) = run_with(
        &pick("Pick = 7", ""),
        json!({"synthesis": {"declaration": "Pick"}, "clocks": clocks}),
    );
    assert_eq!(exit, 20, "{found}");
    assert_eq!(found["code"], "invalid-request", "{found}");
    names(&found["message"], "reads no clocks selection");
}

/// FR-255-AC-53: a value synthesis given an observation setting is refused
/// naming it before package admission: the same run also given `i2.nodes=1`,
/// which alone fails the package admission, is refused naming the observation
/// setting and not the admission failure.
#[test]
#[trace("FR-255-AC-53")]
fn a_value_synthesis_refuses_an_observation_override_before_admission() {
    let unit = pick("Pick = 7", "");
    let members = || json!({"synthesis": {"declaration": "Pick"}});
    let admission = std::collections::BTreeMap::from([(Setting::I2Nodes, 1)]);
    let (_, control) = run_overridden(
        &unit,
        false,
        members(),
        &RequestOverrides {
            limits: Some(&admission),
            ..Default::default()
        },
    );
    names(&control, "i2.nodes");
    let both = std::collections::BTreeMap::from([
        (Setting::I2Nodes, 1),
        (Setting::ObservationInputBytes, 1_048_576),
    ]);
    let (exit, found) = run_overridden(
        &unit,
        false,
        members(),
        &RequestOverrides {
            limits: Some(&both),
            ..Default::default()
        },
    );
    assert_eq!(exit, 20, "{found}");
    assert_eq!(found["code"], "invalid-request", "{found}");
    names(&found["message"], "observation.input_bytes override");
}

/// FR-255-AC-54: two synthesis claim bodies that each fit under `s3.nodes`
/// but together exceed it are refused naming `s3.nodes`, as one body over the
/// bound is; the bound is the package's, not each body's.
#[test]
#[trace("FR-255-AC-54", "FR-255-AC-56")]
fn synthesis_claim_bodies_share_the_packages_s3_nodes_bound() {
    let one = pick("Pick = 7", "");
    let two = format!(
        "{one}synthesis Pick2 using v grammar Digit domain Digit satisfies {{ Pick2 = 7 }};\n"
    );
    let run_at = |unit: &str, nodes: u64| {
        let limits = std::collections::BTreeMap::from([(Setting::S3Nodes, nodes)]);
        run_overridden(
            unit,
            false,
            json!({"synthesis": {"declaration": "Pick"}}),
            &RequestOverrides {
                limits: Some(&limits),
                ..Default::default()
            },
        )
    };
    let refused = |found: &Value| found["code"] == "stage_limit_exceeded";
    let fits = |unit: &str, nodes: u64| !refused(&run_at(unit, nodes).1);
    let single = (1..=64)
        .find(|nodes| fits(&one, *nodes))
        .expect("one body fits at some bound");
    assert!(single > 1 && !fits(&one, single - 1));
    // Each body fits at `single`; together they do not.
    let (exit, found) = run_at(&two, single);
    assert_eq!(exit, 22, "{found}");
    assert_eq!(found["code"], "stage_limit_exceeded", "{found}");
    names(&found, "s3.nodes");
    let together = (single..=128)
        .find(|nodes| fits(&two, *nodes))
        .expect("both bodies fit at some bound");
    assert!(together > single, "{together} > {single}");
    let (_, found) = run_at(&two, together - 1);
    assert_eq!(found["code"], "stage_limit_exceeded", "{found}");
}

/// FSpec FR-823-AC-4, FR-805-AC-13: a value synthesis request carrying `i2`
/// refuses `unknown-member` at `/i2` once the kind is known.
#[test]
#[ix_trace_rs::trace("FSpec-TC-2038", "FSpec-FR-823-AC-4")]
#[ix_trace_rs::trace("FSpec-TC-1955", "FSpec-FR-805-AC-13")]
fn a_value_synthesis_request_with_i2_refuses_unknown_member() {
    let (exit, found) = run_overridden(
        &pick("Pick = 7", ""),
        false,
        json!({"synthesis": {"declaration": "Pick", "i2": {"work_units": 1_000_000}}}),
        &RequestOverrides::default(),
    );
    assert_eq!(exit, 20, "{found}");
    names(&found, "unknown-member");
    names(&found, "/request/synthesis/i2");
}
