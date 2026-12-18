// SPDX-License-Identifier: AGPL-3.0-or-later
//! Request-surface decisions: extension definitions in a request (FR-660),
//! the run command's Markdown extraction in its default build (FR-662), the
//! parse report (FR-663), the current-selection `parameters` refusal
//! (FR-664) and the compile request's `handoff` member (FR-665). The
//! driver's verbs over these surfaces are tested in the driver repository.

use crate::command_harness::{run_file, Output};
use crate::support::config_version_spine::{spine, Case};
use filament_exact::Cancel;
use fsl_cst::SyntaxLimits;
use fsl_foundation::SourceIdentity;
use fsl_replay::spine::{parse, ParseRequest};
use fsl_replay::OutcomeDocument;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";
const FORM: &str = "retention Audit { subject: \"audit\", days: 30 }";

fn retention_definition(directory: &Path, file: &str, keyword: &str) {
    let definition = json!({
        "grammar_schema": {"productions": [
            {"keyword": keyword, "clauses": ["subject", "days"]}
        ]},
        "typed_node_schema": {"nodes": [
            {"keyword": keyword, "node_kind": keyword, "clauses": [
                {"name": "subject", "type": "Text"},
                {"name": "days", "type": "Int[1, 3650]"}
            ]}
        ]}
    });
    std::fs::write(directory.join(file), definition.to_string()).unwrap();
}

/// Writes the extension unit and a compile request whose `extensions`
/// member is `extensions`, and returns the request path.
fn extension_request(directory: &Path, extensions: Value) -> std::path::PathBuf {
    std::fs::write(
        directory.join("unit.native"),
        format!("{HEADER}profile r = \"ext.retention\";\n{FORM}\n"),
    )
    .unwrap();
    let request = json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file": "unit.native", "authority": "agent-ix",
            "identity": "test:extension-request", "document": "Ext", "formal_revision": 1}},
        "extensions": extensions
    }});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn compile_refusal(path: &Path) -> (u8, Value) {
    let error = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect_err("the request refuses");
    (error.category().exit_code(), error.value().unwrap())
}

fn extension_source_and_request(directory: &Path) -> (PathBuf, PathBuf) {
    retention_definition(directory, "retention.json", "retention");
    std::fs::write(
        directory.join("unit.native"),
        format!(
            "{HEADER}profile r = \"ext.retention\";\n{FORM}\nfunction seven using v(): Int[0, 9] pure {{ 7 }}\n"
        ),
    )
    .unwrap();
    let source = directory.join("unit.native");
    let request = directory.join("run.json");
    std::fs::write(
        &request,
        serde_json::to_vec(&json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
            "models": [],
            "program": {"source": {"file": "unit.native", "authority": "agent-ix",
                "identity": "test:extension-run", "document": "Ext", "formal_revision": 1}},
            "extensions": [{"authority": "agent-ix", "identity": "ext.retention",
                "file": "retention.json"}],
            "call": {"function": "seven", "arguments": []}
        }}))
        .unwrap(),
    )
    .unwrap();
    (source, request)
}

/// FR-660: native-run/2 reads its request-owned extension catalog before
/// parsing the selected form and executes the request.
#[test]
#[trace("TC-1740", "FR-660-AC-1")]
fn run_applies_request_extension_definitions() {
    let directory = tempfile::tempdir().unwrap();
    let (_, request) = extension_source_and_request(directory.path());
    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &request,
        &crate::negotiation::Fr290,
    ))
    .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    assert_eq!(result.exit_code, 0, "{}", result.value);
    assert!(result
        .value
        .to_string()
        .contains("\"type\":\"integer\",\"value\":\"7\""));
}

/// FR-660: source-only check admits the extension form supplied in its check
/// inputs and reaches S4.
#[test]
#[trace("TC-1740", "FR-660-AC-1")]
fn check_applies_request_extension_definitions() {
    let directory = tempfile::tempdir().unwrap();
    let (source, _) = extension_source_and_request(directory.path());
    let outcome = fsl_command::command::check_outcome(
        &source,
        &fsl_command::command::CheckInputs {
            extensions: vec![fsl_command::command::CheckExtensionInput {
                authority: "agent-ix".to_owned(),
                identity: "ext.retention".to_owned(),
                file: directory.path().join("retention.json"),
                depends_on: Vec::new(),
                capabilities: Vec::new(),
            }],
            ..fsl_command::command::CheckInputs::default()
        },
    );
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["category"], "success", "{document}");
    assert_eq!(document["last_stage"], "S4", "{document}");
}

/// FR-660-AC-2 (TC-1741): a header selecting an identity the request's
/// `extensions` do not supply refuses `unknown_profile`, not an
/// unknown-member request refusal.
#[test]
#[trace("TC-1741", "FR-660-AC-2")]
fn an_unsupplied_extension_selection_refuses_unknown_profile() {
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "other.json", "other");
    let path = extension_request(
        directory.path(),
        json!([{"authority": "agent-ix", "identity": "ext.other", "file": "other.json"}]),
    );
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "unknown_profile", "{value}");
    assert!(
        value.to_string().contains("unsupported-selection"),
        "{value}"
    );

    // The same unit with no `extensions` member refuses the same way.
    let directory = tempfile::tempdir().unwrap();
    let path = extension_request(directory.path(), json!([]));
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("extensions");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "unknown_profile", "{value}");
    assert!(
        value.to_string().contains("unsupported-selection"),
        "{value}"
    );
}

/// FR-660-AC-3 (TC-1741): a supplied definition missing
/// `typed_node_schema` refuses `invalid_package`/`missing-member` naming it.
#[test]
#[trace("TC-1741", "FR-660-AC-3")]
fn a_supplied_definition_missing_a_member_refuses() {
    let directory = tempfile::tempdir().unwrap();
    let definition = json!({"grammar_schema": {"productions": [
        {"keyword": "retention", "clauses": ["subject", "days"]}
    ]}});
    std::fs::write(
        directory.path().join("retention.json"),
        definition.to_string(),
    )
    .unwrap();
    let path = extension_request(
        directory.path(),
        json!([{"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"}]),
    );
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    let text = value.to_string();
    assert!(text.contains("missing-member"), "{value}");
    assert!(text.contains("ext.retention"), "{value}");
    assert!(text.contains("typed_node_schema"), "{value}");
}

/// FR-660-AC-3 (TC-1741): supplied extension definitions reject core keyword
/// collisions and dependency cycles at compile time.
#[test]
#[trace("TC-1741", "FR-660-AC-3")]
fn supplied_extension_conflicts_and_cycles_refuse() {
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "function.json", "function");
    let path = extension_request(
        directory.path(),
        json!([{"authority": "agent-ix", "identity": "ext.retention",
            "file": "function.json"}]),
    );
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    assert!(
        value.to_string().contains("conflicting-definition"),
        "{value}"
    );
    assert!(value.to_string().contains("function"), "{value}");

    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "a.json", "retention");
    retention_definition(directory.path(), "b.json", "audit_rule");
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}profile a = \"ext.a\";\nprofile b = \"ext.b\";\n{FORM}\n"),
    )
    .unwrap();
    let request = json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file": "unit.native", "authority": "agent-ix",
            "identity": "test:extension-cycle", "document": "Ext", "formal_revision": 1}},
        "extensions": [
            {"authority": "agent-ix", "identity": "ext.a", "file": "a.json",
                "depends_on": [{"authority": "agent-ix", "identity": "ext.b"}]},
            {"authority": "agent-ix", "identity": "ext.b", "file": "b.json",
                "depends_on": [{"authority": "agent-ix", "identity": "ext.a"}]}
        ]
    }});
    let path = directory.path().join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    assert!(value.to_string().contains("definition-cycle"), "{value}");
    assert!(value.to_string().contains("ext.a"), "{value}");
    assert!(value.to_string().contains("ext.b"), "{value}");
}

/// FR-660-AC-4 (TC-1741): malformed `extensions` members refuse
/// `invalid-request` at stage `request` naming the member, and two entries
/// with one identity refuse `conflicting-definition`.
#[test]
#[trace("TC-1741", "FR-660-AC-4")]
fn malformed_extension_entries_refuse_before_compile() {
    for (extensions, member) in [
        (json!(null), "extensions"),
        (
            json!([{"authority": "agent-ix", "identity": "ext.retention",
                "file": "retention.json", "version": "1"}]),
            "version",
        ),
        (
            json!([{"authority": "agent-ix", "identity": "ext.retention"}]),
            "file",
        ),
        (
            json!([{"authority": "agent-ix", "identity": " ", "file": "retention.json"}]),
            "identity",
        ),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let path = extension_request(directory.path(), extensions);
        let (exit, value) = compile_refusal(&path);
        assert_eq!(exit, 20, "{member}: {value}");
        assert_eq!(value["code"], "invalid-request", "{member}: {value}");
        assert_eq!(value["stage"], "request", "{member}: {value}");
        assert!(value.to_string().contains(member), "{member}: {value}");
    }
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "retention.json", "retention");
    let entry =
        json!({"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"});
    let path = extension_request(directory.path(), json!([entry.clone(), entry]));
    let (exit, value) = compile_refusal(&path);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_package", "{value}");
    assert!(
        value.to_string().contains("conflicting-definition"),
        "{value}"
    );
}

/// FR-312's current-snapshot clause-run request over the spine files.
fn current_clause_request() -> Value {
    let source = |file: &str, document: &str| {
        json!({
            "file": file,
            "authority": "agent-ix", "identity": format!("test:fr-664:{file}"),
            "document": document, "formal_revision": 1
        })
    };
    json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [{"format":"semantic-ir/2.0.0", "source":
            source("spine-model.semantic-ir.json", "SpineModel")}],
        "program": {"source": source("spine-unit.native", "SpineUnit")},
        "clause": {
            "selection": {"clause": {"name":"ParentOrder", "observation":"current",
                "self": {"population":format!("ix://{}/config_history", spine::PACKAGE_IDENTITY),
                    "key":"child"}, "anchor":{"kind":"handler", "name":"validate"}}},
            "observations": {"current":"spine-snapshot.json"}
        }
    }})
}

fn run_refusal(directory: &Path, request: &Value) -> (u8, Value) {
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => panic!("the request runs: {}", result.value),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn run_clause_refusal(path: &Path) -> (Value, fsl_replay::spine::ClauseRunRecord) {
    let output = run_file(path);
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let bytes = if output.stdout.is_empty() {
        &output.stderr
    } else {
        &output.stdout
    };
    let wire: Value = serde_json::from_slice(bytes).expect("the refusal is native JSON");
    let read = fsl_replay::spine::read_native_run_result(bytes)
        .expect("the refusal reads back through the strict native-result reader");
    let fsl_replay::spine::NativeRunResult::Clause(record) = read else {
        panic!("the run writes a clause result: {wire}");
    };
    (wire, *record)
}

#[allow(
    clippy::too_many_arguments,
    reason = "the refusal assertion independently compares identity, pointer, catalog pair, provenance, and field"
)]
fn assert_document_refusal(
    record: &fsl_replay::spine::ClauseRunRecord,
    expected_identity: &Value,
    pointer: &str,
    field_member: Option<&str>,
    locus_member: &str,
    object: Option<(&str, &str)>,
    cause: &str,
    field: Option<&str>,
) {
    assert_eq!(record.stage(), "admit");
    assert_eq!(record.code(), Some("invalid_runtime_input"));
    assert_eq!(record.cause(), Some(cause));
    let fields = record.fields().expect("the refusal carries fields");
    assert_eq!(fields.get("member").as_deref(), field_member);
    assert_eq!(fields.get("field").as_deref(), field);
    let Some(fsl_replay::spine::RefusalLocus::Document {
        document: Some(Some(identity)),
        path: Some(Some(path)),
        pointer: actual_pointer,
        object: Some(actual_object),
        member: Some(Some(actual_member)),
    }) = record.refusal_locus()
    else {
        panic!("the read-back carries a complete document locus");
    };
    assert_eq!(
        identity.authority,
        expected_identity["authority"].as_str().unwrap()
    );
    assert_eq!(
        identity.identity,
        expected_identity["identity"].as_str().unwrap()
    );
    assert_eq!(path, "spine-snapshot.json");
    assert_eq!(actual_pointer, pointer);
    assert_eq!(actual_member, locus_member);
    match (object, actual_object) {
        (Some((population, key)), Some(object)) => {
            assert_eq!(
                object.population,
                fsl_semantics::model::key::PopulationKey::decode(population.to_owned())
            );
            assert_eq!(object.key, key);
        }
        (None, None) => {}
        _ => panic!("object locus does not match the expected population and key"),
    }
}

/// FR-664-AC-1 (TC-1747): a `Current` selection carrying `parameters`
/// refuses `invalid-request` at stage `request` naming `parameters`, with or
/// without the request's dependent files present.
#[test]
#[trace("TC-1747", "FR-664-AC-1")]
fn a_current_selection_with_parameters_refuses_naming_parameters() {
    for parameters in [json!({}), json!({"target": {"reference": "child"}})] {
        for with_files in [true, false] {
            let directory = tempfile::tempdir().unwrap();
            spine::write(directory.path(), Case::Healthy).unwrap();
            if !with_files {
                for file in ["spine-model.semantic-ir.json", "spine-unit.native"] {
                    std::fs::remove_file(directory.path().join(file)).unwrap();
                }
            }
            let mut request = current_clause_request();
            request["request"]["clause"]["selection"]["clause"]["parameters"] = parameters.clone();
            let (exit, value) = run_refusal(directory.path(), &request);
            assert_eq!(exit, 20, "{value}");
            assert_eq!(value["code"], "invalid-request", "{value}");
            assert_eq!(value["stage"], "request", "{value}");
            assert!(value.to_string().contains("parameters"), "{value}");
        }
    }
}

/// FR-662-AC-3 (TC-1744): the command owner's default build admits FR-031's
/// extraction mode, so a clause-run request with two `clauses` bindings
/// refuses `extraction-clause-count`, not `invalid-request`.
#[test]
#[trace("TC-1744", "FR-662-AC-3")]
fn the_run_command_reaches_markdown_extraction_by_default() {
    let directory = tempfile::tempdir().unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "spec.md", "authority": "agent-ix", "identity": "ix://agent-ix/spec",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "b", "document": "B"}},
        "clauses": [
            {"clause": "ParentOrder", "package": "doc"},
            {"clause": "NoCycle", "package": "doc"}
        ]
    });
    let (exit, value) = run_refusal(directory.path(), &request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "extraction-clause-count", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["details"], json!({"actual": 2}), "{value}");
}

/// FR-031-AC-6 (TC-109): an extracted program cannot use the run command's
/// function-call mode and refuses before trying to open the Markdown source.
#[test]
#[trace("TC-109", "FR-031-AC-6")]
fn an_extracted_program_with_call_refuses_before_reading_files() {
    let directory = tempfile::tempdir().unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "missing.md", "authority": "agent-ix", "identity": "doc",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "body",
            "document": "Body"}},
        "clauses": [{"clause": "ParentOrder", "package": "doc"}]
    });
    request["request"].as_object_mut().unwrap().remove("clause");
    request["request"]["call"] = json!({"function": "seven", "arguments": []});

    let (exit, value) = run_refusal(directory.path(), &request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "extraction-requires-run", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
}

/// FR-662-AC-3 / TC-1744 step 2: the command preserves FR-030's missing
/// clause selection error with the original identity and authored binding.
#[test]
#[trace("TC-1744", "FR-662-AC-3")]
fn the_run_command_preserves_a_missing_markdown_clause_selection() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("spec.md"),
        "# Doc\n\n## Invariants\n\n### present_clause\n```ix:native\nopaque body\n```\n",
    )
    .unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "spec.md", "authority": "agent-ix", "identity": "ix://agent-ix/spec",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "body",
            "document": "Body"}},
        "clauses": [{"clause": "absent_clause", "package": "agent-ix/spec"}]
    });

    let (exit, value) = run_refusal(directory.path(), &request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "extraction-selection", "{value}");
    assert_eq!(
        value["details"]["original"],
        json!({
            "authority": "agent-ix", "identity": "ix://agent-ix/spec"
        }),
        "{value}"
    );
    assert_eq!(
        value["details"]["binding"],
        json!({
            "clause": "absent_clause", "package": "agent-ix/spec"
        }),
        "{value}"
    );
    assert_eq!(
        value["details"]["outcome"]["availability"]["state"], "available",
        "{value}"
    );
    assert!(value["details"]["outcome"]["clauses"].is_array(), "{value}");
}

/// FR-031-AC-7 (TC-109): unavailable Quire extraction is reported at the
/// Quire stage and retains the completed extraction outcome.
#[test]
#[trace("TC-109", "FR-031-AC-7")]
fn the_run_command_preserves_an_unavailable_markdown_extraction() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("spec.md"),
        "# Doc\n\nNo clauses here.\n",
    )
    .unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "spec.md", "authority": "agent-ix", "identity": "ix://agent-ix/spec",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "body",
            "document": "Body"}},
        "clauses": [{"clause": "ParentOrder", "package": "agent-ix/spec"}]
    });

    let (exit, value) = run_refusal(directory.path(), &request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "quire", "{value}");
    assert_eq!(
        value["details"]["original"]["identity"], "ix://agent-ix/spec",
        "{value}"
    );
    assert_eq!(
        value["details"]["binding"]["clause"], "ParentOrder",
        "{value}"
    );
    assert!(
        value["details"]["outcome"]["availability"].is_object(),
        "{value}"
    );
    assert!(
        value["details"]["outcome"]["diagnostics"].is_array(),
        "{value}"
    );
}

/// FR-031-AC-5/10 (TC-109): the command writes the extraction record and
/// the strict native-result reader returns the same complete member.
#[test]
#[trace("TC-109", "FR-031-AC-5", "FR-031-AC-10")]
fn the_run_command_writes_a_strictly_readable_markdown_extraction_record() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    // An extracted body declares one clause (FR-031-AC-9): the spine unit's
    // header and its first invariant, not its later clauses and function.
    let body = spine::unit_text()
        .lines()
        .take_while(|line| !line.starts_with("invariant NoCycle"))
        .collect::<Vec<_>>()
        .join("\n");
    std::fs::write(
        directory.path().join("spec.md"),
        format!("# Doc\n\n## Invariants\n\n### parent_order\n```ix:native\n{body}\n```\n"),
    )
    .unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "spec.md", "authority": "agent-ix", "identity": "ix://agent-ix/spec",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "body",
            "document": "Body"}},
        "clauses": [{"clause": "parent_order", "package": spine::PACKAGE_IDENTITY}]
    });
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();

    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    assert_eq!(result.exit_code, 0, "{}", result.value);
    let extraction = &result.value.as_value()["extraction"];
    assert_eq!(extraction["original"]["identity"], "ix://agent-ix/spec");
    assert_eq!(extraction["body"]["identity"], "body");
    assert_eq!(extraction["body"]["document"], "Body");
    assert_eq!(extraction["binding"]["clause"], "parent_order");
    assert!(extraction["outcome"]["clauses"].is_array());
    assert!(extraction["map"]["segments"].is_array());
    let encoded = serde_json::to_vec(result.value.as_value()).unwrap();
    let read = fsl_replay::spine::read_native_run_result(&encoded).unwrap();
    let fsl_replay::spine::NativeRunResult::Clause(record) = read else {
        panic!("expected a clause result");
    };
    let decoded_extraction = serde_json::to_value(record.extraction()).unwrap();
    assert_eq!(&decoded_extraction, extraction);
}

/// FR-031-AC-8 (TC-109): a compile refusal's body span is mapped into exact
/// original-document coordinates in the command's extraction record.
#[test]
#[trace("TC-109", "FR-031-AC-8")]
fn the_run_command_maps_a_compile_refusal_to_original_markdown_regions() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let markdown = "# Ω Doc\n\n## Invariants\n\n### compile_error\n```ix:native\nthis is not an FSL unit\n```\n";
    std::fs::write(directory.path().join("spec.md"), markdown).unwrap();
    let mut request = current_clause_request();
    request["request"]["program"] = json!({
        "source": {"file": "spec.md", "authority": "agent-ix", "identity": "ix://agent-ix/spec",
            "document": "Doc", "formal_revision": 1},
        "extraction": {"body": {"authority": "agent-ix", "identity": "body",
            "document": "Body"}},
        "clauses": [{"clause": "compile_error", "package": spine::PACKAGE_IDENTITY}]
    });
    let path = directory.path().join("request.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();

    let result = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    ))
    .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    assert_eq!(result.exit_code, 20, "{}", result.value);
    let document = result.value.as_value();
    assert_eq!(document["disposition"]["stage"], "compile", "{document}");
    let locus = &document["disposition"]["refusal"]["locus"];
    let (body_start, body_end) = if locus["kind"] == "located" {
        (
            locus["span"]["start"]["byte"].as_u64().unwrap() as usize,
            locus["span"]["end"]["byte"].as_u64().unwrap() as usize,
        )
    } else {
        (
            locus["start"].as_u64().unwrap() as usize,
            locus["end"].as_u64().unwrap() as usize,
        )
    };
    let extraction = &document["extraction"];
    let source = fsl_foundation::Source::read(
        SourceIdentity::new("agent-ix", "ix://agent-ix/spec"),
        "spec.md",
        markdown.as_bytes(),
        markdown.len(),
    )
    .unwrap();
    let expected: Vec<Value> = extraction["map"]["segments"]
        .as_array()
        .unwrap()
        .iter()
        .filter_map(|segment| {
            let segment_body_start = segment["body_start"].as_u64()? as usize;
            let segment_body_end = segment["body_end"].as_u64()? as usize;
            let overlap_start = body_start.max(segment_body_start);
            let overlap_end = body_end.min(segment_body_end);
            (overlap_start < overlap_end).then(|| {
                let segment_original_start = segment["original_start"].as_u64().unwrap() as usize;
                let original_start = segment_original_start + overlap_start - segment_body_start;
                let original_end = original_start + overlap_end - overlap_start;
                let span = source
                    .locate(fsl_foundation::Span {
                        start: original_start,
                        end: original_end,
                    })
                    .unwrap();
                json!({"start": span.start, "end": span.end})
            })
        })
        .collect();
    assert!(
        !expected.is_empty(),
        "body refusal locus maps through the extraction record"
    );
    assert_eq!(
        extraction["original_regions"],
        json!(expected),
        "{document}"
    );
}

/// FR-663-AC-1 (TC-1745): a completed parse's outcome document carries the
/// `parsed` report of the labels, path, byte count and S1 usage.
#[test]
#[trace("TC-1745", "FR-663-AC-1")]
fn the_parse_outcome_reports_the_parsed_unit() {
    const FIXTURE: &[u8] = include_bytes!("../fixtures/spine-compile.native");
    let identity = SourceIdentity::new("agent-ix", "test:parent");
    let result = parse(
        &ParseRequest {
            source: &identity,
            path: "tests/fixtures/spine-compile.native",
            bytes: FIXTURE,
        },
        SyntaxLimits::default(),
        &Cancel::new(),
    );
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&OutcomeDocument::from_parse(&result))
            .unwrap(),
    )
    .unwrap();
    let report = &document["result"];
    assert_eq!(report["kind"], "parsed", "{document}");
    assert_eq!(
        report["source"],
        json!({"authority": "agent-ix", "identity": "test:parent"})
    );
    assert_eq!(report["path"], "tests/fixtures/spine-compile.native");
    assert_eq!(report["bytes"], FIXTURE.len().to_string());
    assert_eq!(report["usage"].as_array().unwrap().len(), 4);
    let settings: Vec<&str> = report["usage"]
        .as_array()
        .expect("usage is an array")
        .iter()
        .map(|row| row["setting"].as_str().unwrap())
        .collect();
    assert_eq!(
        settings,
        ["s1.input_bytes", "s1.tokens", "s1.nodes", "s1.work_units"]
    );
    assert_eq!(report["usage"][0]["used"], FIXTURE.len().to_string());

    let malformed = format!(
        "{}\nfunction Broken using v(): Boolean pure {{ a < b < c }}\n",
        std::str::from_utf8(FIXTURE).unwrap()
    );
    let malformed = parse(
        &ParseRequest {
            source: &identity,
            path: "tests/fixtures/broken.native",
            bytes: malformed.as_bytes(),
        },
        SyntaxLimits::default(),
        &Cancel::new(),
    );
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&OutcomeDocument::from_parse(
            &malformed,
        ))
        .unwrap(),
    )
    .unwrap();
    assert_eq!(document["result"]["kind"], "parsed", "{document}");
    assert!(
        document["diagnostics"]
            .as_array()
            .unwrap()
            .iter()
            .any(|diagnostic| { diagnostic["code"] == "invalid_syntax" }),
        "{document}"
    );

    let blank = SourceIdentity::new("", "test:parent");
    let refused = parse(
        &ParseRequest {
            source: &blank,
            path: "tests/fixtures/spine-compile.native",
            bytes: FIXTURE,
        },
        SyntaxLimits::default(),
        &Cancel::new(),
    );
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&OutcomeDocument::from_parse(
            &refused,
        ))
        .unwrap(),
    )
    .unwrap();
    assert!(document["result"].is_null(), "{document}");
}

fn handoff_request(directory: &Path, handoff: Value) -> std::path::PathBuf {
    std::fs::copy(
        "tests/fixtures/spine-compile.native",
        directory.join("program.native"),
    )
    .unwrap();
    let request = json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file": "program.native", "authority": "agent-ix",
            "identity": "test:spine", "document": "Spine", "formal_revision": 1}},
        "handoff": handoff
    }});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

/// FR-665-AC-1 (TC-1748): a compile request's `handoff` member writes the
/// checked-package handoff directory beside the compile.
#[test]
#[trace("TC-1748", "FR-665-AC-1")]
fn a_compile_handoff_member_writes_the_directory() {
    let directory = tempfile::tempdir().unwrap();
    let path = handoff_request(
        directory.path(),
        json!({"directory": "handoff", "package_name": "spine",
            "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
    );
    let package = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    let handoff = directory.path().join("handoff");
    assert_eq!(
        std::fs::read(handoff.join("checked-package.json")).unwrap(),
        package
    );
    let selection: Value =
        serde_json::from_slice(&std::fs::read(handoff.join("selection.json")).unwrap()).unwrap();
    assert_eq!(selection["format"], "filament.checked-handoff.selection/1");
    assert_eq!(
        selection["package"]["source_identity"],
        json!({"authority": "agent-ix", "identity": "test:spine"})
    );
    assert_eq!(
        std::fs::read(handoff.join(selection["package"]["unit"].as_str().unwrap())).unwrap(),
        std::fs::read(directory.path().join("program.native")).unwrap()
    );
    fsl_command::checked_handoff::compile(&handoff)
        .expect("the handoff recompiles with its caller-selected source identity");
    for file in ["identities.json", "equality.json", "inventory.json"] {
        assert!(handoff.join(file).is_file(), "{file}");
    }
    assert!(!handoff.join("mutations").exists());
}

/// FR-665's existing destination refusal leaves every existing byte intact.
#[test]
#[trace("TC-1748", "FR-665-AC-1")]
fn a_compile_handoff_refuses_an_existing_destination_without_mutation() {
    let directory = tempfile::tempdir().unwrap();
    let handoff = directory.path().join("handoff");
    std::fs::create_dir(&handoff).unwrap();
    std::fs::write(handoff.join("sentinel"), b"keep me").unwrap();
    let request = handoff_request(
        directory.path(),
        json!({"directory": "handoff", "package_name": "spine",
            "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
    );
    let mut request_wire: Value =
        serde_json::from_slice(&std::fs::read(&request).unwrap()).unwrap();
    request_wire["request"]["output"] = json!("package.json");
    std::fs::write(&request, serde_json::to_vec(&request_wire).unwrap()).unwrap();

    let (exit, value) = compile_refusal(&request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(std::fs::read(handoff.join("sentinel")).unwrap(), b"keep me");
    assert_eq!(std::fs::read_dir(&handoff).unwrap().count(), 1);
    assert!(!directory.path().join("package.json").exists());
}

/// FR-665/FR-517: supplied execution points are checked against authored
/// declarations and are never silently discarded by the handoff path.
#[test]
#[trace("TC-1748", "FR-665-AC-2")]
fn handoff_execution_points_are_applied_during_compile() {
    let directory = tempfile::tempdir().unwrap();
    let path = handoff_request(
        directory.path(),
        json!({"directory": "handoff", "package_name": "spine",
            "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["handoff"]["execution_points"] = json!({
        "MissingClause": {"kind": "pre", "operation": "set"}
    });
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let error = fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect_err("the unknown clause refuses");
    let refusal = error.value().unwrap();
    assert_eq!(error.category().exit_code(), 20, "{refusal}");
    assert!(
        refusal.to_string().contains("missing_declaration"),
        "{refusal}"
    );
    assert!(refusal.to_string().contains("MissingClause"), "{refusal}");
    assert!(!directory.path().join("handoff").exists());
}

/// FR-665: malformed execution-point values refuse at request admission and
/// leave the handoff destination absent.
#[test]
#[trace("TC-1748", "FR-665-AC-3")]
fn malformed_handoff_execution_points_refuse_before_writing() {
    let directory = tempfile::tempdir().unwrap();
    let path = handoff_request(
        directory.path(),
        json!({"directory": "handoff", "package_name": "spine",
            "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["handoff"]["execution_points"] = json!({
        "ParentOrder": {"kind": "before-operation", "operation": "set"}
    });
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let (exit, refusal) = compile_refusal(&path);
    assert_eq!(exit, 20, "{refusal}");
    assert_eq!(refusal["code"], "invalid-request", "{refusal}");
    assert_eq!(refusal["stage"], "request", "{refusal}");
    assert!(
        refusal.to_string().contains("execution_points"),
        "{refusal}"
    );
    assert!(!directory.path().join("handoff").exists());
}

/// FR-665-AC-3 (TC-1748): a missing native-join budget, invalid corpus name or
/// unknown handoff member refuses at request admission and writes no directory.
#[test]
#[trace("TC-1748", "FR-665-AC-3")]
fn invalid_handoff_members_refuse_before_writing() {
    let cases = [
        (
            json!({"directory": "handoff", "package_name": "spine"}),
            "native_join",
        ),
        (
            json!({"directory": "handoff", "package_name": "spine", "corpus": "all",
                "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
            "corpus",
        ),
        (
            json!({"directory": "handoff", "package_name": "spine", "digest": "sha256",
                "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
            "digest",
        ),
    ];
    for (handoff, member) in cases {
        let directory = tempfile::tempdir().unwrap();
        let path = handoff_request(directory.path(), handoff);
        let (exit, value) = compile_refusal(&path);
        assert_eq!(exit, 20, "{member}: {value}");
        assert_eq!(value["code"], "invalid-request", "{member}: {value}");
        assert_eq!(value["stage"], "request", "{member}: {value}");
        assert!(value.to_string().contains(member), "{member}: {value}");
        assert!(!directory.path().join("handoff").exists());
    }
}

/// The `version` operation over FSL's own linked registry, written as
/// `format` and one `kind`.
fn version_bytes(format: &str, kind: Option<&str>) -> Vec<u8> {
    let request = fsl_command::command::VersionRequest::from_wire(Some(format), kind)
        .expect("a format and a list name");
    fsl_command::command::version(&request, &fsl_command::linked_registry().expect("linked"))
        .expect("version writes")
        .bytes
}

/// FR-661 / FSpec FR-560-AC-1, AC-3 (TC-1742, FSpec-TC-1240): `version`
/// writes a `filament.build-inventory/v1` document holding the five lists,
/// `--kind` selects one of them, and an unknown list is refused naming the
/// value and the five names.
#[test]
#[trace("TC-1742", "FR-661-AC-1", "TC-1742", "FR-661-AC-3")]
#[trace(
    "FSpec-TC-1240",
    "FSpec-FR-560-AC-1",
    "FSpec-TC-1240",
    "FSpec-FR-560-AC-3"
)]
fn version_emits_the_build_inventory_and_kind_selects_one_list() {
    let lists = ["editions", "profiles", "families", "features", "consumers"];
    let bytes = version_bytes("json", None);
    let document: Value = serde_json::from_slice(&bytes).expect("one JSON document");
    assert_eq!(
        document["application"]["version"],
        filament_spec_language::VERSION
    );
    assert_eq!(
        document["format"], "filament.build-inventory/v1",
        "{document}"
    );
    for list in lists {
        assert!(document[list].is_array(), "{list}: {document}");
    }
    assert!(document["editions"]
        .as_array()
        .unwrap()
        .contains(&json!("1-draft")));
    let features: Vec<String> = fsl_semantics::library::bundle::CapabilityId::complete_inventory()
        .iter()
        .map(|id| id.as_str().to_owned())
        .collect();
    assert_eq!(document["features"], json!(features));
    for feature in ["V1-SRC-016", "V1-TYPE-032", "V1-TOOL-011"] {
        assert!(document["features"]
            .as_array()
            .unwrap()
            .contains(&json!(feature)));
    }
    assert_eq!(version_bytes("json", None), bytes);

    let selected_features: Value = serde_json::from_slice(&version_bytes("json", Some("features")))
        .expect("one selected features document");
    assert_eq!(selected_features["features"], document["features"]);

    let selected: Value =
        serde_json::from_slice(&version_bytes("json", Some("profiles"))).expect("one document");
    let members: Vec<&str> = selected
        .as_object()
        .unwrap()
        .keys()
        .map(String::as_str)
        .collect();
    assert_eq!(members, ["application", "format", "profiles"]);
    assert_eq!(selected["application"], document["application"]);

    let refused = fsl_command::command::VersionRequest::from_wire(None, Some("widgets"))
        .expect_err("widgets is no list")
        .to_string();
    for name in std::iter::once("widgets").chain(lists) {
        assert!(refused.contains(name), "{name}: {refused}");
    }
}

/// FR-661-AC-5, FSpec FR-560-AC-1 (TC-1742): with no `--format`, `version`
/// writes the text form.
#[test]
#[trace("TC-1742", "FR-661-AC-5", "FSpec-TC-1240", "FSpec-FR-560-AC-1")]
fn version_writes_text_by_default() {
    let request = fsl_command::command::VersionRequest::from_wire(None, None).unwrap();
    let output =
        fsl_command::command::version(&request, &fsl_command::linked_registry().expect("linked"))
            .expect("version writes");
    let text = String::from_utf8(output.bytes).expect("text");
    assert!(
        text.starts_with("application filament-spec-language "),
        "{text}"
    );
    assert!(text.contains("\nen-1 "), "{text}");
}

/// One CLI invocation, in process. The FSL workspace builds no binary and
/// depends on no driver (FR-287), so the invocation goes through the command
/// owner's in-process entry, `fsl_command::command::run`, as the driver
/// would hand it its argv: the argv is written to `argv.json` in `directory`
/// and run. Until the command owner takes these invocations, the call
/// refuses and the caller's assertion on the decided output fails.
fn driver(directory: &Path, arguments: &[&str]) -> Output {
    let path = directory.join("argv.json");
    std::fs::write(&path, json!({"argv": arguments}).to_string()).unwrap();
    run_file(&path)
}

/// The machine document on stdout, or `null` when stdout holds none, so the
/// caller's assertion on its members reports the difference.
fn stdout_json(output: &Output) -> Value {
    serde_json::from_slice(&output.stdout).unwrap_or(Value::Null)
}

/// FR-660-AC-5 (TC-1741): an extension definition document is a dependent
/// file charged against `dependent_bytes`.
#[test]
#[trace("TC-1741", "FR-660-AC-5")]
fn an_extension_document_is_charged_against_dependent_bytes() {
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "retention.json", "retention");
    let unit = format!(
        "{HEADER}profile r = \"ext.retention\";\n{FORM}\nfunction Keep using v (x: Integer): Integer pure {{ x }}\n"
    );
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    let request = json!({"format": "native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file": "unit.native", "authority": "agent-ix",
            "identity": "test:extension-run", "document": "Ext", "formal_revision": 1}},
        "call": {"function": "Keep", "arguments": [{"parameter": "x", "value": {"type": "integer", "value": "1"}}]},
        "extensions": [{"authority": "agent-ix", "identity": "ext.retention",
            "file": "retention.json"}]
    }});
    let path = directory.path().join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let total = unit.len()
        + std::fs::metadata(directory.path().join("retention.json"))
            .unwrap()
            .len() as usize;
    let limits = |dependent_bytes| fsl_command::command::RunLimits {
        dependent_bytes,
        ..fsl_command::command::RunLimits::default()
    };
    let error = fsl_command::command::run(&fsl_command::command::RunRequest {
        limits: limits(total - 1),
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    })
    .expect_err("one byte over the ceiling refuses");
    assert!(
        error
            .value()
            .unwrap()
            .to_string()
            .contains("dependent_bytes"),
        "{}",
        error.value().unwrap()
    );
    let result = fsl_command::command::run(&fsl_command::command::RunRequest {
        limits: limits(total),
        ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
    })
    .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    assert_eq!(result.exit_code, 0, "{}", result.value);
}

/// Compile a `1-draft` unit whose header holds `lines`, and return the
/// refusal's value, or `None` when it compiled.
fn compile_header(directory: &Path, name: &str, lines: &str) -> Option<Value> {
    let header = format!("language \"ix:native\" edition \"1-draft\";\n{lines}");
    let unit = format!("{name}.native");
    std::fs::write(directory.join(&unit), header).unwrap();
    let request = json!({"format": "native-compile/2","accounting_policy":"filament.value.accounting/v2", "request": {"models": [],
        "program": {"source": {"file": unit, "authority": "agent-ix",
            "identity": format!("test:{name}"), "document": "P",
            "formal_revision": 1}}}});
    let path = directory.join(format!("{name}.json"));
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .err()
        .map(|error| error.value().unwrap().clone())
}

/// FR-661-AC-2, FSpec FR-560-AC-2 (TC-1742, FSpec-TC-1240): every profile
/// `version` lists compiles when a header selects it with its `requires`
/// profiles, and none is spelled `quire.*`.
#[test]
#[trace("TC-1742", "FR-661-AC-2", "FSpec-TC-1240", "FSpec-FR-560-AC-2")]
fn every_listed_profile_is_accepted_by_a_header() {
    let directory = tempfile::tempdir().unwrap();
    let inventory: Value =
        serde_json::from_slice(&version_bytes("json", Some("profiles"))).expect("one document");
    let profiles = inventory["profiles"].as_array().unwrap();
    assert!(!profiles.is_empty());
    for (index, profile) in profiles.iter().enumerate() {
        let identity = profile["identity"].as_str().unwrap();
        assert!(!identity.starts_with("quire."), "{identity}");
        let mut header = String::new();
        for (alias, required) in profile["requires"].as_array().unwrap().iter().enumerate() {
            header.push_str(&format!(
                "profile r{alias} = \"{}\";\n",
                required.as_str().unwrap()
            ));
        }
        header.push_str(&format!("profile p = \"{identity}\";\n"));
        if let Some(value) = compile_header(directory.path(), &format!("unit{index}"), &header) {
            assert_ne!(value["code"], "unknown_profile", "{identity}: {value}");
        }
    }
}

/// FR-661-AC-9, FSpec FR-301-AC-3 (TC-1742): a header selecting a profile the
/// inventory does not list is refused `unknown_profile` before execution at
/// the header's profile locus.
#[test]
#[trace("TC-1742", "FR-661-AC-9", "FSpec-TC-1244", "FSpec-FR-301-AC-3")]
fn a_profile_absent_from_the_inventory_is_refused_at_its_locus() {
    let absent = "filament.nope/v1";
    let inventory = String::from_utf8(version_bytes("json", Some("profiles"))).unwrap();
    assert!(!inventory.contains(absent), "{inventory}");
    let directory = tempfile::tempdir().unwrap();
    let refusal = compile_header(
        directory.path(),
        "absent",
        &format!("profile p = \"{absent}\";\n"),
    )
    .expect("an unlisted profile is refused");
    assert_eq!(refusal["code"], "unknown_profile", "{refusal}");
    assert!(refusal.to_string().contains(absent), "{refusal}");
}

const SPINE_FIXTURE: &str = "tests/fixtures/spine-compile.native";

fn fence(heading: Option<&str>, body: &str) -> String {
    let heading = heading.map_or(String::new(), |id| format!("### {id}\n\n"));
    format!("{heading}```ix:native\n{body}```\n\n")
}

/// FR-662-AC-1, FSpec FR-563-AC-1 (TC-1743, FSpec-TC-1243): `check
/// --markdown` checks each native fence as its own named unit.
#[test]
#[trace("TC-1743", "FR-662-AC-1", "FSpec-TC-1243", "FSpec-FR-563-AC-1")]
#[trace("FSpec-TC-1244", "FSpec-FR-301-AC-5")]
fn check_markdown_names_each_fence_unit() {
    let directory = tempfile::tempdir().unwrap();
    let healthy = std::fs::read_to_string(SPINE_FIXTURE).unwrap();
    let broken = format!("{healthy}function Bad using v (x: Integer): Boolean pure {{ x }}\n");
    let document = format!(
        "# Spec\n\n{}{}```text\nnot checked\n```\n",
        fence(Some("Healthy"), &healthy),
        fence(Some("Broken"), &broken)
    );
    std::fs::write(directory.path().join("spec.md"), document).unwrap();
    let output = driver(
        directory.path(),
        &[
            "check",
            "--markdown",
            "agent-ix",
            "doc",
            "spec.md",
            "--format",
            "json",
        ],
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let outcome = stdout_json(&output);
    assert_eq!(outcome["operation"], "check", "{outcome}");
    let items = outcome["items"].as_array().expect("items");
    assert_eq!(items.len(), 2, "{outcome}");
    assert!(items[0].to_string().contains("doc#Healthy"), "{outcome}");
    let second = items[1].to_string();
    for fragment in ["ill_typed", "doc#Broken", "Broken", "spec.md"] {
        assert!(second.contains(fragment), "{fragment}: {outcome}");
    }
}

/// FR-662-AC-2 (TC-1743): two fences under one heading and a fence under no
/// heading refuse as their own items.
#[test]
#[trace("TC-1743", "FR-662-AC-2")]
fn check_markdown_refuses_doubled_and_headless_fences() {
    let directory = tempfile::tempdir().unwrap();
    let healthy = std::fs::read_to_string(SPINE_FIXTURE).unwrap();
    let document = format!(
        "{}{}{}",
        fence(None, &healthy),
        fence(Some("Twice"), &healthy),
        fence(None, &healthy)
    );
    std::fs::write(directory.path().join("spec.md"), document).unwrap();
    let output = driver(
        directory.path(),
        &[
            "check",
            "--markdown",
            "agent-ix",
            "doc",
            "spec.md",
            "--format",
            "json",
        ],
    );
    let text = String::from_utf8_lossy(&output.stdout);
    assert!(text.contains("missing_declaration"), "{output:?}");
    assert!(text.contains("extraction-clause-count"), "{output:?}");
    assert!(text.contains("\"actual\":2"), "{output:?}");
}

/// FSpec FR-563-AC-2 (FSpec-TC-1243): `check` without `--markdown` reads a
/// Markdown file as native source and refuses it.
#[test]
#[trace("FSpec-TC-1243", "FSpec-FR-563-AC-2")]
fn check_without_markdown_reads_native_source() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("spec.md"), "# Spec\n\ntext\n").unwrap();
    std::fs::write(directory.path().join("-spec.md"), "# Spec\n\ntext\n").unwrap();
    let output = driver(
        directory.path(),
        &["check", "agent-ix", "doc", "spec.md", "--format", "json"],
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    assert!(String::from_utf8_lossy(&output.stdout).contains("invalid_syntax"));
    let markdown = driver(
        directory.path(),
        &[
            "check",
            "--markdown",
            "agent-ix",
            "doc",
            "spec.md",
            "--format",
            "json",
        ],
    );
    assert_eq!(markdown.status.code(), Some(0), "{markdown:?}");
    for arguments in [vec!["check", "-spec.md"], vec!["check", "--", "-spec.md"]] {
        let dash_path = driver(directory.path(), &arguments);
        assert_eq!(dash_path.status.code(), Some(20), "{dash_path:?}");
        assert!(
            String::from_utf8_lossy(&dash_path.stdout).contains("invalid_syntax"),
            "{dash_path:?}"
        );
    }
}

const FENCE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction good using v(): Boolean pure { true }\n";

/// FR-662-AC-1, FSpec FR-563-AC-1 (TC-1743, FSpec-TC-1243): the healthy item
/// is a success with no diagnostic, and the refused item names its unit,
/// keeps its body span and gives the Markdown line and column of the
/// offending token.
#[test]
#[trace("TC-1743", "FR-662-AC-1", "FSpec-TC-1243", "FSpec-FR-563-AC-1")]
fn check_markdown_items_carry_exact_units_spans_and_markdown_coordinates() {
    let directory = tempfile::tempdir().unwrap();
    let broken = FENCE_UNIT.replace("true", "1 + true");
    let document = format!(
        "## Spec\n\n{}{}",
        fence(Some("Healthy"), FENCE_UNIT),
        fence(Some("Broken"), &broken)
    );
    std::fs::write(directory.path().join("spec.md"), &document).unwrap();
    let output = driver(
        directory.path(),
        &[
            "check",
            "--markdown",
            "agent-ix",
            "doc",
            "spec.md",
            "--format",
            "json",
        ],
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let outcome = stdout_json(&output);
    assert_eq!(outcome["category"], "refusal", "{outcome}");
    let items = outcome["items"].as_array().expect("items");
    assert_eq!(items.len(), 2, "{outcome}");

    let healthy = &items[0];
    assert_eq!(healthy["category"], "success", "{outcome}");
    assert_eq!(healthy["diagnostics"], json!([]), "{outcome}");
    assert_eq!(healthy["first_line"], 6, "{outcome}");
    assert_eq!(
        healthy["unit"],
        json!({"document": {"authority": "agent-ix", "identity": "doc"},
            "path": "spec.md", "clause": "Healthy",
            "body": {"authority": "agent-ix", "identity": "doc#Healthy"}}),
        "{outcome}"
    );

    let refused = &items[1];
    assert_eq!(refused["category"], "refusal", "{outcome}");
    assert_eq!(refused["first_line"], 14, "{outcome}");
    let diagnostic = &refused["diagnostics"][0];
    assert_eq!(diagnostic["code"], "ill_typed", "{outcome}");
    assert_eq!(
        diagnostic["unit"],
        json!({"document": {"authority": "agent-ix", "identity": "doc"},
            "path": "spec.md", "clause": "Broken",
            "body": {"authority": "agent-ix", "identity": "doc#Broken"}}),
        "{outcome}"
    );
    let body_start = document.find(&broken).unwrap();
    let token = broken.find("1 + true").unwrap();
    assert_eq!(diagnostic["locus"]["kind"], "region", "{outcome}");
    assert_eq!(diagnostic["locus"]["start"], token, "{outcome}");
    assert_eq!(
        diagnostic["locus"]["end"],
        token + "1 + true".len(),
        "{outcome}"
    );
    let regions = diagnostic["original_regions"].as_array().expect("regions");
    assert_eq!(regions.len(), 1, "{outcome}");
    assert_eq!(regions[0]["kind"], "located", "{outcome}");
    assert_eq!(regions[0]["file"], "spec.md", "{outcome}");
    assert_eq!(
        regions[0]["span"]["start"],
        json!({"byte": body_start + token, "line": 16, "column": 41}),
        "{outcome}"
    );
    assert_eq!(
        regions[0]["span"]["end"],
        json!({"byte": body_start + token + "1 + true".len(), "line": 16, "column": 49}),
        "{outcome}"
    );
}

/// FR-662-AC-2 (TC-1743): a fence no heading owns refuses
/// `missing_declaration`/`missing-name` located at its first line, and the
/// result of the fence under a heading is unchanged.
#[test]
#[trace("TC-1743", "FR-662-AC-2")]
fn check_markdown_headless_fence_refuses_missing_name_at_its_first_line() {
    let directory = tempfile::tempdir().unwrap();
    let document = format!(
        "# Spec\n\n{}{}",
        fence(None, FENCE_UNIT),
        fence(Some("Good"), FENCE_UNIT)
    );
    std::fs::write(directory.path().join("spec.md"), document).unwrap();
    let output = driver(
        directory.path(),
        &["check", "--markdown", "agent-ix", "doc", "spec.md"],
    );
    assert_eq!(output.status.code(), Some(20), "{output:?}");
    let outcome = stdout_json(&output);
    let items = outcome["items"].as_array().expect("items");
    assert_eq!(items.len(), 2, "{outcome}");
    assert_eq!(items[0]["first_line"], 4, "{outcome}");
    assert_eq!(items[0]["unit"]["clause"], Value::Null, "{outcome}");
    assert_eq!(
        items[0]["unit"]["body"]["identity"], "doc#unowned-3",
        "{outcome}"
    );
    let diagnostic = &items[0]["diagnostics"][0];
    assert_eq!(diagnostic["code"], "missing_declaration", "{outcome}");
    assert_eq!(diagnostic["cause"], "missing-name", "{outcome}");
    assert_eq!(
        diagnostic["original_regions"][0]["span"]["start"]["line"],
        4
    );
    assert_eq!(items[1]["category"], "success", "{outcome}");
    assert_eq!(items[1]["diagnostics"], json!([]), "{outcome}");
    assert_eq!(
        items[1]["unit"]["body"]["identity"], "doc#Good",
        "{outcome}"
    );
}

/// The refusal envelope of one argv `check` request: exit status and the
/// machine value on stderr.
fn check_refusal(directory: &Path, arguments: &[&str]) -> (Option<i32>, Value) {
    let output = driver(directory, arguments);
    let value = serde_json::from_slice(&output.stderr).unwrap_or(Value::Null);
    (output.status.code(), value)
}

/// FSpec FR-563 (FSpec-TC-1243): every argv `check` grammar refusal is
/// `invalid-request` at stage `request`, exit 20, naming the option. `--format
/// text` is refused until QSL-2981 serves the text form.
#[test]
#[trace("FSpec-TC-1243", "FSpec-FR-563-AC-2")]
fn check_argv_refuses_each_malformed_grammar() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("spec.md"), "# Spec\n").unwrap();
    let cases: [(&[&str], &str); 11] = [
        (
            &["check", "--markdown", "spec.md"],
            "check expects [--markdown] [--extensions <file>] [--format json] a source, or --fences --root <path> --module-root <path> --alias <name> <artifact>...",
        ),
        (
            &["check", "--bogus", "spec.md"],
            "check option --bogus is not recognized",
        ),
        (
            &["check", "--markdown", "--markdown", "agent-ix", "doc", "spec.md"],
            "check option --markdown is given more than once",
        ),
        (
            &["check", "--format", "json", "--format", "json", "spec.md"],
            "check option --format is given more than once",
        ),
        (
            &["check", "--extensions", "s.json", "--extensions", "s.json", "spec.md"],
            "check option --extensions is given more than once",
        ),
        (
            &["check", "spec.md", "--format"],
            "check option --format expects a value",
        ),
        (
            &["check", "spec.md", "--extensions"],
            "check option --extensions expects a value",
        ),
        (
            &["check", "--extensions", "--markdown", "agent-ix", "doc", "spec.md"],
            "check option --extensions expects a value",
        ),
        (
            &["check", "--format", "text", "spec.md"],
            "check supports only json",
        ),
        (
            &["check"],
            "check expects [--markdown] [--extensions <file>] [--format json] a source, or --fences --root <path> --module-root <path> --alias <name> <artifact>...",
        ),
        (
            &["check", "agent-ix", "doc"],
            "check expects [--markdown] [--extensions <file>] [--format json] a source, or --fences --root <path> --module-root <path> --alias <name> <artifact>...",
        ),
    ];
    for (arguments, message) in cases {
        let (exit, value) = check_refusal(directory.path(), arguments);
        assert_eq!(exit, Some(20), "{arguments:?}: {value}");
        assert_eq!(value["code"], "invalid-request", "{arguments:?}: {value}");
        assert_eq!(value["stage"], "request", "{arguments:?}: {value}");
        assert!(
            value.to_string().contains(message),
            "{arguments:?}: {value}"
        );
    }
}

/// FSpec FR-562-AC-1 (FSpec-TC-1242): the one-operand form with
/// `--extensions` is accepted and supplies the definition.
#[test]
#[trace("FSpec-TC-1242", "FSpec-FR-562-AC-1")]
fn check_extensions_accepts_the_one_operand_form() {
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "retention.json", "retention");
    extension_set(
        directory.path(),
        json!([{"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"}]),
    );
    std::fs::rename(
        directory.path().join("set.json"),
        directory.path().join("-set.json"),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}profile r = \"ext.retention\";\n{FORM}\n"),
    )
    .unwrap();
    let output = driver(
        directory.path(),
        &["check", "--extensions", "-set.json", "unit.native"],
    );
    assert_eq!(output.status.code(), Some(0), "{output:?}");
}

/// FR-663-AC-2 (TC-1745): the `parsed` report is stable, and a token bound
/// equal to the count reached reports `used` equal to `bound`.
#[test]
#[trace("TC-1745", "FR-663-AC-2")]
fn the_parsed_report_is_stable_and_reports_a_reached_bound() {
    let bytes = std::fs::read(SPINE_FIXTURE).unwrap();
    let identity = SourceIdentity::new("agent-ix", "test:parent");
    let report = |limits: SyntaxLimits| -> Value {
        let result = parse(
            &ParseRequest {
                source: &identity,
                path: SPINE_FIXTURE,
                bytes: &bytes,
            },
            limits,
            &Cancel::new(),
        );
        let document: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&OutcomeDocument::from_parse(
                &result,
            ))
            .unwrap(),
        )
        .unwrap();
        document["result"].clone()
    };
    let first = report(SyntaxLimits::default());
    assert_eq!(first["kind"], "parsed", "{first}");
    assert_eq!(first, report(SyntaxLimits::default()));
    let tokens: usize = first["usage"][1]["used"].as_str().unwrap().parse().unwrap();
    let bounded = report(SyntaxLimits {
        tokens,
        ..SyntaxLimits::default()
    });
    assert_eq!(bounded["usage"][1]["setting"], "s1.tokens");
    assert_eq!(bounded["usage"][1]["bound"], bounded["usage"][1]["used"]);
}

/// FR-663-AC-3 (TC-1746): a snapshot admission refusal carries a document
/// locus naming the object and member, and a positionless refusal a `null`
/// locus.
#[test]
#[trace("TC-1746", "FR-663-AC-3")]
fn snapshot_refusals_carry_a_document_locus() {
    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let snapshot_path = directory.path().join("spine-snapshot.json");
    let healthy_snapshot = std::fs::read(&snapshot_path).unwrap();
    let mut snapshot: Value = serde_json::from_slice(&healthy_snapshot).unwrap();
    let snapshot_labels = snapshot["identity"].clone();
    for object in snapshot["populations"][0]["objects"]
        .as_array_mut()
        .unwrap()
    {
        if object["key"] == "child" {
            object["fields"].as_object_mut().unwrap().remove("parent");
        }
    }
    std::fs::write(&snapshot_path, snapshot.to_string()).unwrap();
    let path = directory.path().join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&current_clause_request()).unwrap(),
    )
    .unwrap();
    let text = match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => result.value.to_string(),
        Err(error) => error.value().unwrap().to_string(),
    };
    assert!(text.contains("missing-member"), "{text}");
    let result: Value = serde_json::from_str(&text).unwrap();
    let locus = &result["disposition"]["refusal"]["locus"];
    assert_eq!(locus["kind"], "document", "{result}");
    assert_eq!(locus["document"], snapshot_labels, "{result}");
    assert_eq!(locus["path"], "spine-snapshot.json", "{result}");
    assert_eq!(
        locus["object"]["population"], "ix://example/config-version/config_history",
        "{result}"
    );
    assert_eq!(locus["object"]["key"], "child", "{result}");
    assert_eq!(locus["member"], "parent", "{result}");
    assert!(
        locus["pointer"]
            .as_str()
            .unwrap()
            .starts_with("/populations/"),
        "{result}"
    );
    assert_ne!(locus["pointer"], "/child", "{result}");

    let mut snapshot: Value = serde_json::from_slice(&healthy_snapshot).unwrap();
    for object in snapshot["populations"][0]["objects"]
        .as_array_mut()
        .unwrap()
    {
        if object["key"] == "child" {
            object["fields"]["unexpected"] = json!({"integer": "1"});
        }
    }
    std::fs::write(&snapshot_path, snapshot.to_string()).unwrap();
    let text = match fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &path,
        &crate::negotiation::Fr290,
    )) {
        Ok(result) => result.value.to_string(),
        Err(error) => error.value().unwrap().to_string(),
    };
    assert!(text.contains("unknown-member"), "{text}");
    let result: Value = serde_json::from_str(&text).unwrap();
    let locus = &result["disposition"]["refusal"]["locus"];
    assert_eq!(locus["kind"], "document", "{result}");
    assert_eq!(locus["document"], snapshot_labels, "{result}");
    assert_eq!(locus["path"], "spine-snapshot.json", "{result}");
    assert_eq!(locus["object"]["key"], "child", "{result}");
    assert_eq!(locus["member"], "unexpected", "{result}");
    assert!(
        locus["pointer"]
            .as_str()
            .unwrap()
            .ends_with("/fields/unexpected"),
        "{result}"
    );
    assert_ne!(locus["pointer"], "/child", "{result}");

    let absent = fsl_command::command::run(&fsl_command::command::RunRequest::new(
        &directory.path().join("absent.json"),
        &crate::negotiation::Fr290,
    ))
    .expect_err("an absent request refuses");
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&absent.outcome_document()).unwrap(),
    )
    .unwrap();
    let diagnostic = &document["diagnostics"][0];
    assert!(
        diagnostic.get("locus").is_some_and(Value::is_null),
        "{document}"
    );
}

/// FR-267-AC-25/27 (TC-3081): snapshot admissions and model headers written
/// through `command::run` retain their document locus through strict read-back.
#[test]
#[trace("TC-3081", "FR-267-AC-25", "FR-267-AC-27")]
#[trace("TC-465", "FR-106-AC-82")]
fn snapshot_and_model_header_refusals_round_trip_document_loci() {
    let cases = [
        (
            "missing-parent",
            "missing-member",
            Some("parent"),
            "parent",
            "/populations/0/objects/1/fields/parent",
            Some(("ix://example/config-version/config_history", "child")),
            Some("parent"),
        ),
        (
            "unknown-field",
            "unknown-member",
            Some("extra"),
            "extra",
            "/populations/0/objects/1/fields/extra",
            Some(("ix://example/config-version/config_history", "child")),
            Some("extra"),
        ),
        (
            "wrong-kind",
            "wrong-value-kind",
            Some("kind"),
            "kind",
            "/populations/0/objects/1/fields/versionNumber/kind",
            Some(("ix://example/config-version/config_history", "child")),
            Some("versionNumber"),
        ),
        (
            "model-version",
            "unknown-member",
            Some("version"),
            "version",
            "/model/version",
            None,
            Some("model.version"),
        ),
        (
            "model-digest",
            "unknown-member",
            Some("digest"),
            "digest",
            "/model/digest",
            None,
            Some("model.digest"),
        ),
    ];
    for (case, cause, field_member, locus_member, pointer, object, field) in cases {
        let directory = tempfile::tempdir().unwrap();
        spine::write(directory.path(), Case::Healthy).unwrap();
        let snapshot_path = directory.path().join("spine-snapshot.json");
        let mut snapshot: Value =
            serde_json::from_slice(&std::fs::read(&snapshot_path).unwrap()).unwrap();
        let labels = snapshot["identity"].clone();
        match case {
            "missing-parent" => {
                snapshot["populations"][0]["objects"][1]["fields"]
                    .as_object_mut()
                    .unwrap()
                    .remove("parent");
            }
            "unknown-field" => {
                snapshot["populations"][0]["objects"][1]["fields"]["extra"] =
                    json!({"integer": "1"});
            }
            "wrong-kind" => {
                snapshot["populations"][0]["objects"][1]["fields"]["versionNumber"] =
                    json!({"kind": 1});
            }
            "model-version" => snapshot["model"]["version"] = json!(1),
            "model-digest" => snapshot["model"]["digest"] = json!("abc"),
            _ => unreachable!("the case table is exhaustive"),
        }
        std::fs::write(&snapshot_path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
        let request_path = directory.path().join("request.json");
        std::fs::write(
            &request_path,
            serde_json::to_vec(&current_clause_request()).unwrap(),
        )
        .unwrap();
        let (wire, record) = run_clause_refusal(&request_path);
        assert_eq!(wire["disposition"]["stage"], "admit", "{case}: {wire}");
        assert_document_refusal(
            &record,
            &labels,
            pointer,
            field_member,
            locus_member,
            object,
            cause,
            field,
        );
    }

    let directory = tempfile::tempdir().unwrap();
    spine::write(directory.path(), Case::Healthy).unwrap();
    let request_path = directory.path().join("request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&current_clause_request()).unwrap(),
    )
    .unwrap();
    let output = run_file(&request_path);
    assert_eq!(output.status.code(), Some(0), "{output:?}");
    let read = fsl_replay::spine::read_native_run_result(&output.stdout)
        .expect("the healthy run reads back");
    let fsl_replay::spine::NativeRunResult::Clause(record) = read else {
        panic!("the healthy run writes a clause record");
    };
    assert!(record.refusal_locus().is_none());
}

/// FR-664-AC-2 (TC-1747): FR-652's context and value-invariants selections
/// refuse a `parameters` member before any file is read.
#[test]
#[trace("TC-1747", "FR-664-AC-2")]
fn context_and_value_invariant_selections_refuse_parameters() {
    let directory = tempfile::tempdir().unwrap();
    let mut context_request = current_clause_request();
    context_request["request"]["clause"]["selection"] = json!({
        "context": {"name": "Consistent", "invocation": "i1", "side": "pre",
            "parameters": {}}
    });
    let (exit, value) = run_refusal(directory.path(), &context_request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert!(value.to_string().contains("parameters"), "{value}");

    let mut value_invariants_request = current_clause_request();
    value_invariants_request["request"]
        .as_object_mut()
        .unwrap()
        .remove("clause");
    value_invariants_request["request"]["items"] = json!({
        "observations": {"s1": "spine-snapshot.json"},
        "selections": [{"value_invariants": {"snapshot": "s1", "parameters": {}}}]
    });
    let (exit, value) = run_refusal(directory.path(), &value_invariants_request);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert!(value.to_string().contains("parameters"), "{value}");
    assert!(!value.to_string().contains("unknown variant"), "{value}");
}

/// FR-665-AC-2, FSpec FR-301-AC-5 (TC-1748, FSpec-TC-1244): `inspect
/// --handoff` verifies a written handoff and refuses an altered one.
#[test]
#[trace("TC-1748", "FR-665-AC-2", "FSpec-TC-1244", "FSpec-FR-301-AC-5")]
fn inspect_handoff_verifies_and_refuses_an_altered_copy() {
    let directory = tempfile::tempdir().unwrap();
    let path = handoff_request(
        directory.path(),
        json!({"directory": "handoff", "package_name": "spine",
            "native_join": {"work_units": 1_000_000, "storage": 1_000_000}}),
    );
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .unwrap_or_else(|error| panic!("{}", error.value().unwrap()));
    let verified = fsl_command::command::inspect_handoff(&directory.path().join("handoff"));
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&verified).unwrap(),
    )
    .unwrap();
    assert_eq!(document["operation"], "inspect");
    assert_eq!(document["category"], "success");

    let selection_path = directory.path().join("handoff/selection.json");
    let mut selection: Value =
        serde_json::from_slice(&std::fs::read(&selection_path).unwrap()).unwrap();
    let node_counts = selection["package"]["node_counts"]
        .as_object_mut()
        .expect("the selection has node counts");
    let (form, count) = node_counts.iter_mut().next().expect("a counted node form");
    let form = form.clone();
    *count = (count.as_u64().unwrap() + 1).into();
    std::fs::write(&selection_path, serde_json::to_vec(&selection).unwrap()).unwrap();
    let mismatch_document =
        fsl_command::command::inspect_handoff(&directory.path().join("handoff"));
    let mismatch_wire: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&mismatch_document).unwrap(),
    )
    .unwrap();
    assert_eq!(mismatch_wire["format"], "filament-outcome/2");
    assert_eq!(mismatch_wire["accounting_policy"], "filament.value.accounting/v2");
    assert_eq!(mismatch_wire["category"], "refusal");
    let mismatch = fsl_command::checked_handoff::verify(&directory.path().join("handoff"))
        .expect_err("an altered node count is refused");
    assert!(
        matches!(
            mismatch,
            fsl_command::checked_handoff::Error::SelectionMismatch(ref refusal)
                if refusal.axis == fsl_command::checked_handoff::SelectionAxis::PackageNodes
        ),
        "{form}: {mismatch:?}"
    );

    let package = directory.path().join("handoff/checked-package.json");
    // Restore the valid sidecar so the byte mutation reaches the strict reader.
    let mut selection: Value =
        serde_json::from_slice(&std::fs::read(&selection_path).unwrap()).unwrap();
    let count = selection["package"]["node_counts"][&form]
        .as_u64()
        .expect("the changed node count is present");
    selection["package"]["node_counts"][&form] = (count - 1).into();
    std::fs::write(&selection_path, serde_json::to_vec(&selection).unwrap()).unwrap();
    let mut bytes = std::fs::read(&package).unwrap();
    let last = bytes.len() - 2;
    bytes[last] ^= 1;
    std::fs::write(&package, bytes).unwrap();
    let refusal_document = fsl_command::command::inspect_handoff(&directory.path().join("handoff"));
    let refusal_wire: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&refusal_document).unwrap(),
    )
    .unwrap();
    assert_eq!(refusal_wire["format"], "filament-outcome/2");
    assert_eq!(refusal_wire["accounting_policy"], "filament.value.accounting/v2");
    assert_eq!(refusal_wire["category"], "refusal");
    assert!(
        refusal_wire["diagnostics"][0]["locus"]["pointer"].is_null(),
        "a reader refusal without a position has a null pointer: {refusal_wire}"
    );
    let refusal = fsl_command::checked_handoff::verify(&directory.path().join("handoff"))
        .expect_err("an altered package is refused");
    assert!(
        matches!(
            refusal,
            fsl_command::checked_handoff::Error::ReaderRefused(_)
        ),
        "{refusal:?}"
    );
}

fn extension_set(directory: &Path, entries: Value) {
    std::fs::write(
        directory.join("set.json"),
        json!({"format": "filament.extension-set/v1", "extensions": entries}).to_string(),
    )
    .unwrap();
}

/// FSpec FR-562-AC-1 (FSpec-TC-1242): `check --extensions` supplies the
/// definition a unit selects.
#[test]
#[trace("FSpec-TC-1242", "FSpec-FR-562-AC-1")]
fn check_with_an_extension_set_admits_the_selected_form() {
    let directory = tempfile::tempdir().unwrap();
    retention_definition(directory.path(), "retention.json", "retention");
    extension_set(
        directory.path(),
        json!([{"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"}]),
    );
    std::fs::write(
        directory.path().join("unit.native"),
        format!("{HEADER}profile r = \"ext.retention\";\n{FORM}\n"),
    )
    .unwrap();
    let with = driver(
        directory.path(),
        &[
            "check",
            "--extensions",
            "set.json",
            "agent-ix",
            "unit",
            "unit.native",
        ],
    );
    assert_eq!(with.status.code(), Some(0), "{with:?}");
    let without = driver(
        directory.path(),
        &["check", "agent-ix", "unit", "unit.native"],
    );
    assert_eq!(without.status.code(), Some(20), "{without:?}");
    assert!(String::from_utf8_lossy(&without.stdout).contains("unknown_profile"));
}

/// FSpec FR-562-AC-2, FR-301-AC-5 (FSpec-TC-1242, FSpec-TC-1244): malformed
/// extension sets refuse with exit 20.
#[test]
#[trace(
    "FSpec-TC-1242",
    "FSpec-FR-562-AC-2",
    "FSpec-TC-1244",
    "FSpec-FR-301-AC-5"
)]
fn malformed_extension_sets_refuse() {
    let entry =
        json!({"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"});
    for (entries, code) in [
        (
            json!([{"authority": "agent-ix", "identity": "ext.retention",
                "file": "retention.json", "version": "1"}]),
            "invalid-request",
        ),
        (
            json!([{"authority": "agent-ix", "identity": "ext.retention"}]),
            "invalid-request",
        ),
        (json!([entry.clone(), entry]), "conflicting-definition"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        retention_definition(directory.path(), "retention.json", "retention");
        extension_set(directory.path(), entries);
        std::fs::copy(SPINE_FIXTURE, directory.path().join("unit.native")).unwrap();
        let output = driver(
            directory.path(),
            &[
                "check",
                "--extensions",
                "set.json",
                "agent-ix",
                "unit",
                "unit.native",
            ],
        );
        assert_eq!(output.status.code(), Some(20), "{code}: {output:?}");
        let text = String::from_utf8_lossy(&output.stderr).into_owned()
            + &String::from_utf8_lossy(&output.stdout);
        assert!(text.contains(code), "{code}: {output:?}");
    }
}
