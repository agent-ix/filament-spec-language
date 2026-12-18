// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-660-AC-3 / TC-1741: extension-definition member refusals name their input.

use fsl_command::command;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n";
const FORM: &str = "retention Audit { subject: \"audit\", days: 30 }\n";

fn write_request(directory: &std::path::Path, extension: bool) -> std::path::PathBuf {
    std::fs::write(
        directory.join("unit.native"),
        format!("{HEADER}profile r = \"ext.retention\";\n{FORM}"),
    )
    .unwrap();
    if extension {
        std::fs::write(
            directory.join("retention-definition-missing-member.json"),
            json!({"grammar_schema": {"productions": [
                {"keyword": "retention", "clauses": ["subject", "days"]}
            ]}})
            .to_string(),
        )
        .unwrap();
    }
    let request = json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file":"unit.native", "authority":"agent-ix",
            "identity":"test:extension-input-locus", "document":"Ext", "formal_revision":1}},
        "extensions": if extension { json!([{"authority":"agent-ix",
            "identity":"ext.retention", "file":"retention-definition-missing-member.json"}]) }
            else { json!([]) }
    }});
    let path = directory.join(if extension {
        "compile-missing-member.json"
    } else {
        "compile-no-extension.json"
    });
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn refusal(error: &command::RunError) -> Value {
    error.value().expect("refusal envelope")
}

#[test]
#[trace("FR-660-AC-3", "TC-1741")]
fn extension_missing_typed_node_schema_has_input_locus_and_controls_keep_source_locus() {
    let directory = tempfile::tempdir().unwrap();
    let request_path = write_request(directory.path(), true);
    let error = command::compile(&fsl_command::command::CompileRequest::new(&request_path))
        .err()
        .expect("missing typed_node_schema refuses");
    let result = refusal(&error);
    assert_eq!(result["code"], "invalid_package", "{result}");
    assert_eq!(result["cause"], "missing-member", "{result}");
    assert_eq!(result["stage"], "assembly", "{result}");
    assert_eq!(error.category().exit_code(), 20);
    assert!(
        result["message"]
            .as_str()
            .unwrap()
            .contains("typed_node_schema"),
        "{result}"
    );
    assert_eq!(
        result["details"]["locus"],
        json!({
            "kind":"input",
            "operand": request_path.to_string_lossy(),
            "member":"retention-definition-missing-member.json",
            "pointer":"/typed_node_schema"
        }),
        "{result}"
    );

    std::fs::write(
        directory
            .path()
            .join("retention-definition-missing-member.json"),
        json!({"typed_node_schema": {"nodes": []}}).to_string(),
    )
    .unwrap();
    let missing_grammar =
        command::compile(&fsl_command::command::CompileRequest::new(&request_path))
            .err()
            .expect("missing grammar_schema refuses");
    let missing_grammar = refusal(&missing_grammar);
    assert_eq!(
        missing_grammar["cause"], "missing-member",
        "{missing_grammar}"
    );
    assert_eq!(
        missing_grammar["details"]["locus"]["pointer"], "/grammar_schema",
        "{missing_grammar}"
    );

    std::fs::write(
        directory
            .path()
            .join("retention-definition-missing-member.json"),
        json!({"grammar_schema": {"productions": [{"clauses": []}]},
            "typed_node_schema": {"nodes": []}})
        .to_string(),
    )
    .unwrap();
    let missing_keyword =
        command::compile(&fsl_command::command::CompileRequest::new(&request_path))
            .err()
            .expect("missing production keyword refuses");
    let missing_keyword = refusal(&missing_keyword);
    assert_eq!(
        missing_keyword["cause"], "missing-member",
        "{missing_keyword}"
    );
    assert_eq!(
        missing_keyword["details"]["locus"]["pointer"], "/grammar_schema/productions/0/keyword",
        "{missing_keyword}"
    );

    let control_path = write_request(directory.path(), false);
    let error = command::compile(&fsl_command::command::CompileRequest::new(&control_path))
        .err()
        .expect("unselected extension refuses");
    let control = refusal(&error);
    assert_eq!(control["code"], "unknown_profile", "{control}");
    assert_eq!(control["cause"], "unsupported-selection", "{control}");
    assert_eq!(control["details"]["path"], "unit.native", "{control}");
    assert_eq!(
        control["details"]["source"]["identity"], "test:extension-input-locus",
        "{control}"
    );
    assert!(!control["details"]["span"].is_null(), "{control}");
    assert!(control["details"].get("locus").is_none(), "{control}");

    let malformed_request = json!({"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file":"unit.native", "authority":"agent-ix",
            "identity":"test:extension-input-locus", "document":"Ext", "formal_revision":1}},
        "extensions": null
    }});
    let malformed_path = directory.path().join("compile-malformed-request.json");
    std::fs::write(
        &malformed_path,
        serde_json::to_vec(&malformed_request).unwrap(),
    )
    .unwrap();
    let error = command::compile(&fsl_command::command::CompileRequest::new(&malformed_path))
        .err()
        .expect("malformed extensions request refuses");
    let malformed = refusal(&error);
    assert_eq!(malformed["code"], "invalid-request", "{malformed}");
    assert_eq!(malformed["stage"], "request", "{malformed}");
    assert!(malformed["details"].get("locus").is_none(), "{malformed}");
}

fn assert_extension_pointer(directory: &std::path::Path, document: Value, expected: &str) {
    let request_path = write_request(directory, true);
    std::fs::write(
        directory.join("retention-definition-missing-member.json"),
        serde_json::to_vec(&document).unwrap(),
    )
    .unwrap();
    let error = command::compile(&fsl_command::command::CompileRequest::new(&request_path))
        .err()
        .expect("malformed extension definition refuses");
    let result = refusal(&error);
    assert_eq!(result["code"], "invalid_package", "{result}");
    assert_eq!(result["cause"], "missing-member", "{result}");
    assert_eq!(result["stage"], "assembly", "{result}");
    assert_eq!(result["details"]["locus"]["pointer"], expected, "{result}");
}

#[test]
#[trace("FR-660-AC-3", "TC-1741")]
fn nested_extension_missing_members_point_to_the_exact_document_member() {
    let directory = tempfile::tempdir().unwrap();
    let cases = [
        (
            json!({"grammar_schema":{"productions":[]},"typed_node_schema":{"nodes":[]}}),
            "/grammar_schema/productions/0",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":["subject",null]}]},"typed_node_schema":{"nodes":[]}}),
            "/grammar_schema/productions/0/clauses/1",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":[]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":[{"type":"Text"}]}]}}),
            "/typed_node_schema/nodes/0/clauses/0/name",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":[]}]},"typed_node_schema":{"nodes":[]}}),
            "/typed_node_schema/nodes/0",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":[]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","clauses":[]}]}}),
            "/typed_node_schema/nodes/0/node_kind",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":["subject"]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":[]}]}}),
            "/typed_node_schema/nodes/0/clauses/0",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":["subject"]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":[{"name":"subject"}]}]}}),
            "/typed_node_schema/nodes/0/clauses/0/type",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":["subject"]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":[{"name":"subject","type":"Text"},{"name":"extra","type":"Text"}]}]}}),
            "/grammar_schema/productions/0/clauses/1",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":[]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":[]},{"keyword":"orphan","node_kind":"orphan","clauses":[]}]}}),
            "/grammar_schema/productions/1",
        ),
        (
            json!({"grammar_schema":{"productions":[{"keyword":"retention","clauses":[]}]},"typed_node_schema":{"nodes":[{"keyword":"retention","node_kind":"retention","clauses":"not-an-array"}]}}),
            "/typed_node_schema/nodes/0/clauses",
        ),
    ];
    for (document, pointer) in cases {
        assert_extension_pointer(directory.path(), document, pointer);
    }
}
