// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1047 (TC-3170): request refusals name every missing member and every
//! accepted format, and every request example is read back by its entry.

use std::path::Path;

use fsl_command::command::{
    self, ExportSelection, MonitorProviders, RequestExampleError, RequestOverrides, RunLimits,
};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::negotiation::Fr290;

#[derive(Clone, Copy)]
enum Entry {
    Run,
    RunReader,
    ClauseReader,
    Monitor,
    Compile,
    Analyze,
    Export(ExportSelection),
}

/// The refusal `entry` gives the request file at `path`, as its envelope and
/// exit code; `None` when the entry accepts the request.
fn call(entry: Entry, path: &Path) -> Option<(Value, u8)> {
    let options = fsl_analyze::provider::ProviderOptions::default();
    let cancel = filament_exact::Cancel::new();
    let error = match entry {
        Entry::RunReader => command::prepare_run(&fsl_command::command::RunRequest {
            limits: RunLimits::default(),
            ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
        })
        .err(),
        Entry::ClauseReader => command::read_clause_run_request(path).err(),
        Entry::Run => command::run(&fsl_command::command::RunRequest {
            providers: Vec::new(),
            options,
            cancel: Some(&cancel),
            ..fsl_command::command::RunRequest::new(path, &Fr290)
        })
        .err(),
        Entry::Monitor => command::monitor(
            path,
            std::iter::empty(),
            &mut |_| {},
            MonitorProviders {
                negotiate: &Fr290,
                providers: Vec::new(),
                options: &options,
            },
            RunLimits::default(),
            &command::CommandLimits::monitor(command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            }),
            &cancel,
        )
        .err(),
        Entry::Compile => command::compile(&fsl_command::command::CompileRequest {
            overrides: RequestOverrides::default(),
            ..fsl_command::command::CompileRequest::new(path)
        })
        .err(),
        Entry::Analyze => command::analyze_with_providers_and_limits(
            path,
            RunLimits::default(),
            &command::CommandLimits::analyze(),
            &Fr290,
            Vec::new(),
            &options,
            &cancel,
        )
        .err(),
        Entry::Export(selection) => command::run(&fsl_command::command::RunRequest {
            export: Some(selection),
            limits: RunLimits::default(),
            overrides: RequestOverrides::default(),
            ..fsl_command::command::RunRequest::new(path, &crate::negotiation::Fr290)
        })
        .err(),
    }?;
    Some((error.value().unwrap(), error.category().exit_code()))
}

fn refusal(entry: Entry, document: &Value) -> (Value, u8) {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    std::fs::write(&path, document.to_string()).unwrap();
    call(entry, &path).expect("the request is refused")
}

/// A request-stage `invalid-request` refusal with exactly `message` and
/// `details`, carrying no line or column.
fn assert_refusal(entry: Entry, document: &Value, message: &str, details: &Value) {
    let (value, exit) = refusal(entry, document);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(value["message"], message, "{value}");
    assert_eq!(&value["details"], details, "{value}");
    let text = value.to_string();
    assert!(
        !text.contains("\"line\"") && !text.contains("\"column\""),
        "{value}"
    );
    assert!(!text.contains("unknown_wire"), "{value}");
}

const RUN: &str = "native-run/2";

/// FR-1047-AC-1: every missing member and group at once, as pointers.
#[test]
#[trace("TC-3170", "FR-1047-AC-1")]
fn a_run_request_lists_every_missing_member() {
    assert_refusal(
        Entry::Run,
        &json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {}}),
        "invalid request: missing required members /request/models, /request/program | /request/package, /request/call | /request/clause | /request/items",
        &json!({"missing": ["/request/models", ["/request/program", "/request/package"], ["/request/call", "/request/clause", "/request/items"]]}),
    );
}

/// FR-1047-AC-2: the envelope is read first.
#[test]
#[trace("TC-3170", "FR-1047-AC-2")]
fn a_request_without_its_envelope_members_lists_only_those() {
    assert_refusal(
        Entry::Run,
        &json!({}),
        "invalid request: missing required members /format, /request",
        &json!({"missing": ["/format", "/request"]}),
    );
    assert_refusal(
        Entry::Run,
        &json!({"format": RUN}),
        "invalid request: missing required member /request",
        &json!({"missing": ["/request"]}),
    );
    assert_refusal(
        Entry::Run,
        &json!({"format": "bogus/1"}),
        "invalid request: format bogus/1 is not read by run; run reads native-run/2, native-monitor/2, native-replay/2",
        &json!({"path": "/format", "accepted": ["native-run/2", "native-monitor/2", "native-replay/2"]}),
    );
}

/// FR-1047-AC-2: an argument document is not a request envelope.
#[test]
#[trace("TC-3170", "FR-1047-AC-2")]
fn an_argv_document_is_not_refused_as_a_missing_envelope() {
    let (value, _) = refusal(Entry::Run, &json!({"argv": []}));
    assert!(value["details"].get("missing").is_none(), "{value}");
    assert!(
        !value["message"]
            .as_str()
            .unwrap()
            .contains("missing required"),
        "{value}"
    );
}

/// FR-1047-AC-3: the run entry dispatches a monitor request to its reader.
#[test]
#[trace("TC-3170", "FR-1047-AC-3")]
fn a_monitor_request_lists_the_monitor_members() {
    let document = json!({"format": "native-monitor/2", "accounting_policy":"filament.value.accounting/v2", "request": {}});
    assert_refusal(
        Entry::Run,
        &document,
        "invalid request: missing required members /request/models, /request/program, /request/clauses, /request/trace, /request/records",
        &json!({"missing": ["/request/models", "/request/program", "/request/clauses", "/request/trace", "/request/records"]}),
    );
    assert_refusal(
        Entry::Monitor,
        &document,
        "invalid request: missing required members /request/models, /request/program, /request/clauses, /request/trace",
        &json!({"missing": ["/request/models", "/request/program", "/request/clauses", "/request/trace"]}),
    );
    let mut example: Value =
        serde_json::from_str(&command::request_example("native-monitor/2", None).unwrap()).unwrap();
    assert!(example["request"]
        .as_object_mut()
        .unwrap()
        .remove("records")
        .is_none());
    assert_refusal(
        Entry::Run,
        &example,
        "invalid request: missing required member /request/records",
        &json!({"missing": ["/request/records"]}),
    );
    let replay = json!({"format": "native-replay/2", "accounting_policy":"filament.value.accounting/v2", "request": {}});
    let required_members: Vec<String> = fsl_command::replay_request::MEMBERS
        .iter()
        .map(|member| format!("/request/{member}"))
        .collect();
    let (value, exit) = refusal(Entry::Run, &replay);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    assert_eq!(
        value["details"],
        json!({"missing": required_members}),
        "{value}"
    );
}

/// FR-1047-AC-4: missing members at depth, before any file is read.
#[test]
#[trace("TC-3170", "FR-1047-AC-4")]
fn missing_members_are_listed_at_every_depth() {
    assert_refusal(
        Entry::Run,
        &json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {
            "models": [{"source": {"file": "m.json"}}],
            "call": {"function": "main", "arguments": []},
            "program": {"source": {"file": "p.fsl"}}}}),
        "invalid request: missing required members /request/models/0/format, /request/models/0/source/authority, /request/models/0/source/identity, /request/models/0/source/document, /request/models/0/source/formal_revision, /request/program/source/authority, /request/program/source/identity, /request/program/source/document, /request/program/source/formal_revision",
        &json!({"missing": [
            "/request/models/0/format", "/request/models/0/source/authority",
            "/request/models/0/source/identity", "/request/models/0/source/document",
            "/request/models/0/source/formal_revision",
            "/request/program/source/authority", "/request/program/source/identity",
            "/request/program/source/document", "/request/program/source/formal_revision"]}),
    );
}

/// FR-1047-AC-5: a format the entry does not read names the formats it does.
#[test]
#[trace("TC-3170", "FR-1047-AC-5")]
fn a_format_the_entry_does_not_read_names_the_accepted_formats() {
    let cases = [
        (
            Entry::Run,
            "native-analyze/2",
            "invalid request: format native-analyze/2 is not read by run; run reads native-run/2, native-monitor/2, native-replay/2",
            json!(["native-run/2", "native-monitor/2", "native-replay/2"]),
        ),
        (
            Entry::RunReader,
            "native-monitor/2",
            "invalid request: format native-monitor/2 is not read by run-reader; run-reader reads native-run/2",
            json!(["native-run/2"]),
        ),
        (
            Entry::Monitor,
            "native-run/2",
            "invalid request: format native-run/2 is not read by monitor; monitor reads native-monitor/2",
            json!(["native-monitor/2"]),
        ),
        (
            Entry::Analyze,
            "native-run/2",
            "invalid request: format native-run/2 is not read by analyze; analyze reads native-analyze/2",
            json!(["native-analyze/2"]),
        ),
        (
            Entry::Compile,
            "native-run/2",
            "invalid request: format native-run/2 is not read by compile; compile reads native-compile/2",
            json!(["native-compile/2"]),
        ),
        (
            Entry::Export(ExportSelection::Ordinary),
            "native-export/1",
            "invalid request: format native-export/1 is not read by export; export reads native-run/2",
            json!(["native-run/2"]),
        ),
        (
            Entry::Run,
            "bogus/1",
            "invalid request: format bogus/1 is not read by run; run reads native-run/2, native-monitor/2, native-replay/2",
            json!(["native-run/2", "native-monitor/2", "native-replay/2"]),
        ),
    ];
    for (entry, format, message, accepted) in cases {
        assert_refusal(
            entry,
            &json!({"format": format, "accounting_policy": "filament.value.accounting/v2", "request": {}}),
            message,
            &json!({"path": "/format", "accepted": accepted}),
        );
    }
}

fn counter_export(source: &Path) -> Value {
    json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {
        "models": [],
        "program": {"source": {"file": source, "authority": "export-contracts",
            "identity": "contracts:bin-capacity", "document": "BinCapacity", "formal_revision": 1}},
        "export": {"profile": "filament.output.tla2/v1", "obligations": ["Capacity"]}}})
}

/// FR-1047-AC-6: the export member's name and shape, not a circular message.
#[test]
#[trace("TC-3170", "FR-1047-AC-6")]
fn a_missing_export_member_names_its_shape() {
    let mut ordinary = counter_export(Path::new("absent.native"));
    ordinary["request"]
        .as_object_mut()
        .unwrap()
        .remove("export");
    assert_refusal(
        Entry::Export(ExportSelection::Ordinary),
        &ordinary,
        "invalid request: missing required member /request/export: export reads a native-run/2 request whose request holds an export object with at least profile and obligations",
        &json!({"missing": ["/request/export"]}),
    );
    let evidence = counter_export(Path::new("absent.native"));
    assert_refusal(
        Entry::Export(ExportSelection::Evidence),
        &evidence,
        "invalid request: missing required member /request/export_evidence: export evidence reads a native-run/2 request whose request holds an export_evidence object with package, obligation, tool and artifact, and optionally trace and export",
        &json!({"missing": ["/request/export_evidence"]}),
    );
}

/// FR-1047-AC-17: a run request handed to the export entry lacks the export
/// member; its run members are not unknown members of it.
#[test]
#[trace("TC-3170", "FR-1047-AC-17")]
fn a_run_request_given_to_export_lacks_the_export_member() {
    let selections = [
        (
            ExportSelection::Ordinary,
            "invalid request: missing required member /request/export: export reads a native-run/2 request whose request holds an export object with at least profile and obligations",
            json!({"missing": ["/request/export"]}),
        ),
        (
            ExportSelection::Evidence,
            "invalid request: missing required member /request/export_evidence: export evidence reads a native-run/2 request whose request holds an export_evidence object with package, obligation, tool and artifact, and optionally trace and export",
            json!({"missing": ["/request/export_evidence"]}),
        ),
    ];
    let run_members = [
        ("call", json!({"function": "Ready", "arguments": []})),
        ("clause", json!({})),
        ("items", json!({})),
        ("limits", json!({})),
        ("requirements", json!({})),
        ("sources", json!([])),
        ("require_certified", json!(true)),
        ("tl_lowering", json!({})),
        ("synthesis", json!({})),
        ("verification_plan", json!({})),
        ("model_based_test", json!({})),
        ("refinement_transfer", json!({})),
    ];
    for (selection, message, details) in &selections {
        for (member, value) in &run_members {
            assert_refusal(
                Entry::Export(*selection),
                &with(program_request(), member, value.clone()),
                message,
                details,
            );
        }
    }
    let call = with(
        program_request(),
        "call",
        json!({"function": "Ready", "arguments": []}),
    );
    // A member a run or export reading carries, at any depth, is never
    // unknown: the request only lacks the export member.
    let law = json!([{"identity": "l", "integer_division": "x",
        "source": {"authority": "a", "identity": "i", "document": "D",
            "formal_revision": 1, "file": "l.fsl"}}]);
    let carried = [
        with(program_request(), "libraries", law.clone()),
        with(call.clone(), "libraries", law),
        with(program_request(), "check_mode", json!("kernel")),
    ];
    #[cfg(feature = "filament-extraction")]
    let carried = {
        let mut clauses = program_request();
        clauses["request"]["program"]["clauses"] = json!([{"clause": "c", "package": "p"}]);
        carried.into_iter().chain([clauses])
    };
    for document in carried {
        for (selection, message, details) in &selections {
            assert_refusal(Entry::Export(*selection), &document, message, details);
        }
    }
    // Both sides of `call` and `sources` in member-name order.
    let sources = with(program_request(), "sources", json!([]));
    // A member the export compile reading carries is not the defect beside
    // one that neither reading carries.
    let kernel = with(program_request(), "check_mode", json!("kernel"));
    let output = with(program_request(), "output", json!({"package": "out.json"}));
    for (selection, _, _) in &selections {
        let wrong = with(program_request(), "check_mode", json!("bad"));
        let (value, exit) = refusal(Entry::Export(*selection), &wrong);
        assert_eq!(exit, 20, "{value}");
        let message = value["message"].as_str().expect("a message");
        assert!(
            message.starts_with("invalid request: check_mode must be `linked` or `kernel`"),
            "{value}"
        );
        for (document, defect) in [
            (with(kernel.clone(), "zzz", json!(1)), "zzz"),
            (with(output.clone(), "zzz", json!(1)), "zzz"),
            (with(call.clone(), "bogus", json!(1)), "bogus"),
            (with(call.clone(), "zzz", json!(1)), "zzz"),
            (with(sources.clone(), "bogus", json!(1)), "bogus"),
            (with(sources.clone(), "zzz", json!(1)), "zzz"),
        ] {
            let (value, exit) = refusal(Entry::Export(*selection), &document);
            assert_eq!(exit, 20, "{value}");
            let message = value["message"].as_str().expect("a message");
            // The run reading's expected list names `call` and `sources`;
            // neither is the refused member, and no sources rule is applied.
            let named = format!("invalid request: unknown field `{defect}`,");
            assert!(message.starts_with(&named), "{value}");
            assert!(!message.contains("/request/sources"), "{value}");
            assert!(value["details"].get("missing").is_none(), "{value}");
        }
    }
    let present = with(
        call,
        "export",
        json!({"profile": "filament.output.tla2/v1", "obligations": ["Capacity"]}),
    );
    let (value, exit) = refusal(Entry::Export(ExportSelection::Ordinary), &present);
    assert_eq!(exit, 20, "{value}");
    assert!(value.to_string().contains("`call`"), "{value}");
    assert!(value["details"].get("missing").is_none(), "{value}");
}

/// FR-1047-AC-6: an export lacking its profile keeps FR-1015's refusal.
#[test]
#[trace("TC-3170", "FR-1047-AC-6")]
fn an_export_lacking_its_profile_keeps_the_export_refusal() {
    let mut document = counter_export(Path::new("absent.native"));
    document["request"]["export"] = json!({"obligations": ["Capacity"]});
    let (value, exit) = refusal(Entry::Export(ExportSelection::Ordinary), &document);
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid_runtime_input", "{value}");
    assert_eq!(
        value["details"],
        json!({"path": "/request/export/profile"}),
        "{value}"
    );
    assert!(value["details"].get("missing").is_none(), "{value}");
}

/// FR-1047: the format rule precedes the request, even for a present
/// `export` member.
#[test]
#[trace("TC-3170", "FR-1047-AC-5")]
fn the_format_is_refused_before_a_present_export_member() {
    assert_refusal(
        Entry::Export(ExportSelection::Ordinary),
        &json!({"format": "native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {"export": {}}}),
        "invalid request: format native-compile/2 is not read by export; export reads native-run/2",
        &json!({"path": "/format", "accepted": ["native-run/2"]}),
    );
}

/// FR-1047 Behavior: an unknown or repeated member is refused for that
/// defect, ahead of any missing member.
#[test]
#[trace("TC-3170")]
fn an_unknown_or_repeated_member_wins_over_missing_members() {
    let directory = tempfile::tempdir().unwrap();
    let raw = [
        r#"{"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{},"x":1}"#,
        r#"{"format":"native-run/2","format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{}}"#,
        r#"{"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{"models":[],"models":[]}}"#,
        r#"{"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{"z":1}}"#,
    ];
    for entry in [
        Entry::Run,
        Entry::RunReader,
        Entry::Compile,
        Entry::Analyze,
        Entry::Monitor,
        Entry::Export(ExportSelection::Ordinary),
        Entry::Export(ExportSelection::Evidence),
    ] {
        for (index, text) in raw.iter().enumerate() {
            let format = match entry {
                Entry::Compile => "native-compile/2",
                Entry::Analyze => "native-analyze/2",
                Entry::Monitor => "native-monitor/2",
                _ => "native-run/2",
            };
            let text = text.replace("native-run/2", format);
            let path = directory.path().join(format!("request-{index}.json"));
            std::fs::write(&path, &text).unwrap();
            let (value, _) = call(entry, &path).expect("refused");
            let length = format.len();
            let prefix = match entry {
                Entry::Analyze => "invalid analyze request member request: ",
                _ => "invalid request: ",
            };
            let message = value["message"].as_str().unwrap();
            let expected = match (index, entry) {
                (0, _) => Some(format!(
                    "{prefix}unknown field `x`, expected `format` or `request` at line 1 column {}",
                    29 + length
                )),
                (1 | 2, Entry::Run | Entry::Export(_)) => Some(format!(
                    "invalid clause request member request: duplicate object key {} at byte {}",
                    if index == 1 { "format" } else { "models" },
                    if index == 1 { 25 } else { 48 }
                )),
                (1, _) => Some(format!(
                    "{prefix}duplicate field `format` at line 1 column {}",
                    21 + length
                )),
                (2, _) => Some(format!(
                    "{prefix}duplicate field `models` at line 1 column 21"
                )),
                _ => None,
            };
            match expected {
                Some(expected) => assert_eq!(message, expected, "{text}"),
                None => assert!(
                    message.starts_with(&format!("{prefix}unknown field `z`, expected one of `")),
                    "{text}: {message}"
                ),
            }
            assert_eq!(value["code"], "invalid-request", "{text}: {value}");
            assert!(value["details"].get("missing").is_none(), "{text}: {value}");
        }
    }
}

/// A repeated name inside a subtree this requirement does not read leaves
/// the missing-members list intact.
#[test]
#[trace("TC-3170", "FR-1047-AC-1")]
fn a_repeat_inside_a_member_subtree_keeps_the_missing_list() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    std::fs::write(
        &path,
        r#"{"format":"native-compile/2", "accounting_policy":"filament.value.accounting/v2","request":{"refinement_internals":{"a":1,"a":2}}}"#,
    )
    .unwrap();
    let (value, exit) = call(Entry::Compile, &path).expect("refused");
    assert_eq!(exit, 20, "{value}");
    assert_eq!(
        value["details"],
        json!({"missing": ["/request/program"]}),
        "{value}"
    );
}

/// A run reader keeps `items` as plain JSON: its repeated key is still the
/// repeated-member refusal, not the missing-members list.
#[test]
#[trace("TC-3170")]
fn a_repeat_in_a_plain_json_run_member_is_refused_as_a_repeat() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    // The repeated name is decoded, however its second spelling escapes it.
    for repeated in [r#""a""#, r#""\u0061""#] {
        let text =
            format!(r#"{{"format":"native-run/2", "accounting_policy":"filament.value.accounting/v2","request":{{"items":{{"a":1,{repeated}:2}}}}}}"#);
        std::fs::write(&path, text).unwrap();
        for entry in [Entry::Run, Entry::Export(ExportSelection::Ordinary)] {
            let (value, exit) = call(entry, &path).expect("refused");
            assert_eq!(exit, 20, "{value}");
            assert_eq!(value["code"], "invalid-request", "{value}");
            assert_eq!(
                value["message"],
                "invalid clause request member request: duplicate object key a at byte 51",
                "{value}"
            );
        }
    }
}

/// The seven inputs of FR-1047-AC-7 with the entry that reads each.
fn example_inputs() -> Vec<(&'static str, Option<ExportSelection>, Entry)> {
    vec![
        ("native-run/2", None, Entry::Run),
        ("native-compile/2", None, Entry::Compile),
        ("native-analyze/2", None, Entry::Analyze),
        ("native-monitor/2", None, Entry::Monitor),
        ("native-replay/2", None, Entry::Run),
        (
            "native-run/2",
            Some(ExportSelection::Ordinary),
            Entry::Export(ExportSelection::Ordinary),
        ),
        (
            "native-run/2",
            Some(ExportSelection::Evidence),
            Entry::Export(ExportSelection::Evidence),
        ),
    ]
}

/// FR-1047-AC-7: every example is read back by its entry, and each member of
/// it is required.
#[test]
#[trace("TC-3170", "FR-1047-AC-7", "FR-071-AC-33", "FR-862-AC-9")]
fn every_request_example_is_read_back_and_each_member_is_required() {
    for (format, selection, entry) in example_inputs() {
        let text = command::request_example(format, selection).unwrap();
        assert_eq!(
            text,
            command::request_example(format, selection).unwrap(),
            "{format}"
        );
        assert!(!text.ends_with('\n'), "{text}");
        let document: Value = serde_json::from_str(&text).unwrap();
        assert!(text.starts_with("{\n  \"format\": "), "{text}");
        assert!(
            text.lines().all(|line| {
                let indent = line.len() - line.trim_start().len();
                indent % 2 == 0
            }),
            "two-space indentation: {text}"
        );
        assert!(text.contains("\n  \"request\": {"), "{text}");
        let members: Vec<&str> = document
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        assert!(members == ["accounting_policy", "format", "request"]);
        assert!(text.find("\"format\"") < text.find("\"request\""), "{text}");
        assert_eq!(document["format"], format);
        assert_eq!(document["accounting_policy"], "filament.value.accounting/v2");

        let directory = tempfile::tempdir().unwrap();
        if matches!(
            (format, selection),
            ("native-run/2", Some(ExportSelection::Evidence))
        ) {
            let positions = ["\"models\":", "\"program\":", "\"export_evidence\":"].map(|member| {
                text.find(member)
                    .expect("evidence example member is present")
            });
            assert!(
                positions[0] < positions[1] && positions[1] < positions[2],
                "evidence member order: {text}"
            );
            std::fs::write(
                directory.path().join("unit.native"),
                include_str!("../fixtures/cli-contract/counter.native"),
            )
            .unwrap();
            std::fs::write(
                directory.path().join("counter.json"),
                include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
            )
            .unwrap();
        }
        let path = directory.path().join("request.json");
        std::fs::write(&path, &text).unwrap();
        match (format, selection) {
            ("native-replay/2", _) => {
                // Over an empty directory the request's own byte provision
                // is read while decoding: the missing file is refused.
                std::fs::write(
                    directory.path().join("source-invocation.json"),
                    include_bytes!("../fixtures/cli-contract/source-invocation.json"),
                )
                .unwrap();
                std::fs::write(
                    directory.path().join("source-pre.json"),
                    include_bytes!("../fixtures/cli-contract/source-pre.json"),
                )
                .unwrap();
                let (value, exit) = call(entry, &path).expect("entry.fsl is missing");
                assert_eq!(exit, 20, "{value}");
                assert_eq!(value["stage"], "request", "{value}");
                assert!(
                    value["message"].as_str().unwrap().contains("entry.fsl"),
                    "{value}"
                );
                assert_ne!(value["code"], "invalid-request", "{value}");
                // With an empty entry.fsl the request decodes in full and
                // FR-098's recompile or package admission refuses it.
                std::fs::write(directory.path().join("entry.fsl"), "").unwrap();
                let (value, _) = call(entry, &path).expect("the example does not replay");
                // The recompile of the empty source refuses at stage `source`
                // (the spec does not pin the stage).
                assert_eq!(value["code"], "invalid_syntax", "{value}");
                assert_eq!(value["cause"], "unexpected-end", "{value}");
                assert_eq!(value["stage"], "source", "{value}");
                assert_eq!(
                    value["message"], "the recompile refused at stage source: expected `language`",
                    "{value}"
                );
            }
            (_, Some(ExportSelection::Evidence)) => {
                assert!(
                    ["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"]
                        .iter()
                        .all(|name| std::env::var_os(name).is_none()),
                    "the evidence oracle assumes a host with neither FSL_TOOL_JAVA nor FSL_TOOL_TLA2TOOLS"
                );
                let result = command::run(&fsl_command::command::RunRequest {
                    export: Some(ExportSelection::Evidence),
                    limits: RunLimits::default(),
                    overrides: RequestOverrides::default(),
                    ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
                })
                .expect("the evidence example is accepted");
                // FR-1022 (QSL-4108): bound, then the absent tool settles the
                // typed `tool-unavailable` result naming the example's package.
                let document = result.value.as_value()["export_evidence"].clone();
                assert_eq!(result.exit_code, 21, "{document}");
                assert_eq!(document["value"], "unsupported", "{document}");
                assert_eq!(
                    document["diagnostics"][0]["code"], "tool-unavailable",
                    "{document}"
                );
                let example: Value = serde_json::from_str(&text).unwrap();
                assert_eq!(
                    document["package"], example["request"]["export_evidence"]["package"],
                    "{document}"
                );
            }
            _ => {
                let (value, _) = call(entry, &path)
                    .unwrap_or_else(|| panic!("{format} {selection:?} names a missing program"));
                assert_eq!(value["stage"], "file", "{format} {selection:?}: {value}");
                assert_eq!(value["code"], "io-error", "{value}");
                assert_eq!(
                    value["details"]["path"],
                    json!(directory.path().join("program.fsl")),
                    "{value}"
                );
            }
        }

        for (name, _) in document["request"].as_object().unwrap() {
            let mut reduced = document.clone();
            reduced["request"].as_object_mut().unwrap().remove(name);
            let (value, exit) = if format == "native-replay/2"
                && matches!(name.as_str(), "invocation" | "observation")
            {
                // The request reads its byte provision before it checks the
                // invocation, so the provided file exists.
                let directory = tempfile::tempdir().unwrap();
                std::fs::write(directory.path().join("entry.fsl"), "").unwrap();
                std::fs::write(
                    directory.path().join("source-invocation.json"),
                    include_bytes!("../fixtures/cli-contract/source-invocation.json"),
                )
                .unwrap();
                std::fs::write(
                    directory.path().join("source-pre.json"),
                    include_bytes!("../fixtures/cli-contract/source-pre.json"),
                )
                .unwrap();
                let path = directory.path().join("request.json");
                std::fs::write(&path, reduced.to_string()).unwrap();
                call(entry, &path).expect("the request is refused")
            } else {
                refusal(entry, &reduced)
            };
            assert_eq!(exit, 20, "{format} without {name}: {value}");
            if format == "native-replay/2" && name == "invocation" {
                // Required only of a function-target replay, so the request
                // reader (FR-071-AC-33) names it, not the shape check.
                assert_eq!(value["stage"], "request", "{value}");
                assert_eq!(value["code"], "invalid_runtime_input", "{value}");
                assert_eq!(value["cause"], "missing-member", "{value}");
                let pointer = if name == "invocation" {
                    "/replay/invocation"
                } else {
                    "/observation"
                };
                assert!(
                    value["message"].as_str().unwrap().contains(pointer),
                    "{value}"
                );
                continue;
            }
            if format == "native-replay/2" && name == "observation" {
                assert_eq!(value["stage"], "request", "{value}");
                assert_eq!(value["code"], "invalid-request", "{value}");
                assert!(
                    value["message"]
                        .as_str()
                        .unwrap()
                        .contains("missing member at \"/observation\""),
                    "{value}"
                );
                continue;
            }
            assert_eq!(value["code"], "invalid-request", "{value}");
            let pointer = format!("/request/{name}");
            let expected = match one_of_group(format, selection, name) {
                Some(group) => json!(group
                    .iter()
                    .map(|member| format!("/request/{member}"))
                    .collect::<Vec<_>>()),
                None => json!(pointer),
            };
            assert_eq!(
                value["details"],
                json!({"missing": [expected]}),
                "{format} {selection:?} without {name}: {value}"
            );
        }
    }
}

/// The one-of group of the run, export and analyze readings that holds `name`.
fn one_of_group(
    format: &str,
    selection: Option<ExportSelection>,
    name: &str,
) -> Option<&'static [&'static str]> {
    let groups: &'static [&'static [&'static str]] = match (format, selection) {
        ("native-run/2", None) => &[&["program", "package"], &["call", "clause", "items"]],
        ("native-run/2", Some(ExportSelection::Ordinary)) | ("native-analyze/2", _) => {
            &[&["program", "package"]]
        }
        _ => &[],
    };
    groups.iter().copied().find(|group| group.contains(&name))
}

/// FR-1047-AC-8: an unknown format and a selection for another format.
#[test]
#[trace("TC-3170", "FR-1047-AC-8")]
fn the_example_entry_refuses_an_unknown_format_and_a_misplaced_selection() {
    for format in ["native-prove/2", "native-generate/2"] {
        let text = command::request_example(format, None).unwrap();
        assert_eq!(text, command::request_example(format, None).unwrap());
        let document: Value = serde_json::from_str(&text).unwrap();
        let mut members: Vec<&str> = document
            .as_object()
            .unwrap()
            .keys()
            .map(String::as_str)
            .collect();
        members.sort_unstable();
        assert_eq!(
            members,
            ["accounting_policy", "format", "request"],
            "{text}"
        );
        assert_eq!(document["format"], format);
        assert_eq!(
            document["accounting_policy"],
            "filament.value.accounting/v2"
        );
    }
    let unknown = command::request_example("native-export/1", None).unwrap_err();
    assert_eq!(
        unknown,
        RequestExampleError::UnknownFormat {
            format: "native-export/1".to_owned(),
            known: vec![
                "native-run/2",
                "native-compile/2",
                "native-analyze/2",
                "native-prove/2",
                "native-generate/2",
                "native-monitor/2",
                "native-replay/2"
            ],
        }
    );
    assert_eq!(
        unknown.to_string(),
        "unknown request format native-export/1; request formats are native-run/2, native-compile/2, native-analyze/2, native-prove/2, native-generate/2, native-monitor/2, native-replay/2"
    );
    let misplaced =
        command::request_example("native-compile/2", Some(ExportSelection::Ordinary)).unwrap_err();
    assert_eq!(
        misplaced,
        RequestExampleError::SelectionNeedsRunFormat {
            format: "native-compile/2".to_owned()
        }
    );
    assert_eq!(
        misplaced.to_string(),
        "an export selection reads native-run/2, not native-compile/2"
    );
    for error in [&unknown, &misplaced] {
        assert_eq!(error.code().as_str(), "invalid-request");
    }
}

/// The serialized outcome document of the refusal the run entry gives
/// `document`, validated against `OUTCOME_SCHEMA_2`; its one diagnostic.
fn refusal_diagnostic(document: &Value) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    std::fs::write(&path, document.to_string()).unwrap();
    let Err(error) = command::run(&fsl_command::command::RunRequest {
        providers: Vec::new(),
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&path, &Fr290)
    }) else {
        panic!("the request is refused");
    };
    let serialized: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("the document writes"),
    )
    .expect("the document serializes");
    crate::cli_contract::assert_outcome_schema(&serialized);
    assert_eq!(serialized["category"], "refusal", "{serialized}");
    assert_eq!(error.category().exit_code(), 20);
    let diagnostics = serialized["diagnostics"].as_array().unwrap();
    assert_eq!(diagnostics.len(), 1, "{serialized}");
    diagnostics[0].clone()
}

/// FR-286-AC-38: the refusal documents of FR-1047-AC-1 and AC-5 serialize
/// their details in the closed vocabulary and validate.
#[test]
#[trace("TC-3201", "FR-286-AC-38")]
fn request_refusal_documents_serialize_missing_and_accepted_details() {
    let missing = refusal_diagnostic(&json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {}}));
    assert_eq!(missing["code"], "invalid-request", "{missing}");
    assert_eq!(
        missing["details"],
        json!({"missing": ["/request/models", ["/request/program", "/request/package"],
            ["/request/call", "/request/clause", "/request/items"]]}),
        "{missing}"
    );
    assert_eq!(
        missing["message"],
        "invalid request: missing required members /request/models, /request/program | /request/package, /request/call | /request/clause | /request/items"
    );
    let accepted = refusal_diagnostic(&json!({"format": "native-analyze/2", "accounting_policy":"filament.value.accounting/v2", "request": {}}));
    assert_eq!(accepted["code"], "invalid-request", "{accepted}");
    assert_eq!(
        accepted["details"],
        json!({"accepted": ["native-run/2", "native-monitor/2", "native-replay/2"], "path": "/format"}),
        "{accepted}"
    );
    assert_eq!(
        accepted["message"],
        "invalid request: format native-analyze/2 is not read by run; run reads native-run/2, native-monitor/2, native-replay/2"
    );
    let old = refusal_diagnostic(&json!({"format": "native-run/1", "request": {}}));
    assert_eq!(old["code"], "invalid-request", "{old}");
    assert_eq!(
        old["details"]["accepted"],
        json!(["native-run/2", "native-monitor/2", "native-replay/2"])
    );
    assert!(old["message"].as_str().unwrap().contains("native-run/1"));
}

/// FR-1047-AC-9: an export `request` that is not an object is refused naming
/// `/request`, with no `missing` list; the spec scopes it to the export entry.
#[test]
#[trace("TC-3202", "FR-1047-AC-9")]
fn an_export_request_that_is_not_an_object_is_refused_naming_the_request() {
    for request in [json!(3), json!([]), json!("x"), json!(null), json!(true)] {
        assert_refusal(
            Entry::Export(ExportSelection::Ordinary),
            &json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": request}),
            "invalid clause request member /request: expected an object",
            &json!({}),
        );
    }
}

/// FR-100-AC-25's message, under which a request that selects a source and
/// no run member is refused.
const NO_RUN_MESSAGE: &str =
    "a 1-draft program runs through the spine; the request selects no call";

/// The run entry and both run-reader entries.
const RUN_READING: [Entry; 3] = [Entry::Run, Entry::RunReader, Entry::ClauseReader];

fn source_selection() -> Value {
    json!({"file": "p.fsl", "authority": "example", "identity": "example:p", "document": "P", "formal_revision": 1})
}

/// FR-1047-AC-10's `program` request: a selected program and no run member.
fn program_request() -> Value {
    json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {"models": [], "program": {"source": source_selection()}}})
}

/// FR-1047-AC-10's `package` request.
fn package_request() -> Value {
    json!({"format": RUN, "accounting_policy": "filament.value.accounting/v2", "request": {"models": [], "package": {"file": "p.json"}}})
}

/// `document` with `request.<member>` set to `value`.
fn with(mut document: Value, member: &str, value: Value) -> Value {
    document["request"][member] = value;
    document
}

fn native_rule_models() -> Value {
    json!([{"format": "native-rule-model/1", "source": source_selection()}])
}

fn complete_libraries(count: usize) -> Value {
    Value::Array(
        (0..count)
            .map(|index| json!({"identity": format!("example/lib{index}"), "source": source_selection()}))
            .collect(),
    )
}

fn assert_no_run_member(entry: Entry, document: &Value) {
    assert_refusal(
        entry,
        document,
        NO_RUN_MESSAGE,
        &json!({"missing": [["/request/call", "/request/clause", "/request/items"]]}),
    );
}

/// `entry` gives `document` another refusal than the no-run-member one, with
/// `code` and `exit`, naming `named`.
fn assert_comes_first(entry: Entry, document: &Value, code: &str, exit: u8, named: &str) -> Value {
    let (value, actual) = refusal(entry, document);
    assert_not_no_run_member(&value);
    assert_eq!(actual, exit, "{document}: {value}");
    assert_eq!(value["code"], code, "{document}: {value}");
    assert!(value.to_string().contains(named), "{named}: {value}");
    value
}

fn assert_not_no_run_member(value: &Value) {
    assert!(value["details"].get("missing").is_none(), "{value}");
    assert_ne!(value["message"], NO_RUN_MESSAGE, "{value}");
}

/// A request-stage `invalid-request` refusal that comes first.
fn assert_invalid_first(entry: Entry, document: &Value, named: &str) {
    let value = assert_comes_first(entry, document, "invalid-request", 20, named);
    assert_eq!(value["stage"], "request", "{value}");
}

/// FR-1047-AC-10: a selected source with no run member is refused with the
/// run group alone, under the no-call message, before any named file is read.
#[test]
#[trace("TC-3170", "FR-1047-AC-10")]
fn a_selected_source_with_no_run_member_names_the_group_before_reading() {
    for entry in RUN_READING {
        assert_no_run_member(entry, &program_request());
        assert_no_run_member(entry, &package_request());

        let mut without_models = program_request();
        without_models["request"]
            .as_object_mut()
            .unwrap()
            .remove("models");
        assert_refusal(
            entry,
            &without_models,
            "invalid request: missing required members /request/models, /request/call | /request/clause | /request/items",
            &json!({"missing": ["/request/models", ["/request/call", "/request/clause", "/request/items"]]}),
        );

        assert_invalid_first(
            entry,
            &with(package_request(), "libraries", complete_libraries(1)),
            "libraries",
        );
    }
}

/// FR-1047-AC-11: the request size limit and the typed reader's decode
/// refusals come before the no-run-member refusal.
#[test]
#[trace("TC-3170", "FR-1047-AC-11")]
fn size_and_decode_refusals_precede_the_no_run_member_refusal() {
    for document in [program_request(), package_request()] {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("request.json");
        let text = document.to_string();
        std::fs::write(&path, &text).unwrap();
        let limits = RunLimits {
            request_bytes: text.len() - 1,
            ..RunLimits::default()
        };
        let error = command::prepare_run(&fsl_command::command::RunRequest {
            limits,
            ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
        })
        .err()
        .expect("the request is one byte over");
        let value = error.value().unwrap();
        assert_not_no_run_member(&value);
        assert_eq!(error.category().exit_code(), 22, "{value}");
        assert_eq!(value["code"], "resource_exhausted", "{value}");
        assert!(value.to_string().contains("request_bytes"), "{value}");

        for entry in RUN_READING {
            for (member, added) in [
                ("extra", json!(1)),
                ("extensions", json!(3)),
                ("requirements", json!({})),
            ] {
                assert_invalid_first(entry, &with(document.clone(), member, added), member);
            }
        }

        let twice = with(document.clone(), "clocks", json!({}));
        std::fs::write(&path, twice.to_string()).unwrap();
        let supplied = serde_json::value::RawValue::from_string(
            json!({"c": {"kind": "event_position", "sequence_authority": "a"}}).to_string(),
        )
        .unwrap();
        let error = command::prepare_run(&fsl_command::command::RunRequest {
            limits: RunLimits::default(),
            overrides: RequestOverrides {
                clocks: Some(&supplied),
                ..RequestOverrides::default()
            },
            ..fsl_command::command::RunRequest::new(&path, &crate::negotiation::Fr290)
        })
        .err()
        .expect("clocks are given twice");
        let value = error.value().unwrap();
        assert_not_no_run_member(&value);
        assert_eq!(error.category().exit_code(), 20, "{value}");
        assert_eq!(value["code"], "invalid-request", "{value}");
        assert_eq!(value["stage"], "request", "{value}");
        let message = value["message"].as_str().unwrap();
        assert!(
            message.contains("clocks") && message.contains("--clocks"),
            "{value}"
        );
    }
}

/// FR-1047-AC-12: `sources` beside `program` is refused first.
#[test]
#[trace("TC-3170", "FR-1047-AC-12")]
fn program_sources_refusal_precedes_the_no_run_member_refusal() {
    for entry in RUN_READING {
        assert_invalid_first(
            entry,
            &with(program_request(), "sources", json!([])),
            "/request/sources",
        );
    }
}

/// FR-1047-AC-13: a package request's own member refusals come first.
#[test]
#[trace("TC-3170", "FR-1047-AC-13")]
fn package_member_refusals_precede_the_no_run_member_refusal() {
    for entry in RUN_READING {
        for (member, added, named) in [
            ("integer_division", json!("floor"), "integer_division"),
            ("refinement_internals", json!([]), "refinement_internals"),
            (
                "clocks",
                json!({"c": {"kind": "event_position", "sequence_authority": "a"}}),
                "clocks",
            ),
            (
                "sources",
                json!([source_selection(), source_selection()]),
                "/request/sources/1",
            ),
        ] {
            assert_invalid_first(entry, &with(package_request(), member, added), named);
        }
    }
}

/// FR-1047-AC-14: a program request's checks that read no file come first.
#[test]
#[trace("TC-3170", "FR-1047-AC-14")]
fn program_request_checks_precede_the_no_run_member_refusal() {
    let extension =
        json!({"authority": "example", "identity": "example:extension", "file": "e.json"});
    for entry in [Entry::Run, Entry::RunReader] {
        assert_invalid_first(
            entry,
            &with(program_request(), "refinement_internals", json!([])),
            "refinement_internals",
        );

        let mut library = complete_libraries(1);
        library[0]["integer_division"] = json!("ceiling");
        for (document, named) in [
            (
                with(program_request(), "integer_division", json!("ceiling")),
                "integer_division",
            ),
            (
                with(program_request(), "libraries", library),
                "libraries[0].integer_division",
            ),
        ] {
            let value = assert_comes_first(entry, &document, "unknown_profile", 20, named);
            assert_eq!(value["cause"], "unsupported-selection", "{value}");
        }

        let twice = json!([extension.clone(), extension.clone()]);
        let (value, _) = refusal(entry, &with(program_request(), "extensions", twice));
        assert_not_no_run_member(&value);
        assert_eq!(value["code"], "invalid_package", "{value}");
        assert!(
            value.to_string().contains("conflicting-definition"),
            "{value}"
        );

        assert_comes_first(
            entry,
            &with(program_request(), "libraries", complete_libraries(64)),
            "resource_exhausted",
            22,
            "selected files",
        );

        let mut revision = program_request();
        revision["request"]["program"]["source"]["formal_revision"] = json!(0);
        let (value, _) = refusal(entry, &revision);
        assert_not_no_run_member(&value);
        assert_eq!(value["code"], "invalid-identifier", "{value}");
    }
}

/// AC-10's `program` request with an extraction holding `bindings` clause
/// bindings.
#[cfg(feature = "filament-extraction")]
fn extraction_request(bindings: usize) -> Value {
    let mut document = program_request();
    document["request"]["program"]["extraction"] =
        json!({"body": {"authority": "example", "identity": "example:body", "document": "Body"}});
    document["request"]["program"]["clauses"] =
        Value::Array(vec![json!({"clause": "c", "package": ""}); bindings]);
    document
}

/// FR-1047-AC-15: the extraction clause count is refused first.
#[cfg(feature = "filament-extraction")]
#[test]
#[trace("TC-3170", "FR-1047-AC-15")]
fn extraction_clause_count_precedes_the_no_run_member_refusal() {
    for entry in [Entry::Run, Entry::ClauseReader] {
        let value = assert_comes_first(
            entry,
            &extraction_request(0),
            "extraction-clause-count",
            20,
            "extraction",
        );
        assert_eq!(value["stage"], "request", "{value}");
    }
}

/// FR-1047-AC-16: every other check gives way to the no-run-member refusal.
#[test]
#[trace("TC-3170", "FR-1047-AC-16")]
fn later_checks_give_way_to_the_no_run_member_refusal() {
    assert_no_run_member(
        Entry::ClauseReader,
        &with(program_request(), "refinement_internals", json!([])),
    );
    let mut revision = program_request();
    revision["request"]["program"]["source"]["formal_revision"] = json!(0);
    assert_no_run_member(Entry::ClauseReader, &revision);
    for entry in RUN_READING {
        assert_no_run_member(
            entry,
            &with(program_request(), "models", native_rule_models()),
        );
    }
    assert_no_run_member(
        Entry::RunReader,
        &with(package_request(), "models", native_rule_models()),
    );
    assert_no_run_member(
        Entry::RunReader,
        &with(package_request(), "export_evidence", json!({})),
    );
    #[cfg(feature = "filament-extraction")]
    {
        assert_no_run_member(Entry::RunReader, &extraction_request(0));
        assert_no_run_member(
            Entry::Run,
            &with(extraction_request(1), "refinement_internals", json!([])),
        );
    }
}

/// FR-644-AC-26 (SR-002 FND-004): `trace` stays required unless `protocol` is
/// selected, on both entries, and a protocol request requires neither
/// `clauses` nor `trace`; the refusal is the request shape's, before any file.
#[test]
#[trace("FR-644-AC-26", "TC-3170", "FR-1047-AC-3")]
fn a_monitor_request_requires_a_trace_unless_it_selects_a_protocol() {
    let clauses = json!({"format": "native-monitor/2", "accounting_policy":"filament.value.accounting/v2", "request": {"clauses": [{"name": "C"}]}});
    assert_refusal(
        Entry::Monitor,
        &clauses,
        "invalid request: missing required members /request/models, /request/program, /request/trace",
        &json!({"missing": ["/request/models", "/request/program", "/request/trace"]}),
    );
    assert_refusal(
        Entry::Run,
        &clauses,
        "invalid request: missing required members /request/models, /request/program, /request/trace, /request/records",
        &json!({"missing": ["/request/models", "/request/program", "/request/trace", "/request/records"]}),
    );
    let protocol = json!({"format": "native-monitor/2", "accounting_policy":"filament.value.accounting/v2", "request": {"protocol": {"name": "Flow"}}});
    assert_refusal(
        Entry::Monitor,
        &protocol,
        "invalid request: missing required members /request/models, /request/program, /request/protocol/recording",
        &json!({"missing": ["/request/models", "/request/program", "/request/protocol/recording"]}),
    );
    assert_refusal(
        Entry::Run,
        &protocol,
        "invalid request: missing required members /request/models, /request/program, /request/protocol/recording, /request/records",
        &json!({"missing": ["/request/models", "/request/program", "/request/protocol/recording", "/request/records"]}),
    );
}
