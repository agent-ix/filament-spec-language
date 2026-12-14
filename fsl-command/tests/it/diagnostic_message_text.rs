// SPDX-License-Identifier: AGPL-3.0-or-later
//! The messages of check refusals name the author's spelling and the
//! construct, and carry no Rust `Debug` text of a refusal's internal types.

use std::path::{Path, PathBuf};

use fsl_command::command::{self, CheckInputs};
use ix_trace_rs::trace;
use serde_json::Value;

const BATTERY: &str = "example/plan-battery";

fn model() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../tests/fixtures/o2-battery-dispatch.semantic-ir.json")
}

/// The first diagnostic of the check outcome of `text`, which selects the
/// battery model.
fn first_diagnostic(text: &str) -> Value {
    first_diagnostic_with(text, vec![(BATTERY.to_owned(), model())])
}

/// The first diagnostic of the check outcome of `text` over `models`.
fn first_diagnostic_with(text: &str, models: Vec<(String, PathBuf)>) -> Value {
    let directory = tempfile::tempdir().unwrap();
    let file = directory.path().join("unit.fsl");
    std::fs::write(&file, text).unwrap();
    let inputs = CheckInputs {
        models,
        ..CheckInputs::default()
    };
    let outcome = command::check_outcome(&file, &inputs);
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(outcome.document()).unwrap(),
    )
    .unwrap();
    document["diagnostics"][0].clone()
}

/// Spellings that only a Rust `Debug` rendering of a refusal writes.
fn assert_no_debug_text(message: &str) {
    for leak in [
        " { ",
        "Span",
        "DeclarationKey",
        "Some(",
        "None",
        "RateOneHybrid",
        "InvalidRustSpelling",
        "Population(",
    ] {
        assert!(
            !message.contains(leak),
            "the message carries Debug text `{leak}`: {message}"
        );
    }
}

/// An `abstraction` binding with a dotted Rust path, and a `hybrid`
/// declaration whose one variable is a clock, refuse with messages that name
/// the binding's population and the written segment, and the declaration and
/// the timed model form, in words.
#[test]
#[trace("FR-304-AC-6", "FR-447-AC-2")]
fn diagnostic_messages_carry_no_debug_structures() {
    let abstraction = first_diagnostic(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile c = \"filament.model.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         abstraction B using c {\n\
         \x20 population P::batteries to \"db.batteries\";\n\
         }\n",
    );
    assert_eq!(
        abstraction["code"], "invalid_model_binding",
        "{abstraction}"
    );
    assert_eq!(
        abstraction["cause"], "malformed-declaration",
        "{abstraction}"
    );
    let message = abstraction["message"].as_str().expect("a message");
    assert_no_debug_text(message);
    assert!(message.contains("`batteries`"), "{message}");
    assert!(message.contains("\"db.batteries\""), "{message}");
    assert!(
        message.contains("invalid Rust segment \"db.batteries\""),
        "{message}"
    );
    assert!(message.contains("segments with `::`"), "{message}");
    assert!(message.contains("`abstraction`"), "{message}");

    let keyword = first_diagnostic(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile c = \"filament.model.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         abstraction B using c {\n\
         \x20 population P::batteries to \"store::type::Batteries\";\n\
         }\n",
    );
    assert_eq!(keyword["cause"], "malformed-declaration", "{keyword}");
    let message = keyword["message"].as_str().expect("a message");
    assert_no_debug_text(message);
    assert!(
        message.contains("invalid Rust segment \"type\""),
        "{message}"
    );
    assert!(!message.contains("`::`"), "{message}");

    let hybrid = first_diagnostic_with(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile energy = \"filament.temporal.infinite-trace/v1\";\n\
         hybrid Clockish using energy {\n\
         \x20 initial { mode Run when { t = 0 }; }\n\
         \x20 mode Run invariant { t >= 0 and t <= 5 } flow { t' = 1; }\n\
         }\n",
        Vec::new(),
    );
    assert_eq!(hybrid["code"], "invalid_timed_model", "{hybrid}");
    assert_eq!(hybrid["cause"], "rate-one-hybrid", "{hybrid}");
    let message = hybrid["message"].as_str().expect("a message");
    assert_no_debug_text(message);
    assert!(message.contains("`hybrid Clockish`"), "{message}");
    assert!(message.contains("`time dense`"), "{message}");
}

/// A construct the unit's header profiles do not admit names the construct
/// with its own article and keyword.
#[test]
#[trace("FR-304-AC-8")]
fn model_gate_refusal_names_the_construct_with_its_article() {
    let diagnostic = first_diagnostic(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         abstraction B using v {\n\
         \x20 population P::batteries to \"db::batteries\";\n\
         }\n",
    );
    assert_eq!(diagnostic["code"], "unsupported_construct", "{diagnostic}");
    let message = diagnostic["message"].as_str().expect("a message");
    assert!(
        message.starts_with(
            "an `abstraction` declaration needs the header profile `filament.model.complete/v1`"
        ),
        "{message}"
    );
}

/// The refusal of `zzz` in an export request, with the selected export
/// member absent or present: the reader's message and its exit.
fn export_unknown_member(members: Value, selection: command::ExportSelection) -> (String, u8) {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    let mut request = serde_json::json!({"format": "native-run/1", "request": members});
    request["request"]["zzz"] = Value::from(1);
    std::fs::write(&path, request.to_string()).unwrap();
    let error = match command::run(&command::RunRequest {
        export: Some(selection),
        ..command::RunRequest::new(&path, &crate::negotiation::Fr290)
    }) {
        Ok(_) => panic!("an unknown member is refused"),
        Err(error) => error,
    };
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(
            &error.outcome_document(fsl_replay::Operation::Export),
        )
        .unwrap(),
    )
    .unwrap();
    (
        document["diagnostics"][0]["message"]
            .as_str()
            .expect("a message")
            .to_owned(),
        error.category().exit_code(),
    )
}

/// An unknown member of an export request is refused naming the member, and
/// the message names the export member the request reads beside the members
/// its reader lists.
#[test]
fn export_unknown_member_message_names_the_export_member() {
    let program = serde_json::json!({"source": {"file": "absent.fsl", "authority": "a",
        "identity": "a:b", "document": "B", "formal_revision": 1}});
    let export = serde_json::json!({"profile": "filament.output.tla2/v1", "obligations": ["X"]});
    for (members, selection, selected) in [
        (
            serde_json::json!({"models": [], "program": program}),
            command::ExportSelection::Ordinary,
            "`export`",
        ),
        (
            serde_json::json!({"models": [], "program": program, "export": export}),
            command::ExportSelection::Ordinary,
            "`export`",
        ),
        (
            serde_json::json!({"models": [], "program": program}),
            command::ExportSelection::Evidence,
            "`export_evidence`",
        ),
    ] {
        let (message, exit) = export_unknown_member(members, selection);
        assert_eq!(exit, 20, "{message}");
        assert!(
            message.starts_with("invalid request: unknown field `zzz`, expected"),
            "{message}"
        );
        assert!(
            message.ends_with(&format!("; an export request also reads {selected}")),
            "{message}"
        );
    }
}

/// A population named in a function body refuses `missing_declaration` at the
/// population's segment, and the message names the written name, the segment
/// and where a population is read.
#[test]
#[trace("FR-391-AC-8")]
fn function_body_population_refusal_names_the_population() {
    let diagnostic = first_diagnostic(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         function f using v(): Boolean pure { forall(b in P::batteries: true) }\n",
    );
    assert_eq!(diagnostic["code"], "missing_declaration", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "missing-name", "{diagnostic}");
    let message = diagnostic["message"].as_str().expect("a message");
    assert!(message.contains("`P::batteries`"), "{message}");
    assert!(
        message.contains("`batteries` names no population"),
        "{message}"
    );
}

/// A `native-prove/1` request the prove reader refuses names the prove
/// request, not the analyze request whose reader it shares.
#[test]
#[trace("FSpec-FR-833-AC-3", "FSpec-FR-833-AC-4")]
fn prove_refusal_names_prove() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("prove.json");
    for (request, member) in [
        (
            serde_json::json!({"program": {}, "package": {}, "items": [{}]}),
            "/request/package",
        ),
        (
            serde_json::json!({"program": {}, "items": []}),
            "/request/items",
        ),
    ] {
        std::fs::write(
            &path,
            serde_json::to_vec(
                &serde_json::json!({"format": "native-prove/1", "request": request}),
            )
            .unwrap(),
        )
        .unwrap();
        let error = command::prove(
            &path,
            &crate::negotiation::Fr290,
            &filament_exact::Cancel::new(),
        )
        .err()
        .expect("the prove request is refused");
        assert_eq!(error.category().exit_code(), 20, "{error}");
        assert_eq!(
            error.value().unwrap()["code"],
            "invalid-request",
            "{error}"
        );
        let message = error.to_string();
        assert!(
            message.starts_with(&format!("invalid prove request member {member}: prove ")),
            "{message}"
        );
        assert!(!message.contains("analyze"), "{message}");
    }
}

/// A function body that names a population refuses `missing_declaration`
/// whether or not an invariant calls the function, located at the population's
/// second segment.
#[test]
#[trace("FR-391-AC-8")]
fn called_function_body_population_refuses_missing_name() {
    let header = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         function f using v(): Boolean pure { forall(b in P::batteries: true) }\n";
    let called = format!("{header}invariant A using v on P::Battery at current {{ f() }}\n");
    for text in [header.to_owned(), called] {
        let diagnostic = first_diagnostic(&text);
        assert_eq!(diagnostic["code"], "missing_declaration", "{diagnostic}");
        assert_eq!(diagnostic["cause"], "missing-name", "{diagnostic}");
        let (start, end) = (
            diagnostic["locus"]["start"].as_u64().expect("a start") as usize,
            diagnostic["locus"]["end"].as_u64().expect("an end") as usize,
        );
        assert_eq!(&text[start..end], "batteries", "{diagnostic}");
    }
}

/// The forms FR-391 does allow still check beside the refusal: a function
/// reading a population through a `Population<T>[N]` parameter, a function
/// reached from an invariant that reads a model field (it keeps the model
/// family's field typing and gains no population), and an invariant that
/// names the population in its own body.
#[test]
#[trace("FR-391-AC-8")]
fn population_reads_in_a_parameter_and_in_an_invariant_body_still_check() {
    let diagnostic = first_diagnostic(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model P = \"example/plan-battery\";\n\
         function g using v(p: Population<P::Battery>[4]): Boolean pure { \
         forall(b in allInstances<P::Battery>(p): true) }\n\
         function h using v(b: Reference<P::Battery>): Boolean pure { b.soc = b.soc }\n\
         invariant A using v on P::Battery at current { \
         h(self) and forall(b in P::batteries: true) }\n",
    );
    assert_eq!(diagnostic, Value::Null, "{diagnostic}");
}
