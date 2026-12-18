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
    let mut request = serde_json::json!({"format": "native-run/2", "accounting_policy":"filament.value.accounting/v2", "request": members});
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
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap(),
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

/// A `native-prove/2` request the prove reader refuses names the prove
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
                &serde_json::json!({"format": "native-prove/2", "accounting_policy":"filament.value.accounting/v2", "request": request}),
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
        assert_eq!(error.value().unwrap()["code"], "invalid-request", "{error}");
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

/// QSL-4593: one message per route, each built through the public command.
/// Every message is prose that names the declared names and values, with no
/// Rust `Debug` rendering of an internal type.
mod diagnostic_messages_have_no_debug_text {
    use std::path::Path;

    use fsl_command::command::{self, RequestOverrides, RunLimits};
    use ix_trace_rs::trace;
    use serde_json::{json, Value};

    use super::first_diagnostic_with;

    /// Spellings only a Rust `Debug` rendering writes: a struct body, an
    /// option, a quoted field, a tuple-variant wrapper, a path separator
    /// outside the declared names `names` the message quotes, and the
    /// internal type names of the six routes.
    fn assert_no_debug_text(message: &str, names: &[&str]) {
        let mut rest = message.to_owned();
        for name in names {
            rest = rest.replace(name, "");
        }
        for leak in [
            "{",
            "}",
            "Some(",
            "None",
            "::",
            ": \"",
            "Span",
            "Induction(",
            "MissingMember",
            "OrderNotWellFounded",
            "Parameter",
            "RateOneHybrid",
            "Location",
            "NodeKey",
            "Origin",
            "Role(",
            "Diagnostic",
            "Extraction(",
            "CheckedPackage",
        ] {
            assert!(
                !rest.contains(leak),
                "the message carries Debug text `{leak}`: {message}"
            );
        }
    }

    const INDUCTION_HEAD: &str = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         predicate AtLeastZero using v(x: Integer): Boolean { x >= 0 }\n\
         predicate IsZero using v(x: Integer): Boolean { x = 0 }\n\
         predicate Next using v(a: Integer, b: Integer): Boolean { b = a + 1 }\n\
         function Rank using v(x: Integer): Integer pure { x }\n";

    /// Route 1: induction refusals name the member and the written name.
    #[test]
    #[trace("FR-1064-AC-4", "FR-1064-AC-6", "FR-1064-AC-7", "FR-1064-AC-8")]
    fn induction_refusals() {
        for (declaration, code, cause, expected) in [
            (
                "induction CountUp of AtLeastZero { base IsZero; step Next; }\n",
                "invalid_model_binding",
                "malformed-declaration",
                "invalid_model_binding (malformed-declaration): \
                 in the `induction` declaration `CountUp`: \
                 the induction has no `order` member",
            ),
            (
                "induction CountUp of AtLeastZero { base IsOne; step Next; order Rank; }\n",
                "missing_declaration",
                "missing-name",
                "missing_declaration (missing-name): \
                 in the `induction` declaration `CountUp`: \
                 the base `IsOne` names no declaration",
            ),
            (
                "induction CountUp of AtLeastZero { base IsZero; step Next; order IsZero; }\n",
                "invalid_model_binding",
                "malformed-declaration",
                "invalid_model_binding (malformed-declaration): \
                 in the `induction` declaration `CountUp`: \
                 the order `IsZero` is not well-founded",
            ),
            (
                "induction CountUp of AtLeastZero { base IsZero; step IsZero; order Rank; }\n",
                "invalid_model_binding",
                "malformed-declaration",
                "invalid_model_binding (malformed-declaration): \
                 in the `induction` declaration `CountUp`: \
                 the step `IsZero` does not have the shape the induction needs",
            ),
        ] {
            let diagnostic =
                first_diagnostic_with(&format!("{INDUCTION_HEAD}{declaration}"), Vec::new());
            assert_eq!(diagnostic["code"], code, "{diagnostic}");
            assert_eq!(diagnostic["cause"], cause, "{diagnostic}");
            let message = diagnostic["message"].as_str().expect("a message");
            assert_eq!(message, expected);
            assert_no_debug_text(message, &[]);
        }
    }

    /// The four filament-examples induction refusals (missing `order`, an
    /// unknown base, a non-integer order and a one-parameter step) name the
    /// declaration they are in by its kind `induction` and its name `CountUp`,
    /// never as an `abstraction` declaration.
    #[test]
    #[trace("FR-1064-AC-4", "FR-1064-AC-6", "FR-1064-AC-7", "FR-1064-AC-8")]
    fn induction_refusal_names_the_induction_declaration() {
        for members in [
            "base IsZero; step Next;",
            "base IsOne; step Next; order Rank;",
            "base IsZero; step Next; order IsZero;",
            "base IsZero; step IsZero; order Rank;",
        ] {
            let diagnostic = first_diagnostic_with(
                &format!("{INDUCTION_HEAD}induction CountUp of AtLeastZero {{ {members} }}\n"),
                Vec::new(),
            );
            let message = diagnostic["message"].as_str().expect("a message");
            assert!(
                message.contains("in the `induction` declaration `CountUp`: "),
                "the message names the induction declaration: {message}"
            );
            assert!(
                !message.contains("abstraction"),
                "the message names no abstraction: {message}"
            );
        }
    }

    /// Route 2: a zero weight of a random parameter names the operation and
    /// the parameter as written.
    #[test]
    #[trace("FR-185-AC-2")]
    fn invalid_weight_refusal() {
        let model = Path::new(env!("CARGO_MANIFEST_DIR"))
            .join("../tools/fsl-probability-check/tests/fixtures/link.semantic-ir.json");
        let diagnostic = first_diagnostic_with(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             model Link = \"test/link\";\n\
             random Link::Msg::send_a(lost) ~ { true: 0, false: 1 };\n",
            vec![("test/link".to_owned(), model)],
        );
        assert_eq!(
            diagnostic["code"], "invalid_probabilistic_model",
            "{diagnostic}"
        );
        assert_eq!(diagnostic["cause"], "invalid-weight", "{diagnostic}");
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "invalid_probabilistic_model (invalid-weight): `Link::Msg::send_a(lost)` \
             has a weight that is not a positive exact rational"
        );
        assert_no_debug_text(message, &["Link::Msg::send_a"]);
    }

    /// Route 3: a hybrid whose variables are all clocks names the declaration
    /// and the timed form that declares it.
    #[test]
    #[trace("FR-447-AC-2")]
    fn rate_one_hybrid_refusal() {
        let diagnostic = first_diagnostic_with(
            "language \"ix:native\" edition \"1-draft\";\n\
             profile energy = \"filament.temporal.infinite-trace/v1\";\n\
             hybrid Clockish using energy {\n\
             \x20 initial { mode Run when { t = 0 }; }\n\
             \x20 mode Run invariant { t >= 0 and t <= 5 } flow { t' = 1; }\n\
             }\n",
            Vec::new(),
        );
        assert_eq!(diagnostic["code"], "invalid_timed_model", "{diagnostic}");
        assert_eq!(diagnostic["cause"], "rate-one-hybrid", "{diagnostic}");
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "invalid_timed_model (rate-one-hybrid): in a hybrid model or temporal claim: \
             every continuous variable of `hybrid Clockish` has rate 1, so each is a clock; \
             declare the model `time dense` with `Clock` fields instead"
        );
        assert_no_debug_text(message, &[]);
    }

    /// The exit status and outcome document of `check --markdown` over
    /// `document`, run through the command's argument route.
    fn check_markdown(document: &str) -> (u8, Value) {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("spec.md"), document).unwrap();
        let path = directory.path().join("request.json");
        std::fs::write(
            &path,
            json!({"argv": ["check", "--markdown", "agent-ix", "doc", "spec.md"]}).to_string(),
        )
        .unwrap();
        let result = command::run(&command::RunRequest::new(&path, &crate::negotiation::Fr290))
            .expect("the check runs");
        (result.exit_code, result.value.as_value().clone())
    }

    /// Route 4: `check --markdown` names the refused fence's declared names,
    /// and a document over the extraction line limit is stopped in words.
    #[test]
    #[trace("FR-1064-AC-6", "FR-662-AC-4")]
    fn check_markdown_diagnostics() {
        let (_, fenced) = check_markdown(&format!(
            "# Doc\n\n### CountUp\n```ix:native\n{INDUCTION_HEAD}\
             induction CountUp of AtLeastZero {{ base IsOne; step Next; order Rank; }}\n```\n"
        ));
        let diagnostic = &fenced["items"][0]["diagnostics"][0];
        assert_eq!(diagnostic["code"], "missing_declaration", "{fenced}");
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "missing_declaration (missing-name): \
             in the `induction` declaration `CountUp`: \
             the base `IsOne` names no declaration"
        );
        assert_no_debug_text(message, &[]);

        // A document over the extraction line limit: the whole document is
        // incomplete at S0, with no items and one diagnostic.
        let (exit, long) = check_markdown(&"\n".repeat(fsl_source::MAX_LINES + 1));
        assert_eq!(long["category"], "incomplete", "{long}");
        assert_eq!(exit, 22, "{long}");
        assert_eq!(long["last_stage"], "S0", "{long}");
        assert_eq!(long["items"], json!([]), "{long}");
        let diagnostics = long["diagnostics"].as_array().expect("diagnostics");
        assert_eq!(diagnostics.len(), 1, "{long}");
        assert_eq!(diagnostics[0]["code"], "resource_exhausted", "{long}");
        assert_eq!(diagnostics[0]["cause"], "intake-limit-exceeded", "{long}");
        assert_eq!(
            diagnostics[0]["details"],
            json!({
                "kind": "line-count-exceeded",
                "bound": "4096",
                "actual": "4098",
                "setting": "extraction.lines"
            }),
            "{long}"
        );
        let message = diagnostics[0]["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "resource_exhausted (intake-limit-exceeded): original document has 4098 lines, \
             over the extraction line limit 4096; raise the check limit `extraction.lines`"
        );
        assert_no_debug_text(message, &[]);
    }

    /// FR-662-AC-4 over FR-030's preflight line limit: a document of 4,097
    /// lines (4,096 newlines and the trailing empty line) is a whole-document
    /// limit, incomplete at the source stage the extraction preflight belongs
    /// to, with one diagnostic naming the typed cause, the actual line count,
    /// the configured 4,096 and the check limit that raises it. A document of
    /// exactly 4,096 lines is not limited.
    #[test]
    #[trace("FR-662-AC-4", "FR-030-AC-5")]
    fn check_markdown_line_limit_names_stage_cause_and_setting() {
        let (exit, long) = check_markdown(&"\n".repeat(fsl_source::MAX_LINES));
        assert_eq!(long["category"], "incomplete", "{long}");
        assert_eq!(exit, 22, "{long}");
        assert_eq!(long["last_stage"], "S0", "{long}");
        assert_eq!(long["items"], json!([]), "{long}");
        let diagnostics = long["diagnostics"].as_array().expect("diagnostics");
        assert_eq!(diagnostics.len(), 1, "{long}");
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic["code"], "resource_exhausted", "{long}");
        assert_eq!(diagnostic["cause"], "intake-limit-exceeded", "{long}");
        assert_eq!(
            diagnostic["details"],
            json!({
                "kind": "line-count-exceeded",
                "bound": "4096",
                "actual": "4097",
                "setting": "extraction.lines"
            }),
            "{long}"
        );
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "resource_exhausted (intake-limit-exceeded): original document has 4097 lines, \
             over the extraction line limit 4096; raise the check limit `extraction.lines`"
        );
        assert_no_debug_text(message, &[]);

        let (exit, fitting) = check_markdown(&"\n".repeat(fsl_source::MAX_LINES - 1));
        assert_eq!(fitting["category"], "success", "{fitting}");
        assert_eq!(exit, 0, "{fitting}");
        assert_eq!(fitting["diagnostics"], json!([]), "{fitting}");
    }

    /// FR-662-AC-4 over FR-030's preflight byte limit: exactly 1,048,576
    /// source bytes are admitted and one byte more is incomplete at S0 with
    /// the typed cause, byte count, bound and setting.
    #[test]
    #[trace("FR-662-AC-4", "FR-030-AC-5")]
    fn check_markdown_byte_limit_names_stage_cause_and_setting() {
        let (exit, fitting) = check_markdown(&"a".repeat(fsl_source::MAX_SOURCE_BYTES));
        assert_eq!(fitting["category"], "success", "{fitting}");
        assert_eq!(exit, 0, "{fitting}");
        assert_eq!(fitting["diagnostics"], json!([]), "{fitting}");

        // One byte over the bound has the same typed whole-document limit.
        let (exit, wide) = check_markdown(&"a".repeat(fsl_source::MAX_SOURCE_BYTES + 1));
        assert_eq!(wide["category"], "incomplete", "{wide}");
        assert_eq!(exit, 22, "{wide}");
        assert_eq!(wide["last_stage"], "S0", "{wide}");
        assert_eq!(wide["items"], json!([]), "{wide}");
        let diagnostics = wide["diagnostics"].as_array().expect("diagnostics");
        assert_eq!(diagnostics.len(), 1, "{wide}");
        let diagnostic = &diagnostics[0];
        assert_eq!(diagnostic["code"], "resource_exhausted", "{wide}");
        assert_eq!(diagnostic["cause"], "intake-limit-exceeded", "{wide}");
        assert_eq!(
            diagnostic["details"],
            json!({
                "kind": "input-bytes-exceeded",
                "bound": "1048576",
                "actual": "1048577",
                "setting": "extraction.source_bytes"
            }),
            "{wide}"
        );
        assert_eq!(
            diagnostic["message"],
            "resource_exhausted (intake-limit-exceeded): original document has 1048577 bytes, \
             over the extraction byte limit 1048576; raise the check limit \
             `extraction.source_bytes`",
            "{wide}"
        );
        assert_no_debug_text(diagnostic["message"].as_str().expect("a message"), &[]);
    }

    /// The single diagnostic of `inspect --handoff` over `handoff`.
    fn inspect_diagnostic(handoff: &Path) -> Value {
        let document = command::inspect_handoff_with_operand(handoff, "handoff");
        let outcome: Value = serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
        )
        .unwrap();
        assert_eq!(outcome["category"], "refusal", "{outcome}");
        outcome["diagnostics"][0].clone()
    }

    /// Rewrite `handoff`'s `selection.json` with `edit`.
    fn edit_selection(handoff: &Path, edit: impl FnOnce(&mut Value)) {
        let selection = handoff.join("selection.json");
        let mut changed: Value =
            serde_json::from_slice(&std::fs::read(&selection).expect("selection")).unwrap();
        edit(&mut changed);
        std::fs::write(&selection, serde_json::to_vec(&changed).unwrap()).unwrap();
    }

    /// A handoff of one temporal clause `Due` over the spine model.
    fn write_clause_handoff(root: &Path) -> std::path::PathBuf {
        let source = root.join("due.native");
        std::fs::write(
            &source,
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.model.complete/v1\";\n\
             profile t = \"filament.temporal.event-position.false-extension/v1\";\n\
             model M = \"acme/orders\";\n\
             temporal Due using t over (view: M::Widget) clock \"model-steps\" on origin \
             { always[0,1] true }\n",
        )
        .unwrap();
        let handoff = root.join("handoff");
        fsl_command::checked_handoff::write(
            &fsl_command::checked_handoff::CheckedHandoffRequest {
                emit: fsl_command::package_inputs::Request {
                    source,
                    package_name: "due".to_owned(),
                    models: vec![Path::new(env!("CARGO_MANIFEST_DIR"))
                        .join("../tests/fixtures/spine-model.semantic-ir.json")],
                    libraries: Vec::new(),
                    execution_points: None,
                    temporal_selections: vec![fsl_command::package_inputs::ClockSelection {
                        clause: "Due".to_owned(),
                        clock: filament_contract_model::ClockConfiguration::EventPosition {
                            sequence_authority: "caller-events".into(),
                        },
                    }],
                    out: None,
                },
                corpus: fsl_command::checked_handoff::Corpus::None,
                native_join: fsl_package::NativeJoinLimits::new(1 << 40, 1 << 28),
            },
            &handoff,
        )
        .expect("the clause handoff is written");
        handoff
    }

    /// Route 5: the handoff reader's refusals name the departing axis, and the
    /// clause by its authored name when the departure belongs to one.
    #[test]
    #[trace("FR-665-AC-2")]
    fn handoff_reader_refusals() {
        let root = tempfile::tempdir().expect("temporary root");
        let handoff = root.path().join("handoff");
        crate::inspect_handoff_locus::write_handoff(&handoff);
        edit_selection(&handoff, |selection| {
            let counts = selection["package"]["node_counts"]
                .as_object_mut()
                .expect("selection node counts");
            let (_, count) = counts.iter_mut().next().expect("a node count");
            *count = json!(count.as_u64().unwrap() + 1);
        });
        let diagnostic = inspect_diagnostic(&handoff);
        assert_eq!(
            diagnostic["code"], "handoff-read-back-differs",
            "{diagnostic}"
        );
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "the admitted package differs from the selection: \
             the package departs from the selection on package.nodes"
        );
        assert_no_debug_text(message, &[]);

        let root = tempfile::tempdir().expect("temporary root");
        let handoff = write_clause_handoff(root.path());
        fsl_command::checked_handoff::verify(&handoff)
            .expect("the unchanged clause handoff verifies");
        edit_selection(&handoff, |selection| {
            selection["clauses"][0]["activation"]["guarded"] = json!(true);
        });
        let diagnostic = inspect_diagnostic(&handoff);
        assert_eq!(
            diagnostic["code"], "handoff-read-back-differs",
            "{diagnostic}"
        );
        let message = diagnostic["message"].as_str().expect("a message");
        assert_eq!(
            message,
            "the admitted package differs from the selection: \
             the package departs from the selection on clause.activation (clause `Due`)"
        );
        assert_no_debug_text(message, &[]);
    }

    /// Route 5, the reader outcomes that are not refusals. The handoff reads
    /// with the reader's default ceilings and the file ceiling equal to its
    /// byte limit, so no handoff reaches them through `inspect`; their texts
    /// are checked here, each naming every member of the reader's outcome.
    #[test]
    fn handoff_reader_incomplete_texts() {
        use filament_contract_model::{
            CheckedPackageBudgetIncomplete, CheckedPackageIncomplete, CheckedPackageLimit,
            CheckedPackagePendingOutcome, CheckedPackageReadExhausted, CheckedPackageRefusalCode,
            JsonPointer, NativeJoinLocus, NativeJoinLocusSource, PackageReadDeniedCharge,
            PackageReadResource, PackageReadStage,
        };
        use fsl_package::refusal_text;

        let pointer = JsonPointer::parse("/graph/7").expect("a pointer");
        for (text, expected) in [
            (
                refusal_text::checked_package_incomplete_text(&CheckedPackageIncomplete {
                    limit_kind: CheckedPackageLimit::Nodes,
                    limit: 4,
                    consumed: 5,
                    path: Some(pointer.clone()),
                }),
                "the package read exhausted its nodes limit at document member /graph/7 \
                 (bound 4, consumed 5)",
            ),
            (
                refusal_text::checked_package_incomplete_text(&CheckedPackageIncomplete {
                    limit_kind: CheckedPackageLimit::Bytes,
                    limit: 4,
                    consumed: 5,
                    path: None,
                }),
                "the package read exhausted its bytes limit (bound 4, consumed 5)",
            ),
            (
                refusal_text::checked_package_budget_incomplete_text(
                    &CheckedPackageBudgetIncomplete {
                        denied: PackageReadDeniedCharge {
                            resource: PackageReadResource::ReadStorage,
                            amount: 64,
                        },
                        limit: 100,
                        consumed: 130,
                        path: Some(pointer),
                    },
                ),
                "the package read exhausted its read storage budget at document member \
                 /graph/7 at a charge of 64 (bound 100, consumed 130)",
            ),
            (
                refusal_text::checked_package_read_exhausted_text(&CheckedPackageReadExhausted {
                    denied: PackageReadDeniedCharge {
                        resource: PackageReadResource::Work,
                        amount: 9,
                    },
                    configured_bound: 8,
                    locus: NativeJoinLocus {
                        source: NativeJoinLocusSource::PackageRead(PackageReadStage::Graph, 3),
                        form: "graph_node",
                    },
                    pending: Some(CheckedPackagePendingOutcome::Refused(
                        CheckedPackageRefusalCode::MalformedWire,
                    )),
                }),
                "the package read exhausted its work budget (bound 8) at a charge of 9 it \
                 could not pay, in `graph_node` at the package read's semantic graph stage, \
                 index 3, while building a `malformed_wire` refusal",
            ),
            (
                refusal_text::checked_package_read_exhausted_text(&CheckedPackageReadExhausted {
                    denied: PackageReadDeniedCharge {
                        resource: PackageReadResource::Work,
                        amount: 9,
                    },
                    configured_bound: 8,
                    locus: NativeJoinLocus {
                        source: NativeJoinLocusSource::GraphNode(2),
                        form: "join",
                    },
                    pending: Some(CheckedPackagePendingOutcome::Incomplete(
                        CheckedPackageLimit::Edges,
                    )),
                }),
                "the package read exhausted its work budget (bound 8) at a charge of 9 it \
                 could not pay, in `join` at semantic graph node 2, while building an \
                 incomplete outcome at its edges limit",
            ),
        ] {
            assert_eq!(text, expected);
            assert_no_debug_text(&text, &[]);
        }
    }

    /// Route 6: a compile whose package is over `emit.output_bytes` refuses
    /// `stage_limit_exceeded`/`input-bytes-exceeded`, exit 22, with no
    /// package, naming the setting, the bound, the count and the locus in
    /// words; at bound 0 the count is 1.
    #[test]
    fn emit_output_bytes_limit() {
        const NODE: &str = r#"test:qsl-4593:["Point",]:0"#;
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("program.native"),
            include_bytes!("../../../tests/fixtures/spine-compile.native"),
        )
        .unwrap();
        let path = directory.path().join("compile.json");
        std::fs::write(
            &path,
            json!({"format": "native-compile/2", "accounting_policy":"filament.value.accounting/v2", "request": {
                "models": [], "program": {"source": {"file": "program.native",
                    "authority": "agent-ix", "identity": "test:qsl-4593", "document": "Spine",
                    "formal_revision": 1}}}})
            .to_string(),
        )
        .unwrap();
        let length = command::compile(&command::CompileRequest::new(&path))
            .expect("the unit compiles")
            .package_bytes()
            .len() as u64;
        for (bound, actual) in [(length - 1, length), (0, 1)] {
            let limits = std::collections::BTreeMap::from([(
                fsl_foundation::Setting::EmitOutputBytes,
                bound,
            )]);
            let error = command::compile(&command::CompileRequest {
                limits: Some(RunLimits::default()),
                overrides: RequestOverrides {
                    limits: Some(&limits),
                    ..RequestOverrides::default()
                },
                ..command::CompileRequest::new(&path)
            })
            .err()
            .expect("a bound under the package refuses with no package");
            assert_eq!(error.category().exit_code(), 22, "{error}");
            let refusal = error.value().expect("a refusal envelope");
            assert_eq!(refusal["code"], "stage_limit_exceeded", "{refusal}");
            assert_eq!(refusal["cause"], "input-bytes-exceeded", "{refusal}");
            assert_eq!(refusal["stage"], "emit", "{refusal}");
            assert_eq!(refusal["details"]["path"], "program.native", "{refusal}");
            let message = refusal["message"].as_str().expect("a message");
            assert_eq!(
                message,
                format!(
                    "E4 emit output byte limit {bound} reached ({actual}) at the declaration \
                     occurrence 0 of node `{NODE}`; \
                     raise it with `--limit emit.output_bytes=<n>`"
                )
            );
            assert_no_debug_text(message, &[NODE]);
        }
    }
}
