// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-002, FR-010, FR-256: the `parse` operation called in process, and the
//! outcome document and FR-285 exit code it serializes to. These are the
//! library halves of the criteria the retired `filament-spec parse` command was
//! tested through; the frontend's arguments and streams are the driver's
//! (FR-287-AC-3 to AC-9).
use filament_exact::Cancel;
use filament_semantic_value::catalog::Category;
use fsl_cst::{cst::TokenClass, SyntaxLimits};
use fsl_foundation::diagnostic::Staged;
use fsl_foundation::source::SourceReadCause;
use fsl_foundation::{Source, SourceIdentity};
use fsl_replay::spine::{parse, FrontEndFailure, ParseRequest, ParsedUnitSource, SpineLimits};
use fsl_replay::OutcomeDocument;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const FIXTURE: &[u8] = include_bytes!("../fixtures/spine-compile.native");
const HEADER: &str =
    "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n";

fn parse_with(
    identity: &SourceIdentity,
    path: &str,
    bytes: &[u8],
    limits: SyntaxLimits,
) -> (
    Result<Staged<ParsedUnitSource>, FrontEndFailure>,
    OutcomeDocument,
) {
    let result = parse(
        &ParseRequest {
            source: identity,
            path,
            bytes,
        },
        limits,
        &Cancel::new(),
    );
    let document = OutcomeDocument::from_parse(&result);
    (result, document)
}

fn document_value(document: &OutcomeDocument) -> Value {
    serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(document)
            .expect("the document encodes"),
    )
    .expect("the document is JSON")
}

/// FR-002-AC-1, FR-010-AC-1 (TC-012, TC-015): the fixture parses to an
/// admissible `ParsedSource` holding its exact bytes, and its outcome document
/// is `parse`, last stage S2, success, exit code 0.
#[test]
#[trace("TC-012", "FR-002-AC-1", "FR-002-AC-7")]
#[trace("TC-015", "FR-010-AC-1")]
#[trace("FR-663-AC-1")]
fn the_fixture_parses_to_an_admissible_source_and_a_success_document() {
    let identity = SourceIdentity::new("agent-ix", "test:parent");
    let (result, document) = parse_with(
        &identity,
        "tests/fixtures/spine-compile.native",
        FIXTURE,
        SyntaxLimits::default(),
    );
    let parsed = result.as_ref().expect("the fixture parses");
    let syntax = parsed.value().syntax();
    let limits = SyntaxLimits::default();
    assert!(syntax.is_admissible(), "{:?}", syntax.diagnostics());
    assert!(syntax.diagnostics().is_empty());
    assert_eq!(parsed.value().source().text().as_bytes(), FIXTURE);
    assert_eq!(document.category(), Category::Success);
    assert_eq!(document.category().exit_code(), 0);
    assert_eq!(
        document_value(&document),
        json!({
            "format": "filament-outcome/2","accounting_policy":"filament.value.accounting/v2", "operation": "parse", "last_stage": "S2",
            "category": "success", "items": [], "diagnostics": [], "artifacts": [],
            "result": {
                "kind": "parsed",
                "source": {"authority": "agent-ix", "identity": "test:parent"},
                "path": "tests/fixtures/spine-compile.native",
                "bytes": FIXTURE.len().to_string(),
                "usage": [
                    {"setting": "s1.input_bytes", "bound": limits.source_bytes.to_string(),
                        "used": FIXTURE.len().to_string()},
                    {"setting": "s1.tokens", "bound": limits.tokens.to_string(),
                        "used": syntax.cst().tokens().len().to_string()},
                    {"setting": "s1.nodes", "bound": limits.nodes.to_string(),
                        "used": syntax.cst().nodes().len().to_string()},
                    {"setting": "s1.work_units", "bound": syntax.parser_work().budget.to_string(),
                        "used": syntax.parser_work().steps.to_string()},
                ],
            }
        })
    );
}

/// FR-010-AC-2, AC-9 (TC-015): a source S1 refuses as malformed exits 20 at
/// S1 with `invalid_syntax`; a construct S1 recognizes and the profile does
/// not support exits 21 at S1 with `unsupported_construct`. The unselected
/// extension form is FR-354-AC-4's parser refusal.
#[test]
#[trace("TC-015", "FR-010-AC-2", "FR-010-AC-9")]
#[trace("FR-354-AC-4", "FR-660-AC-6")]
fn malformed_syntax_exits_20_and_an_unsupported_construct_exits_21() {
    let identity = SourceIdentity::new("agent-ix", "test:refused");
    for (declaration, exit, category, stage, code) in [
        (
            "function f using v(: Boolean pure { true }",
            20,
            "refusal",
            "S1",
            "invalid_syntax",
        ),
        (
            "retention Audit { subject: \"audit\", days: 30 }",
            21,
            "unsupported",
            "S1",
            "unsupported_construct",
        ),
    ] {
        let text = format!("{HEADER}{declaration}\n");
        let (result, document) = parse_with(
            &identity,
            "unit.native",
            text.as_bytes(),
            SyntaxLimits::default(),
        );
        assert!(result.is_err(), "{code}");
        assert_eq!(document.category().exit_code(), exit, "{code}");
        let value = document_value(&document);
        assert_eq!(value["category"], category, "{code}");
        assert_eq!(value["last_stage"], stage, "{code}");
        assert_eq!(value["diagnostics"][0]["code"], code, "{code}");
    }
}

/// FR-010-AC-4 (TC-015): an exhausted parser request exits 22, incomplete.
#[test]
#[trace("TC-015", "FR-010-AC-4")]
fn an_exhausted_parse_exits_22() {
    let identity = SourceIdentity::new("agent-ix", "test:exhausted");
    let limits = SyntaxLimits {
        source_bytes: FIXTURE.len() - 1,
        ..SyntaxLimits::default()
    };
    let (_, document) = parse_with(&identity, "unit.native", FIXTURE, limits);
    assert_eq!(document.category(), Category::Incomplete);
    assert_eq!(document.category().exit_code(), 22);
    let value = document_value(&document);
    assert_eq!(value["last_stage"], "S1");
    assert_eq!(value["diagnostics"][0]["code"], "stage_limit_exceeded");
}

/// FR-010-AC-6 (TC-017): valid source at a non-UTF-8 Unix file path, read
/// through source intake, parses and carries the exact labels.
#[cfg(all(unix, not(target_os = "macos")))]
#[test]
#[trace("TC-017", "FR-010-AC-6")]
fn source_at_a_non_utf8_path_parses_with_the_exact_labels() {
    use std::ffi::OsString;
    use std::os::unix::ffi::OsStringExt;

    let temp = tempfile::tempdir().unwrap();
    let path = temp
        .path()
        .join(OsString::from_vec(b"source-\xff.native".to_vec()));
    std::fs::write(&path, FIXTURE).unwrap();
    let bytes = std::fs::read(&path).unwrap();
    let identity = SourceIdentity::new("agent-ix", "exact:é");
    let (result, document) = parse_with(
        &identity,
        &path.to_string_lossy(),
        &bytes,
        SyntaxLimits::default(),
    );
    assert_eq!(document.category().exit_code(), 0);
    let parsed = result.unwrap();
    let reference = parsed.value().source().reference();
    assert_eq!(reference.authority(), "agent-ix");
    assert_eq!(reference.identity(), "exact:é");
}

/// FR-010-AC-7 (TC-015, TC-017): a missing or unreadable source path refuses
/// at source intake, exit code 20, before any parse. Through `command`, a
/// request naming a missing file and one naming a directory each refuse with
/// exit 20 and no package bytes.
#[test]
#[trace("TC-015", "FR-010-AC-7")]
#[trace("TC-017", "FR-010-AC-7")]
fn a_missing_or_unreadable_source_path_refuses_at_intake_with_exit_20() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::create_dir(directory.path().join("a-directory.native")).unwrap();
    for file in ["missing.native", "a-directory.native"] {
        let request = json!({"format":"native-compile/2","accounting_policy":"filament.value.accounting/v2","request":{"models":[],"program":{
            "source":{"file":file,"authority":"agent-ix","identity":"test:intake",
            "document":"Intake","formal_revision":1}}}});
        std::fs::write(
            directory.path().join("compile.json"),
            serde_json::to_vec(&request).unwrap(),
        )
        .unwrap();
        let output = crate::command_harness::compile(directory.path());
        assert_eq!(output.status.code(), Some(20), "{file}");
        assert!(output.stdout.is_empty(), "{file}");
        assert!(!output.stderr.is_empty(), "{file}");
    }
}

/// FR-010-AC-11 (TC-425): `parse` called in process names its source by
/// authority and identity only; a blank label refuses at source intake as
/// `invalid_source_identity`, cause `blank-label`, naming `identity`, before
/// any file is involved; `format` takes the same two labels.
#[test]
#[trace("TC-425", "FR-010-AC-11")]
fn parse_and_format_take_the_two_source_labels() {
    let identity = SourceIdentity::new("agent-ix", "specs/a.quire");
    let (result, _) = parse_with(
        &identity,
        "tests/fixtures/spine-compile.native",
        FIXTURE,
        SyntaxLimits::default(),
    );
    assert_eq!(
        serde_json::to_value(result.unwrap().value().source().reference()).unwrap(),
        json!({"authority": "agent-ix", "identity": "specs/a.quire"})
    );

    // A refusal names the labels it was given, so a swap or a drop fails.
    let limits = SyntaxLimits {
        tokens: 0,
        ..SyntaxLimits::default()
    };
    let (_, limited) = parse_with(&identity, "unit.native", FIXTURE, limits);
    assert_eq!(limited.category().exit_code(), 22);
    assert_eq!(
        document_value(&limited)["diagnostics"][0]["locus"]["source"],
        json!({"authority": "agent-ix", "identity": "specs/a.quire"})
    );

    let blank = SourceIdentity::new("agent-ix", "");
    let refusal = Source::read_typed(blank, "missing.native", b"", usize::MAX)
        .expect_err("a blank label refuses");
    let fields = refusal.cause.identity_fields().expect("an identity cause");
    assert_eq!(fields.cause, "blank-label");
    assert_eq!(fields.label, Some("identity"));
    assert!(matches!(refusal.cause, SourceReadCause::BlankLabel { .. }));

    let value_format = std::fs::read_to_string("tests/fixtures/value-format.native").unwrap();
    let parsed = fsl_cst::parse(
        &fsl_cst::ParserContext::new(),
        identity,
        "tests/fixtures/value-format.native",
        value_format.as_bytes(),
        SyntaxLimits::default(),
    )
    .expect("the format fixture parses");
    let formatted = fsl_cst::format::format(&parsed).expect("admissible source formats");
    assert!(formatted.contains("// the larger coordinate"));
}

/// FR-256-AC-5 (TC-750): `parse` takes its S1 limits as given. The defaults
/// refuse a 100,000-deep source `stage_limit_exceeded` (exit 22); the limits
/// raised to fit parse it (exit 0). `s1.work_units` lowered below the
/// source's need refuses and raised admits it.
#[test]
#[trace("TC-750", "FR-256-AC-5")]
fn parse_takes_caller_limits_as_given() {
    let identity = SourceIdentity::new("test", "test:deep");
    let depth = 100_000;
    let text = format!(
        "{HEADER}function f using v(): Boolean pure {{ {}1{} }}\n",
        "(".repeat(depth),
        ")".repeat(depth)
    );
    let defaults = SpineLimits::default().source;
    let (_, refused) = parse_with(&identity, "deep.native", text.as_bytes(), defaults);
    assert_eq!(refused.category().exit_code(), 22);
    assert_eq!(
        document_value(&refused)["diagnostics"][0]["code"],
        "stage_limit_exceeded"
    );
    let raised = SyntaxLimits {
        source_bytes: 10_000_000,
        tokens: 1_000_000,
        nodes: 10_000_000,
        work_units: 256,
        ..defaults
    };
    let (_, parsed) = parse_with(&identity, "deep.native", text.as_bytes(), raised);
    assert_eq!(parsed.category().exit_code(), 0);
    assert_eq!(document_value(&parsed)["category"], "success");

    for (units, exit) in [(16, 22), (24, 0), (256, 0)] {
        let limits = SyntaxLimits {
            work_units: units,
            ..defaults
        };
        let (_, document) = parse_with(&identity, "unit.native", FIXTURE, limits);
        assert_eq!(document.category().exit_code(), exit, "{units}");
        if exit == 22 {
            let value = document_value(&document);
            assert_eq!(value["diagnostics"][0]["cause"], "work-budget-exceeded");
            assert!(value["diagnostics"][0]["message"]
                .as_str()
                .unwrap()
                .contains("S1 work limit"));
        }
    }
}

/// FR-762-AC-7 (TC-2154): the `parse` operation refuses a recovered unit with
/// two independent syntax errors at S1, exit 20, carrying both diagnostics.
#[test]
#[trace("TC-2154", "FR-762-AC-7")]
fn a_recovered_unit_refuses_at_s1_with_both_diagnostics() {
    let text = "language \"ix:native\" edition \"1-draft\";\n\
         record A { x: Integer y: Integer; }\n\
         record B { u: Integer; v: Integer; }\n\
         record C { z: ; }\n";
    let identity = SourceIdentity::new("agent-ix", "test:recovery");
    let (result, document) = parse_with(
        &identity,
        "recovery.native",
        text.as_bytes(),
        SyntaxLimits::default(),
    );
    assert!(result.is_err(), "a recovered unit is refused");
    assert_eq!(document.category().exit_code(), 20);
    let value = document_value(&document);
    assert_eq!(value["last_stage"], "S1");
    assert_eq!(value["diagnostics"].as_array().map(Vec::len), Some(2));
}

/// FR-663-AC-7 (QSL-4594): the `s1.work_units` usage row a successful `parse`
/// reports is the parser steps taken against the step budgets applied, summed
/// over the engine runs, and never shows more used than the bound.
///
/// A clean parse makes two engine runs (selection prelude, main parse), each held
/// to (significant tokens + 1) * 288 steps at the default limit, so the bound is
/// 2 * (tokens + 1) * 288 (43200 for this fixture's 74 tokens). The steps are not read from the report's
/// own ledger: the parse's total charges (`work().s1`, counted by the
/// cancellation handle) are the lexer's one charge per CST leaf plus the
/// parser steps, so steps = charges - leaves.
#[test]
#[trace("FR-663-AC-7")]
fn parse_work_units_never_exceed_reported_bound() {
    let identity = SourceIdentity::new("agent-ix", "test:work-bound");
    let (result, document) = parse_with(
        &identity,
        "tests/fixtures/spine-compile.native",
        FIXTURE,
        SyntaxLimits::default(),
    );
    let parsed = result.as_ref().expect("the fixture parses");
    let value = document_value(&document);
    let row = value["result"]["usage"]
        .as_array()
        .expect("usage rows")
        .iter()
        .find(|row| row["setting"] == "s1.work_units")
        .expect("the work row");
    let number = |field: &str| -> u128 { row[field].as_str().unwrap().parse().unwrap() };
    let (bound, used) = (number("bound"), number("used"));
    let cst = parsed.value().syntax().cst();
    let significant = cst
        .tokens()
        .iter()
        .filter(|token| token.class() == TokenClass::Token)
        .count() as u128;
    assert_eq!(bound, 2 * (significant + 1) * 288, "two engine runs");
    let leaves = cst.tokens().len() as u128;
    assert_eq!(used, u128::from(parsed.work().s1) - leaves);
    assert!(used < bound, "used {used} against a bound of {bound}");
}
