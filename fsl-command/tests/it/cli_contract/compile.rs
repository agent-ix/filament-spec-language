// SPDX-License-Identifier: AGPL-3.0-or-later
//! QSL-2470: `fsl compile <request>` at the command surface the driver calls
//! (`command::compile` with overrides, and with byte ceilings
//! for `--limit`): success, every refusal class, the `--output`, `--clocks`
//! and `--limit` overrides, and odd request and source input.

use fsl_command::command::{RequestOverrides, RunLimits};
use ix_trace_rs::trace;
use serde_json::value::RawValue;
use serde_json::{json, Value};

use super::{compile, Case, Outcome, INVALID_UTF8};

const SOURCE: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    record Parcel { pieces: Int[0, 31]; }\n\
    function Total using v(pieces: Integer): Integer pure { pieces + 2 }\n";

const CLOCKED: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile e = \"filament.temporal.event-position.false-extension/v1\";\n\
    record Reading { level: Int[0, 9]; }\n\
    temporal E using e over (r: Reading) clock \"events\" on origin { eventually[0,2] holds(r.level = 2) }\n";

fn request(file: &str) -> Value {
    json!({"format": "native-compile/1", "request": {"models": [], "program": {"source": {
        "file": file, "authority": "compile-contracts", "identity": "parcel",
        "document": "ParcelCompile", "formal_revision": 1}}}})
}

/// A case holding `source` as `parcel.fsl` and its compile request.
fn parcel(source: &[u8]) -> (Case, std::path::PathBuf) {
    let case = Case::new();
    case.write("parcel.fsl", source);
    let path = case.json("compile.json", &request("parcel.fsl"));
    (case, path)
}

fn plain(path: &std::path::Path) -> Outcome {
    compile(path, None, &RequestOverrides::default())
}

fn clocks() -> Value {
    json!({"events": {"kind": "event_position", "sequence_authority": "events"}})
}

/// FR-286: a compile writes one `package` outcome at S4, success,
/// exit 0, with the checked package handed back beside it.
#[test]
#[trace("FR-286-AC-25", "FR-285-AC-1")]
fn compile_succeeds_with_one_package_outcome_and_a_checked_package() {
    let (_case, path) = parcel(SOURCE.as_bytes());
    let outcome = plain(&path);
    let document = outcome.expect("package", "success", 0);
    assert_eq!(document["last_stage"], "S4", "{document}");
    assert_eq!(document["diagnostics"], json!([]), "{document}");
    let package: Value =
        serde_json::from_slice(outcome.package.as_ref().expect("package bytes")).unwrap();
    assert_eq!(package["contract_version"], "filament.checked-package/v2");
}

/// FR-027-AC-7 (TC-435): a language the command does not admit carries
/// FR-272's typed unsupported-selection cause in both command projections.
#[test]
#[trace("FR-027-AC-7", "TC-435")]
fn an_unadmitted_language_has_a_typed_selection_cause() {
    let source = SOURCE.replace("ix:native", "ix:another-language");
    let (_case, path) = parcel(source.as_bytes());
    let error = match fsl_command::command::compile(&fsl_command::command::CompileRequest {
        overrides: RequestOverrides::default(),
        ..fsl_command::command::CompileRequest::new(&path)
    }) {
        Ok(_) => panic!("the command refuses an unadmitted language"),
        Err(error) => error,
    };

    let value = error.value().expect("the command error serializes");
    assert_eq!(value["code"], "unknown_language", "{value}");
    assert_eq!(value["cause"], "unsupported-selection", "{value}");

    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("the outcome serializes"),
    )
    .expect("the outcome is JSON");
    assert_eq!(
        document["diagnostics"][0]["code"], "unknown_language",
        "{document}"
    );
    assert_eq!(
        document["diagnostics"][0]["cause"], "unsupported-selection",
        "{document}"
    );
}

/// FR-110-AC-2 (TC-490): an unknown header profile retains its typed
/// unsupported-selection cause at both command boundaries.
#[test]
#[trace("FR-110-AC-2", "TC-490")]
fn an_unknown_profile_has_a_typed_selection_cause() {
    let source = SOURCE.replace("filament.value.complete/v1", "test:unknown-profile");
    let (_case, path) = parcel(source.as_bytes());
    let error = match fsl_command::command::compile(&fsl_command::command::CompileRequest {
        overrides: RequestOverrides::default(),
        ..fsl_command::command::CompileRequest::new(&path)
    }) {
        Ok(_) => panic!("the command refuses an unknown profile"),
        Err(error) => error,
    };

    let value = error.value().expect("the command error serializes");
    assert_eq!(value["code"], "unknown_profile", "{value}");
    assert_eq!(value["cause"], "unsupported-selection", "{value}");

    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
            .expect("the outcome serializes"),
    )
    .expect("the outcome is JSON");
    assert_eq!(
        document["diagnostics"][0]["code"], "unknown_profile",
        "{document}"
    );
    assert_eq!(
        document["diagnostics"][0]["cause"], "unsupported-selection",
        "{document}"
    );
}

/// FR-810-AC-3 (`--output`): the override writes the package byte-equal to
/// the returned package; FR-810-AC-2: a second run over the now-existing
/// path refuses `invalid-request`, exit 20, and leaves its bytes unchanged.
#[test]
#[trace("FR-810-AC-2", "FR-810-AC-3")]
fn output_override_writes_the_package_and_never_overwrites() {
    let (case, path) = parcel(SOURCE.as_bytes());
    let target = case.path("parcel.package.json");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let written = compile(&path, None, &overrides);
    written.expect("package", "success", 0);
    let bytes = std::fs::read(&target).expect("the package file");
    assert_eq!(Some(&bytes), written.package.as_ref());

    let again = compile(&path, None, &overrides);
    let diagnostic = again.refused("package", 20, "invalid-request");
    assert!(
        diagnostic.to_string().contains("parcel.package.json"),
        "{diagnostic}"
    );
    assert_eq!(std::fs::read(&target).unwrap(), bytes);
}

/// `--output` beside a request that carries `output` refuses
/// `invalid-request`, exit 20, and writes neither path.
#[test]
fn output_override_beside_an_output_member_refuses() {
    let case = Case::new();
    case.write("parcel.fsl", SOURCE.as_bytes());
    let mut both = request("parcel.fsl");
    both["request"]["output"] = json!({"package": "member.json"});
    let path = case.json("compile.json", &both);
    let target = case.path("flag.json");
    let overrides = RequestOverrides {
        output: Some(&target),
        ..RequestOverrides::default()
    };
    let outcome = compile(&path, None, &overrides);
    outcome.refused("package", 20, "invalid-request");
    assert!(!target.exists());
    assert!(!case.path("member.json").exists());
}

/// FR-640-AC-13 (`--clocks`): the override compiles the package the member
/// compiles; FR-640-AC-14: both refuse `invalid-request` at stage `request`.
#[test]
#[trace("FR-640-AC-13", "FR-640-AC-14")]
fn clocks_override_equals_the_member_and_both_refuse() {
    let case = Case::new();
    case.write("parcel.fsl", CLOCKED.as_bytes());
    let mut member = request("parcel.fsl");
    member["request"]["clocks"] = clocks();
    let member = case.json("member.json", &member);
    let bare = case.json("bare.json", &request("parcel.fsl"));
    let supplied = RawValue::from_string(clocks().to_string()).unwrap();
    let overrides = RequestOverrides {
        clocks: Some(&supplied),
        ..RequestOverrides::default()
    };

    let expected = plain(&member);
    expected.expect("package", "success", 0);
    let flagged = compile(&bare, None, &overrides);
    flagged.expect("package", "success", 0);
    assert_eq!(flagged.package, expected.package);
    assert_eq!(flagged.bytes, expected.bytes);

    let missing = plain(&bare);
    assert_eq!(missing.exit, 20, "{}", missing.document);
    missing.expect("package", "refusal", 20);

    let twice = compile(&member, None, &overrides);
    twice.refused("package", 20, "invalid-request");
    assert!(twice.document["last_stage"].is_null(), "{}", twice.document);
}

/// FR-869-AC-1 (`--limit` request bytes): one byte over the request ceiling
/// stops at intake with exit 22 naming `request_bytes`; the raised ceiling
/// compiles.
#[test]
#[trace("FR-869-AC-1")]
fn request_byte_ceiling_is_reached_and_raised() {
    let (_case, path) = parcel(SOURCE.as_bytes());
    let ceiling = RunLimits::default().request_bytes;
    let mut bytes = std::fs::read(&path).unwrap();
    bytes.resize(ceiling + 1, b' ');
    std::fs::write(&path, &bytes).unwrap();
    let over = compile(&path, Some(RunLimits::default()), &RequestOverrides::default());
    over.expect("package", "incomplete", 22);
    assert!(
        over.document.to_string().contains("request_bytes"),
        "{}",
        over.document
    );
    let fits = compile(
        &path,
        Some(RunLimits {
            request_bytes: bytes.len(),
            ..RunLimits::default()
        }),
        &RequestOverrides::default(),
    );
    fits.expect("package", "success", 0);
}

/// FR-001-AC-4 (`--limit s1.input_bytes=N`): a source over the S1 byte
/// ceiling refuses `stage_limit_exceeded` naming the setting, exit 22; the
/// ceiling at the source's size compiles.
#[test]
#[trace("FR-001-AC-4", "FR-869-AC-2")]
fn source_byte_stage_limit_is_reached_and_raised() {
    let (_case, path) = parcel(SOURCE.as_bytes());
    let mut limits = std::collections::BTreeMap::from([(
        fsl_foundation::Setting::S1InputBytes,
        SOURCE.len() as u64 - 1,
    )]);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    let over = compile(&path, Some(RunLimits::default()), &overrides);
    let diagnostic = over.refused("package", 22, "stage_limit_exceeded");
    assert!(
        diagnostic.to_string().contains("s1.input_bytes"),
        "{diagnostic}"
    );

    limits.insert(fsl_foundation::Setting::S1InputBytes, SOURCE.len() as u64);
    let overrides = RequestOverrides {
        limits: Some(&limits),
        ..RequestOverrides::default()
    };
    compile(&path, Some(RunLimits::default()), &overrides).expect("package", "success", 0);
}

/// FR-001-AC-3, AC-8: invalid UTF-8 and a NUL byte in the source refuse with
/// a source diagnostic, exit 20, and no package.
#[test]
#[trace("FR-001-AC-3", "FR-001-AC-8")]
fn invalid_utf8_and_nul_sources_refuse() {
    let mut nul = SOURCE.as_bytes().to_vec();
    nul.extend_from_slice(b"\0\n");
    for source in [INVALID_UTF8.to_vec(), nul] {
        let (_case, path) = parcel(&source);
        let outcome = plain(&path);
        outcome.expect("package", "refusal", 20);
        assert!(outcome.package.is_none());
        let diagnostics = outcome.document["diagnostics"].as_array().unwrap();
        assert!(!diagnostics.is_empty(), "{}", outcome.document);
    }
}

/// FR-286-AC-19: an ill-typed unit refuses `ill_typed` at S3, exit 20.
#[test]
#[trace("FR-286-AC-19", "FR-285-AC-3")]
fn ill_typed_source_refuses_at_s3() {
    let source = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function bad using v(): Int[0, 9] pure { true }\n";
    let (_case, path) = parcel(source.as_bytes());
    let outcome = plain(&path);
    outcome.refused("package", 20, "ill_typed");
    assert_eq!(outcome.document["last_stage"], "S3", "{}", outcome.document);
}

/// file errors: a missing, a directory and an empty request operand,
/// and a missing source file, each refuse with exit 20 and one diagnostic.
#[test]
#[trace("FR-285-AC-1")]
fn missing_empty_and_directory_operands_refuse() {
    let case = Case::new();
    std::fs::create_dir_all(case.path("folder")).unwrap();
    let empty = case.write("empty.json", b"");
    let missing_source = case.json("compile.json", &request("absent.fsl"));
    for path in [
        case.path("absent.json"),
        case.path("folder"),
        empty,
        missing_source,
    ] {
        let outcome = plain(&path);
        outcome.expect("package", "refusal", 20);
        assert_eq!(
            outcome.document["diagnostics"].as_array().map(Vec::len),
            Some(1),
            "{}: {}",
            path.display(),
            outcome.document
        );
    }
}

/// FR-286: a malformed request, an unknown format and an unknown request
/// member each refuse `invalid-request`, exit 20, before any stage.
#[test]
#[trace("FR-286")]
fn malformed_requests_refuse_invalid_request() {
    let case = Case::new();
    case.write("parcel.fsl", SOURCE.as_bytes());
    let mut unknown_member = request("parcel.fsl");
    unknown_member["request"]["extra"] = json!(true);
    let mut wrong_format = request("parcel.fsl");
    wrong_format["format"] = json!("native-compile/9");
    let malformed = case.write("malformed.json", b"{\"format\": ");
    for (path, code) in [
        (malformed, "invalid-request"),
        (case.json("member.json", &unknown_member), "invalid-request"),
        // FR-1047: a format the entry does not read is `invalid-request`.
        (case.json("format.json", &wrong_format), "invalid-request"),
    ] {
        let outcome = plain(&path);
        outcome.refused("package", 20, code);
        assert!(
            outcome.document["last_stage"].is_null(),
            "{}",
            outcome.document
        );
    }
}

/// The text `fsl compile` writes for the compile of `path`: FR-865's renderer over the
/// document alone, with the sources the compile admitted.
fn text_of(path: &std::path::Path, overrides: &RequestOverrides<'_>) -> String {
    let outcome = fsl_command::command::compile(&fsl_command::command::CompileRequest {
        overrides: *overrides,
        ..fsl_command::command::CompileRequest::new(path)
    })
    .expect("the compile succeeds");
    let sources = crate::render_sources(outcome.sources());
    let render_context = fsl_replay::test_support::FixtureContext::new();
    fsl_inspect::render_outcome(
        outcome.document(),
        fsl_inspect::RenderForm::Text,
        &sources,
        fsl_replay::RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("the document renders")
    .value()
    .as_str()
    .to_owned()
}

/// FR-286-AC-39, FR-810-AC-6: the compile document names the package's length
/// and the path of each file written, joined to the request file's directory.
#[test]
#[trace("TC-3203", "FR-286-AC-39", "FR-810-AC-6")]
fn compile_document_names_the_package_and_where_it_was_written() {
    let case = Case::new();
    case.write("reqs/parcel.fsl", SOURCE.as_bytes());
    let mut member = request("parcel.fsl");
    member["request"]["output"] = json!({"package": "spine.package.json"});
    let with_output = case.json("reqs/with-output.json", &member);
    let written = plain(&with_output);
    let document = written.expect("package", "success", 0);
    let bytes = written.package.as_ref().expect("package bytes");
    let output = case.path("reqs/spine.package.json");
    assert_eq!(
        document["result"],
        json!({"kind": "packaged", "package": {
            "bytes": bytes.len(), "output": output.to_string_lossy(), "handoff": null}}),
        "{document}"
    );
    assert_eq!(document["artifacts"], json!([]), "{document}");
    assert_eq!(
        &std::fs::read(&output).expect("the file at the named path"),
        bytes
    );

    let bare = case.json("reqs/bare.json", &request("parcel.fsl"));
    let unwritten = plain(&bare);
    assert_eq!(
        unwritten.expect("package", "success", 0)["result"],
        json!({"kind": "packaged", "package": {
            "bytes": bytes.len(), "output": null, "handoff": null}})
    );

    let cli = case.path("cli.package.json");
    let overrides = RequestOverrides {
        output: Some(&cli),
        ..RequestOverrides::default()
    };
    let given = compile(&bare, None, &overrides);
    assert_eq!(
        given.expect("package", "success", 0)["result"]["package"]["output"],
        json!(cli.to_string_lossy())
    );
    assert!(cli.exists());

    let mut with_handoff = request("parcel.fsl");
    with_handoff["request"]["handoff"] = json!({"directory": "handoff", "package_name": "parcel",
        "native_join": {"storage": 1_u64 << 24}});
    let handed = plain(&case.json("reqs/handoff.json", &with_handoff));
    let handoff = case.path("reqs/handoff");
    assert_eq!(
        handed.expect("package", "success", 0)["result"],
        json!({"kind": "packaged", "package": {
            "bytes": bytes.len(), "output": null, "handoff": handoff.to_string_lossy()}})
    );
    assert!(handoff.is_dir());
}

/// FR-286-AC-39: a compile refusal and a `check` outcome have `result` `null`.
#[test]
#[trace("TC-3203", "FR-286-AC-39")]
fn compile_refusal_and_check_have_a_null_result() {
    let (_case, path) = parcel(b"\xff");
    let refused = plain(&path);
    assert_eq!(
        refused.document["result"],
        Value::Null,
        "{}",
        refused.document
    );
    let checked = fsl_command::command::check_outcome(
        &_case.write("check.fsl", SOURCE.as_bytes()),
        &fsl_command::command::CheckInputs::default(),
    );
    let document: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(checked.document()).unwrap(),
    )
    .unwrap();
    assert_eq!(document["result"], Value::Null, "{document}");
}

/// FR-865-AC-12 to AC-15: the text of each compile document, rendered from the
/// document alone.
#[test]
#[trace(
    "TC-3198",
    "FR-865-AC-12",
    "FR-865-AC-13",
    "FR-865-AC-14",
    "FR-865-AC-15"
)]
fn compile_text_says_what_was_produced_and_where() {
    let case = Case::new();
    case.write("reqs/parcel.fsl", SOURCE.as_bytes());
    let mut member = request("parcel.fsl");
    member["request"]["output"] = json!({"package": "spine.package.json"});
    let with_output = case.json("reqs/with-output.json", &member);
    let bytes = plain(&case.json("reqs/bare.json", &request("parcel.fsl")))
        .package
        .expect("package bytes")
        .len();
    let header = "package: success (exit 0) at stage packaging\n";
    let produced = format!("produced: checked package ({bytes} bytes)\n");

    let output = case.path("reqs/spine.package.json");
    assert_eq!(
        text_of(&with_output, &RequestOverrides::default()),
        format!(
            "{header}{produced}written to: {}\n",
            output.to_string_lossy()
        )
    );
    assert_eq!(
        text_of(&case.path("reqs/bare.json"), &RequestOverrides::default()),
        format!(
            "{header}{produced}nothing written: no --output option, output member or handoff member was given\n"
        )
    );
    let mut with_handoff = request("parcel.fsl");
    with_handoff["request"]["handoff"] = json!({"directory": "handoff", "package_name": "parcel",
        "native_join": {"storage": 1_u64 << 24}});
    let handoff = case.path("reqs/handoff");
    assert_eq!(
        text_of(
            &case.json("reqs/handoff.json", &with_handoff),
            &RequestOverrides::default()
        ),
        format!(
            "{header}{produced}handoff written to: {}\n",
            handoff.to_string_lossy()
        )
    );
}

/// FR-865-AC-17: the compile request with `models` `[]` over a unit selecting
/// a model refuses `missing_import`/`missing-selection` with `selection`
/// `model`, that row's hint, and the hint line in its text.
#[test]
#[trace("TC-3199", "FR-865-AC-17", "FR-865-AC-24", "FR-286-AC-40")]
fn compile_without_the_selected_model_carries_the_model_selection() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.model.complete/v1\";\n\
        model Config = \"example/config-version\";\n\
        invariant NoCycle using v on Config::ConfigVersion at current { not reaches(self, self, parent) }\n";
    let (case, path) = parcel(unit.as_bytes());
    let outcome = plain(&path);
    let diagnostic = outcome.refused("package", 20, "missing_import");
    let hint = "Supply the model in the request's models member, or with --model <identity>=<file> on fsl check.";
    assert_eq!(diagnostic["cause"], "missing-selection", "{diagnostic}");
    assert_eq!(diagnostic["selection"], "model", "{diagnostic}");
    assert_eq!(diagnostic["hint"], hint, "{diagnostic}");
    let Err(error) = fsl_command::command::compile(&fsl_command::command::CompileRequest {
        overrides: RequestOverrides::default(),
        ..fsl_command::command::CompileRequest::new(&path)
    }) else {
        panic!("the compile is refused");
    };
    let document = error.outcome_document();
    let render_context = fsl_replay::test_support::FixtureContext::new();
    let text = fsl_inspect::render_outcome(
        &document,
        fsl_inspect::RenderForm::Text,
        &crate::render_sources(&error.sources),
        fsl_replay::RenderLimits::default(),
        render_context.bounds(),
        render_context.storage(),
    )
    .expect("the document renders")
    .value()
    .as_str()
    .to_owned();
    assert!(
        text.lines().any(|line| line == format!("  hint: {hint}")),
        "{text}"
    );
    drop(case);
}

const LIBRARY_HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n";
const BIG: &str = "function big using v(x: Int[0, 9]): Boolean pure { x > 5 }\n";
const SMALL: &str = "function small using v(x: Int[0, 9]): Boolean pure { x < 2 }\n";
const PICK: &str = "record R { a: Boolean; }\nfunction pick using v(r: R): Boolean pure { true }\n";
pub(crate) const UNIT_OF_UNITS: &str = "import \"test/units\" as u;\n\
    function q using v(x: Int[0, 9]): Boolean pure { u::big(x) }\n";
const UNIT_OF_WRAP: &str = "import \"test/wrap\" as w;\n\
    function q using v(): Boolean pure { w::t() }\n";
const WRAP: &str = "import \"test/units\" as u;\n\
    function t using v(): Boolean pure { u::big(7) }\n";
const OTHER: &str = "function o using v(): Boolean pure { true }\n";

const HINT_UNIMPORTED: &str =
    "Call a function of a library that the unit imports directly, or add the import.";

fn file_source(file: &str) -> Value {
    json!({"file": file, "authority": "compile-contracts", "identity": file.trim_end_matches(".fsl"),
        "document": "Doc", "formal_revision": 1})
}

/// FR-121-AC-32's unit over `libraries` (identity, body), with the request
/// members `extra` merged in and `call_site` as the member when `Some`.
pub(crate) fn call_site_request(
    case: &Case,
    unit: &str,
    libraries: &[(&str, &str)],
    call_site: Option<Value>,
    extra: Value,
) -> std::path::PathBuf {
    case.write("parcel.fsl", format!("{LIBRARY_HEADER}{unit}").as_bytes());
    let supplied: Vec<Value> = libraries
        .iter()
        .map(|(identity, body)| {
            let file = format!("{}.fsl", identity.replace('/', "-"));
            case.write(&file, format!("{LIBRARY_HEADER}{body}").as_bytes());
            json!({"identity": identity, "source": file_source(&file)})
        })
        .collect();
    let mut body = request("parcel.fsl");
    body["request"]["libraries"] = Value::Array(supplied);
    if let Some(call_site) = call_site {
        body["request"]["call_site"] = call_site;
    }
    for (member, value) in extra.as_object().expect("members") {
        body["request"][member] = value.clone();
    }
    case.json("call-site.json", &body)
}

pub(crate) fn imported(library: &str, function: &str) -> Value {
    json!({"kind": "imported-function", "library": library, "function": function})
}

/// The `output` and `handoff` members of a request that writes both.
pub(crate) fn writes_both() -> Value {
    json!({"output": {"package": "out.json"},
        "handoff": {"directory": "handoff", "package_name": "parcel",
            "native_join": {"storage": 1_u64 << 24}}})
}

pub(crate) fn libraries_of_ac_15() -> [(&'static str, String); 2] {
    [
        ("test/units", format!("{BIG}{SMALL}")),
        ("test/other", OTHER.to_owned()),
    ]
}

fn refused_call_site(libraries: &[(&str, &str)], unit: &str, call_site: Value) -> Outcome {
    let case = Case::new();
    let path = call_site_request(&case, unit, libraries, Some(call_site), json!({}));
    let outcome = plain(&path);
    drop(case);
    outcome
}

fn unimported_diagnostic(library: &str) -> Value {
    json!({
        "cause": "missing-selection",
        "code": "missing_import",
        "details": null,
        "hint": HINT_UNIMPORTED,
        "locus": null,
        "message": format!(
            "missing_import/missing-selection: package parcel imports no library {library}"
        ),
        "selection": "unimported-library",
    })
}

/// FR-027-AC-15: a selection of a library the unit does not import refuses
/// with the one diagnostic, byte for byte, before anything is written.
#[test]
#[trace("TC-3210", "FR-027-AC-15")]
fn a_call_site_in_an_unimported_library_refuses_with_its_diagnostic_and_writes_nothing() {
    let case = Case::new();
    let owned = libraries_of_ac_15();
    let libraries: Vec<(&str, &str)> = owned.iter().map(|(a, b)| (*a, b.as_str())).collect();
    let path = call_site_request(
        &case,
        UNIT_OF_UNITS,
        &libraries,
        Some(imported("test/other", "big")),
        writes_both(),
    );
    let outcome = plain(&path);
    outcome.refused("package", 20, "missing_import");
    assert_eq!(outcome.document["last_stage"], "I1", "{}", outcome.document);
    assert_eq!(
        outcome.document["diagnostics"],
        json!([unimported_diagnostic("test/other")]),
        "{}",
        outcome.document
    );
    assert!(outcome.package.is_none());
    assert!(!case.path("out.json").exists());
    assert!(!case.path("handoff").exists());
}

/// FR-027-AC-16: that refusal is category `refusal`, exit 20, stage `I1`.
#[test]
#[trace("TC-3210", "FR-027-AC-16")]
fn the_call_site_refusal_is_a_refusal_at_stage_i1_with_exit_20() {
    let owned = libraries_of_ac_15();
    let libraries: Vec<(&str, &str)> = owned.iter().map(|(a, b)| (*a, b.as_str())).collect();
    let outcome = refused_call_site(&libraries, UNIT_OF_UNITS, imported("test/other", "big"));
    assert_eq!(outcome.exit, 20, "{}", outcome.document);
    outcome.expect("package", "refusal", 20);
    assert_eq!(outcome.document["category"], "refusal");
    assert_eq!(outcome.document["last_stage"], "I1", "{}", outcome.document);
}

/// FR-027-AC-17: a library no one supplied, and a library only a dependency
/// imports, each refuse as AC-15 does, naming that library.
#[test]
#[trace("TC-3210", "FR-027-AC-17")]
fn an_absent_and_a_transitive_only_library_refuse_naming_the_library() {
    let absent = refused_call_site(
        &[("test/units", BIG)],
        UNIT_OF_UNITS,
        imported("test/absent", "big"),
    );
    absent.expect("package", "refusal", 20);
    assert_eq!(
        absent.document["diagnostics"],
        json!([unimported_diagnostic("test/absent")]),
        "{}",
        absent.document
    );
    let transitive = refused_call_site(
        &[("test/units", BIG), ("test/wrap", WRAP)],
        UNIT_OF_WRAP,
        imported("test/units", "big"),
    );
    transitive.expect("package", "refusal", 20);
    assert_eq!(
        transitive.document["diagnostics"],
        json!([unimported_diagnostic("test/units")]),
        "{}",
        transitive.document
    );
}

/// FR-027-AC-18: a function the imported library does not declare refuses
/// `missing_declaration`/`missing-name`, with no `selection` member.
#[test]
#[trace("TC-3210", "FR-027-AC-18")]
fn an_undeclared_imported_function_refuses_missing_declaration() {
    let outcome = refused_call_site(
        &[("test/units", &format!("{BIG}{SMALL}"))],
        UNIT_OF_UNITS,
        imported("test/units", "nope"),
    );
    outcome.expect("package", "refusal", 20);
    assert_eq!(outcome.document["last_stage"], "I1", "{}", outcome.document);
    assert_eq!(
        outcome.document["diagnostics"],
        json!([{
            "cause": "missing-name",
            "code": "missing_declaration",
            "details": null,
            "hint": "Declare the name or import the package that declares it.",
            "locus": null,
            "message": "missing_declaration/missing-name: package test/units declares no function test/units::nope",
        }]),
        "{}",
        outcome.document
    );
}

/// FR-027-AC-19: a function whose signature is package-dependent refuses
/// `ill_typed`/`operator-ineligible`, with no `selection` member.
#[test]
#[trace("TC-3210", "FR-027-AC-19")]
fn a_package_dependent_imported_function_refuses_ill_typed() {
    let outcome = refused_call_site(
        &[("test/units", &format!("{BIG}{PICK}"))],
        UNIT_OF_UNITS,
        imported("test/units", "pick"),
    );
    outcome.expect("package", "refusal", 20);
    assert_eq!(outcome.document["last_stage"], "I1", "{}", outcome.document);
    assert_eq!(
        outcome.document["diagnostics"],
        json!([{
            "cause": "operator-ineligible",
            "code": "ill_typed",
            "details": null,
            "hint": "Use an operator that accepts this type.",
            "locus": null,
            "message": "ill_typed/operator-ineligible: package test/units function test/units::pick has a package-dependent signature",
        }]),
        "{}",
        outcome.document
    );
}

/// FR-027-AC-20: a located site changes nothing: the package bytes, the
/// written file and the handoff equal those of the request without
/// `call_site`.
#[test]
#[trace("TC-3210", "FR-027-AC-20")]
fn a_located_call_site_changes_nothing_in_the_outcome() {
    let libraries = [("test/units", BIG), ("test/other", OTHER)];
    let plain_case = Case::new();
    let without = plain(&call_site_request(
        &plain_case,
        UNIT_OF_UNITS,
        &libraries,
        None,
        writes_both(),
    ));
    let without_document = without.expect("package", "success", 0).clone();

    let case = Case::new();
    let path = call_site_request(
        &case,
        UNIT_OF_UNITS,
        &libraries,
        Some(imported("test/units", "big")),
        writes_both(),
    );
    let with = plain(&path);
    let with_document = with.expect("package", "success", 0).clone();
    assert_eq!(with.package, without.package);
    assert_eq!(
        std::fs::read(case.path("out.json")).unwrap(),
        without.package.clone().unwrap()
    );
    assert_eq!(with_document["last_stage"], without_document["last_stage"]);
    assert_eq!(with_document["diagnostics"], json!([]));
    assert_eq!(
        directory_files(&case.path("handoff")),
        directory_files(&plain_case.path("handoff"))
    );
}

fn directory_files(directory: &std::path::Path) -> std::collections::BTreeMap<String, Vec<u8>> {
    fn collect(
        root: &std::path::Path,
        directory: &std::path::Path,
        files: &mut std::collections::BTreeMap<String, Vec<u8>>,
    ) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                collect(root, &path, files);
            } else {
                let relative = path
                    .strip_prefix(root)
                    .unwrap()
                    .to_string_lossy()
                    .into_owned();
                files.insert(relative, std::fs::read(path).unwrap());
            }
        }
    }

    let mut files = std::collections::BTreeMap::new();
    collect(directory, directory, &mut files);
    files
}

/// FR-027-AC-22: a call_site request with a non-library program identity is
/// refused as invalid request naming call_site.
#[test]
#[trace("TC-3210", "FR-027-AC-22")]
fn a_call_site_with_a_non_library_program_identity_refuses_invalid_request() {
    let case = Case::new();
    let path = call_site_request(
        &case,
        UNIT_OF_UNITS,
        &[("test/units", BIG)],
        Some(imported("test/units", "big")),
        writes_both(),
    );
    let mut request: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
    request["request"]["program"]["source"]["identity"] = json!("");
    let path = case.json("invalid-program-identity.json", &request);

    let outcome = plain(&path);
    let diagnostic = outcome.refused("package", 20, "invalid-request");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("call_site"),
        "{diagnostic}"
    );
    assert!(!case.path("out.json").exists());
    assert!(!case.path("handoff").exists());
}

/// FR-027-AC-21: a malformed `call_site`, and one over a model unit or an
/// array of units, refuses `invalid-request` naming `call_site`.
#[test]
#[trace("TC-3210", "FR-027-AC-21")]
fn a_malformed_call_site_refuses_invalid_request_naming_it() {
    let valid = imported("test/units", "big");
    let without = |member: &str| {
        let mut value = valid.clone();
        value.as_object_mut().unwrap().remove(member);
        value
    };
    let with = |member: &str, replacement: Value| {
        let mut value = valid.clone();
        value[member] = replacement;
        value
    };
    let mut extra = valid.clone();
    extra["extra"] = json!(true);
    let cases = [
        Value::Null,
        json!("imported-function"),
        json!([]),
        without("kind"),
        without("library"),
        without("function"),
        with("library", json!("")),
        with("library", json!(7)),
        with("function", json!(7)),
        with("function", json!("not an identifier")),
        with("function", json!("")),
        extra,
        with("kind", json!("function")),
        with("kind", json!(7)),
    ];
    for call_site in cases {
        let case = Case::new();
        let path = call_site_request(
            &case,
            UNIT_OF_UNITS,
            &[("test/units", BIG)],
            Some(call_site.clone()),
            writes_both(),
        );
        let outcome = plain(&path);
        let diagnostic = outcome.refused("package", 20, "invalid-request");
        assert!(
            diagnostic["message"]
                .as_str()
                .unwrap()
                .contains("call_site"),
            "{call_site}: {diagnostic}"
        );
        assert!(!case.path("out.json").exists(), "{call_site}");
        assert!(!case.path("handoff").exists(), "{call_site}");
    }

    let model_unit = "language \"ix:native\" edition \"1-draft\";\n\
        domain \"example/shop\";\n\
        object Order identity (id) { id: Int[0, 999]; }\n\
        population orders: Order;\n";
    let case = Case::new();
    case.write("parcel.fsl", model_unit.as_bytes());
    let mut model = request("parcel.fsl");
    model["request"].as_object_mut().unwrap().remove("models");
    model["request"]["call_site"] = valid.clone();
    let outcome = plain(&case.json("model.json", &model));
    let diagnostic = outcome.refused("package", 20, "invalid-request");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("call_site"),
        "{diagnostic}"
    );

    let case = Case::new();
    case.write("a.fsl", SOURCE.as_bytes());
    case.write("b.fsl", SOURCE.as_bytes());
    let mut array = request("a.fsl");
    array["request"]["program"] = json!([file_source("a.fsl"), file_source("b.fsl")]);
    array["request"]["call_site"] = valid;
    let outcome = plain(&case.json("array.json", &array));
    let diagnostic = outcome.refused("package", 20, "invalid-request");
    assert!(
        diagnostic["message"]
            .as_str()
            .unwrap()
            .contains("call_site"),
        "{diagnostic}"
    );
}

/// FR-027: an array of one unit is the single-object program, so a valid
/// `call_site` over it is located and changes nothing.
#[test]
#[trace("TC-3210", "FR-027-AC-21")]
fn a_one_unit_array_takes_a_call_site_like_the_single_program() {
    let libraries = [("test/units", BIG)];
    let single_case = Case::new();
    let single = plain(&call_site_request(
        &single_case,
        UNIT_OF_UNITS,
        &libraries,
        Some(imported("test/units", "big")),
        json!({}),
    ));
    single.expect("package", "success", 0);

    let case = Case::new();
    let path = call_site_request(
        &case,
        UNIT_OF_UNITS,
        &libraries,
        Some(imported("test/units", "big")),
        json!({"program": [file_source("parcel.fsl")]}),
    );
    let array = plain(&path);
    array.expect("package", "success", 0);
    assert_eq!(array.package, single.package);

    let case = Case::new();
    let path = call_site_request(
        &case,
        UNIT_OF_UNITS,
        &libraries,
        Some(imported("test/absent", "big")),
        json!({"program": [file_source("parcel.fsl")]}),
    );
    plain(&path).refused("package", 20, "missing_import");
}
