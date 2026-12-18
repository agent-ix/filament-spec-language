// SPDX-License-Identifier: AGPL-3.0-or-later
//! Drive checked-in source programs through the public command entry points.

use filament_exact::Cancel;
use fsl_replay::OutcomeDocument;
use ix_trace_rs::trace;
use serde::Deserialize;
use serde_json::{json, Value};
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Path, PathBuf};

const AREA_CATALOG: &str = include_str!("../corpus/areas.txt");

fn corpus_areas() -> impl Iterator<Item = &'static str> {
    AREA_CATALOG
        .lines()
        .map(str::trim)
        .filter(|line| !line.is_empty())
}

/// A member that must be present: a string or `null`.
fn member<'de, D: serde::Deserializer<'de>>(deserializer: D) -> Result<Option<String>, D::Error> {
    Option::<String>::deserialize(deserializer)
}

#[derive(Debug, Deserialize)]
#[serde(deny_unknown_fields)]
struct Expectation {
    verb: String,
    exit_code: u8,
    category: String,
    /// Required: the ADR-011 stage the outcome reached, or `null` for none.
    #[serde(deserialize_with = "member")]
    last_stage: Option<String>,
    code: Option<String>,
    cause: Option<String>,
    result: Option<Value>,
    flips_with: Option<String>,
}

#[derive(Debug)]
struct Actual {
    exit_code: u8,
    category: Option<String>,
    last_stage: Option<Option<String>>,
    code: Option<String>,
    cause: Option<String>,
    result: Option<Value>,
    analyze_document: Option<Value>,
}

/// An area without a corpus directory is skipped until its ticket adds it.
/// A created directory must contain at least one `.native` file.
fn run_area(area: &str) {
    let root = corpus_root();
    let directory = root.join(area);
    if !directory.exists() {
        return;
    }
    let report = run_directory(&directory).unwrap_or_else(|error| panic!("{error}"));
    println!("{report}");
}

fn corpus_root() -> PathBuf {
    Path::new(env!("CARGO_MANIFEST_DIR")).join("tests/corpus")
}

pub(super) fn run_directory(directory: &Path) -> Result<String, String> {
    run_directory_observing(directory, |_, _| {})
}

fn run_directory_observing(
    directory: &Path,
    mut observe: impl FnMut(&str, &Actual),
) -> Result<String, String> {
    let entries = std::fs::read_dir(directory)
        .map_err(|error| format!("{}: cannot read corpus area: {error}", directory.display()))?;
    let mut programs = BTreeSet::new();
    let mut expectations = BTreeSet::new();
    let mut requests = BTreeSet::new();
    let mut compile_requests = BTreeSet::new();
    for entry in entries {
        let entry = entry.map_err(|error| {
            format!("{}: cannot read corpus entry: {error}", directory.display())
        })?;
        let path = entry.path();
        if !path.is_file() {
            continue;
        }
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        if let Some(stem) = name.strip_suffix(".native") {
            programs.insert(stem.to_owned());
        } else if let Some(stem) = name.strip_suffix(".expected.json") {
            expectations.insert(stem.to_owned());
        } else if let Some(stem) = name.strip_suffix(".compile.request.json") {
            compile_requests.insert(stem.to_owned());
        } else if let Some(stem) = name.strip_suffix(".request.json") {
            requests.insert(stem.to_owned());
        }
    }

    if let Some(orphan) = programs.difference(&expectations).next() {
        return Err(format!(
            "{}: program has no expectation file",
            directory.join(format!("{orphan}.native")).display()
        ));
    }
    if let Some(orphan) = expectations.difference(&programs).next() {
        return Err(format!(
            "{}: expectation has no program",
            directory.join(format!("{orphan}.expected.json")).display()
        ));
    }
    if let Some(orphan) = requests.difference(&programs).next() {
        return Err(format!(
            "{}: request has no paired program",
            directory.join(format!("{orphan}.request.json")).display()
        ));
    }
    if let Some(orphan) = compile_requests.difference(&programs).next() {
        return Err(format!(
            "{}: compile request has no paired program",
            directory
                .join(format!("{orphan}.compile.request.json"))
                .display()
        ));
    }
    if let Some(orphan) = compile_requests.difference(&requests).next() {
        return Err(format!(
            "{}: compile request has no paired run request",
            directory
                .join(format!("{orphan}.compile.request.json"))
                .display()
        ));
    }
    if programs.is_empty() {
        return Err(format!(
            "{}: corpus area has no .native programs",
            directory.display()
        ));
    }

    let mut flips = BTreeMap::<String, usize>::new();
    let mut failures = Vec::new();
    for stem in programs {
        let program_path = directory.join(format!("{stem}.native"));
        let expectation_path = directory.join(format!("{stem}.expected.json"));
        let expected_bytes = match std::fs::read(&expectation_path) {
            Ok(bytes) => bytes,
            Err(error) => {
                failures.push(format!("{}: {error}", expectation_path.display()));
                continue;
            }
        };
        let expected: Expectation = match serde_json::from_slice(&expected_bytes) {
            Ok(expected) => expected,
            Err(error) => {
                failures.push(format!(
                    "{}: invalid expectation: {error}",
                    expectation_path.display()
                ));
                continue;
            }
        };
        if let Some(key) = expected.flips_with.as_deref().filter(|key| *key != "none") {
            *flips.entry(key.to_owned()).or_default() += 1;
        }
        let actual = match execute(&program_path, &expected) {
            Ok(actual) => actual,
            Err(error) => {
                failures.push(error);
                continue;
            }
        };
        observe(&stem, &actual);
        let mismatch = mismatch(&program_path, &expected, &actual);
        if let Some(mismatch) = mismatch {
            failures.push(mismatch);
        }
    }

    let flip_report = if flips.is_empty() {
        "flips_with: none".to_owned()
    } else {
        format!(
            "flips_with: {}",
            flips
                .iter()
                .map(|(key, count)| format!("{key} ({count})"))
                .collect::<Vec<_>>()
                .join(", ")
        )
    };
    if failures.is_empty() {
        Ok(flip_report)
    } else {
        failures.push(flip_report);
        Err(failures.join("\n"))
    }
}

fn execute(program: &Path, expected: &Expectation) -> Result<Actual, String> {
    let request = program.with_extension("request.json");
    if request.exists() {
        let compile_request = program.with_extension("compile.request.json");
        if compile_request.exists() {
            execute_compiled_request(&compile_request, &request, program, expected)
        } else {
            execute_request(&request, program, expected, None)
        }
    } else {
        execute_compile(program, expected)
    }
}

/// Compile a source with its declared check mode, then run the emitted package.
/// This covers behavior whose runtime outcome depends on a compile-time mode.
fn execute_compiled_request(
    compile_request: &Path,
    run_request: &Path,
    paired_program: &Path,
    expected: &Expectation,
) -> Result<Actual, String> {
    let scratch =
        tempfile::tempdir().map_err(|error| format!("cannot stage compile/run: {error}"))?;
    let staged_program = scratch.path().join("program.native");
    std::fs::copy(paired_program, &staged_program)
        .map_err(|error| format!("{}: cannot stage source: {error}", paired_program.display()))?;

    let mut compile: Value = serde_json::from_slice(
        &std::fs::read(compile_request)
            .map_err(|error| format!("{}: {error}", compile_request.display()))?,
    )
    .map_err(|error| {
        format!(
            "{}: invalid compile request: {error}",
            compile_request.display()
        )
    })?;
    require_paired_program(compile_request, paired_program, &compile, None)?;
    let compile_members = compile
        .get_mut("request")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| format!("{}: request must be an object", compile_request.display()))?;
    let program = compile_members
        .get_mut("program")
        .ok_or_else(|| format!("{}: request has no program", compile_request.display()))?;
    let source = program
        .get_mut("source")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| {
            format!(
                "{}: compile program must select one source",
                compile_request.display()
            )
        })?;
    source.insert(
        "file".to_owned(),
        Value::String("program.native".to_owned()),
    );
    let output = compile_members
        .get_mut("output")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| {
            format!(
                "{}: compile request needs output.package",
                compile_request.display()
            )
        })?;
    output.insert(
        "package".to_owned(),
        Value::String("checked-package.json".to_owned()),
    );
    let staged_compile = scratch.path().join("compile.request.json");
    std::fs::write(
        &staged_compile,
        serde_json::to_vec(&compile).map_err(|error| error.to_string())?,
    )
    .map_err(|error| {
        format!(
            "{}: cannot stage compile request: {error}",
            staged_compile.display()
        )
    })?;
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&staged_compile))
        .map_err(|error| format!("{}: compile failed: {error}", compile_request.display()))?;

    let mut run: Value = serde_json::from_slice(
        &std::fs::read(run_request)
            .map_err(|error| format!("{}: {error}", run_request.display()))?,
    )
    .map_err(|error| format!("{}: invalid run request: {error}", run_request.display()))?;
    let run_members = run
        .get_mut("request")
        .and_then(Value::as_object_mut)
        .ok_or_else(|| format!("{}: request must be an object", run_request.display()))?;
    run_members.insert(
        "package".to_owned(),
        json!({"file": "checked-package.json"}),
    );
    run_members.remove("program");
    let staged_run = scratch.path().join("run.request.json");
    std::fs::write(
        &staged_run,
        serde_json::to_vec(&run).map_err(|error| error.to_string())?,
    )
    .map_err(|error| {
        format!(
            "{}: cannot stage run request: {error}",
            staged_run.display()
        )
    })?;
    execute_request(
        &staged_run,
        &staged_program,
        expected,
        Some(&scratch.path().join("checked-package.json")),
    )
}

fn execute_request(
    request: &Path,
    paired_program: &Path,
    expected: &Expectation,
    expected_package: Option<&Path>,
) -> Result<Actual, String> {
    let request_json: Value = serde_json::from_slice(
        &std::fs::read(request).map_err(|error| format!("{}: {error}", request.display()))?,
    )
    .map_err(|error| format!("{}: invalid request: {error}", request.display()))?;
    require_paired_program(request, paired_program, &request_json, expected_package)?;
    match request_json.get("format").and_then(Value::as_str) {
        Some(format @ ("native-run/2" | "native-monitor/2" | "native-analyze/2")) => {
            let verb = match format {
                "native-run/2" => "run",
                "native-monitor/2" => "monitor",
                _ => "analyze",
            };
            if expected.verb != verb {
                return Err(format!(
                    "{}: expected verb {:?} does not match {format} request",
                    request.display(),
                    expected.verb
                ));
            }
            let ran = if format == "native-analyze/2" {
                fsl_command::command::analyze(request, &OneCandidate, &Cancel::new())
            } else {
                fsl_command::command::run(&fsl_command::command::RunRequest::new(
                    request,
                    &crate::negotiation::Fr290,
                ))
            };
            match ran {
                Ok(result) => {
                    let value = result.value.as_value().clone();
                    if value.get("format").and_then(Value::as_str) == Some("native-run-result/3") {
                        let bytes =
                            serde_json::to_vec(&value).map_err(|error| error.to_string())?;
                        fsl_replay::spine::read_native_run_result(&bytes).map_err(|error| {
                            format!("{}: invalid native result: {error}", request.display())
                        })?;
                    }
                    let outcome = value.get("outcome");
                    let (category, last_stage) = match &result.outcome {
                        Some(document) => lifecycle(document)?,
                        None => lifecycle_members(&value)?,
                    };
                    let (category, last_stage) = (Some(category), Some(last_stage));
                    Ok(Actual {
                        exit_code: result.exit_code,
                        category,
                        last_stage,
                        code: value
                            .get("code")
                            .or_else(|| outcome.and_then(|outcome| outcome.get("code")))
                            .or_else(|| value.pointer("/disposition/refusal/code"))
                            .or_else(|| value.pointer("/disposition/outcome/code"))
                            .and_then(string_member)
                            .map(str::to_owned),
                        cause: value
                            .get("cause")
                            .or_else(|| outcome.and_then(|outcome| outcome.get("cause")))
                            .or_else(|| value.pointer("/disposition/refusal/cause"))
                            .or_else(|| value.pointer("/disposition/outcome/cause"))
                            .and_then(string_member)
                            .map(str::to_owned),
                        result: outcome
                            .and_then(|outcome| outcome.get("value"))
                            .or_else(|| value.pointer("/disposition/outcome/value"))
                            .or_else(|| {
                                (value.get("format").and_then(Value::as_str)
                                    == Some("filament-outcome/2"))
                                .then(|| value.get("result"))
                                .flatten()
                            })
                            .or_else(|| {
                                (value.get("format").and_then(Value::as_str)
                                    == Some("native-run-result/3"))
                                .then(|| value.get("outcome"))
                                .flatten()
                            })
                            .or_else(|| outcome.filter(|outcome| outcome.get("kind").is_some()))
                            .cloned(),
                        analyze_document: (format == "native-analyze/2").then_some(value),
                    })
                }
                Err(error) => {
                    let value = error.value().map_err(|error| {
                        format!("{}: cannot encode refusal: {error}", request.display())
                    })?;
                    actual_error(
                        &error.outcome_document(),
                        error.category().exit_code(),
                        &value,
                    )
                }
            }
        }
        Some("native-compile/2") => {
            if !matches!(expected.verb.as_str(), "check" | "compile") {
                return Err(format!(
                    "{}: expected verb {:?} does not match native-compile/2 request",
                    request.display(),
                    expected.verb
                ));
            }
            match fsl_command::command::compile(&fsl_command::command::CompileRequest::new(request))
            {
                Ok(compiled) => {
                    let (category, last_stage) = lifecycle(compiled.document())?;
                    Ok(Actual {
                        exit_code: 0,
                        category: Some(category),
                        last_stage: Some(last_stage),
                        code: None,
                        cause: None,
                        result: None,
                        analyze_document: None,
                    })
                }
                Err(error) => {
                    let value = error.artifact_value().map_err(|error| {
                        format!("{}: cannot encode refusal: {error}", request.display())
                    })?;
                    Ok(actual_error(
                        &error.outcome_document(),
                        error.category().exit_code(),
                        &value,
                    )?)
                }
            }
        }
        _ => Err(format!(
            "{}: request format must be native-run/2 or native-compile/2",
            request.display()
        )),
    }
}

fn require_paired_program(
    request: &Path,
    paired_program: &Path,
    document: &Value,
    expected_package: Option<&Path>,
) -> Result<(), String> {
    let program = document
        .get("request")
        .and_then(|request| request.get("program"));
    if program.is_none() {
        if let Some(expected_package) = expected_package {
            let selected = document
                .pointer("/request/package/file")
                .and_then(Value::as_str)
                .ok_or_else(|| {
                    format!("{}: request has no package selection", request.display())
                })?;
            let request_directory = request
                .parent()
                .ok_or_else(|| format!("{}: request has no parent directory", request.display()))?;
            if request_directory
                .join(selected)
                .canonicalize()
                .ok()
                .as_deref()
                == expected_package.canonicalize().ok().as_deref()
            {
                return Ok(());
            }
            return Err(format!(
                "{}: selected package {:?} does not match the package compiled from {}",
                request.display(),
                selected,
                paired_program.display()
            ));
        }
        return Err(format!(
            "{}: request has no program selection",
            request.display()
        ));
    }
    let program = program.expect("checked above");
    let sources = if let Some(source) = program.get("source") {
        vec![source]
    } else if let Some(sources) = program.as_array() {
        sources.iter().collect()
    } else {
        return Err(format!(
            "{}: request program must select a source object or array",
            request.display()
        ));
    };
    let paired_program = paired_program.canonicalize().map_err(|error| {
        format!(
            "{}: cannot resolve paired program: {error}",
            paired_program.display()
        )
    })?;
    let request_directory = request
        .parent()
        .ok_or_else(|| format!("{}: request has no parent directory", request.display()))?;
    let mut selected = Vec::new();
    for source in sources {
        let Some(file) = source.get("file").and_then(Value::as_str) else {
            continue;
        };
        let selected_path = request_directory.join(file);
        if selected_path.canonicalize().ok().as_ref() == Some(&paired_program) {
            return Ok(());
        }
        selected.push(file.to_owned());
    }
    Err(format!(
        "{}: request program selection {:?} does not point to paired corpus program {}",
        request.display(),
        selected,
        paired_program.display()
    ))
}

/// With no request sidecar, `compile` is the current public API's closest
/// check entry point. `verb: check` remains expectation data; no new command
/// verb or result shape is introduced here.
fn execute_compile(program: &Path, expected: &Expectation) -> Result<Actual, String> {
    if expected.verb != "check" {
        return Err(format!(
            "{}: no request is present, so expected verb must be check",
            program.display()
        ));
    }
    let scratch = tempfile::tempdir().map_err(|error| {
        format!(
            "{}: cannot create compile request directory: {error}",
            program.display()
        )
    })?;
    std::fs::copy(program, scratch.path().join("program.native"))
        .map_err(|error| format!("{}: cannot stage source: {error}", program.display()))?;
    let request = json!({
        "format": "native-compile/2","accounting_policy":"filament.value.accounting/v2",
        "request": {
            "models": [],
            "program": {"source": {
                "file": "program.native",
                "authority": "agent-ix",
                "identity": format!("test:corpus:{}", program.file_stem().and_then(|s| s.to_str()).unwrap_or("program")),
                "document": program.file_name().and_then(|s| s.to_str()).unwrap_or("program.native"),
                "formal_revision": 1
            }}
        }
    });
    let request_path = scratch.path().join("request.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&request).map_err(|error| error.to_string())?,
    )
    .map_err(|error| {
        format!(
            "{}: cannot write compile request: {error}",
            program.display()
        )
    })?;
    match fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&request_path)) {
        Ok(compiled) => {
            let (category, last_stage) = lifecycle(compiled.document())?;
            Ok(Actual {
                exit_code: 0,
                category: Some(category),
                last_stage: Some(last_stage),
                code: None,
                cause: None,
                result: None,
                analyze_document: None,
            })
        }
        Err(error) => {
            let value = error.artifact_value().map_err(|error| {
                format!("{}: cannot encode refusal: {error}", program.display())
            })?;
            Ok(actual_error(
                &error.outcome_document(),
                error.category().exit_code(),
                &value,
            )?)
        }
    }
}

fn string_member(value: &Value) -> Option<&str> {
    value.as_str()
}

fn actual_error(
    document: &OutcomeDocument,
    exit_code: u8,
    value: &Value,
) -> Result<Actual, String> {
    let (category, last_stage) = lifecycle(document)?;
    Ok(Actual {
        exit_code,
        category: Some(category),
        last_stage: Some(last_stage),
        code: value.get("code").and_then(string_member).map(str::to_owned),
        cause: value
            .get("cause")
            .and_then(string_member)
            .map(str::to_owned),
        result: None,
        analyze_document: None,
    })
}

/// The `category` and `last_stage` members of a lifecycle outcome document.
fn lifecycle(document: &OutcomeDocument) -> Result<(String, Option<String>), String> {
    let bytes = fsl_command::outcome_format::outcome_document_bytes(document)
        .map_err(|error| format!("cannot encode the lifecycle outcome: {error}"))?;
    let value: Value = serde_json::from_slice(&bytes)
        .map_err(|error| format!("invalid lifecycle outcome: {error}"))?;
    lifecycle_members(&value)
}

/// The `category` and `last_stage` members of a `filament-outcome/2` document.
fn lifecycle_members(value: &Value) -> Result<(String, Option<String>), String> {
    let object = value
        .as_object()
        .ok_or_else(|| "the lifecycle outcome is not an object".to_owned())?;
    let category = object
        .get("category")
        .and_then(Value::as_str)
        .ok_or_else(|| "the lifecycle outcome has no category member".to_owned())?;
    let last_stage = match object.get("last_stage") {
        Some(Value::Null) => None,
        Some(Value::String(stage)) => Some(stage.clone()),
        _ => return Err("the lifecycle outcome has no last_stage member".to_owned()),
    };
    Ok((category.to_owned(), last_stage))
}

fn mismatch(program: &Path, expected: &Expectation, actual: &Actual) -> Option<String> {
    let differs = expected.exit_code != actual.exit_code
        || actual.category.as_ref() != Some(&expected.category)
        || actual.last_stage.as_ref() != Some(&expected.last_stage)
        || optional_differs(&expected.code, &actual.code)
        || optional_differs(&expected.cause, &actual.cause)
        || expected
            .result
            .as_ref()
            .is_some_and(|value| actual.result.as_ref() != Some(value));
    differs.then(|| {
        format!(
            "{}: expectation mismatch: verb={} exit_code expected={} actual={} category expected={} actual={} last_stage expected={} actual={} code expected={} actual={} cause expected={} actual={} result expected={:?} actual={:?} flips_with={}",
            program.display(),
            expected.verb,
            expected.exit_code,
            actual.exit_code,
            expected.category.as_str(),
            display_option(&actual.category),
            display_stage(&Some(expected.last_stage.clone())),
            display_stage(&actual.last_stage),
            display_option(&expected.code),
            display_option(&actual.code),
            display_option(&expected.cause),
            display_option(&actual.cause),
            expected.result,
            actual.result,
            expected.flips_with.as_deref().unwrap_or("none"),
        )
    })
}

fn optional_differs(expected: &Option<String>, actual: &Option<String>) -> bool {
    expected
        .as_ref()
        .is_some_and(|expected| actual.as_ref() != Some(expected))
}

fn display_stage(value: &Option<Option<String>>) -> &str {
    match value {
        None => "<not exposed>",
        Some(None) => "null",
        Some(Some(stage)) => stage,
    }
}

fn display_option(value: &Option<String>) -> &str {
    value.as_deref().unwrap_or("<not exposed>")
}

#[test]
/// QSL-2039 acceptance coverage: the user-written value/type source corpus.
fn corpus_values() {
    assert_values_corpus_counts();
    let directory = corpus_root().join("values");
    assert_values_corpus_inventory(&directory);
    assert_values_programs_compile_at_s4(&directory);
    let report = run_directory(&directory).unwrap_or_else(|error| panic!("{error}"));
    assert_eq!(report, expected_flip_report());
    println!("{report}");
}

/// STD-654: the five float-bearing equality cases now check, while
/// `String = Text` keeps its settled `type-mismatch` refusal.
#[trace(
    "FSpec-TC-194",
    "FSpec-FR-149-AC-22",
    "FSpec-FR-149-AC-25",
    "FSpec-FR-149-AC-26"
)]
#[test]
fn std654_equality_corpus_cases_follow_the_settled_matrix() {
    let directory = corpus_root().join("values");
    for stem in [
        "float-record-eq-ac25",
        "float-union-eq-ac25",
        "float-opt-eq-ac25",
        "float-seq-eq-ac25",
        "float-set-elem-ac26",
        "string-text-eq-ac22",
    ] {
        let program = directory.join(format!("{stem}.native"));
        let expectation = directory.join(format!("{stem}.expected.json"));
        let bytes = std::fs::read(&expectation)
            .unwrap_or_else(|error| panic!("{}: {error}", expectation.display()));
        let expected: Expectation = serde_json::from_slice(&bytes).unwrap_or_else(|error| {
            panic!("{}: invalid expectation: {error}", expectation.display())
        });
        assert_eq!(expected.flips_with, None, "{stem} is settled");
        let actual = execute(&program, &expected)
            .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
        assert_eq!(mismatch(&program, &expected, &actual), None, "{stem}");
    }
}

const REQUIRED_VALUE_CASES: &[&str] = &[
    "alias-cycle-bad",
    "alias-ok",
    "bool-and-int-bad",
    "bool-eq-ok",
    "bool-ok",
    "bool-order-bad",
    "bool-truthy-bad",
    "case-enum-bad",
    "conv-narrow-2007",
    "conv-narrow-noguard",
    "conv-rat-narrow",
    "conv-text-num",
    "dec-eq-convert",
    "dec-int-mix-bad",
    "dec-malformed-bad",
    "dec-mult-ok",
    "dec-numeral-1965",
    "dec-ok",
    "dec-to-int-bad",
    "div-1989",
    "div-profile-select",
    "div-profile-using",
    "enum-dup-member-bad",
    "enum-ok",
    "enum-order-bad",
    "enum-ordered-ok",
    "enum-two-bad",
    "enum-unknown-member-bad",
    "float-conv-alias-eq",
    "float-conv-alias-onesided",
    "float-conv-eq-2004",
    "float-conv-inline-onesided",
    "float-conv-int-ok",
    "float-eq-ok",
    "float-exact-mix-bad",
    "float-ok",
    "float-opt-eq-ac25",
    "float-record-eq-ac25",
    "float-seq-eq-ac25",
    "float-set-elem-ac26",
    "float-to-int-bad",
    "float-to-rat",
    "float-union-eq-ac25",
    "float-width-bad",
    "fn-ok",
    "fn-param-named-set-2006",
    "fn-undeclared-bad",
    "if-kinds-differ-bad",
    "if-nonbool-cond-bad",
    "int-arith",
    "int-arith-ok",
    "int-arith-outside",
    "int-arith-range-bad",
    "int-eq-mixed-bad",
    "int-eq-mixed-convert-ok",
    "int-eq-sum-1986",
    "int-guard-if-range-ok",
    "int-literal-huge-bad",
    "int-literal-ok",
    "int-lt-mixed-ok",
    "int-narrow-param-bad",
    "int-neg-ok",
    "int-power-bad",
    "int-reversed-bounds-bad",
    "int-rounding-mode",
    "int-sub-ok",
    "int-unbounded-ok",
    "int-unbounded-to-int-bad",
    "int-widen-ok",
    "let-alias-ok",
    "let-annot-2008",
    "let-arith-range",
    "let-scope-bad",
    "let-shadow",
    "map-type-src",
    "mod-range-2002",
    "mod-zero-2002",
    "no-profile-unit",
    "null-primary-bad",
    "obj-src-decimal",
    "obj-src-enum",
    "obj-src-float",
    "obj-src-qty",
    "obj-src-record",
    "opt-Some-param",
    "opt-Some-range-bad",
    "opt-Some-result",
    "opt-absent-eq",
    "opt-lowercase-some",
    "opt-nested",
    "opt-none",
    "opt-ok",
    "opt-order-bad",
    "opt-present-nonopt-bad",
    "opt-some",
    "opt-unguarded-bad",
    "profile-dup-bad",
    "profile-ok",
    "profile-unknown-alias-bad",
    "qty-affine",
    "qty-carried",
    "qty-carried-order",
    "qty-convert-ok",
    "qty-decimal-literal",
    "qty-dim-bad",
    "qty-int-mix-bad",
    "qty-mult-ok",
    "qty-ok",
    "qty-power-ok",
    "qty-scalar-mult",
    "qty-units-bad",
    "qty-unknown-unit-bad",
    "r-float",
    "r-opt",
    "r-qty",
    "r-rat",
    "r-union0",
    "r-union1",
    "rat-int-eq-convert",
    "rat-int-mix-bad",
    "rat-literal-amb-bad",
    "rat-literal-ok",
    "rat-ok",
    "rat-range-bad",
    "rec-extra-init-bad",
    "rec-field-range-bad",
    "rec-missing-field-bad",
    "rec-ok",
    "rec-recursive-bad",
    "rec-recursive-opt-ok",
    "rem-1989",
    "slash-int-nohint-bad",
    "slash-int-rational-ok",
    "slash-int-zero-bad",
    "string-order-bad",
    "string-text-eq-ac22",
    "text-bare-bad",
    "text-concat-bad",
    "text-contains-bad",
    "text-literal-bare",
    "text-literal-long-bad",
    "text-literal-ok",
    "text-ok",
    "text-profile-bad",
    "text-size-ok",
    "timestamp-bad",
    "timestamp-extra-ok",
    "timestamp-param",
    "tup-arity-bad",
    "tup-index",
    "tup-ok",
    "tup-recursive-opt-bad",
    "union-arity-bad",
    "union-dup-arm-bad",
    "union-eq-ok",
    "union-missing-arm-bad",
    "union-ok",
    "union-recursive-bad",
    "union-unknown-arm-bad",
    "uuid-bad-literal",
    "uuid-extra-ok",
    "uuid-literal",
];

const REQUIRED_VALUE_REQUESTS: &[&str] = &[
    "alias-ok",
    "bool-eq-ok",
    "bool-ok",
    "dec-eq-convert",
    "enum-ok",
    "enum-ordered-ok",
    "float-conv-int-ok",
    "float-eq-ok",
    "float-ok",
    "float-to-rat",
    "fn-ok",
    "int-arith",
    "int-arith-ok",
    "int-arith-outside",
    "int-eq-mixed-convert-ok",
    "int-guard-if-range-ok",
    "int-literal-ok",
    "int-lt-mixed-ok",
    "int-neg-ok",
    "int-sub-ok",
    "int-unbounded-ok",
    "int-widen-ok",
    "let-alias-ok",
    "profile-ok",
    "qty-convert-ok",
    "qty-decimal-literal",
    "qty-mult-ok",
    "qty-ok",
    "qty-power-ok",
    "r-float",
    "r-opt",
    "r-qty",
    "r-rat",
    "r-union0",
    "r-union1",
    "rat-int-eq-convert",
    "rec-ok",
    "rec-recursive-opt-ok",
    "text-literal-ok",
    "text-ok",
    "text-size-ok",
    "timestamp-extra-ok",
    "timestamp-param",
    "tup-ok",
    "union-eq-ok",
    "union-ok",
    "uuid-extra-ok",
    "uuid-literal",
];

const REQUIRED_FLIPS_BY_CASE: &[(&str, &str)] = &[
    ("dec-numeral-1965", "QSL-1965"),
    ("let-annot-2008", "QSL-2008"),
    ("div-1989", "QSL-1989"),
    ("rem-1989", "QSL-1989"),
    ("div-profile-select", "QSL-1989"),
    ("div-profile-using", "QSL-1989"),
    ("conv-text-num", "none"),
    ("float-conv-eq-2004", "QSL-2004"),
    ("fn-param-named-set-2006", "none"),
    ("int-eq-sum-1986", "QSL-1986"),
    ("null-primary-bad", "none"),
    ("opt-Some-result", "none"),
    ("opt-some", "none"),
    ("opt-lowercase-some", "none"),
    ("tup-index", "G-025"),
    ("map-type-src", "G-027"),
    ("obj-src-record", "G-028"),
    ("obj-src-enum", "G-028"),
    ("obj-src-decimal", "none"),
    ("obj-src-float", "none"),
    ("obj-src-qty", "none"),
    ("qty-scalar-mult", "none"),
    ("qty-carried", "none"),
    ("qty-carried-order", "none"),
    ("qty-affine", "none"),
    ("float-conv-alias-eq", "QSL-2004"),
    ("float-conv-alias-onesided", "QSL-2004"),
    ("float-conv-inline-onesided", "QSL-2004"),
    ("no-profile-unit", "none"),
];

const EXPECTED_FLIP_COUNTS: &[(&str, usize)] = &[
    ("G-025", 1),
    ("G-027", 1),
    ("G-028", 2),
    ("QSL-1965", 1),
    ("QSL-1986", 1),
    ("QSL-1989", 4),
    ("QSL-2004", 4),
    ("QSL-2008", 1),
];

fn assert_values_corpus_inventory(directory: &Path) {
    let mut cases = BTreeSet::new();
    let mut requests = BTreeSet::new();
    for entry in std::fs::read_dir(directory).unwrap() {
        let path = entry.unwrap().path();
        let Some(name) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        if let Some(stem) = name.strip_suffix(".native") {
            cases.insert(stem.to_owned());
        } else if let Some(stem) = name.strip_suffix(".request.json") {
            requests.insert(stem.to_owned());
        }
    }
    assert_eq!(
        cases,
        names(REQUIRED_VALUE_CASES),
        "required corpus cases changed"
    );
    assert_eq!(
        requests,
        names(REQUIRED_VALUE_REQUESTS),
        "required run request cases changed"
    );

    let required_flips: BTreeMap<_, _> = REQUIRED_FLIPS_BY_CASE.iter().copied().collect();
    let expected_counts: BTreeMap<_, _> = EXPECTED_FLIP_COUNTS.iter().copied().collect();
    let mut actual_counts = BTreeMap::<&str, usize>::new();
    for (case, flip) in &required_flips {
        let path = directory.join(format!("{case}.expected.json"));
        let bytes =
            std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        let expected: Expectation = serde_json::from_slice(&bytes)
            .unwrap_or_else(|error| panic!("{}: invalid expectation: {error}", path.display()));
        assert_eq!(
            expected.flips_with.as_deref(),
            Some(*flip),
            "{}: pinned flip key changed",
            path.display()
        );
        if *flip != "none" {
            *actual_counts.entry(flip).or_default() += 1;
        }
    }
    assert_eq!(actual_counts, expected_counts, "pinned flip counts changed");
}

fn names(values: &[&str]) -> BTreeSet<String> {
    values.iter().map(|value| (*value).to_owned()).collect()
}

fn expected_flip_report() -> String {
    format!(
        "flips_with: {}",
        EXPECTED_FLIP_COUNTS
            .iter()
            .map(|(key, count)| format!("{key} ({count})"))
            .collect::<Vec<_>>()
            .join(", ")
    )
}

fn assert_values_programs_compile_at_s4(directory: &Path) {
    let expected = Expectation {
        verb: "check".to_owned(),
        exit_code: 0,
        category: "success".to_owned(),
        last_stage: Some("S4".to_owned()),
        code: None,
        cause: None,
        result: None,
        flips_with: None,
    };
    for entry in std::fs::read_dir(directory).unwrap() {
        let request = entry.unwrap().path();
        let Some(filename) = request.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let Some(stem) = filename.strip_suffix(".request.json") else {
            continue;
        };
        let program = directory.join(format!("{stem}.native"));
        let actual = execute_compile(&program, &expected)
            .unwrap_or_else(|error| panic!("{}: {error}", program.display()));
        if let Some(error) = mismatch(&program, &expected, &actual) {
            panic!("{error}");
        }
    }
}

/// Keep the source corpus broad enough to cover accepted and refused values
/// in every named family, rather than allowing one large family to mask a gap.
fn assert_values_corpus_counts() {
    let directory = corpus_root().join("values");
    let entries = std::fs::read_dir(&directory)
        .unwrap_or_else(|error| panic!("{}: {error}", directory.display()));
    let mut counts = BTreeMap::<&'static str, (usize, usize)>::new();
    let mut accepts = 0;
    let mut rejects = 0;
    const FAMILIES: &[&str] = &[
        "bool-",
        "int-",
        "dec-",
        "rat-",
        "float-",
        "qty-",
        "text-",
        "enum-",
        "uuid-",
        "timestamp-",
        "opt-",
        "rec-",
        "tup-",
        "union-",
    ];

    for entry in entries {
        let path = entry.unwrap().path();
        let Some(filename) = path.file_name().and_then(|name| name.to_str()) else {
            continue;
        };
        let Some(stem) = filename.strip_suffix(".expected.json") else {
            continue;
        };
        let bytes =
            std::fs::read(&path).unwrap_or_else(|error| panic!("{}: {error}", path.display()));
        let expected: Expectation = serde_json::from_slice(&bytes)
            .unwrap_or_else(|error| panic!("{}: invalid expectation: {error}", path.display()));
        if expected.exit_code == 0 {
            accepts += 1;
        } else {
            rejects += 1;
        }
        for family in FAMILIES {
            if stem.starts_with(family) {
                let counts = counts.entry(family).or_default();
                if expected.exit_code == 0 {
                    counts.0 += 1;
                } else {
                    counts.1 += 1;
                }
            }
        }
    }

    assert!(
        accepts >= 40,
        "expected at least 40 accepting values programs, found {accepts}"
    );
    assert!(
        rejects >= 40,
        "expected at least 40 rejecting values programs, found {rejects}"
    );
    for family in FAMILIES {
        let (accepted, rejected) = counts.get(family).copied().unwrap_or_default();
        assert!(
            accepted > 0,
            "value family {family} has no accepting program"
        );
        assert!(
            rejected > 0,
            "value family {family} has no rejecting program"
        );
    }
}

#[trace("FR-093-AC-59", "FR-680-AC-1", "FR-680-AC-8", "TC-3063")]
#[test]
fn corpus_collections() {
    let directory = corpus_root().join("collections");
    let report = run_directory(&directory).unwrap_or_else(|error| panic!("{error}"));
    families::assert_families("collections", families::COLLECTION_FAMILIES);
    println!("{report}");
}

/// A function whose quantifier binder is named like its parameter checks
/// through the corpus pipeline.
#[test]
fn quantifier_binder_shadowing_a_function_parameter_is_allowed() {
    let directory = corpus_root().join("collections");
    let stem = "quant-binder-shadow";
    let program = directory.join(format!("{stem}.native"));
    let expected: Expectation = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.expected.json"))).unwrap(),
    )
    .unwrap();
    let actual = execute(&program, &expected).unwrap();
    assert_eq!(mismatch(&program, &expected, &actual), None, "{stem}");
}

/// FR-100-AC-4: a Boolean result crosses the run boundary in tagged form.
#[trace("FR-100-AC-4")]
#[test]
fn unbounded_forall_run_result_uses_the_tagged_boolean_envelope() {
    let directory = corpus_root().join("collections");
    let stem = "r-unbounded-forall";
    let program = directory.join(format!("{stem}.native"));
    let expected: Expectation = serde_json::from_slice(
        &std::fs::read(directory.join(format!("{stem}.expected.json"))).unwrap(),
    )
    .unwrap();
    let actual = execute(&program, &expected).unwrap();
    assert_eq!(mismatch(&program, &expected, &actual), None, "{stem}");
}

/// FSpec FR-146-AC-1 and AC-4: recursion whose calls sit in a query or a
/// collection literal is admitted by `check`, and evaluates its declared
/// result, only when every call edge decreases the measure.
#[trace("FSpec-TC-191", "FSpec-FR-146-AC-1", "FSpec-FR-146-AC-4")]
#[test]
fn recursion_through_queries_and_collections_checks_and_runs() {
    const HEADER: &str = "language \"ix:native\" edition \"1-draft\";\n\
                          profile v = \"filament.value.complete/v1\";\n\
                          type C = Int[0, 4];\n\
                          type I = Integer;\n";
    const PARAMETERS: &str = "using v(n: Int[0, 9], s: Sequence<Int[0, 9]>[0, 4])";
    let a = format!("function a {PARAMETERS}: Boolean pure decreases(n)");
    let b = format!("function b {PARAMETERS}: Boolean pure decreases(n)");
    let number = format!("function a {PARAMETERS}: Integer pure decreases(n)");
    let mutual = format!(
        "{a} {{ if n > 0 then forall(x in s: b(n - 1, s)) else true }}\n\
         {b} {{ if n > 0 then exists(x in s: a(n - 1, s)) else false }}\n"
    );
    let cases = [
        (
            "self-forall",
            format!("{a} {{ forall(x in s: if n > 0 then a(n - 1, s) else true) }}\n"),
        ),
        (
            "self-exists",
            format!("{a} {{ if n > 0 then exists(x in s: x > 0 and a(n - 1, s)) else true }}\n"),
        ),
        ("mutual-quantifiers", mutual.clone()),
        (
            "filter-and-map",
            format!(
                "{a} {{ if n > 0 then size(filter(x in s: b(n - 1, s))) > 0 else true }}\n\
                 {b} {{ if n > 0 then size(map(x in s: a(n - 1, s))) > 0 else false }}\n"
            ),
        ),
        (
            "count",
            format!("{a} {{ if n > 0 then count<C>(x in s: a(n - 1, s)) > 0 else true }}\n"),
        ),
        (
            "sum",
            format!("{number} {{ if n > 0 then sum<I>(x in s: a(n - 1, s) + x) else 0 }}\n"),
        ),
        (
            "fold",
            format!(
                "{number} {{ if n > 0 then \
                 fold<I>(acc, x in s: acc + a(n - 1, s), identity: 0) else 0 }}\n"
            ),
        ),
        (
            "collection-literal",
            "function len using v(s: Sequence<Integer>[0, 4]): Integer pure { 0 }\n\
             function a using v(n: Int[0, 9]): Integer pure decreases(n) \
             { if n > 0 then len(sequence[a(n - 1), a(n - 1)]) else 0 }\n"
                .to_owned(),
        ),
    ];
    let scratch = tempfile::tempdir().expect("recursion directory");
    for (stem, declarations) in &cases {
        write_case(
            scratch.path(),
            stem,
            &format!("{HEADER}{declarations}"),
            &expectation("check", 0),
        );
    }
    // In each mutual pair the edge from b back to a passes `n` unchanged.
    let refused = [
        (
            "quantifier-edge-bad",
            format!(
                "{a} {{ if n > 0 then forall(x in s: b(n - 1, s)) else true }}\n\
                 {b} {{ if n > 0 then exists(x in s: a(n, s)) else false }}\n"
            ),
        ),
        (
            "collection-literal-edge-bad",
            "function len using v(s: Sequence<Integer>[0, 4]): Integer pure { 0 }\n\
             function a using v(n: Int[0, 9]): Integer pure decreases(n) \
             { if n > 0 then len(sequence[b(n - 1)]) else 0 }\n\
             function b using v(n: Int[0, 9]): Integer pure decreases(n) \
             { if n > 0 then len(sequence[a(n)]) else 0 }\n"
                .to_owned(),
        ),
    ];
    for (stem, declarations) in &refused {
        write_case(
            scratch.path(),
            stem,
            &format!("{HEADER}{declarations}"),
            &json!({
                "verb":"check",
                "exit_code":20,
                "category":"refusal",
                "last_stage":"S3",
                "code":"undefined_expression",
                "cause":"unproved-decrease"
            })
            .to_string(),
        );
    }
    // b(1) holds because a(0) is true, so a(2) over one element is true.
    write_case(
        scratch.path(),
        "mutual-run",
        &format!("{HEADER}{mutual}function f using v(): Boolean pure {{ a(2, sequence[1]) }}\n"),
        &json!({
            "verb":"run",
            "exit_code":0,
            "category":"success",
            "last_stage":"S6a",
            "result":{"type":"boolean","value":true}
        })
        .to_string(),
    );
    let request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request":{
            "models":[],
            "program":{"source":{
                "file":"mutual-run.native",
                "authority":"agent-ix",
                "identity":"test:corpus:mutual-run",
                "document":"mutual-run",
                "formal_revision":1
            }},
            "call":{"function":"f","arguments":[]}
        }
    });
    std::fs::write(
        scratch.path().join("mutual-run.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    assert_eq!(
        run_directory(scratch.path()),
        Ok("flips_with: none".to_owned())
    );
}

/// A same-named quantifier binder and qualified operation-parameter read
/// compile together in a precondition.
#[test]
fn operation_parameter_quantifier_shadowing_is_allowed() {
    let fixtures = corpus_root().join("operations/parameters");
    let scratch = tempfile::tempdir().expect("operation parameter shadow directory");
    let stem = "operation-parameter-quantifier-shadow";
    for extension in ["native", "expected.json", "request.json"] {
        let name = format!("{stem}.{extension}");
        std::fs::copy(fixtures.join(&name), scratch.path().join(&name))
            .unwrap_or_else(|error| panic!("stage {name}: {error}"));
    }
    stage_parameter_models(scratch.path(), &fixtures, None)
        .unwrap_or_else(|error| panic!("stage operation parameter model: {error}"));
    let report = run_directory(scratch.path())
        .unwrap_or_else(|error| panic!("operation parameter shadow corpus: {error}"));
    assert_eq!(report, "flips_with: none");
}

#[trace("TC-3064", "FR-680-AC-9")]
#[test]
fn two_path_guard_corpus() {
    let directory = corpus_root().join("collections");
    let mut stems = vec!["fact-guard-sum-2var".to_owned()];
    for entry in std::fs::read_dir(&directory).unwrap() {
        let path = entry.unwrap().path();
        if path
            .extension()
            .is_some_and(|extension| extension == "native")
        {
            let stem = path.file_stem().unwrap().to_str().unwrap();
            if stem.starts_with("fact-guard-2path-") {
                stems.push(stem.to_owned());
            }
        }
    }
    assert_eq!(stems.len(), 23);
    for stem in stems {
        let expected: Expectation = serde_json::from_slice(
            &std::fs::read(directory.join(format!("{stem}.expected.json"))).unwrap(),
        )
        .unwrap();
        let program = directory.join(format!("{stem}.native"));
        let actual = execute(&program, &expected).unwrap();
        assert_eq!(mismatch(&program, &expected, &actual), None, "{stem}");
    }
}

#[trace("TC-3064", "FR-680-AC-9")]
#[test]
fn two_path_guard_runtime() {
    let directory = tempfile::tempdir().unwrap();
    let source = include_bytes!("../corpus/collections/fact-guard-sum-2var.native");
    std::fs::write(directory.path().join("program.native"), source).unwrap();
    for (x, y, expected) in [(4_i64, 5_i64, "9"), (6_i64, 5_i64, "0")] {
        let request = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2", "request": {
            "models": [],
            "program": {"source": {
                "file": "program.native", "authority": "agent-ix",
                "identity": "test:two-path-guard", "document": "TwoPathGuard",
                "formal_revision": 1
            }},
            "call": {"function": "f", "arguments": [
                {"parameter": "x", "value": {"type": "integer", "value": x.to_string()}},
                {"parameter": "y", "value": {"type": "integer", "value": y.to_string()}}
            ]}
        }});
        let request_path = directory.path().join("request.json");
        std::fs::write(&request_path, serde_json::to_vec(&request).unwrap()).unwrap();
        let output = crate::command_harness::run_file(&request_path);
        assert_eq!(output.status.code(), Some(0), "{output:?}");
        let value: Value = serde_json::from_slice(&output.stdout).unwrap();
        assert_eq!(
            value["outcome"],
            json!({"kind": "completed", "value": {"type": "integer", "value": expected}}),
            "x={x}, y={y}: {value}"
        );
    }
}

#[test]
#[trace("FR-650-AC-1", "FR-650-AC-3", "FR-650-AC-11")]
fn corpus_collection_call_values() {
    let directory = corpus_root().join("collections/calls");
    let report = run_directory(&directory).unwrap_or_else(|error| panic!("{error}"));
    println!("{report}");
}

#[trace("FR-312-AC-1")]
#[test]
fn corpus_operations() {
    let directory = corpus_root().join("operations");
    let report = run_directory(&directory).unwrap_or_else(|error| panic!("{error}"));
    families::assert_families("operations", families::OPERATION_FAMILIES);
    families::assert_flips("operations", families::OPERATION_FLIPS);
    println!("{report}");
}

fn stage_parameter_models(
    directory: &Path,
    fixtures: &Path,
    decimal_extension: Option<&str>,
) -> Result<(), String> {
    let repository = Path::new(env!("CARGO_MANIFEST_DIR"));
    let bases = if let Some(extension) = decimal_extension {
        vec![(
            "examples/checked-handoff/model.semantic-ir.json",
            Some(extension),
            "workflow-model.json",
        )]
    } else {
        vec![
            (
                "examples/checked-handoff/model.semantic-ir.json",
                Some("workflow.population.json"),
                "workflow-model.json",
            ),
            (
                "examples/switch-transition/switch.semantic-ir.json",
                Some("switch.population.json"),
                "switch-model.json",
            ),
        ]
    };
    for (base, extension, output) in bases {
        let bytes = std::fs::read(repository.join(base)).map_err(|error| error.to_string())?;
        let mut model: Value = serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
        if let Some(extension) = extension {
            let extension_path = if decimal_extension.is_some() {
                fixtures.join(extension)
            } else {
                fixtures.join("models").join(extension)
            };
            let bytes = std::fs::read(extension_path).map_err(|error| error.to_string())?;
            let extension: Value =
                serde_json::from_slice(&bytes).map_err(|error| error.to_string())?;
            let model = model
                .as_object_mut()
                .ok_or_else(|| format!("{base}: model must be an object"))?;
            let populations = model.entry("populations").or_insert_with(|| json!([]));
            let populations = populations
                .as_array_mut()
                .ok_or_else(|| format!("{base}: populations must be an array"))?;
            populations.extend(
                extension
                    .get("populations")
                    .and_then(Value::as_array)
                    .ok_or_else(|| "parameter fixture must declare populations".to_owned())?
                    .iter()
                    .cloned(),
            );
            model
                .get_mut("types")
                .and_then(Value::as_array_mut)
                .ok_or_else(|| format!("{base}: types must be an array"))?
                .extend(
                    extension
                        .get("types")
                        .and_then(Value::as_array)
                        .into_iter()
                        .flatten()
                        .cloned(),
                );
            if let Some(construct) = extension.get("construct") {
                model
                    .get_mut("constructs")
                    .and_then(Value::as_array_mut)
                    .ok_or_else(|| format!("{base}: constructs must be an array"))?
                    .push(construct.clone());
            }
            for operation in extension
                .get("operations")
                .and_then(Value::as_array)
                .into_iter()
                .flatten()
            {
                let owner = operation
                    .get("owner")
                    .and_then(Value::as_str)
                    .ok_or_else(|| "parameter operation must name its owner".to_owned())?;
                let declaration = operation
                    .get("declaration")
                    .ok_or_else(|| "parameter operation must have a declaration".to_owned())?;
                model
                    .get_mut("types")
                    .and_then(Value::as_array_mut)
                    .and_then(|types| {
                        types.iter_mut().find(|record| {
                            record.get("identity").and_then(Value::as_str) == Some(owner)
                        })
                    })
                    .and_then(|record| record.get_mut("operations"))
                    .and_then(Value::as_array_mut)
                    .ok_or_else(|| format!("{base}: operation owner {owner} is absent"))?
                    .push(declaration.clone());
            }
        }
        if base == "examples/checked-handoff/model.semantic-ir.json" {
            let unused = [
                "ix://agent-ix/checked-handoff/Ratio",
                "ix://agent-ix/checked-handoff/Exact",
            ];
            let types = model
                .get_mut("types")
                .and_then(Value::as_array_mut)
                .ok_or_else(|| format!("{base}: types must be an array"))?;
            let before = types.len();
            types.retain(|declaration| {
                !unused
                    .iter()
                    .any(|identity| declaration["identity"] == *identity)
            });
            if before - types.len() != unused.len() {
                return Err(
                    "the parameter base must hold exactly the two unused Rational aliases"
                        .to_owned(),
                );
            }
            let remaining = serde_json::to_string(&model).map_err(|error| error.to_string())?;
            for identity in unused {
                if remaining.contains(&format!("\"{identity}\"")) {
                    return Err(format!(
                        "parameter fixture still references omitted declaration {identity}"
                    ));
                }
            }
        }
        let bytes = serde_json::to_vec(&model).map_err(|error| error.to_string())?;
        fsl_model_intake::package_input([bytes.as_slice()]).map_err(|error| {
            format!("parameter fixture must pass actual outer admission: {error:?}")
        })?;
        std::fs::write(directory.join(output), bytes).map_err(|error| error.to_string())?;
    }
    Ok(())
}

#[test]
fn corpus_operation_parameters() {
    let fixtures = corpus_root().join("operations/parameters");
    let scratch = tempfile::tempdir().expect("parameter request directory");
    for part in ["", "data", "admission"] {
        let source = fixtures.join(part);
        let destination = scratch.path().join(part);
        std::fs::create_dir_all(&destination).expect("parameter data directory");
        for entry in std::fs::read_dir(&source).expect("parameter corpus inputs") {
            let entry = entry.expect("parameter corpus entry");
            if entry.file_type().expect("parameter input type").is_file() {
                std::fs::copy(entry.path(), destination.join(entry.file_name()))
                    .expect("stage authored parameter input");
            }
        }
    }
    stage_parameter_models(scratch.path(), &fixtures, None)
        .unwrap_or_else(|error| panic!("parameter model fixture: {error}"));
    let admission = run_directory(&scratch.path().join("admission"))
        .unwrap_or_else(|error| panic!("parameter model admission: {error}"));
    println!("parameter model admission: {admission}");
    let report = run_directory(scratch.path()).unwrap_or_else(|error| panic!("{error}"));
    println!("{report}");
}

/// Materialize QSL-2041's minimal native-Decimal operation model from the
/// existing checked-handoff fixture and its parameter-only extension
/// `source/<extension>`.
fn stage_original_decimal_parameter_model(
    destination: &Path,
    source: &Path,
    extension: &str,
) -> Result<(), String> {
    stage_parameter_models(destination, source, Some(extension))
}

#[trace(
    "TC-3042",
    "FR-056-AC-66",
    "FR-056-AC-68",
    "FR-056-AC-71",
    "FR-056-AC-72"
)]
#[test]
fn corpus_decimal_model_and_native_parameter_cases() {
    let fixtures = corpus_root().join("operations/parameters/pending/decimal-model");
    for directory in [&fixtures, &fixtures.join("admission")] {
        let report = run_directory(directory)
            .unwrap_or_else(|error| panic!("Decimal parameter corpus: {error}"));
        println!("{report}");
    }

    let original = corpus_root().join("operations/parameters/pending/original-decimal-model");
    for extension in ["workflow.decimal.json", "workflow.native-decimal.json"] {
        let scratch = tempfile::tempdir().expect("original Decimal parameter request directory");
        for name in [
            "decimal.native",
            "decimal.expected.json",
            "decimal.request.json",
        ] {
            std::fs::copy(original.join(name), scratch.path().join(name))
                .unwrap_or_else(|error| panic!("stage original Decimal case {name}: {error}"));
        }
        stage_original_decimal_parameter_model(scratch.path(), &original, extension)
            .unwrap_or_else(|error| {
                panic!("original Decimal parameter model {extension}: {error}")
            });
        let report = run_directory(scratch.path()).unwrap_or_else(|error| {
            panic!("original native Decimal parameter corpus {extension}: {error}")
        });
        println!("{report}");
    }
}

#[test]
fn corpus_temporal() {
    run_area("temporal");
}

#[test]
#[trace("FR-620-AC-17")]
fn corpus_protocol() {
    let mut checked_deadlock = false;
    let report = run_directory_observing(&corpus_root().join("protocol"), |stem, actual| {
        if stem == "staged-saga-deadlock-free" {
            checked_deadlock = true;
            let document = actual
                .analyze_document
                .as_ref()
                .expect("the admitted protocol request returns its analyze document");
            let item = document["items"]
                .as_array()
                .and_then(|items| items.first())
                .expect("the selected protocol deadlock item is retained");
            assert_eq!(item["claim_name"], "PartFlow", "{document}");
            assert_eq!(
                item["record"]["diagnostic"]["cause"], "unbounded-extent",
                "{document}"
            );
        }
    })
    .unwrap_or_else(|error| panic!("{error}"));
    assert!(checked_deadlock, "the deadlock corpus case was executed");
    println!("{report}");
    families::assert_families("protocol", families::PROTOCOL_FAMILIES);
    families::assert_flips("protocol", families::PROTOCOL_FLIPS);
}

#[test]
fn corpus_refinement() {
    run_area("refinement");
}

#[test]
fn corpus_probability() {
    run_area("probability");
}

const ACCEPTING_PROGRAM: &str = include_str!("../fixtures/spine-compile.native");
const RUN_PROGRAM: &str = include_str!("../fixtures/spine-run.native");

fn expectation(verb: &str, exit_code: u8) -> String {
    json!({"verb":verb,"exit_code":exit_code,"category":"success","last_stage":"S4"}).to_string()
}

fn write_case(directory: &Path, name: &str, program: &str, expected: &str) {
    std::fs::write(directory.join(format!("{name}.native")), program).unwrap();
    std::fs::write(directory.join(format!("{name}.expected.json")), expected).unwrap();
}

#[test]
fn corpus_runner_accepts_matching_expectation() {
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "accepting",
        ACCEPTING_PROGRAM,
        &expectation("check", 0),
    );
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");
}

#[test]
fn corpus_runner_detects_exit_code_mismatch() {
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "accepting",
        ACCEPTING_PROGRAM,
        &expectation("check", 10),
    );
    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("accepting.native"), "{error}");
    assert!(error.contains("exit_code expected=10 actual=0"), "{error}");
}

#[test]
fn corpus_runner_detects_code_and_cause_mismatch() {
    let directory = tempfile::tempdir().unwrap();
    let invalid = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.model.complete/v1\";\n";
    write_case(
            directory.path(),
            "refusing",
            invalid,
            &json!({"verb":"check","exit_code":20,"category":"refusal","last_stage":"S3","code":"wrong_code","cause":"wrong_cause"}).to_string(),
        );
    let error = run_directory(directory.path()).unwrap_err();
    assert!(
        error.contains("code expected=wrong_code actual="),
        "{error}"
    );
    assert!(
        error.contains("cause expected=wrong_cause actual="),
        "{error}"
    );
}

#[test]
fn corpus_runner_reads_code_from_run_outcome() {
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "run-refusal",
        RUN_PROGRAM,
        &json!({
            "verb":"run",
            "exit_code":20,
            "category":"refusal",
            "last_stage":"S6a",
            "code":"wrong_code",
            "cause":"wrong_cause"
        })
        .to_string(),
    );
    let request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request":{
            "models":[],
            "program":{"source":{
                "file":"run-refusal.native",
                "authority":"agent-ix",
                "identity":"test:corpus:run-refusal",
                "document":"RunRefusal",
                "formal_revision":1
            }},
            "call":{"function":"nope","arguments":[]}
        }
    });
    std::fs::write(
        directory.path().join("run-refusal.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();

    let error = run_directory(directory.path()).unwrap_err();
    assert!(
        error.contains("code expected=wrong_code actual=missing_declaration"),
        "{error}"
    );
}

#[test]
fn corpus_runner_rejects_request_for_a_different_program() {
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "paired",
        ACCEPTING_PROGRAM,
        &expectation("run", 0),
    );
    let request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request":{
            "models":[],
            "program":{"source":{
                "file":"different.native",
                "authority":"agent-ix",
                "identity":"test:corpus:different",
                "document":"Different",
                "formal_revision":1
            }},
            "call":{"function":"seven","arguments":[]}
        }
    });
    std::fs::write(
        directory.path().join("paired.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();

    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("different.native"), "{error}");
    assert!(
        error.contains("does not point to paired corpus program"),
        "{error}"
    );
}

#[test]
fn corpus_runner_rejects_request_without_a_paired_program() {
    let directory = tempfile::tempdir().unwrap();
    let request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request":{
            "models":[],
            "program":{"source":{
                "file":"missing.native",
                "authority":"agent-ix",
                "identity":"test:corpus:missing",
                "document":"Missing",
                "formal_revision":1
            }},
            "call":{"function":"seven","arguments":[]}
        }
    });
    std::fs::write(
        directory.path().join("orphan.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();

    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("orphan.request.json"), "{error}");
    assert!(error.contains("request has no paired program"), "{error}");
}

#[test]
fn corpus_runner_rejects_program_without_expectation() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("orphan.native"), ACCEPTING_PROGRAM).unwrap();
    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("orphan.native"), "{error}");
    assert!(error.contains("no expectation file"), "{error}");
}

#[test]
fn corpus_runner_rejects_expectation_without_program() {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(
        directory.path().join("orphan.expected.json"),
        expectation("check", 0),
    )
    .unwrap();
    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("orphan.expected.json"), "{error}");
    assert!(error.contains("no program"), "{error}");
}

#[test]
fn corpus_runner_reports_flip_keys() {
    let directory = tempfile::tempdir().unwrap();
    let expected =
        json!({"verb":"check","exit_code":0,"category":"success","last_stage":"S4","flips_with":"QSL-1965"})
            .to_string();
    write_case(directory.path(), "one", ACCEPTING_PROGRAM, &expected);
    write_case(directory.path(), "two", ACCEPTING_PROGRAM, &expected);
    assert_eq!(
        run_directory(directory.path()).unwrap(),
        "flips_with: QSL-1965 (2)"
    );
}

#[test]
fn corpus_runner_executes_all_programs_before_reporting_mismatches() {
    let directory = tempfile::tempdir().unwrap();
    let expected = json!({"verb":"check","exit_code":10,"category":"success","last_stage":"S4","flips_with":"QSL-1965"}).to_string();
    write_case(directory.path(), "one", ACCEPTING_PROGRAM, &expected);
    write_case(directory.path(), "two", ACCEPTING_PROGRAM, &expected);

    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("one.native"), "{error}");
    assert!(error.contains("two.native"), "{error}");
    assert!(error.contains("flips_with: QSL-1965 (2)"), "{error}");
}

#[test]
fn corpus_runner_uses_public_entry_point() {
    use syn::visit::Visit;

    #[derive(Default)]
    struct Calls {
        compile: bool,
        run: bool,
        forbidden: BTreeSet<String>,
    }

    impl<'ast> Visit<'ast> for Calls {
        fn visit_path(&mut self, path: &'ast syn::Path) {
            if let Some(segment) = path.segments.first() {
                if matches!(
                    segment.ident.to_string().as_str(),
                    "fsl_package" | "fsl_semantics" | "fsl_eval"
                ) {
                    self.forbidden.insert(segment.ident.to_string());
                }
            }
            syn::visit::visit_path(self, path);
        }

        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(path) = call.func.as_ref() {
                let segments = path
                    .path
                    .segments
                    .iter()
                    .map(|segment| segment.ident.to_string())
                    .collect::<Vec<_>>();
                if segments
                    == [
                        "fsl_command".to_owned(),
                        "command".to_owned(),
                        "compile".to_owned(),
                    ]
                {
                    self.compile = true;
                }
                if segments
                    == [
                        "fsl_command".to_owned(),
                        "command".to_owned(),
                        "run".to_owned(),
                    ]
                {
                    self.run = true;
                }
            }
            syn::visit::visit_expr_call(self, call);
        }
    }

    let source = include_str!("source_corpus.rs");
    let syntax = syn::parse_file(source).expect("source_corpus.rs must parse as Rust");
    let mut calls = Calls::default();
    calls.visit_file(&syntax);
    assert!(
        calls.forbidden.is_empty(),
        "source corpus code references forbidden crates: {:?}",
        calls.forbidden
    );
    assert!(
        calls.compile,
        "runner must call fsl_command::command::compile"
    );
    assert!(calls.run, "runner must call fsl_command::command::run");
}

#[test]
fn absent_area_is_allowed_but_created_empty_area_is_rejected() {
    assert!(corpus_areas().next().is_some());
    let directory = tempfile::tempdir().unwrap();
    let error = run_directory(directory.path()).unwrap_err();
    assert!(error.contains("no .native programs"), "{error}");
}

fn write_run_request(directory: &Path, stem: &str, function: &str) {
    let request = json!({
        "format":"native-run/2","accounting_policy":"filament.value.accounting/v2",
        "request":{
            "models":[],
            "program":{"source":{
                "file": format!("{stem}.native"),
                "authority":"agent-ix",
                "identity": format!("test:corpus:{stem}"),
                "document":"Run",
                "formal_revision":1
            }},
            "call":{"function":function,"arguments":[]}
        }
    });
    std::fs::write(
        directory.join(format!("{stem}.request.json")),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
}

/// FR-286-AC-1, TC-770: the runner compares the lifecycle outcome's
/// `category` and `last_stage` members, a `null` stage included.
#[test]
#[trace("TC-770", "FR-286-AC-1", "FR-286-AC-5", "FR-286-AC-6")]
fn corpus_runner_compares_category_and_last_stage() {
    // A compiled package reached S4.
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "accepting",
        ACCEPTING_PROGRAM,
        &json!({"verb":"check","exit_code":0,"category":"success","last_stage":"S4"}).to_string(),
    );
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");

    // A refused call stops at S6a.
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "refusal",
        RUN_PROGRAM,
        &json!({"verb":"run","exit_code":20,"category":"refusal","last_stage":"S6a"}).to_string(),
    );
    write_run_request(directory.path(), "refusal", "nope");
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");

    // A wrong stage, a `null` stage and a wrong category are mismatches.
    for (member, wrong) in [
        ("last_stage", json!("S3")),
        ("last_stage", Value::Null),
        ("category", json!("violation")),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let mut expected =
            json!({"verb":"check","exit_code":0,"category":"success","last_stage":"S4"});
        expected[member] = wrong;
        write_case(
            directory.path(),
            "accepting",
            ACCEPTING_PROGRAM,
            &expected.to_string(),
        );
        let error = run_directory(directory.path()).unwrap_err();
        assert!(error.contains(&format!("{member} expected=")), "{error}");
    }
}

/// FR-286-AC-1, TC-770: an outcome that omits `category` or `last_stage` is
/// a mismatch against an expectation naming it, never a silent pass.
#[test]
#[trace("TC-770", "FR-286-AC-1")]
fn corpus_runner_detects_missing_lifecycle_fields() {
    let expected: Expectation = serde_json::from_value(
        json!({"verb":"run","exit_code":0,"category":"success","last_stage":null}),
    )
    .unwrap();
    assert_eq!(expected.last_stage, None);
    for omitted in [
        json!({"verb":"run","exit_code":0,"category":"success"}),
        json!({"verb":"run","exit_code":0,"last_stage":"S6a"}),
    ] {
        assert!(serde_json::from_value::<Expectation>(omitted).is_err());
    }

    let actual = Actual {
        exit_code: 0,
        category: None,
        last_stage: None,
        code: None,
        cause: None,
        result: None,
        analyze_document: None,
    };
    let mismatch =
        mismatch_of(&expected, &actual).expect("members the outcome does not carry are a mismatch");
    assert!(mismatch.contains("category expected=success actual=<not exposed>"));
    assert!(mismatch.contains("last_stage expected=null actual=<not exposed>"));

    let complete = Actual {
        category: Some("success".to_owned()),
        last_stage: Some(None),
        ..actual
    };
    assert_eq!(mismatch_of(&expected, &complete), None);
}

fn mismatch_of(expected: &Expectation, actual: &Actual) -> Option<String> {
    mismatch(Path::new("case.native"), expected, actual)
}

/// FSpec FR-290's negotiation for the analyze corpus cases: one candidate is
/// `supported`, none `unsupported`.
struct OneCandidate;

impl fsl_analyze::analyze::document::Negotiate for OneCandidate {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        use fsl_analyze::analyze::{DispositionDiagnostic, Payload};
        use fsl_route::routing::RouteDisposition;
        match candidates {
            fsl_route::CandidateOutcome::Candidates(set) if set.candidates().len() == 1 => (
                RouteDisposition::Supported(set.candidates()[0].clone()),
                None,
            ),
            _ => (
                RouteDisposition::Unsupported,
                Some(DispositionDiagnostic {
                    code: fsl_route::NegotiationOutcome::UnsupportedRequestedCapability.code(),
                    payload: Payload::Kind(item.kind),
                }),
            ),
        }
    }
}

const LIFECYCLE_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile e = \"filament.temporal.event-position.false-extension/v1\";\n\
    profile f = \"filament.temporal.fixed-sample.false-extension/v1\";\n\
    profile w = \"filament.temporal.timestamped-event.finite-window/v1\";\n\
    profile i = \"filament.temporal.infinite-trace/v1\";\n\
    dimension Time;\n\
    unit s : Time = rational(1, 1);\n\
    unit ms : Time = rational(1, 1000) * s;\n\
    record Reading { level: Int[0, 9]; }\n\
    temporal E using e over (r: Reading) clock \"events\" on origin { eventually[0,2] holds(r.level = 2) }\n\
    temporal S using f over (r: Reading) clock \"sample\" on origin { eventually[0,3] holds(r.level = 2) }\n\
    temporal T using w over (r: Reading) clock \"plant-ms\" on origin { eventually[0,5] holds(r.level > 0) }\n\
    temporal Reaches using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 2) }\n\
    temporal Never using i over (r: Reading) clock \"steps\" on origin { always holds(r.level < 2) }\n";

fn lifecycle_program(stem: &str) -> Value {
    json!({"source": {"file": format!("{stem}.native"), "authority": "agent-ix",
        "identity": format!("test:corpus:{stem}"), "document": "Lifecycle", "formal_revision": 1}})
}

fn level(level: i64) -> Value {
    json!({"sample": {"level": {"integer": level.to_string()}}})
}

fn lifecycle_clocks() -> Value {
    json!({
        "events": {"kind": "event_position", "sequence_authority": "events"},
        "sample": {"kind": "fixed_sample",
            "epoch": {"kind": "integer", "decimal": "0"},
            "period": {"kind": "integer", "decimal": "1"}, "unit": "s"},
        "plant-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"},
    })
}

/// FR-286-AC-1, FR-286-AC-5, TC-770: a clause run, a monitor run and an
/// analyze run each carry `category` and `last_stage`, and the runner
/// compares both for each.
#[test]
#[trace("TC-770", "FR-286-AC-1", "FR-286-AC-5", "FR-286-AC-6")]
fn corpus_runner_compares_lifecycle_members_of_every_command_kind() {
    // An infinite-trace clause whose eventuality is witnessed by the last
    // sample completes successfully at S6a.
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "clause",
        LIFECYCLE_UNIT,
        &json!({"verb":"run","exit_code":0,"category":"success","last_stage":"S6a"}).to_string(),
    );
    let request = json!({"format":"native-run/2","accounting_policy":"filament.value.accounting/v2","request":{
        "models":[], "program": lifecycle_program("clause"), "clocks": lifecycle_clocks(),
        "clause":{"selection":{"temporal":{"name":"Reaches",
            "trace":{"finite":[level(0), level(2)]}}},"observations":{}}}});
    std::fs::write(
        directory.path().join("clause.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");

    // A monitor run whose `Never` clause is violated: violation at S6a.
    let directory = tempfile::tempdir().unwrap();
    write_case(
        directory.path(),
        "monitor",
        LIFECYCLE_UNIT,
        &json!({"verb":"monitor","exit_code":10,"category":"violation","last_stage":"S6a"})
            .to_string(),
    );
    let mut records: Vec<String> = [0, 1, 2, 1]
        .iter()
        .map(|value| json!({"observation": level(*value)}).to_string())
        .collect();
    records.push(json!({"end": true}).to_string());
    std::fs::write(directory.path().join("records.jsonl"), records.join("\n")).unwrap();
    let request = json!({"format":"native-monitor/2","accounting_policy":"filament.value.accounting/v2","request":{
        "models":[], "program": lifecycle_program("monitor"), "clocks": lifecycle_clocks(),
        "clauses":[{"name":"Reaches"},{"name":"Never"}],
        "trace":{"kind":"finite"}, "records":"records.jsonl"}});
    std::fs::write(
        directory.path().join("monitor.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");

    // An analyze run whose claim holds. FR-621 names the in-process engine stage.
    let directory = tempfile::tempdir().unwrap();
    let unit = format!(
        "{}temporal Q using t0 over (c: M::Counter) clock \"model-steps\" on origin {{ always holds(c.value <= 3) }}\n",
        std::str::from_utf8(include_bytes!(
            "../../fsl-conformance/cases/counter-step.native"
        ))
        .unwrap()
    );
    write_case(
        directory.path(),
        "analyze",
        &unit,
        &json!({"verb":"analyze","exit_code":0,"category":"success","last_stage":"S6c"})
            .to_string(),
    );
    std::fs::write(
        directory.path().join("package.json"),
        include_bytes!("../../fsl-conformance/cases/counter-step-package.json"),
    )
    .unwrap();
    std::fs::write(
        directory.path().join("v0.json"),
        include_bytes!("../../fsl-conformance/cases/counter-step-v0.json"),
    )
    .unwrap();
    let request = json!({"format":"native-analyze/2","accounting_policy":"filament.value.accounting/v2","request":{
        "program": {"source": {"file": "analyze.native", "authority": "test",
            "identity": "counter-step", "document": "CounterStep", "formal_revision": 1}},
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "package.json",
            "authority": "test", "identity": "counter-step-package", "document": "Package",
            "formal_revision": 1}}],
        "documents": [{"file": "v0.json"}],
        "items": [{"claim": "Q"}]}});
    std::fs::write(
        directory.path().join("analyze.request.json"),
        serde_json::to_vec(&request).unwrap(),
    )
    .unwrap();
    assert_eq!(run_directory(directory.path()).unwrap(), "flips_with: none");
}

#[path = "source_corpus_collection_contexts.rs"]
mod collection_contexts;

#[path = "source_corpus_families.rs"]
mod families;
