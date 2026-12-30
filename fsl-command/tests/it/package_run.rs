// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-100, FR-945, FR-1039 (TC-3019): a `native-run/1` request that selects a
//! checked package in place of a `program` runs its `call` from the package,
//! under the package's recorded integer-division law (FR-767), with the
//! source removed, and refuses a package that cannot run at stage `request`.

use std::path::Path;

use ix_trace_rs::trace;
use serde_json::{json, Value};

#[path = "../../../tests/support/catalog_bound_mutations.rs"]
pub(crate) mod catalog_bound_mutations;
use catalog_bound_mutations::catalog_refusal_cases;

const FLOOR_HALF: &str = "language \"ix:native\" edition \"1-draft\";\n\
     profile v = \"filament.value.complete/v1\";\n\
     profile d = \"filament.value.integer-division.floor/v1\";\n\
     function half using v(): Integer pure { -7 div 2 }\n\
     function twice using v(a: Int[-7, 7]): Int[-14, 14] pure { a + a }\n";

mod backend_conformance {
    use super::*;
    use filament_eval::ExecutionBackendChoice;
    use fsl_command::command::{self, RunExecution, RunRequest};
    use fsl_eval::execution::{Interpreter, SuppliedBackends};

    #[trace("FR-296-AC-5")]
    #[test]
    fn interpreter_only_routes_never_discard_backend_selection() {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let path = directory.path().join("backend-contract.json");
        let backends = SuppliedBackends {
            jit: Some(&Interpreter),
            aot: Some(&Interpreter),
        };
        let mut outcomes = Vec::new();
        for (route, request) in [
            json!({"models":models.clone(), "program":{"source":source("program.fsl")}, "clause":graph_clause("Low", "a")}),
            json!({"models":models.clone(), "package":{"directory":"handoff"}, "call":{"function":"large", "arguments":[{"parameter":"x", "value":{"type":"integer", "value":"7"}}]}}),
            json!({"models":models.clone(), "program":{"source":source("program.fsl")}, "items":{"selections":[{"call":{"function":"large", "arguments":[{"parameter":"x", "value":{"type":"integer", "value":"7"}}]}}]}}),
            json!({"models":models.clone(), "package":{"directory":"handoff"}, "items":{"selections":[{"call":{"function":"large", "arguments":[{"parameter":"x", "value":{"type":"integer", "value":"7"}}]}}]}}),
        ].into_iter().enumerate() {
            std::fs::write(
                &path,
                serde_json::to_vec(&json!({"format":"native-run/1", "request":request})).unwrap(),
            )
            .unwrap();
            let control = command::run(&mut RunRequest::new(&path, &mut crate::negotiation::Fr290))
                .expect("the interpreter control is an admitted executable request");
            assert_eq!(control.exit_code, 0, "route {route}");
            for backend in [ExecutionBackendChoice::Jit, ExecutionBackendChoice::Aot] {
                let result = command::run(&mut RunRequest {
                    execution: Some(RunExecution::supplied(backend, &backends)),
                    ..RunRequest::new(&path, &mut crate::negotiation::Fr290)
                });
                let code = result.as_ref().map(|result| result.exit_code).unwrap_or_else(|error| error.category().exit_code());
                let refused = matches!(result, Err(ref error)
                    if matches!(error.cause, command::RunCause::SpineRun(ref refusal)
                        if matches!(refusal.as_ref(), fsl_replay::spine::RunRefusal::Unsupported(entry) if entry.backend == backend)));
                outcomes.push((route, backend, code, refused));
            }
        }
        assert_eq!(outcomes.len(), 8);
        assert!(
            outcomes.iter().all(|(_, _, _, refused)| *refused),
            "route 0=clause, 1=package, 2=source batch, 3=package batch; actual exit then typed refusal: {outcomes:?}"
        );
    }
}

mod frame_owners;

pub(super) fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:package-run:{file}"),
        "document": "PackageRun", "formal_revision": 1})
}

/// Compiles `unit` in `directory` to `package.json` and the `handoff`
/// directory, then removes the source.
fn compile(directory: &Path, unit: &str) {
    compile_named(directory, unit, "package-run-unit");
}

pub(super) fn compile_named(directory: &Path, unit: &str, package_name: &str) {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let request = json!({"models": [], "program": {"source": source("unit.native")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": package_name,
            "native_join": {"storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the unit compiles");
    std::fs::remove_file(directory.join("unit.native")).unwrap();
}

fn compile_temporal_package(directory: &Path) -> Value {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile ep = \"filament.temporal.event-position.false-extension/v1\";\n\
        model Config = \"example/config-version\";\n\
        temporal Budgeted using ep over (c: Config::ConfigVersion) clock \"model-steps\" on origin {\n\
          always[0,1] holds(c.versionNumber >= 0)\n\
        }\n";
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    std::fs::write(
        directory.join("model.semantic-ir.json"),
        crate::config_version_spine::spine::DOMAIN_PACKAGE,
    )
    .unwrap();
    let request = json!({"format": "native-compile/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {
            "file": "model.semantic-ir.json", "authority": "agent-ix",
            "identity": "example/config-version", "document": "ConfigVersion",
            "formal_revision": 1}}],
        "program": {"source": source("unit.native")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "test:package-run-unit",
            "native_join": {"storage": 1_u64 << 24}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the temporal package compiles");
    let package: Value =
        serde_json::from_slice(&std::fs::read(directory.join("package.json")).unwrap()).unwrap();
    let bindings = package["temporal_bindings"].as_array().unwrap();
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["clock"]["kind"], "event_position");
    bindings[0]["clock"].clone()
}

/// Runs `request` as a `native-run/1` request in `directory`: the exit code
/// and the result or refusal document.
pub(super) fn run(directory: &Path, request: Value) -> (u8, Value) {
    let path = directory.join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": request})).unwrap(),
    )
    .unwrap();
    match fsl_command::command::run(&mut fsl_command::command::RunRequest::new(
        &path,
        &mut crate::negotiation::Fr290,
    )) {
        Ok(result) => (result.exit_code, result.value.as_value().clone()),
        Err(error) => (error.category().exit_code(), error.value().unwrap()),
    }
}

fn run_with_read_storage_limit(
    directory: &Path,
    request: Value,
    bound: u64,
) -> (u8, Value, Option<Value>) {
    use std::collections::BTreeMap;

    let path = directory.join("read-storage-request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": request})).unwrap(),
    )
    .unwrap();
    let limits = BTreeMap::from([(fsl_foundation::Setting::I2ReadStorageBytes, bound)]);
    let overrides = fsl_command::command::RequestOverrides {
        limits: Some(&limits),
        ..Default::default()
    };
    match fsl_command::command::run(&mut fsl_command::command::RunRequest {
        overrides,
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    }) {
        Ok(result) => (result.exit_code, result.value.as_value().clone(), None),
        Err(error) => {
            let outcome: serde_json::Value = serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                    .unwrap(),
            )
            .unwrap();
            (
                error.category().exit_code(),
                error.value().unwrap(),
                Some(outcome),
            )
        }
    }
}

fn has_read_storage_refusal(value: &Value) -> bool {
    value["details"]["stop"]["setting"] == "i2.read_storage_bytes"
        || value["diagnostics"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|diagnostic| diagnostic["details"]["stop"]["setting"] == "i2.read_storage_bytes")
}

fn read_storage_details(value: &Value) -> &Value {
    if value["details"]["stop"]["setting"] == "i2.read_storage_bytes" {
        &value["details"]
    } else {
        &value["diagnostics"][0]["details"]
    }
}

fn minimum_read_storage_bound(mut is_refused: impl FnMut(u64) -> bool) -> u64 {
    let mut high = 1_u64;
    while is_refused(high) {
        assert!(
            high < 16_777_216,
            "fixture exceeds the published byte default"
        );
        high *= 2;
    }
    let mut low = 0;
    while low + 1 < high {
        let middle = low + (high - low) / 2;
        if is_refused(middle) {
            low = middle;
        } else {
            high = middle;
        }
    }
    high
}

fn assert_read_storage_bound_results(
    directory: &Path,
    request: Value,
    minimum: u64,
    expect_admitted: impl Fn(u8, &Value),
) {
    // A package run and package synthesis keep the catalog category of
    // `stage_limit_exceeded`, exit 22 (FSpec FR-255-AC-51, FR-286-AC-42); only a
    // plan request's reader limit refuses at exit 20 (FSpec FR-805-AC-13).
    for bound in [0, minimum - 1] {
        let (exit, value, outcome) = run_with_read_storage_limit(directory, request.clone(), bound);
        assert_eq!(exit, 22, "{value}");
        assert_eq!(value["stage"], "package_read", "{value}");
        assert_eq!(value["code"], "stage_limit_exceeded", "{value}");
        let details = read_storage_details(&value);
        let stop = &details["stop"];
        assert_eq!(stop["setting"], "i2.read_storage_bytes", "{value}");
        assert_eq!(stop["bound"], bound.to_string(), "{value}");
        assert_eq!(stop["cause"], "storage-limit", "{value}");
        assert_eq!(stop["needed"]["kind"], "exact", "{value}");
        assert_eq!(stop["needed"]["unit"], "bytes", "{value}");
        let needed = stop["needed"]["amount"]
            .as_str()
            .unwrap()
            .parse::<u64>()
            .unwrap();
        assert!(needed > bound, "{value}");
        if bound == minimum - 1 {
            assert_eq!(needed, minimum, "{value}");
        }
        for key in ["kind", "bound", "actual", "setting"] {
            assert!(details.get(key).is_none(), "{details}");
        }
        let outcome = outcome.expect("strict-read refusal outcome document");
        super::cli_contract::assert_outcome_schema(&outcome);
        let diagnostic_details = &outcome["diagnostics"][0]["details"];
        assert_eq!(diagnostic_details, details, "{outcome}");
        if !stop["location"].is_null() {
            assert!(
                stop["location"]
                    .as_str()
                    .is_some_and(|path| path.starts_with('/')),
                "package pointer must remain an RFC 6901 path: {value}"
            );
        }
    }
    let (exit, value, _) = run_with_read_storage_limit(directory, request, minimum);
    assert!(
        !has_read_storage_refusal(&value),
        "exact byte bound: {value}"
    );
    expect_admitted(exit, &value);
}

pub(super) fn names(value: &Value, text: &str) {
    assert!(value.to_string().contains(text), "names {text}: {value}");
}

/// FR-1039-AC-1, FR-100-AC-22, FR-945-AC-1: the package's recorded `floor`
/// law evaluates `-7 div 2` to `-4` from the file and from the handoff
/// directory with the source removed, the result echoing the selection;
/// `integer_division` beside `package`, `program` beside `package`, and a
/// request with neither selection refuse at the request.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-100-AC-22")]
#[trace("TC-2625", "FR-945-AC-1")]
fn a_package_only_call_runs_under_the_recorded_law_without_source() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let call = json!({"function": "half", "arguments": []});
    for package in [
        json!({"file": "package.json"}),
        json!({"directory": "handoff"}),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": [], "package": package, "call": call}),
        );
        assert_eq!(exit, 0, "{value}");
        assert_eq!(
            value["outcome"]["value"],
            json!({"type":"integer", "value":"-4"}),
            "{value}"
        );
        assert_eq!(value["package"], package, "{value}");
        assert!(value.get("source").is_none(), "{value}");
    }
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "twice", "arguments": [{"parameter": "a", "value": {"type":"integer","value":"-7"}}]}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["outcome"]["value"],
        json!({"type":"integer", "value":"-14"}),
        "{value}"
    );

    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "absent.json"},
            "integer_division": "floor", "call": call}),
    );
    assert_eq!(exit, 20, "{value}");
    names(&value, "integer_division");
    assert!(!value.to_string().contains("absent.json"), "{value}");
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "program": {"source": source("unit.native")}, "call": call}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    names(&value, "program");
    let (exit, value) = run(directory.path(), json!({"models": [], "call": call}));
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    names(&value, "program");
}

/// FR-255-AC-51: package-run and package synthesis each charge the checked
/// package's measured strict-read heap bytes to the caller's named setting.
#[test]
#[trace("TC-721", "TC-3300", "FR-255-AC-51", "FR-286-AC-42")]
fn package_run_and_synthesis_honor_exact_strict_read_storage_bounds() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);

    let package_run = json!({"models": [], "package": {"file": "package.json"},
        "call": {"function": "half", "arguments": []}});
    let run_minimum = minimum_read_storage_bound(|bound| {
        let (_, value, _) =
            run_with_read_storage_limit(directory.path(), package_run.clone(), bound);
        has_read_storage_refusal(&value)
    });
    assert!(run_minimum > 0);
    assert_read_storage_bound_results(directory.path(), package_run, run_minimum, |exit, value| {
        assert_eq!(exit, 0, "{value}");
        assert_eq!(value["outcome"]["value"]["value"], "-4", "{value}");
    });

    let synthesis = json!({"models": [], "package": {"file": "package.json"},
        "synthesis": {"declaration": "missing"}});
    let synthesis_minimum = minimum_read_storage_bound(|bound| {
        let (_, value, _) = run_with_read_storage_limit(directory.path(), synthesis.clone(), bound);
        has_read_storage_refusal(&value)
    });
    assert!(synthesis_minimum > 0);
    assert_read_storage_bound_results(
        directory.path(),
        synthesis,
        synthesis_minimum,
        |exit, value| {
            assert!(
                !has_read_storage_refusal(value),
                "the strict read was admitted before synthesis validation: {exit} {value}"
            );
        },
    );
}

/// FR-110-AC-16: analyze package admission uses the request catalog when it
/// validates the handoff package's lock selections.
#[test]
#[trace("FR-110-AC-16", "TC-3217")]
fn package_analyze_rejects_an_unknown_law_at_its_lock_row() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let path = directory.path().join("handoff/checked-package.json");
    let mut package: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let original = package.clone();
    let selections = package["lock"]["definition_selections"]
        .as_array_mut()
        .expect("definition selections");
    let (index, row) = selections
        .iter_mut()
        .enumerate()
        .find(|(_, row)| {
            row["identity"] == fsl_replay::DefinitionRole::IntegerDivisionFloor.identity()
        })
        .expect("floor law row");
    row["identity"] = "filament.value.integer-division.ceiling/v1".into();
    std::fs::write(&path, serde_json::to_vec(&package).unwrap()).unwrap();
    let request_path = directory.path().join("analyze.json");
    std::fs::write(
        &request_path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": {
            "models": [], "documents": [], "package": {"directory": "handoff"},
            "items": []
        }}))
        .unwrap(),
    )
    .unwrap();

    std::fs::write(&path, serde_json::to_vec(&original).unwrap()).unwrap();
    fsl_command::command::analyze(
        &request_path,
        &mut crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect("unchanged floor package admits on the analyze route");
    std::fs::write(&path, serde_json::to_vec(&package).unwrap()).unwrap();

    let error = fsl_command::command::analyze(
        &request_path,
        &mut crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect_err("unknown package law must be refused before item settlement");
    assert_eq!(error.category().exit_code(), 20);
    let refusal = error.value().expect("a refusal document");
    assert_eq!(refusal["code"], "unknown_profile", "{refusal}");
    assert_eq!(refusal["cause"], "unsupported-selection", "{refusal}");
    assert_eq!(
        refusal["details"]["path"],
        format!("/lock/definition_selections/{index}"),
        "{refusal}"
    );
    for case in catalog_refusal_cases(&original, index) {
        std::fs::write(&path, serde_json::to_vec(&case.package).unwrap()).unwrap();
        let error = fsl_command::command::analyze(
            &request_path,
            &mut crate::negotiation::Fr290,
            &filament_exact::Cancel::new(),
        )
        .expect_err("mutated law row must be refused before item settlement");
        assert_eq!(error.category().exit_code(), 20);
        let refusal = error.value().expect("a refusal document");
        assert_eq!(refusal["code"], case.code, "{refusal}");
        assert_eq!(refusal["cause"], case.cause, "{refusal}");
        let path = refusal["details"]["path"].as_str().expect("refusal path");
        assert!(
            path.ends_with(&case.path),
            "expected {} in {path}",
            case.path
        );
    }
}

/// FR-110-AC-16: file and handoff package execution use the supplied
/// definition catalog when validating the lock, preserving the offending row.
#[test]
#[trace("FR-110-AC-16", "TC-3217")]
fn package_run_rejects_an_unknown_law_at_its_lock_row() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let path = directory.path().join("package.json");
    let mut package: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let original = package.clone();
    for package in [
        json!({"file": "package.json"}),
        json!({"directory": "handoff"}),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": [], "package": package,
                "call": {"function": "half", "arguments": []}}),
        );
        assert_eq!(exit, 0, "unchanged floor package must admit: {value}");
    }
    let selections = package["lock"]["definition_selections"]
        .as_array_mut()
        .expect("definition selections");
    let (index, row) = selections
        .iter_mut()
        .enumerate()
        .find(|(_, row)| {
            row["identity"] == fsl_replay::DefinitionRole::IntegerDivisionFloor.identity()
        })
        .expect("floor law row");
    row["identity"] = "filament.value.integer-division.ceiling/v1".into();
    let mutated = serde_json::to_vec(&package).unwrap();
    std::fs::write(&path, &mutated).unwrap();
    std::fs::write(
        directory.path().join("handoff/checked-package.json"),
        &mutated,
    )
    .unwrap();

    for (package, path_prefix) in [
        (json!({"file": "package.json"}), "/request/package"),
        (json!({"directory": "handoff"}), ""),
    ] {
        let (exit, refusal) = run(
            directory.path(),
            json!({"models": [], "package": package,
                "call": {"function": "half", "arguments": []}}),
        );
        assert_eq!(exit, 20, "{refusal}");
        assert_eq!(refusal["code"], "unknown_profile", "{refusal}");
        assert_eq!(refusal["cause"], "unsupported-selection", "{refusal}");
        assert_eq!(
            refusal["details"]["path"],
            format!("{path_prefix}/lock/definition_selections/{index}"),
            "{refusal}"
        );
    }

    for case in catalog_refusal_cases(&original, index) {
        let bytes = serde_json::to_vec(&case.package).unwrap();
        std::fs::write(&path, &bytes).unwrap();
        std::fs::write(
            directory.path().join("handoff/checked-package.json"),
            &bytes,
        )
        .unwrap();
        for (package, path_prefix) in [
            (json!({"file": "package.json"}), "/request/package"),
            (json!({"directory": "handoff"}), ""),
        ] {
            let (exit, refusal) = run(
                directory.path(),
                json!({"models": [], "package": package,
                    "call": {"function": "half", "arguments": []}}),
            );
            assert_eq!(exit, 20, "{refusal}");
            assert_eq!(refusal["code"], case.code, "{refusal}");
            assert_eq!(refusal["cause"], case.cause, "{refusal}");
            let expected_path = if case.path == "/operation/laws/0/definition" {
                case.path.as_str().to_owned()
            } else {
                format!("{path_prefix}{}", case.path)
            };
            let path = refusal["details"]["path"].as_str().expect("refusal path");
            assert!(
                path.ends_with(&expected_path),
                "expected {expected_path} in {path}"
            );
        }
    }
}

/// FR-1039: native-run's multi-selection wrapper executes each package call
/// from the checked artifact after the source used to produce it is removed.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
fn package_call_items_run_from_the_checked_artifact_without_source() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"directory": "handoff"},
        "items": {"selections": [
            {"call": {"function": "half", "arguments": []}},
            {"call": {"function": "twice", "arguments": [
                {"parameter": "a", "value": {"type":"integer","value":"-7"}}
            ]}}
        ]}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["items"][0]["result"]["outcome"]["value"],
        json!({"type":"integer", "value":"-4"}),
        "{value}"
    );
    assert_eq!(
        value["items"][1]["result"]["outcome"]["value"],
        json!({"type":"integer", "value":"-14"}),
        "{value}"
    );
}

/// FR-1039: a package request with two run members refuses before package reads.
#[test]
#[trace("TC-3019", "FR-1039-AC-2")]
fn package_synthesis_conflicts_with_a_call_before_package_read() {
    let directory = tempfile::tempdir().unwrap();
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "absent.json"},
            "synthesis": {"declaration": "Pick"},
            "call": {"function": "half", "arguments": []}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    names(&value, "synthesis");
    names(&value, "mutually exclusive");
    assert!(!value.to_string().contains("absent.json"), "{value}");
}

/// FR-1015: export over a checked package uses the request's exact source
/// identity/version pair and does not need the source file to remain present.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-1039-AC-4")]
fn package_export_uses_its_explicit_source_package_without_source_reads() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let source_package = json!({"identity": "recorded:package-run-unit", "version": "7"});
    let (exit, value) = run(
        directory.path(),
        json!({"models": [],
            "package": {"file": "package.json", "source_package": source_package},
            "export": {"profile": "filament.output.tla2/v1",
                "obligations": ["not-a-claim"], "minimum_fidelity": "any"}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["export"]["package"]["source_package"], source_package,
        "{value}"
    );
    assert!(value.get("source").is_none(), "{value}");
}

/// FR-1015: package export requires explicit source metadata before the
/// package path is read; checked-package/v2 does not retain formal_revision.
/// The request is admitted before its observer, so an observer with no
/// backend (`apalache`) or one whose tool may be absent (`tlc`) leaves the
/// request refusal unchanged.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-1039-AC-4")]
#[trace("TC-3020", "FR-1015-AC-10")]
fn package_export_without_source_package_refuses_before_package_read() {
    for observer in [None, Some("apalache"), Some("tlc")] {
        let directory = tempfile::tempdir().unwrap();
        let mut export = json!({"profile": "filament.output.tla2/v1",
            "obligations": ["not-a-claim"]});
        if let Some(observer) = observer {
            export["observer"] = json!(observer);
        }
        let (exit, value) = run(
            directory.path(),
            json!({"models": [], "package": {"file": "absent.json"}, "export": export}),
        );
        assert_eq!(exit, 20, "{observer:?}: {value}");
        assert_eq!(value["stage"], "request", "{value}");
        names(&value, "missing-member");
        names(&value, "/request/package/source_package");
        assert!(!value.to_string().contains("absent.json"), "{value}");
        assert!(
            !value.to_string().contains("unsupported_projection"),
            "{value}"
        );
    }
}

/// FR-1015: package export reports a malformed source identity/version pair
/// as a typed request refusal before the checked-package path is read.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-1039-AC-4")]
fn package_export_with_malformed_source_package_refuses_before_package_read() {
    let directory = tempfile::tempdir().unwrap();
    for (source_package, cause, path) in [
        (
            json!(null),
            "wrong-value-kind",
            "/request/package/source_package",
        ),
        (
            json!("not-an-object"),
            "wrong-value-kind",
            "/request/package/source_package",
        ),
        (
            json!({"identity": 42, "version": "7"}),
            "wrong-value-kind",
            "/request/package/source_package/identity",
        ),
        (
            json!({"identity": "recorded:package-run-unit", "version": false}),
            "wrong-value-kind",
            "/request/package/source_package/version",
        ),
        (
            json!({"identity": "recorded:package-run-unit"}),
            "missing-member",
            "/request/package/source_package/version",
        ),
        (
            json!({"identity": "", "version": "7"}),
            "invalid-value",
            "/request/package/source_package/identity",
        ),
        (
            json!({"identity": "recorded:package-run-unit", "version": ""}),
            "invalid-value",
            "/request/package/source_package/version",
        ),
        (
            json!({"identity": "recorded:package-run-unit", "version": "7", "digest": "sha256:abc"}),
            "unknown-member",
            "/request/package/source_package/digest",
        ),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": [],
                "package": {"file": "absent.json", "source_package": source_package},
                "export": {"profile": "filament.output.tla2/v1",
                    "obligations": ["not-a-claim"]}}),
        );
        assert_eq!(exit, 20, "{value}");
        assert_eq!(value["stage"], "request", "{value}");
        names(&value, cause);
        names(&value, path);
        assert!(!value.to_string().contains("absent.json"), "{value}");
    }
}

/// FR-650: the package owner admits a call snapshot and runs without looking
/// for the source that produced the checked artifact.
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
fn package_call_snapshot_is_admitted_by_the_v2_package_owner() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    std::fs::write(
        directory.path().join("snapshot.json"),
        json!({"format": "filament.state.snapshot/v1",
            "identity": {"authority": "test", "identity": "package-call-snapshot"},
            "observation": "current",
            "anchor": {"kind": "initialization", "name": "start"},
            "populations": []})
        .to_string(),
    )
    .unwrap();
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "half", "arguments": [], "snapshot": "snapshot.json"}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["outcome"]["value"],
        json!({"type":"integer", "value":"-4"}),
        "{value}"
    );
    assert!(value.get("source").is_none(), "{value}");
}

/// FR-931-AC-11/12: source TL atoms use one precedence-aware printer over
/// checked expressions, retain the `holds(...)` wrapper, and use alias-free
/// declaration identities for calls and enum literals.
#[test]
#[trace("FR-931-AC-11", "FR-931-AC-12")]
fn source_tl_labels_use_checked_precedence_and_alias_free_declaration_keys() {
    let directory = tempfile::tempdir().unwrap();
    let mut unit = crate::config_version_spine::spine::unit_text();
    unit = unit.replace(
        "profile v = \"filament.model.complete/v1\";",
        "profile v = \"filament.model.complete/v1\";\n\
         profile inf = \"filament.temporal.infinite-trace/v1\";\n\
         import \"test/lib\" as library;",
    );
    unit.push_str(
        "enum Mode { On, Off }\n\
         record Pair { left: Integer; right: Integer; }\n\
         temporal Canonical using inf over (x: Config::ConfigVersion) clock \"model-steps\" on origin { once[0,2] (holds(if library::positive(2) then Mode::On = Mode::On else Mode::Off = Mode::Off) and holds(Pair{left: 1, right: 2} = Pair{left: 1, right: 2}) and holds(x.versionNumber <= 2)) }\n",
    );
    std::fs::write(directory.path().join("unit.native"), &unit).unwrap();
    std::fs::write(
        directory.path().join("library.native"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function positive using v(n: Int[0, 1000]): Boolean pure { n > 0 }\n",
    )
    .unwrap();
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        crate::config_version_spine::spine::DOMAIN_PACKAGE,
    )
    .unwrap();

    let request = json!({"models": [{"format": "semantic-ir/2.0.0", "source": {
        "file": "model.semantic-ir.json", "authority": "agent-ix",
        "identity": "example/config-version", "document": "ConfigVersion",
        "formal_revision": 1}}],
        "libraries": [{"identity":"test/lib", "source":source("library.native")}],
        "program": {"source": source("unit.native")},
        "tl_lowering": {"clause": "Canonical"}});
    let (exit, value) = run(directory.path(), request.clone());
    assert_eq!(exit, 0, "{value}");
    let atom = value["tl_lowering"]["atoms"]["p0"]
        .as_str()
        .expect("the atom has canonical checked text");
    assert_eq!(
        atom,
        "holds(if ix://test/lib/positive(2) then ix://test:package-run:unit.native/Mode::On = ix://test:package-run:unit.native/Mode::On else ix://test:package-run:unit.native/Mode::Off = ix://test:package-run:unit.native/Mode::Off)",
        "{value}"
    );
    assert_eq!(
        value["tl_lowering"]["atoms"]["p1"],
        "holds(ix://test:package-run:unit.native/Pair { left: 1, right: 2 } = ix://test:package-run:unit.native/Pair { left: 1, right: 2 })",
        "{value}"
    );
    assert_eq!(
        value["tl_lowering"]["atoms"]["p2"], "holds(x.versionNumber <= 2)",
        "{value}"
    );

    let renamed_unit = unit
        .replace("model Config =", "model C =")
        .replace("Config::", "C::")
        .replace("as library", "as math")
        .replace("library::", "math::");
    std::fs::write(directory.path().join("unit.native"), renamed_unit).unwrap();
    let (renamed_exit, renamed) = run(directory.path(), request);
    assert_eq!(renamed_exit, 0, "{renamed}");
    assert_eq!(
        renamed["tl_lowering"]["atoms"],
        value["tl_lowering"]["atoms"]
    );
}

/// FR-100 "Request-file preparation for the driver": preparing a package
/// request performs no call, and the prepared package call runs to the same
/// value as `run`.
#[test]
#[trace("TC-3019", "FR-100-AC-22")]
fn a_prepared_package_call_runs_through_its_executor() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let path = directory.path().join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": {"models": [],
            "package": {"file": "package.json"},
            "call": {"function": "half", "arguments": []}}}))
        .unwrap(),
    )
    .unwrap();
    let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
        limits: fsl_command::command::RunLimits::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap_or_else(|error| panic!("the package request prepares: {error}"));
    let fsl_command::command::PreparedRun::Package(prepared) = prepared else {
        panic!("a package request prepares a package call");
    };
    let result = fsl_command::command::execute_package_run(*prepared).expect("the call runs");
    assert_eq!(result.exit_code, 0);
    assert_eq!(
        result.value.as_value()["outcome"]["value"],
        json!({"type":"integer", "value":"-4"}),
        "{}",
        result.value
    );
}

#[test]
#[trace("TC-721", "FR-255-AC-81")]
fn source_and_package_runs_resolve_the_same_live_occurrence_setting() {
    use fsl_command::command::{self, RequestOverrides, RunRequest};
    use fsl_foundation::Setting;
    use std::collections::BTreeMap;

    let directory = tempfile::tempdir().unwrap();
    let seven = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function seven using v(): Integer pure { 7 }\n";
    compile(directory.path(), seven);
    std::fs::write(directory.path().join("unit.native"), seven).unwrap();
    let path = directory.path().join("run.json");
    for (route, selection) in [
        ("program", json!({"source": source("unit.native")})),
        ("package", json!({"file": "package.json"})),
    ] {
        let mut request = json!({"format":"native-run/1","request":{
            "models": [], "call":{"function":"seven","arguments":[]}
        }});
        request["request"][route] = selection;
        std::fs::write(&path, request.to_string()).unwrap();
        for bound in [None, Some(1), Some(0)] {
            let limits = BTreeMap::from_iter(bound.map(|bound| (Setting::EvaluationLiveOccurrences, bound)));
            let result = command::run(&mut RunRequest {
                overrides: RequestOverrides { limits: Some(&limits), ..Default::default() },
                ..RunRequest::new(&path, &mut crate::negotiation::Fr290)
            }).unwrap_or_else(|error| panic!("{route}, bound {bound:?}: {error}"));
            let outcome = &result.value.as_value()["outcome"];
            if bound == Some(0) {
                assert_eq!(result.exit_code, 22, "{route}, bound {bound:?}: {outcome}");
                assert_eq!(outcome, &json!({
                    "kind":"incomplete","limit":"live-frames","value":"0",
                    "setting":"evaluation.live_occurrences"
                }), "{route}, bound {bound:?}");
                let lifecycle = result.outcome.as_ref()
                    .expect("the evaluator preserves its lifecycle outcome");
                let bytes = fsl_command::outcome_format::outcome_document_bytes(lifecycle).unwrap();
                let document: Value = serde_json::from_slice(&bytes).unwrap();
                assert_eq!(document["result"]["limit"], json!({
                    "kind":"live-frames","bound":"0","counter":"1",
                    "field":"evaluation.live_occurrences","setting":"evaluation.live_occurrences"
                }), "{route}, bound {bound:?}: {document}");
            } else {
                assert_eq!(result.exit_code, 0, "{route}, bound {bound:?}: {outcome}");
                assert_eq!(outcome["value"], json!({"type":"integer","value":"7"}), "{route}, bound {bound:?}");
            }
        }
    }
}

/// FR-531-AC-65/66/67: the production package-run route propagates its
/// already-charged native ledger into the package model input before exact
/// temporal source attribution reads the admitted use-location graph.
#[test]
#[trace("TC-1331", "FR-531-AC-65", "FR-531-AC-66", "FR-531-AC-67")]
fn package_temporal_run_uses_the_prepared_caller_budget_for_source_attribution() {
    let directory = tempfile::tempdir().unwrap();
    let clock = compile_temporal_package(directory.path());
    let snapshot = |identity: &str, version: &str| {
        json!({"format": "filament.state.snapshot/v1",
            "identity": {"authority": "agent-ix", "identity": identity},
            "observation": "current",
            "anchor": {"kind": "handler", "name": "validate"},
            "model": {"identity": "example/config-version"},
            "populations": [{"population": "ix://example/config-version/config_history",
                "complete": true, "objects": [{"key": "child",
                    "type": "ix://example/config-version/ConfigVersion",
                    "fields": {"versionNumber": {"integer": version},
                        "parent": {"absent": {}}}}]}]})
    };
    for (file, identity, version) in [
        ("first.json", "test:package-run:first", "1"),
        ("second.json", "test:package-run:second", "2"),
    ] {
        std::fs::write(
            directory.path().join(file),
            serde_json::to_vec(&snapshot(identity, version)).unwrap(),
        )
        .unwrap();
    }
    let (exit, value) = run(
        directory.path(),
        json!({"models": [{"format": "semantic-ir/2.0.0", "source": {
            "file": "model.semantic-ir.json", "authority": "agent-ix",
            "identity": "example/config-version", "document": "ConfigVersion",
            "formal_revision": 1}}],
            "package": {"directory": "handoff"},
            "sources": [source("unit.native")],
            "clause": {"selection": {"temporal": {
                "name": "Budgeted",
                "trace": {"progressed": {
                    "positions": ["first", "second"],
                    "progress": {"watermark": 1, "completeness": {"complete": {"through": 1}},
                        "scope": "closed", "execution": "closed"},
                    "lower_boundary": "authoritative-origin",
                    "binding": {"profile": "filament.temporal.event-position.false-extension/v1",
                        "clock": "model-steps", "parameters": clock}}},
                "over": {"reference": {"population": "ix://example/config-version/config_history",
                    "key": "child"}}}},
                "observations": {"first": "first.json", "second": "second.json"}}}),
    );
    assert_eq!(exit, 0, "{value}");
    assert!(value.to_string().contains("versionNumber >= 0"), "{value}");
}

/// FR-945-AC-2: a function the package does not declare refuses
/// `missing_declaration` at stage `call`.
#[test]
#[trace("TC-2625", "FR-945-AC-2")]
fn a_package_call_names_a_declared_function() {
    let directory = tempfile::tempdir().unwrap();
    compile(directory.path(), FLOOR_HALF);
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "missing", "arguments": []}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "call", "{value}");
    assert_eq!(value["code"], "missing_declaration", "{value}");
}

/// FR-1039-AC-3: a missing file, a non-v2 document, a package the strict
/// reader refuses and a `models` entry the package records no selection of
/// each refuse at stage `request`, exit 20, with no fallback to source.
#[test]
#[trace("TC-3019", "FR-1039-AC-3")]
fn a_package_that_cannot_run_refuses_at_the_request() {
    let directory = tempfile::tempdir().unwrap();
    crate::config_version_spine::spine::write(
        directory.path(),
        crate::config_version_spine::Case::Healthy,
    )
    .unwrap();
    compile(directory.path(), FLOOR_HALF);
    let mut wire: Value =
        serde_json::from_slice(&std::fs::read(directory.path().join("package.json")).unwrap())
            .unwrap();
    wire["contract_version"] = json!("filament.checked-package/v1");
    std::fs::write(directory.path().join("v1.json"), wire.to_string()).unwrap();
    wire["contract_version"] = json!("filament.checked-package/v2");
    wire["unexpected"] = json!(true);
    std::fs::write(directory.path().join("extra.json"), wire.to_string()).unwrap();
    let call = json!({"function": "half", "arguments": []});
    let spine_entry = json!([{"format": "semantic-ir/2.0.0",
        "source": source("spine-model.semantic-ir.json")}]);
    for (file, models, code, locus) in [
        ("absent.json", json!([]), "invalid-request", "absent.json"),
        (
            "v1.json",
            json!([]),
            "unsupported-wire",
            "/request/package/contract_version",
        ),
        (
            "extra.json",
            json!([]),
            "invalid_package",
            "/request/package",
        ),
        (
            "package.json",
            spine_entry,
            "invalid-request",
            "/request/models/0",
        ),
    ] {
        let (exit, value) = run(
            directory.path(),
            json!({"models": models, "package": {"file": file}, "call": call}),
        );
        assert_eq!(exit, 20, "{file}: {value}");
        assert_eq!(value["stage"], "request", "{file}: {value}");
        names(&value, code);
        names(&value, locus);
    }
}

/// The public source and source-free handoff calls preserve source enum
/// arguments, canonical enum results and ordered comparison.
#[test]
#[trace("FR-531-AC-50", "FR-1039-AC-1")]
fn source_enum_package_calls_match_source_canonical_values_without_source() {
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        enum Status { READY, DONE }\n\
        ordered enum Level { LOW, MID, HIGH }\n\
        function ready using v(): Status pure { Status::READY }\n\
        function echo using v(s: Status): Status pure { s }\n\
        function later using v(): Boolean pure { Level::LOW < Level::HIGH }\n";
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"), UNIT).unwrap();
    let request = |call: Value| {
        json!({"models": [],
        "program": {"source": source("unit.native")}, "call": call})
    };
    let ready = json!({"function":"ready", "arguments":[]});
    let (exit, original) = run(directory.path(), request(ready.clone()));
    assert_eq!(exit, 0, "{original}");
    let enum_value = original["outcome"]["value"].clone();
    assert_eq!(enum_value["type"], "enum", "{original}");
    assert_eq!(enum_value["member"], "READY", "{original}");
    let echo = json!({"function":"echo", "arguments":[
        {"parameter":"s", "value": enum_value}]});
    let later = json!({"function":"later", "arguments":[]});
    let mut expected = Vec::new();
    for call in [ready, echo, later] {
        let (exit, value) = run(directory.path(), request(call.clone()));
        assert_eq!(exit, 0, "{value}");
        expected.push((call, value["outcome"]["value"].clone()));
    }
    assert_eq!(expected[1].1, expected[0].1);
    assert_eq!(expected[2].1, json!({"type":"boolean", "value":true}));
    let selected_source = source("unit.native");
    // The source command compiles under its actual identity label. Select
    // that same package for the handoff instead of this file's other fixture name.
    compile_named(
        directory.path(),
        UNIT,
        selected_source["identity"]
            .as_str()
            .expect("source identity label"),
    );
    assert!(!directory.path().join("unit.native").exists());
    for (call, canonical) in expected {
        let (exit, value) = run(
            directory.path(),
            json!({"models":[],
            "package":{"directory":"handoff"}, "call":call}),
        );
        assert_eq!(exit, 0, "{value}");
        assert_eq!(value["outcome"]["value"], canonical, "{value}");
        assert!(value.get("source").is_none(), "{value}");
    }
}

/// FSpec FR-154 "Unit bounds": a call run from a checked package refuses a
/// record argument beyond the field's bound as the call over the source does.
#[test]
#[trace("TC-1702", "FR-650-AC-25")]
fn a_package_call_refuses_a_record_argument_beyond_its_unit_bound() {
    let directory = tempfile::tempdir().unwrap();
    let origin = |identity: &str| {
        json!({"generated": {"generatorIdentity": identity, "generatorVersion": "1.0.0",
            "inputIdentities": [identity]}})
    };
    let mut model: Value = serde_json::from_slice(include_bytes!(
        "../../../tests/fixtures/spine-model.semantic-ir.json"
    ))
    .unwrap();
    model["constructs"].as_array_mut().unwrap().push(json!({
        "kind": {"module": "acme/orders", "name": "value_record"},
        "moduleVersion": "1.0.0",
        "construct": {"identity": "none", "shape": "record", "members": {},
            "meaning": "filament.meaning.model.record-value-type/v1"}
    }));
    let delay = "ix://acme/orders/Delay";
    let maximum = "ix://acme/orders/Delay/max";
    let span = "ix://acme/orders/Span";
    let field = "ix://acme/orders/Span/d";
    let types = model["types"].as_array_mut().unwrap();
    types.push(
        json!({"identity": delay, "displayName": "Delay", "kind": "alias",
        "target": "ix://filament/unit/ms", "roles": [], "origin": origin(delay),
        "extensions": [], "unknownPolicy": "reject",
        "constraints": [{"identity": maximum, "keyword": "max", "operands": {"value": "3"},
            "appliesTo": delay, "diagnosticCode": "bound.max", "origin": origin(maximum)}]}),
    );
    types.push(json!({"identity": span, "displayName": "Span",
        "kind": {"module": "acme/orders", "name": "value_record"},
        "roles": [], "origin": origin(span), "extensions": [], "unknownPolicy": "reject",
        "constraints": [], "supertypes": [], "operations": [],
        "fields": [{"identity": field, "name": "d", "typeRef": delay, "presence": "required",
            "nullable": false, "defaultKind": "none",
            "multiplicity": {"lower": 1, "upper": 1, "ordered": false, "unique": false},
            "origin": origin(field)}]}));
    std::fs::write(
        directory.path().join("model.semantic-ir.json"),
        serde_json::to_vec(&model).unwrap(),
    )
    .unwrap();
    let models = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "model.semantic-ir.json", "authority": "agent-ix",
        "identity": "acme/orders", "document": "Orders", "formal_revision": 1}}]);
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.model.complete/v1\";\n\
         model M = \"acme/orders\";\n\
         dimension Time;\nunit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         function span using v(r: M::Span): Boolean pure { true }\n\
         \
         function make using v(): M::Span pure { M::Span { d: 3 ms } }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let compile = directory.path().join("compile.json");
    std::fs::write(
        &compile,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": {
            "models": models, "program": {"source": source("unit.native")},
            "output": {"package": "package.json"},
            "handoff": {"directory": "handoff", "package_name": "package-run-unit",
                "native_join": {"storage": 1_u64 << 24}}}}))
        .unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the unit compiles");

    for (selected, from) in [
        ("program", json!({"source": source("unit.native")})),
        ("package", json!({"directory": "handoff"})),
    ] {
        let run_call = |call: Value| {
            let mut request = json!({"models": models, "call": call});
            request[selected] = from.clone();
            run(directory.path(), request)
        };
        // The value the route's own `make` writes, at the magnitude asked.
        let (_, made) = run_call(json!({"function": "make", "arguments": []}));
        let made = made["outcome"]["value"].clone();
        let call = |magnitude: &str| {
            let mut value = made.clone();
            value["fields"][0]["value"]["numerator"] = json!(magnitude);
            json!({"function": "span", "arguments": [{"parameter": "r", "value": value}]})
        };
        let (exit, admitted) = run_call(call("3"));
        assert_eq!(exit, 0, "{selected} {admitted}");
        let (exit, refused) = run_call(call("4"));
        assert_eq!(exit, 20, "{selected} {refused}");
        assert_eq!(refused["code"], "invalid_runtime_input", "{refused}");
        assert_eq!(refused["cause"], "invalid-value", "{refused}");
        assert_eq!(
            refused["details"],
            json!({"position": 0, "path": "/fields/0/value", "constraint": maximum,
                "keyword": "max", "bound": "3"}),
            "{selected} {refused}"
        );
        // Without its domain packages the compiled package does not load, so
        // no call runs unchecked.
        if selected == "package" {
            let (exit, value) = run(
                directory.path(),
                json!({"models": [], "package": from, "call": call("4")}),
            );
            assert_eq!(exit, 20, "{value}");
            assert_eq!(value["stage"], "request", "{value}");
        }
    }
}

// FR-1039-AC-14 to AC-17: the state-clause, function, temporal and items
// members run over a package, and the outcome equals the source route's.

const GRAPH_MODEL: &str = "language \"ix:native\" edition \"1-draft\";
domain \"example/graph\";
object Node { rank: Int[0, 9]; relationship next: Node [0, 1]; }
population nodes: Node;
";

/// `Low` holds of a node of rank below 2, `Origin` of a node of rank 0 by an
/// implication; `large` is a Boolean function.
const GRAPH_PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";
profile P = \"filament.model.complete/v1\";
profile v = \"filament.value.complete/v1\";
model M = \"example/graph\";
invariant Low using P on M::Node at current { self.rank < 2 }
invariant Origin using P on M::Node at current { self.rank = 0 implies self.rank < 1 }
invariant Twin using P on M::Node at current { self.rank = 0 implies self.rank < 1 }
invariant Guarded using P on M::Node at current { self.rank > 5 implies (self.rank = 0 implies self.rank < 1) }
invariant Every using P on M::Node at current { forall(n in M::nodes : n.rank < 2) }
invariant EveryTwin using P on M::Node at current { forall(n in M::nodes : n.rank < 2) }
invariant Forward using P on M::Node at current { exists(n in M::nodes : n.rank = 2 and reaches(self, n, next)) }
function large using v(x: Int[0, 9]): Boolean pure { x > 4 }
function high using v(n: M::Node): Boolean pure { deref(n).rank > 1 }
";

/// The `nodes` snapshot: `a -> b -> c`, with ranks 0, 1 and 2.
fn graph_snapshot() -> Value {
    let node = |key: &str, rank: &str| {
        json!({"key": key, "type": "ix://example/graph/Node",
            "fields": {"rank": {"integer": rank}}})
    };
    let end = |key: &str| json!({"population": "ix://example/graph/nodes", "key": key});
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "agent-ix", "identity": "test:graph:current"},
        "observation": "current",
        "anchor": {"kind": "handler", "name": "validate"},
        "model": {"identity": "example/graph"},
        "populations": [{
            "population": "ix://example/graph/nodes",
            "complete": true,
            "objects": [node("a", "0"), node("b", "1"), node("c", "2")],
        }],
        "relationships": [{
            "relationship": "ix://example/graph/relationship/Node-next-Node",
            "complete": true,
            "instances": [
                {"source": end("a"), "target": end("b")},
                {"source": end("b"), "target": end("c")},
            ],
        }],
    })
}

/// Writes the graph model unit, program and snapshot, and compiles the
/// program to `package.json` and the `handoff` directory under the source
/// route's package name. The program source stays until a test removes it.
pub(super) fn compile_graph(directory: &Path) -> Value {
    std::fs::write(directory.join("graph.fsl"), GRAPH_MODEL).unwrap();
    std::fs::write(directory.join("program.fsl"), GRAPH_PROGRAM).unwrap();
    std::fs::create_dir_all(directory.join("data")).unwrap();
    std::fs::write(
        directory.join("data/current.json"),
        serde_json::to_vec(&graph_snapshot()).unwrap(),
    )
    .unwrap();
    let models = json!([{"format": "native-model-unit/1", "source": source("graph.fsl")}]);
    let request = json!({"format": "native-compile/1", "request": {
        "models": models, "program": {"source": source("program.fsl")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "test:package-run:program.fsl",
            "native_join": {"storage": 1_u64 << 24}}}});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the graph unit compiles");
    models
}

/// The same `members` over the program source and then, with the program
/// source removed, over the handoff directory.
fn from_source_then_package(
    directory: &Path,
    models: &Value,
    members: Value,
) -> ((u8, Value), (u8, Value)) {
    let request = |selected: &str, from: Value| {
        let mut request = members.clone();
        request["models"] = models.clone();
        request[selected] = from;
        request
    };
    let from_source = run(
        directory,
        request("program", json!({"source": source("program.fsl")})),
    );
    std::fs::remove_file(directory.join("program.fsl")).unwrap();
    let from_package = run(
        directory,
        request("package", json!({"directory": "handoff"})),
    );
    (from_source, from_package)
}

#[cfg(feature = "test-support")]
#[test]
fn ordinary_closed_sample_uses_tl_from_source_and_package() {
    use fsl_eval::temporal::with_closed_sample_tl_probe;

    let directory = tempfile::tempdir().unwrap();
    let unit = r#"
language "ix:native" edition "1-draft";
profile ep = "filament.temporal.event-position.false-extension/v1";
profile v = "filament.value.complete/v1";
record Level { valueLevel: String; }
temporal Sample using ep over (r: Level) clock "events" on origin {
    eventually[0,0] holds(convert<Integer>(r.valueLevel) >= 3)
}
temporal Wider using ep over (r: Level) clock "events" on origin {
    eventually[0,1] holds(convert<Integer>(r.valueLevel) >= 3)
}
record Counter { countValue: Int[0, 9]; }
temporal Diagnostic using ep over (r: Counter) clock "events" on origin {
    eventually[0,0] holds(r.countValue >= 3)
}
"#;
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let clocks = json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    let compile_path = directory.path().join("compile.json");
    std::fs::write(
        &compile_path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": {
            "models": [], "program": {"source": source("unit.native")}, "clocks": clocks,
            "output": {"package": "package.json"},
            "handoff": {"directory": "handoff", "package_name": "closed-sample",
                "native_join": {"storage": 1_u64 << 24}}
        }})).unwrap(),
    ).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the sample clause compiles in linked mode");

    let mut source_dispositions = Vec::new();
    for (owner, program) in [
        ("program", json!({"source": source("unit.native")})),
        ("package", json!({"directory": "handoff"})),
    ] {
        if owner == "package" {
            std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        }
        let request = |name: &str, sample: &str| {
            let mut request = json!({
                "models": [],
                "clause": {"selection": {"temporal": {
                    "name": name,
                    "trace": {"finite": [{"sample": {
                        "valueLevel": {"kind": "string", "text": sample}
                    }}]}
                }}, "observations": {}}
            });
            request[owner] = program.clone();
            if owner == "program" {
                request["clocks"] = clocks.clone();
            }
            request
        };
        for (index, (sample, code, verdict, expected_attempts)) in [
            ("5", 0, "holds", 1),
            ("1", 10, "violated", 1),
            ("x", 10, "undefined", 0),
        ].into_iter().enumerate()
        {
            let ((actual, evidence), probe) = with_closed_sample_tl_probe(false, || {
                run(directory.path(), request("Sample", sample))
            });
            assert_eq!(actual, code, "{owner} {sample}: {evidence}");
            assert_eq!(probe.attempts, expected_attempts, "{owner} {sample}: {evidence}");
            assert!(probe.fault.is_none(), "{owner} {sample}: {probe:?}");
            let disposition = &evidence["disposition"];
            let temporal = &disposition["temporal"];
            assert_eq!(temporal["kind"], verdict, "{owner}: {evidence}");
            assert_eq!(disposition["truth"], code == 0, "{owner}: {evidence}");
            assert_eq!(evidence["basis"], "closed-scope", "{owner}: {evidence}");
            if code == 10 {
                let counterexample = &temporal["counterexample"];
                assert_eq!(temporal["position"], 0, "{owner}: {evidence}");
                assert_eq!(counterexample["trace_position"], 0, "{owner}: {evidence}");
                assert_eq!(counterexample["prefix"], json!([{"sample": "0"}]));
                assert_eq!(counterexample["loop"], json!([]));
                if verdict == "undefined" {
                    assert_eq!(counterexample["kind"]["type"], "undefined-evaluation");
                    assert_eq!(counterexample["kind"]["cause"], "malformed-number");
                    assert_eq!(disposition["outcome"]["reason"], "malformed-number");
                    assert_eq!(disposition["outcome"]["detail"]["scalar_index"], "0");
                } else {
                    assert_eq!(counterexample["kind"], "formula");
                }
            }
            if owner == "program" {
                source_dispositions.push(disposition.clone());
            } else {
                assert_eq!(disposition, &source_dispositions[index], "{owner}: {evidence}");
            }
        }
        let ((code, output), probe) = with_closed_sample_tl_probe(true, || {
            run(directory.path(), request("Sample", "5"))
        });
        assert_eq!(code, 30, "{owner}: {output}");
        assert_eq!(probe.attempts, 1, "{owner}: {output}");
        let fault = probe.fault.expect("the selected evaluator returns a typed fault");
        assert_eq!(fault.stage(), "eval.temporal");
        assert_eq!(fault.invariant(), "closed-sample-tl-unavailable");
        let disposition = &output["disposition"];
        let (stage, invariant) = if owner == "program" {
            ("FR-330", "trace-subject-temporal-evaluation")
        } else {
            (fault.stage(), fault.invariant())
        };
        assert_eq!(disposition["internal_fault"], json!({
            "stage": stage, "invariant": invariant,
        }), "{owner}: {output}");
        assert!(disposition.get("temporal").is_none(), "{owner}: {output}");
        assert!(disposition.get("truth").is_none(), "{owner}: {output}");
        let ((code, output), probe) = with_closed_sample_tl_probe(true, || {
            run(directory.path(), request("Wider", "5"))
        });
        assert_eq!(code, 0, "{owner}: {output}");
        assert_eq!(probe.attempts, 0, "{owner}: {output}");
        assert!(probe.fault.is_none(), "{owner}: {probe:?}");
        assert_eq!(output["disposition"]["temporal"]["kind"], "holds");
    }

    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let diagnostic = json!({
        "models": [],
        "program": {"source": source("unit.native")},
        "clocks": clocks,
        "tl_lowering": {"clause": "Diagnostic", "cross_evaluate": {
            "trace": {"finite": [{"sample": {
                "countValue": {"integer": "5"}
            }}]}
        }}
    });
    let ((code, comparison), probe) =
        with_closed_sample_tl_probe(true, || run(directory.path(), diagnostic));
    assert_eq!(code, 0, "{comparison}");
    assert_eq!(probe.attempts, 0, "{comparison}");
    assert!(probe.fault.is_none(), "{probe:?}");
    assert_eq!(comparison["tl_lowering"]["cross_evaluation"]["agree"], true);
}

pub(super) fn graph_clause(name: &str, key: &str) -> Value {
    json!({"selection": {"clause": {"name": name, "observation": "current",
        "self": {"population": "ix://example/graph/nodes", "key": key},
        "anchor": {"kind": "handler", "name": "validate"}}},
        "observations": {"current": "data/current.json"}})
}

/// FR-1039-AC-14: a state clause over a snapshot runs from the package and
/// writes the source route's report, in both verdicts.
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_state_clause_over_a_package_equals_the_source_report() {
    for (name, key, holds) in [
        ("Low", "a", true),
        ("Low", "c", false),
        ("Origin", "c", true),
        ("Origin", "a", true),
        ("Twin", "a", true),
        ("Twin", "c", true),
        ("Guarded", "a", true),
        ("Guarded", "c", true),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let (from_source, from_package) = from_source_then_package(
            directory.path(),
            &models,
            json!({"clause": graph_clause(name, key)}),
        );
        assert_eq!(from_source.0, if holds { 0 } else { 10 }, "{from_source:?}");
        assert_eq!(from_package, from_source, "{name} over {key}");
    }
}

/// FR-1039-AC-14: a `forall` clause refuted at node `c` exits 10 with the
/// same report, deciding quantifier and witness, from the package as from the
/// source, also when a second clause carries the same expression.
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_forall_clause_over_a_package_equals_the_source_report() {
    for name in ["Every", "EveryTwin"] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let (from_source, from_package) = from_source_then_package(
            directory.path(),
            &models,
            json!({"clause": graph_clause(name, "a")}),
        );
        assert_eq!(from_source.0, 10, "{from_source:?}");
        assert_eq!(from_package, from_source, "{name}");
    }
}

/// FR-1039-AC-14: an invariant on an object the program itself declares reads
/// the object's fields from the package as it does from the source, for a
/// violated and for a satisfied state.
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_state_clause_on_an_inline_object_over_a_package_equals_the_source_report() {
    const PROGRAM: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile P = \"filament.model.complete/v1\";\n\
        object Requirement {\n\
          verified: Boolean;\n\
          testRefs: Sequence<String>;\n\
          population requirements;\n\
        }\n\
        invariant HasTest using P on Requirement at current {\n\
          self.verified implies size(self.testRefs) > 0\n\
        }\n";
    let clause = json!({"selection": {"clause": {"name": "HasTest", "observation": "current",
        "self": {"population": "requirements", "key": "FR-001"},
        "anchor": {"kind": "handler", "name": "validate"}}},
        "observations": {"current": "current.json"}});
    for (tests, exit) in [
        (json!([]), 10),
        (json!([{"kind": "string", "text": "TC-1"}]), 0),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path();
        std::fs::write(path.join("program.fsl"), PROGRAM).unwrap();
        let snapshot = json!({"format": "filament.state.snapshot/v1",
            "identity": {"authority": "agent-ix", "identity": "example:current"},
            "observation": "current", "anchor": {"kind": "handler", "name": "validate"},
            "populations": [{"population": "requirements", "complete": true, "objects": [
                {"key": "FR-001", "type": "Requirement", "fields": {
                    "verified": {"boolean": true}, "testRefs": {"sequence": tests}}}]}]});
        std::fs::write(path.join("current.json"), snapshot.to_string()).unwrap();
        let request = json!({"format": "native-compile/1", "request": {
            "models": [], "program": {"source": source("program.fsl")},
            "handoff": {"directory": "handoff", "package_name": "test:package-run:program.fsl",
                "native_join": {"storage": 1_u64 << 24}}}});
        std::fs::write(path.join("compile.json"), request.to_string()).unwrap();
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(
            &path.join("compile.json"),
        ))
        .map(|_| ())
        .expect("the inline object unit compiles");
        let (from_source, from_package) =
            from_source_then_package(path, &json!([]), json!({"clause": clause}));
        assert_eq!(from_source.0, exit, "{from_source:?}");
        assert_eq!(from_package, from_source);
    }
}

/// FR-1039-AC-18: package `reaches` preserves the source verdict and witness.
#[test]
#[trace("TC-3019", "FR-1039-AC-18")]
fn a_state_clause_reading_reaches_over_a_package_equals_the_source_report() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let (from_source, from_package) = from_source_then_package(
        directory.path(),
        &models,
        json!({"clause": graph_clause("Forward", "a")}),
    );
    assert_eq!(from_source.0, 0, "{from_source:?}");
    assert_eq!(from_source.1["disposition"]["truth"], true);
    assert_eq!(from_source.1["witness"]["deciding_element"]["object_identity"], "c");
    assert_eq!(from_package, from_source);
}
/// FR-1039-AC-14: a `{file}` selection builds no model world and refuses.
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_state_clause_over_a_package_file_requires_a_directory() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let (exit, value) = run(
        directory.path(),
        json!({"models": models, "package": {"file": "package.json"},
            "clause": graph_clause("Low", "a")}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert_eq!(
        value["details"],
        json!({"member": "clause", "requires": "directory"}),
        "{value}"
    );
}

const RETENTION_UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    profile r = \"ext.retention\";\n\
    retention Audit { subject: \"audit\", days: 30 }\n\
    function Small using v(n: Int[0, 9]): Boolean pure { n <= 9 }\n";

fn retention_entry() -> Value {
    json!([{"authority": "agent-ix", "identity": "ext.retention", "file": "retention.json"}])
}

/// Writes the `ext.retention` definition and compiles `RETENTION_UNIT` with
/// it to `package.json` and a handoff, as QSL-4212 does for generate.
fn compile_retention(directory: &Path) {
    std::fs::write(
        directory.join("retention.json"),
        json!({
            "grammar_schema": {"productions": [
                {"keyword": "retention", "clauses": ["subject", "days"]}]},
            "typed_node_schema": {"nodes": [
                {"keyword": "retention", "node_kind": "retention", "clauses": [
                    {"name": "subject", "type": "Text"},
                    {"name": "days", "type": "Int[1, 3650]"}]}]}
        })
        .to_string(),
    )
    .unwrap();
    std::fs::write(directory.join("unit.native"), RETENTION_UNIT).unwrap();
    let request = json!({"models": [], "program": {"source": source("unit.native")},
        "extensions": retention_entry(),
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "package-run-retention",
            "native_join": {"storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the retention unit compiles");
}

fn small_call() -> Value {
    json!({"function": "Small", "arguments": [
        {"parameter": "n", "value": {"type": "integer", "value": "4"}}]})
}

/// FR-660-AC-10: a `native-run/1` call over `package` `{file}` reads an
/// extension-form package against the definition its `extensions` member
/// supplies; an absent entry or an unreadable file refuses as before.
#[test]
#[trace("FR-660-AC-10")]
fn a_package_call_reads_an_extension_form_against_the_supplied_definition() {
    let directory = tempfile::tempdir().unwrap();
    compile_retention(directory.path());
    let package = json!({"file": "package.json"});

    let (exit, absent) = run(
        directory.path(),
        json!({"models": [], "package": package, "call": small_call()}),
    );
    assert_eq!(exit, 20, "{absent}");
    assert!(absent.to_string().contains("invalid_package"), "{absent}");

    let (exit, gone) = run(
        directory.path(),
        json!({"models": [], "package": package, "call": small_call(),
            "extensions": [{"authority": "agent-ix", "identity": "ext.retention",
                "file": "gone.json"}]}),
    );
    assert_eq!(exit, 20, "{gone}");
    let text = gone.to_string();
    assert!(
        text.contains("io-error") && text.contains("gone.json"),
        "{gone}"
    );

    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": package, "call": small_call(),
            "extensions": retention_entry()}),
    );
    assert_eq!(exit, 0, "{value}");
    assert_eq!(
        value["outcome"]["value"],
        json!({"type": "boolean", "value": true}),
        "{value}"
    );
}

/// FR-1039-AC-15: a Boolean function claim runs from the package and writes
/// the source route's report.
#[test]
#[trace("TC-3019", "FR-1039-AC-15")]
fn a_function_claim_over_a_package_equals_the_source_report() {
    for (value, exit) in [("7", 0), ("2", 10)] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let clause = json!({"selection": {"function": {"name": "large",
            "arguments": [{"parameter": "x", "value": {"type": "integer", "value": value}}],
            "snapshot": "current"}},
            "observations": {"current": "data/current.json"}});
        let (from_source, from_package) =
            from_source_then_package(directory.path(), &models, json!({"clause": clause}));
        assert_eq!(from_source.0, exit, "{from_source:?}");
        assert_eq!(from_package, from_source, "large({value})");
    }
}

/// FR-1039-AC-16: an `items` request over a package reads the package once
/// and writes the source route's items document.
#[test]
#[trace("TC-3019", "FR-1039-AC-16")]
fn items_over_a_package_equal_the_source_items_document() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let selection = |name: &str, key: &str| {
        json!({"clause": {"name": name, "observation": "current",
            "self": {"population": "ix://example/graph/nodes", "key": key},
            "anchor": {"kind": "handler", "name": "validate"}}})
    };
    let items = json!({"items": {"selections": [
        selection("Low", "a"),
        selection("Low", "c"),
        {"function": {"name": "large",
            "arguments": [{"parameter": "x", "value": {"type": "integer", "value": "7"}}],
            "snapshot": "current"}},
        {"call": {"function": "large",
            "arguments": [{"parameter": "x", "value": {"type": "integer", "value": "3"}}]}},
    ], "observations": {"current": "data/current.json"}}});
    let before = fsl_command::command::package_admissions();
    let (from_source, from_package) = from_source_then_package(directory.path(), &models, items);
    assert_eq!(
        from_source.1["items"].as_array().unwrap().len(),
        4,
        "{from_source:?}"
    );
    // The package is read once for four selections.
    assert_eq!(fsl_command::command::package_admissions() - before, 1);
    // A package call echoes the selected package, as FR-1039-AC-1 has it; the
    // source route's call result names no package. Every other member is equal.
    let mut from_package = from_package;
    let echoed = from_package
        .1
        .pointer_mut("/items/3/result")
        .and_then(|result| result.as_object_mut())
        .and_then(|result| result.remove("package"));
    assert_eq!(
        echoed,
        Some(json!({"directory": "handoff"})),
        "{from_package:?}"
    );
    // A package selection has no program source to name.
    let mut expected = from_source;
    assert!(expected.1["source"].is_object(), "{expected:?}");
    assert!(from_package.1["source"].is_null(), "{from_package:?}");
    expected.1["source"] = Value::Null;
    let program = expected
        .1
        .pointer_mut("/items/3/result")
        .and_then(|result| result.as_object_mut())
        .and_then(|result| result.remove("source"));
    assert!(
        program.is_some(),
        "the source call result names its program: {expected:?}"
    );
    assert_eq!(from_package, expected);
}

/// FR-1039-AC-17: an empty trace or a loop-less lasso refuses as the source
/// route refuses it, not as unimplemented.
#[test]
#[trace("TC-3019", "FR-1039-AC-17")]
fn an_empty_trace_over_a_package_refuses_as_the_source_does() {
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        profile m = \"filament.model.complete/v1\";\n\
        profile t = \"filament.temporal.infinite-trace/v1\";\n\
        model Config = \"example/config-version\";\n\
        record Counter { level: Int[0, 9]; }\n\
        temporal Settles using t over (c: Counter) clock \"steps\" on each (q: Counter) \
        { eventually always not holds(c.level = 0) }\n";
    for trace in [
        json!({"finite": []}),
        json!({"lasso": {"prefix": [], "loop": []}}),
    ] {
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("model.semantic-ir.json"),
            crate::config_version_spine::spine::DOMAIN_PACKAGE,
        )
        .unwrap();
        std::fs::write(directory.path().join("program.fsl"), unit).unwrap();
        let models = json!([{"format": "semantic-ir/2.0.0", "source": {
            "file": "model.semantic-ir.json", "authority": "agent-ix",
            "identity": "example/config-version", "document": "ConfigVersion",
            "formal_revision": 1}}]);
        let request = json!({"format": "native-compile/1", "request": {
            "models": models, "program": {"source": source("program.fsl")},
            "output": {"package": "package.json"},
            "handoff": {"directory": "handoff", "package_name": "test:package-run:program.fsl",
                "native_join": {"storage": 1_u64 << 24}}}});
        let path = directory.path().join("compile.json");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .expect("the record unit compiles");
        let clause = json!({"selection": {"temporal": {"name": "Settles", "trace": trace}},
            "observations": {}});
        let (from_source, from_package) =
            from_source_then_package(directory.path(), &models, json!({"clause": clause}));
        assert_eq!(from_source.0, 20, "{trace}: {from_source:?}");
        assert!(
            !from_package.1.to_string().contains("not implemented"),
            "{from_package:?}"
        );
        // A checked package holds no source, so its refusal names the clause
        // and no source region; every other member equals the source's.
        let mut expected = from_source.clone();
        let region = expected
            .1
            .pointer_mut("/disposition/refusal")
            .and_then(|refusal| refusal.as_object_mut())
            .and_then(|refusal| refusal.remove("locus"));
        assert!(
            region.is_some(),
            "the source refusal carries a region: {from_source:?}"
        );
        assert_eq!(from_package, expected, "{trace}");
    }
}

/// FR-1039-AC-20: both routes settle the same selected model test.
#[test]
#[trace("FR-1039-AC-20")]
fn a_model_based_test_over_a_package_matches_source() {
    for initialization in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        if initialization {
            let mut snapshot = graph_snapshot();
            snapshot["anchor"] = json!({"kind": "initialization", "name": "start"});
            std::fs::write(directory.path().join("data/current.json"),
                serde_json::to_vec(&snapshot).unwrap()).unwrap();
        }
        let (from_source, from_package) = from_source_then_package(
            directory.path(),
            &models,
            json!({"model_based_test": {"clause": "Origin", "seed": 1, "max_cases": 1,
                "max_trace_length": 2, "initial": "data/current.json"}}),
        );
        assert_eq!(from_source.0, if initialization { 0 } else { 20 }, "{from_source:?}");
        if initialization {
            assert_eq!(from_source.1["model_based_test"]["result"], "tested", "{from_source:?}");
            assert_eq!(from_source.1["model_based_test"]["cases"]["generated"], 1, "{from_source:?}");
            assert_eq!(from_source.1["model_based_test"]["checking"], "not-checked", "{from_source:?}");
        }
        assert_eq!(from_package, from_source);
    }
}

#[test]
#[trace("FR-1039-AC-20")]
fn model_based_test_selection_is_checked_before_initial_snapshot_io() {
    for selection in [
        json!({"clause": "Origin", "seed": 1, "max_cases": 1, "max_trace_length": 2}),
        json!({"clause": "absent", "seed": 1, "max_cases": 1,
            "max_trace_length": 2, "initial": "missing.json"}),
        json!({"clause": "large", "seed": 1, "max_cases": 1,
            "max_value_bits": 4, "initial": "missing.json"}),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let (from_source, from_package) = from_source_then_package(
            directory.path(), &models, json!({"model_based_test": selection}),
        );
        assert_eq!(from_source.0, 20, "{from_source:?}");
        assert_eq!(from_source.1["code"], "invalid_runtime_input", "{from_source:?}");
        assert_eq!(from_package, from_source);
    }
}

/// FR-1039-AC-21: a compiled package carries its (here empty) type-invariant
/// table, so a `value_invariants` item over it is decided and writes an empty
/// items document; the source route writes the same items.
#[test]
#[trace("TC-3019", "FR-1039-AC-21")]
fn a_value_invariants_item_over_a_compiled_package_writes_an_empty_items_document() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let items = json!({"items": {"selections": [
        {"value_invariants": {"snapshot": "current"}},
    ], "observations": {"current": "data/current.json"}}});
    let (from_source, from_package) = from_source_then_package(directory.path(), &models, items);
    assert_ne!(
        from_source.1["code"], "unknown_required_feature",
        "{from_source:?}"
    );
    assert_eq!(from_source.0, 0, "{from_source:?}");
    assert_eq!(from_package.0, 0, "{from_package:?}");
    assert_eq!(
        from_package.1["format"], "native-run-items/1",
        "{from_package:?}"
    );
    assert_eq!(from_package.1["items"], json!([]), "{from_package:?}");
    assert_eq!(
        from_package.1["items"], from_source.1["items"],
        "the package route writes the source route's items"
    );
    assert_eq!(from_package.1["selections"], from_source.1["selections"]);
}

/// A missing selected plan document is located before runtime input reads.
#[test]
#[trace("FR-1039-AC-20")]
fn a_verification_plan_over_a_package_locates_a_missing_document() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let (exit, value) = run(
        directory.path(),
        json!({"models": models, "package": {"directory": "handoff"},
            "verification_plan": {"universe_snapshot": "data/current.json",
                "document": {"file": "plan.json"}, "max_trace_length": 8}}),
    );
    assert_ne!(exit, 0, "{value}");
    assert_eq!(value["code"], "io-error", "{value}");
    assert!(value.to_string().contains("/request/verification_plan/document"), "{value}");
}

/// FR-1039-AC-15: each argument form a function selection reads (a bare
/// canonical integer, a typed integer, an object reference, an object absent
/// from the snapshot, a name the function does not declare) writes the
/// report the source route writes.
#[test]
#[trace("TC-3019", "FR-1039-AC-15")]
fn function_claim_arguments_over_a_package_equal_the_source_report() {
    let node = |identity: &str| {
        json!({"type": "reference",
            "universe": {"package": "example/graph",
                "path": ["model", "object_type", "ix://example/graph/Node"], "ordinal": 0},
            "object_type": {"owner_effective_type": null, "original": {
                "package": "example/graph", "node": "ix://example/graph/Node"}},
            "identity": identity})
    };
    let cases = [
        ("large", "x", json!(7)),
        ("large", "x", json!({"type": "integer", "value": "7"})),
        ("large", "y", json!({"type": "integer", "value": "7"})),
        ("high", "n", node("63")),
        ("high", "n", node("61")),
        ("high", "n", node("6d697373696e67")),
        (
            "high",
            "n",
            json!({"reference": {"population": "ix://example/graph/nodes", "key": "c"}}),
        ),
    ];
    for (function, parameter, value) in cases {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let clause = json!({"selection": {"function": {"name": function,
            "arguments": [{"parameter": parameter, "value": value}],
            "snapshot": "current"}},
            "observations": {"current": "data/current.json"}});
        let (from_source, from_package) =
            from_source_then_package(directory.path(), &models, json!({"clause": clause}));
        assert_eq!(
            from_package, from_source,
            "{function}({parameter}: {value})"
        );
    }
}

/// FR-1039-AC-16: a function item expanded from a population selector binds
/// each object of the population over a package, as the source route does,
/// and the items document is the same whatever order the selections run in.
#[test]
#[trace("TC-3019", "FR-1039-AC-16")]
fn population_expanded_function_items_over_a_package_equal_the_source_items() {
    let function = |name: &str, argument: Value| {
        json!({"function": {"name": name,
            "arguments": [{"parameter": if name == "large" { "x" } else { "n" }, "value": argument}],
            "snapshot": "current"}})
    };
    let each = json!({"each": {"population": "ix://example/graph/nodes"}});
    let seven = json!({"type": "integer", "value": "7"});
    let observations = json!({"current": "data/current.json"});
    let mut documents = Vec::new();
    for selections in [
        vec![
            function("high", each.clone()),
            function("large", seven.clone()),
        ],
        vec![
            function("large", seven.clone()),
            function("high", each.clone()),
        ],
    ] {
        let directory = tempfile::tempdir().unwrap();
        let models = compile_graph(directory.path());
        let items = json!({"items": {"selections": selections, "observations": observations}});
        let (mut from_source, from_package) =
            from_source_then_package(directory.path(), &models, items);
        assert_eq!(
            from_source.1["items"].as_array().unwrap().len(),
            4,
            "{from_source:?}"
        );
        from_source.1["source"] = Value::Null;
        assert_eq!(from_package, from_source);
        documents.push(from_package);
    }
    // The same selections in either order report the same results.
    let mut first: Vec<_> = documents[0].1["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["result"].clone())
        .collect();
    let mut second: Vec<_> = documents[1].1["items"]
        .as_array()
        .unwrap()
        .iter()
        .map(|item| item["result"].clone())
        .collect();
    first.sort_by_key(ToString::to_string);
    second.sort_by_key(ToString::to_string);
    assert_eq!(first, second);
}

/// FR-1039-AC-15: a snapshot FR-106 refuses gives a function claim the
/// source route's `SnapshotAdmission` report.
#[test]
#[trace("TC-3019", "FR-1039-AC-15")]
fn a_function_claim_over_a_refused_snapshot_equals_the_source_report() {
    let directory = tempfile::tempdir().unwrap();
    let models = compile_graph(directory.path());
    let mut snapshot = graph_snapshot();
    snapshot["model"] = json!({"identity": "example/other"});
    std::fs::write(
        directory.path().join("data/current.json"),
        serde_json::to_vec(&snapshot).unwrap(),
    )
    .unwrap();
    let clause = json!({"selection": {"function": {"name": "large",
        "arguments": [{"parameter": "x", "value": {"type": "integer", "value": "7"}}],
        "snapshot": "current"}},
        "observations": {"current": "data/current.json"}});
    let (from_source, from_package) =
        from_source_then_package(directory.path(), &models, json!({"clause": clause}));
    assert_eq!(
        from_source.1["disposition"]["stage"], "admit",
        "{from_source:?}"
    );
    assert_eq!(from_package, from_source);
}

/// The ConfigVersion spine unit (`post VersionAdvances` on `attemptUpdate`,
/// two invariants) and its documents for `case`, compiled to a package
/// beside the source.
fn compile_config_version(
    directory: &Path,
    case: crate::config_version_spine::cases::Case,
) -> Value {
    compile_config_version_with_model(directory, case, |_| {})
}

fn compile_config_version_with_model(
    directory: &Path,
    case: crate::config_version_spine::cases::Case,
    update: impl FnOnce(&Path),
) -> Value {
    use crate::config_version_spine::{cases::Case, spine};
    spine::write(directory, Case::Healthy).unwrap();
    spine::write(directory, case).unwrap();
    std::fs::rename(
        directory.join("spine-unit.native"),
        directory.join("program.fsl"),
    )
    .unwrap();
    update(&directory.join("spine-model.semantic-ir.json"));
    let models = json!([{"format": "semantic-ir/2.0.0", "source": {
        "file": "spine-model.semantic-ir.json", "authority": "agent-ix",
        "identity": "example/config-version", "document": "ConfigVersion",
        "formal_revision": 1}}]);
    let request = json!({"format": "native-compile/1", "request": {
        "models": models, "program": {"source": source("program.fsl")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": "test:package-run:program.fsl",
            "native_join": {"storage": 1_u64 << 24}}}});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the ConfigVersion unit compiles");
    models
}

/// `selection` run over the ConfigVersion documents of `case`, from the source
/// and then from the package.
fn config_version_clause(
    directory: &Path,
    case: crate::config_version_spine::cases::Case,
    selection: Value,
) -> ((u8, Value), (u8, Value)) {
    let models = compile_config_version(directory, case);
    let clause = json!({"selection": selection, "observations": {
        "current": "spine-snapshot.json", "call": "spine-invocation.json",
        "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}});
    from_source_then_package(directory, &models, json!({"clause": clause}))
}

/// FR-1039-AC-14: a postcondition over an invocation (plain `Clause`, reading
/// the pre and the post snapshot) writes the source route's report, for each
/// verdict the update cases produce.
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_postcondition_over_an_invocation_equals_the_source_report() {
    use crate::config_version_spine::cases::Case;
    for case in [
        Case::Unchanged,
        Case::Advanced,
        Case::Changed,
        Case::ForbiddenParent,
    ] {
        let directory = tempfile::tempdir().unwrap();
        let (from_source, from_package) = config_version_clause(
            directory.path(),
            case,
            json!({"clause": {"name": "VersionAdvances", "observation": "call"}}),
        );
        assert_eq!(from_package, from_source, "{case:?}");
    }
}

/// FR-1039-AC-14: a `context` selection over an invocation writes the source
/// route's report (here the missing-name report: the unit declares no
/// state-machine invariant).
#[test]
#[trace("TC-3019", "FR-1039-AC-14")]
fn a_context_selection_over_an_invocation_equals_the_source_report() {
    use crate::config_version_spine::cases::Case;
    for side in ["pre", "post"] {
        let directory = tempfile::tempdir().unwrap();
        let (from_source, from_package) = config_version_clause(
            directory.path(),
            Case::Advanced,
            json!({"context": {"name": "NoSuchInvariant", "invocation": "call", "side": side}}),
        );
        assert_eq!(from_package, from_source, "{side}: {from_source:?}");
    }
}

#[test]
#[trace("TC-3019", "FR-1039-AC-19")]
fn a_frame_run_over_a_handoff_equals_the_source_report() {
    use crate::config_version_spine::cases::Case;
    for (case, name, wanted_exit) in [
        (Case::Advanced, "Config::ConfigVersion::attemptUpdate", 0),
        (Case::ForbiddenParent, "Config::ConfigVersion::attemptUpdate", 10),
        (Case::Advanced, "Nope::ConfigVersion::attemptUpdate", 20),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let (source, package) = config_version_clause(
            directory.path(), case,
            json!({"frame": {"operation": name, "invocation": "call"}}),
        );
        assert_eq!(source.0, wanted_exit, "{source:?}");
        assert_eq!(package, source, "{case:?}, {name}");
        if wanted_exit == 10 {
            let witness = &package.1["disposition"]["refusal"]["frame_witness"];
            assert_eq!(witness["code"], "frame_violation", "{package:?}");
            assert_eq!(witness["cause"], "unauthorized-change", "{package:?}");
        }
    }
}

fn add_config_version_contract(
    document: &mut Value,
    requires: &[&str],
    ensures: &[&str],
) -> bool {
    match document {
        Value::Object(row) => {
            if let (Some(owner), Some(operations)) = (
                row.get("identity").and_then(Value::as_str).map(str::to_owned),
                row.get_mut("operations").and_then(Value::as_array_mut),
            ) {
                if let Some(operation) = operations
                    .iter_mut()
                    .find(|operation| operation["name"] == "attemptUpdate")
                {
                    let query = ensures.contains(&"self.probe()").then(|| {
                        let mut query = operation.clone();
                        query["identity"] = json!(format!("{owner}/probe"));
                        query["name"] = json!("probe");
                        query["frame"] = json!({"modifies": [], "creates": [], "deletes": []});
                        query
                    });
                    let mut clauses = Vec::new();
                    for (list, texts) in [("pre", requires), ("post", ensures)] {
                        let mut references = Vec::new();
                        for (index, body) in texts.iter().enumerate() {
                            let id = format!("{list}{index}");
                            clauses.push(json!({
                                "identity": format!("{owner}/{id}"), "clauseId": id,
                                "language": "filament", "text": body,
                                "sourceSpan": operation["origin"]["source"],
                                "origin": operation["origin"],
                            }));
                            references.push(id);
                        }
                        operation[list] = json!(references);
                    }
                    operations.extend(query);
                    row.insert("clauses".into(), json!(clauses));
                    return true;
                }
            }
            row.values_mut().any(|child| add_config_version_contract(child, requires, ensures))
        }
        Value::Array(rows) => rows.iter_mut().any(|child| add_config_version_contract(child, requires, ensures)),
        _ => false,
    }
}

#[test]
#[trace("FR-1039-AC-19", "FR-702-AC-1", "FR-702-AC-2")]
fn package_frame_preserves_contract_order_and_undefined_or_incomplete_results() {
    use crate::config_version_spine::cases::Case;
    for (requires, ensures, bounds, wanted_exit, category) in [
        ("self.versionNumber > 5", "false", json!({}), 10, "violation"),
        ("self.versionNumber < 5", "self.versionNumber = pre(self.versionNumber)", json!({}), 10, "violation"),
        ("self.versionNumber < 5", "pre(self.versionNumber) < self.versionNumber", json!({}), 0, "success"),
        ("true", "self.probe()", json!({}), 10, "undefined"),
        ("true", "convert<Integer>(self.versionNumber) = pre(self.versionNumber) + 1", json!({"integer_bits": 0}), 22, "incomplete"),
    ] {
        let directory = tempfile::tempdir().unwrap();
        let model = compile_config_version_with_model(directory.path(), Case::Advanced, |path| {
            let mut document = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            assert!(add_config_version_contract(&mut document, &[requires], &[ensures]));
            std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
            if category == "undefined" {
                use std::io::Write as _;
                let mut program = std::fs::OpenOptions::new()
                    .append(true)
                    .open(path.with_file_name("program.fsl"))
                    .unwrap();
                writeln!(
                    program,
                    "body CheckProbe using v on Config::ConfigVersion::probe() {{ true }}\n\
                     pre RejectProbe using v on Config::ConfigVersion::probe {{ false }}"
                )
                .unwrap();
            }
        });
        let clause = json!({"selection": {"frame": {
            "operation": "Config::ConfigVersion::attemptUpdate", "invocation": "call"}},
            "bounds": bounds,
            "observations": {"call": "spine-invocation.json",
                "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}});
        let (source, package) = from_source_then_package(directory.path(), &model, json!({"clause": clause}));
        assert_eq!(source.0, wanted_exit, "{category}: {source:?}");
        let disposition = &source.1["disposition"];
        if category == "undefined" {
            assert_eq!(disposition["category"], "violation", "{source:?}");
            assert_eq!(disposition["outcome"]["kind"], "undefined", "{source:?}");
            assert_eq!(disposition["outcome"]["reason"], "precondition-false", "{source:?}");
        } else {
            assert_eq!(disposition["category"], category, "{source:?}");
        }
        if category == "incomplete" {
            assert_eq!(disposition["outcome"]["limit"], "integer_bits", "{source:?}");
            assert_eq!(disposition["outcome"]["setting"], "value.integer_bits", "{source:?}");
        }
        assert_eq!(package, source, "{requires}, {ensures}");
    }
}

#[test]
#[trace("FR-1039-AC-19", "FR-115-AC-6")]
fn a_package_frame_uses_the_inherited_declaring_frame_and_the_selected_context() {
    use crate::config_version_spine::cases::Case;
    let directory = tempfile::tempdir().unwrap();
    let subtype = "ix://example/config-version/Sub";
    let base = "ix://example/config-version/ConfigVersion";
    let models =
        compile_config_version_with_model(directory.path(), Case::Advanced, |path| {
            let mut document: Value = serde_json::from_slice(&std::fs::read(path).unwrap()).unwrap();
            let types = document["types"].as_array_mut().expect("type declarations");
            types.push(json!({
                "identity": subtype, "displayName": "Sub",
                "kind": {"module": "example/config-version", "name": "object_type"},
                "roles": [], "constraints": [], "extensions": [], "unknownPolicy": "reject",
                "origin": {"generated": {"generatorIdentity": subtype,
                    "generatorVersion": "1.0.0", "inputIdentities": [base]}},
                "supertypes": [base], "fields": [], "operations": [],
            }));
            std::fs::write(path, serde_json::to_vec(&document).unwrap()).unwrap();
        });
    for file in ["spine-pre-snapshot.json", "spine-post-snapshot.json"] {
        let path = directory.path().join(file);
        let mut snapshot: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        let objects = snapshot["populations"][0]["objects"].as_array_mut().unwrap();
        let child = objects.iter_mut().find(|object| object["key"] == "child").unwrap();
        child["type"] = json!(subtype);
        std::fs::write(path, serde_json::to_vec(&snapshot).unwrap()).unwrap();
    }
    let path = directory.path().join("spine-invocation.json");
    let mut invocation: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    invocation["context"] = json!(subtype);
    std::fs::write(path, serde_json::to_vec(&invocation).unwrap()).unwrap();
    let clause = json!({"selection": {"frame": {
        "operation": "Config::Sub::attemptUpdate", "invocation": "call"}},
        "observations": {"call": "spine-invocation.json",
            "pre": "spine-pre-snapshot.json", "post": "spine-post-snapshot.json"}});
    let (source, package) = from_source_then_package(directory.path(), &models, json!({"clause": clause}));
    assert_eq!(source.0, 0, "{source:?}");
    assert_eq!(package, source);
}

#[test]
#[trace("FR-1039-AC-19", "FR-531-AC-84")]
fn package_frame_distinguishes_absent_alias_metadata_and_invalid_handoffs() {
    use crate::config_version_spine::cases::Case;
    let directory = tempfile::tempdir().unwrap();
    let models = compile_config_version(directory.path(), Case::Advanced);
    let operation = "Config::ConfigVersion::attemptUpdate";
    let request = |package: Value| json!({"models": models, "package": package,
        "clause": {"selection": {"frame": {"operation": operation, "invocation": "call"}},
            "observations": {"call": "spine-invocation.json"}}});
    let (exit, refusal) = run(directory.path(), request(json!({
        "file": "package.json", "equality": "handoff/equality.json"
    })));
    assert_eq!(exit, 21, "{refusal}");
    assert_eq!(refusal["code"], "unknown_required_feature", "{refusal}");
    let message = refusal["message"].as_str().unwrap();
    assert!(message.contains(operation), "{message}");
    assert!(message.contains("frame-model-alias"), "{message}");
    let (exit, value) = run(
        directory.path(),
        request(json!({"directory": "absent"})),
    );
    assert_ne!(value["code"], "unknown_required_feature", "{value}");
    assert_eq!(exit, 20, "{value}");

    let path = directory.path().join("handoff/identities.json");
    let identity: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let binding = json!({"alias": "Config", "model": "example/config-version"});
    assert_eq!(identity["model_aliases"], json!([binding]));
    for (case, aliases) in [
        ("omitted", None),
        ("duplicate", Some(json!([binding, binding]))),
        ("invalid", Some(json!([{"alias": "X::Y", "model": "example/config-version"}]))),
        ("foreign", Some(json!([{"alias": "Config", "model": "example/foreign"}]))),
        ("unknown-member", Some(json!([{"alias": "Config", "model": "example/config-version", "extra": true}]))),
        ("old-format", Some(json!([binding]))),
    ] {
        let mut changed = identity.clone();
        if let Some(aliases) = aliases {
            changed["model_aliases"] = aliases;
        } else {
            changed.as_object_mut().unwrap().remove("model_aliases");
        }
        if case == "old-format" {
            changed["format"] = json!("filament.checked-handoff.identities/7");
        }
        std::fs::write(&path, serde_json::to_vec(&changed).unwrap()).unwrap();
        let (exit, refusal) = run(directory.path(), request(json!({"directory": "handoff"})));
        assert_eq!(exit, 20, "{case}: {refusal}");
        assert_eq!(refusal["code"], "invalid_package", "{case}: {refusal}");
        let expected = if case == "old-format" { "identities/7" } else { "model_aliases" };
        assert!(refusal.to_string().contains(expected), "{case}: {refusal}");
    }
}

/// FR-660-AC-10: a `native-run/1` export over `program` reads the package it
/// emits against the definition the `extensions` member supplies.
#[test]
#[trace("FR-660-AC-10")]
fn an_export_over_a_source_package_reads_an_extension_form_against_the_supplied_definition() {
    let directory = tempfile::tempdir().unwrap();
    compile_retention(directory.path());
    let request = |extensions: Value| {
        json!({"models": [], "program": {"source": source("unit.native")},
            "extensions": extensions,
            "export": {"profile": "filament.output.tla2/v1",
                "obligations": ["Small"], "minimum_fidelity": "any"}})
    };

    let (exit, absent) = run(directory.path(), request(json!([])));
    assert_eq!(exit, 20, "{absent}");
    assert!(absent.to_string().contains("unknown_profile"), "{absent}");

    let (exit, gone) = run(
        directory.path(),
        request(
            json!([{"authority": "agent-ix", "identity": "ext.retention",
            "file": "gone.json"}]),
        ),
    );
    assert_eq!(exit, 20, "{gone}");
    assert!(gone.to_string().contains("gone.json"), "{gone}");

    let (exit, value) = run(directory.path(), request(retention_entry()));
    assert_eq!(exit, 0, "{value}");
    assert_eq!(value["export"]["status"], "assembled", "{value}");
    assert_eq!(
        value["export"]["records"][0]["obligation"], "Small",
        "{value}"
    );
    assert!(!value.to_string().contains("unheld_definition"), "{value}");
}

#[test]
#[trace("FR-945-AC-3", "FR-945-AC-4")]
fn fr945_package_record_result_equals_source_and_a_file_names_the_missing_witness() {
    let directory = tempfile::tempdir().unwrap();
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        record Point { x: Int[0, 9]; note: Boolean?; }\n\
        record Result { point: Point; points: Sequence<Point>[0, 3]; }\n\
        function start using v(): Result pure { Result { point: Point { x: 1, note: true }, points: sequence[Point { x: 2 }] } }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let (exit, mut source_answer) = run(
        directory.path(),
        json!({"models": [], "program": {"source": source("unit.native")},
            "call": {"function": "start", "arguments": []}}),
    );
    assert_eq!(exit, 0, "{source_answer}");
    compile_named(directory.path(), unit, source("unit.native")["identity"].as_str().unwrap());
    let (exit, mut package_answer) = run(
        directory.path(),
        json!({"models": [], "package": {"directory": "handoff"},
            "call": {"function": "start", "arguments": []}}),
    );
    assert_eq!(exit, 0, "{package_answer}");
    assert!(source_answer.as_object_mut().unwrap().remove("source").is_some());
    let package_echo = package_answer.as_object_mut().unwrap().remove("package");
    assert_eq!(package_echo, Some(json!({"directory": "handoff"})));
    assert_eq!(package_answer, source_answer);
    let answer = &package_answer["outcome"]["value"];
    let fields = answer["fields"].as_array().expect("record fields");
    let point = &fields.iter().find(|field| field["name"] == "point").unwrap()["value"];
    let path = &fields.iter().find(|field| field["name"] == "points").unwrap()["value"];
    assert_eq!(point["type"], "record", "{answer}");
    assert_eq!(path["type"], "sequence", "{answer}");
    assert_eq!(
        point["fields"].as_array().unwrap().iter().find(|field| field["name"] == "note").unwrap()["value"],
        json!({"type": "boolean", "value": true}),
        "{answer}"
    );
    let elements = path["elements"].as_array().unwrap();
    assert_eq!(elements.len(), 1, "{answer}");
    let item = &elements[0];
    assert_eq!(item["name"], point["name"], "{answer}");
    assert_eq!(
        item["fields"].as_array().unwrap().iter().find(|field| field["name"] == "note").unwrap()["value"],
        Value::Null,
        "{answer}"
    );
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "start", "arguments": []}}),
    );
    assert_eq!(exit, 21, "{value}");
    let message = value.to_string();
    assert!(message.contains("unknown_required_feature"), "{message}");
    assert!(message.contains("\"function\":\"start\""), "{message}");
    assert!(message.contains("`start`"), "{message}");
    assert!(message.contains("missing-source-record-witness"), "{message}");
    assert!(message.contains("Select the package directory"), "{message}");
}

#[test]
#[trace("FR-945-AC-4")]
fn fr945_package_identity_bearing_parameter_without_handoff_refuses() {
    let directory = tempfile::tempdir().unwrap();
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        record Point { x: Int[0, 9]; }\n\
        function echo using v(point: Point): Point pure { point }\n";
    compile_named(directory.path(), unit, "identity-bearing-parameter");
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "echo", "arguments": []}}),
    );
    assert_eq!(exit, 21, "{value}");
    assert_eq!(value["stage"], "call", "{value}");
    assert_eq!(value["code"], "unknown_required_feature", "{value}");
}

#[test]
#[trace("FR-945-AC-4")]
fn fr945_package_scalar_signature_with_record_body_closure_refuses() {
    let directory = tempfile::tempdir().unwrap();
    let unit = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        record Point { x: Int[0, 9]; }\n\
        function make using v(): Point pure { Point { x: 1 } }\n\
        function scalar using v(): Integer pure { make().x }\n";
    compile_named(directory.path(), unit, "scalar-record-closure");
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "package.json"},
            "call": {"function": "scalar", "arguments": []}}),
    );
    assert_eq!(exit, 21, "{value}");
    assert_eq!(value["stage"], "call", "{value}");
    assert_eq!(value["code"], "unknown_required_feature", "{value}");
}
