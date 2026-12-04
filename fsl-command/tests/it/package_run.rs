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

fn source(file: &str) -> Value {
    json!({"file": file, "authority": "agent-ix", "identity": format!("test:package-run:{file}"),
        "document": "PackageRun", "formal_revision": 1})
}

/// Compiles `unit` in `directory` to `package.json` and the `handoff`
/// directory, then removes the source.
fn compile(directory: &Path, unit: &str) {
    compile_named(directory, unit, "package-run-unit");
}

fn compile_named(directory: &Path, unit: &str, package_name: &str) {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let request = json!({"models": [], "program": {"source": source("unit.native")},
        "output": {"package": "package.json"},
        "handoff": {"directory": "handoff", "package_name": package_name,
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&path).expect("the unit compiles");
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
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    fsl_command::command::compile(&path).expect("the temporal package compiles");
    let package: Value =
        serde_json::from_slice(&std::fs::read(directory.join("package.json")).unwrap()).unwrap();
    let bindings = package["temporal_bindings"].as_array().unwrap();
    assert_eq!(bindings.len(), 1);
    assert_eq!(bindings[0]["clock"]["kind"], "event_position");
    bindings[0]["clock"].clone()
}

/// Runs `request` as a `native-run/1` request in `directory`: the exit code
/// and the result or refusal document.
fn run(directory: &Path, request: Value) -> (u8, Value) {
    let path = directory.join("request.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": request})).unwrap(),
    )
    .unwrap();
    match fsl_command::command::run(&path, &crate::negotiation::Fr290) {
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
    match fsl_command::command::run_with_overrides(&path, &overrides, &crate::negotiation::Fr290) {
        Ok(result) => (result.exit_code, result.value.as_value().clone(), None),
        Err(error) => {
            let outcome =
                serde_json::to_value(error.outcome_document(fsl_replay::Operation::Execute))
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
    value["details"]["setting"] == "i2.read_storage_bytes"
        || value["diagnostics"]
            .as_array()
            .into_iter()
            .flatten()
            .any(|diagnostic| diagnostic["details"]["setting"] == "i2.read_storage_bytes")
}

fn read_storage_details(value: &Value) -> &Value {
    if value["details"]["setting"] == "i2.read_storage_bytes" {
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
    // An I2 reader limit is a refusal, exit 20: `RunCause::PackageReadLimit` has
    // category Refusal (#4901). No FSL criterion states this exit.
    for bound in [0, minimum - 1] {
        let (exit, value, outcome) = run_with_read_storage_limit(directory, request.clone(), bound);
        assert_eq!(exit, 20, "{value}");
        let details = read_storage_details(&value);
        assert_eq!(details["setting"], "i2.read_storage_bytes", "{value}");
        assert_eq!(details["bound"], bound.to_string(), "{value}");
        assert!(details["actual"].as_str().is_some(), "{value}");
        assert_eq!(details["kind"], "input-bytes-exceeded", "{value}");
        let outcome = outcome.expect("strict-read refusal outcome document");
        super::cli_contract::assert_outcome_schema(&outcome);
        let diagnostic_details = &outcome["diagnostics"][0]["details"];
        assert_eq!(diagnostic_details, details, "{outcome}");
        if let Some(path) = details.get("path") {
            assert!(
                path.as_str().is_some_and(|path| path.starts_with('/')),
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

fn names(value: &Value, text: &str) {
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
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect("unchanged floor package admits on the analyze route");
    std::fs::write(&path, serde_json::to_vec(&package).unwrap()).unwrap();

    let error = fsl_command::command::analyze(
        &request_path,
        &crate::negotiation::Fr290,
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
            &crate::negotiation::Fr290,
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
#[test]
#[trace("TC-3019", "FR-1039-AC-1")]
#[trace("TC-3019", "FR-1039-AC-4")]
fn package_export_without_source_package_refuses_before_package_read() {
    let directory = tempfile::tempdir().unwrap();
    let (exit, value) = run(
        directory.path(),
        json!({"models": [], "package": {"file": "absent.json"},
            "export": {"profile": "filament.output.tla2/v1",
                "obligations": ["not-a-claim"]}}),
    );
    assert_eq!(exit, 20, "{value}");
    assert_eq!(value["stage"], "request", "{value}");
    names(&value, "missing-member");
    names(&value, "/request/package/source_package");
    assert!(!value.to_string().contains("absent.json"), "{value}");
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
    let prepared =
        fsl_command::command::prepare_run(&path, fsl_command::command::RunLimits::default())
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
                "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}}}))
        .unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&compile).expect("the unit compiles");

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
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    fsl_command::command::compile(&path).expect("the retention unit compiles");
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
