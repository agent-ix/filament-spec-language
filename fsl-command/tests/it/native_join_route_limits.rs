// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-255-AC-66: through the public command, the caller's `i2.work_units` and
//! `i2.native_join_storage` limits and the native-join allowance of the
//! synthesis, settle and analyze routes.

use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

use fsl_command::command::{self, RequestOverrides, RunLimits, RunRequest};
use fsl_foundation::{Setting, SettingName};
use ix_trace_rs::trace;
use serde_json::{json, Value};

#[path = "analyze_support.rs"]
#[allow(dead_code, reason = "this module uses only the analyze fixtures")]
mod analyze_support;

const SETTINGS: [Setting; 2] = [Setting::I2WorkUnits, Setting::I2NativeJoinStorage];

const SQ: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }\n";

const PICK: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    type Digit = Int[0, 9];\n\
    synthesis Pick using v grammar Digit domain Digit satisfies { Pick * Pick = 49 };\n";

fn source() -> Value {
    json!({"file": "unit.native", "authority": "agent-ix", "identity": "test:route-limits",
        "document": "RouteLimits", "formal_revision": 1})
}

/// The smallest bound in `1..=ceiling` for which `succeeds` holds.
fn smallest_sufficient(ceiling: u64, succeeds: impl Fn(u64) -> bool) -> u64 {
    assert!(succeeds(ceiling), "the ceiling suffices");
    let (mut low, mut high) = (0_u64, ceiling);
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if succeeds(middle) {
            high = middle;
        } else {
            low = middle;
        }
    }
    high
}

/// A `native-run/1` request over `unit` with the one `member` beside the program.
fn write_run_request(directory: &Path, unit: &str, member: (&str, Value)) -> PathBuf {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut request = json!({"models": [], "program": {"source": source()}});
    request[member.0] = member.1;
    let path = directory.join("run.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-run/1", "request": request})).unwrap(),
    )
    .unwrap();
    path
}

/// The `run` outcome as (exit, document), or the refusal envelope.
fn run_under(request: &Path, setting: Setting, bound: u64) -> Result<(u8, Value), Value> {
    let limits = BTreeMap::from([(setting, bound)]);
    command::run(&RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(request, &crate::negotiation::Fr290)
    })
    .map(|result| {
        (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).unwrap(),
        )
    })
    .map_err(|error| error.value().expect("a refusal envelope").clone())
}

/// FR-255-AC-66: on the synthesis route each setting bounds the native-join
/// allowance: the need passes, one below it is refused with the denied native
/// charge and the `LimitExceeded` of that setting at the bound.
#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_the_native_join_budget_of_synthesis() {
    let directory = tempfile::tempdir().unwrap();
    let request = write_run_request(
        directory.path(),
        PICK,
        ("synthesis", json!({"declaration": "Pick"})),
    );
    for (setting, spelling, charge) in [
        (Setting::I2WorkUnits, "I2WorkUnits", "kind: Work"),
        (
            Setting::I2NativeJoinStorage,
            "I2NativeJoinStorage",
            "kind: Storage",
        ),
    ] {
        let passes = |bound| {
            run_under(&request, setting, bound).is_ok_and(|(exit, document)| {
                exit == 0 && document["synthesis"]["status"] == "candidate"
            })
        };
        let need = smallest_sufficient(1 << 40, passes);
        assert!(
            need > 0 && !passes(need - 1),
            "{} bounds the route",
            setting.name()
        );
        let refusal = run_under(&request, setting, need - 1).expect_err("one below the need");
        let text = refusal.to_string();
        assert!(
            text.contains("NativeJoinDeniedCharge")
                && text.contains(charge)
                && text.contains(&format!(
                    "LimitExceeded {{ setting: {spelling}, configured_bound: {}",
                    need - 1
                )),
            "one below the need of {need} is a native-join denial of {}: {text}",
            setting.name()
        );
    }
}

/// FR-255-AC-66, observed: the settle route of a dependency-free `call` with
/// requirement claims charges neither setting, so both limits pass at 0.
#[trace("FR-255-AC-66")]
#[test]
fn the_settle_route_of_a_dependency_free_call_charges_no_native_join_allowance() {
    let directory = tempfile::tempdir().unwrap();
    let call = json!({"function": "sq",
        "arguments": [{"parameter": "x", "value": {"type":"integer","value":"3"}}],
        "requirements": {}});
    let request = write_run_request(directory.path(), SQ, ("call", call));
    for setting in SETTINGS {
        let (exit, document) = run_under(&request, setting, 0).expect("passes at a zero bound");
        assert_eq!(exit, 0, "{}: {document}", setting.name());
        assert_eq!(document["requirements"].as_array().map(Vec::len), Some(3));
    }
}

/// The analyze outcome under the caller limit `setting=bound` as exit and document.
fn analyze_under(request: &Path, setting: Setting, bound: u64) -> (u8, Value) {
    let mut limits = analyze_support::analyze_size_limits();
    limits
        .set(SettingName::Stage(setting), bound)
        .expect("analyze exposes the setting");
    match command::analyze_with_limits(
        request,
        RunLimits::default(),
        &limits,
        &crate::negotiation::Fr290,
        &filament_exact::Cancel::new(),
    ) {
        Ok(result) => (
            result.exit_code,
            serde_json::from_str(&result.value.to_string()).unwrap(),
        ),
        Err(error) => {
            let document = error.outcome_document(fsl_replay::Operation::Analyze);
            (
                error.category().exit_code(),
                serde_json::from_slice(
                    &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
                )
                .unwrap(),
            )
        }
    }
}

/// FR-255-AC-66, observed: a source-route analyze `simulation` item passes at
/// the measured `i2.work_units` need and is refused one below it at stage S4,
/// while `i2.native_join_storage` charges nothing on this route.
#[trace("FR-255-AC-66")]
#[test]
fn the_analyze_route_charges_i2_work_units_at_package_admission_and_no_storage() {
    let directory = tempfile::tempdir().unwrap();
    let request = analyze_support::analyze_request_with_model(
        directory.path(),
        &analyze_support::analyze_source(""),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    );
    let mut document: Value = serde_json::from_slice(&std::fs::read(&request).unwrap()).unwrap();
    document["request"]["items"] =
        json!([{"kind": "simulation", "simulation": {"mode": "enumerate"}}]);
    std::fs::write(&request, document.to_string()).unwrap();
    let settles = |setting, bound| {
        let (exit, document) = analyze_under(&request, setting, bound);
        exit == 0 && document["items"][0]["category"] == "success"
    };
    let need = smallest_sufficient(1 << 40, |bound| settles(Setting::I2WorkUnits, bound));
    let (exit, refusal) = analyze_under(&request, Setting::I2WorkUnits, need - 1);
    assert_ne!(exit, 0, "{refusal}");
    assert_eq!(refusal["last_stage"], "S4", "{refusal}");
    assert_eq!(
        refusal["diagnostics"][0]["code"], "resource_exhausted",
        "{refusal}"
    );
    assert!(
        settles(Setting::I2NativeJoinStorage, 0),
        "storage is not charged"
    );
}
