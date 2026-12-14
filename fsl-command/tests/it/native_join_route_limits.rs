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

const WIDE: u64 = 1 << 40;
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

/// The refusal of `request` under the caller limit `setting=bound`.
fn run_error_under(request: &Path, setting: Setting, bound: u64) -> Option<Box<command::RunError>> {
    let limits = BTreeMap::from([(setting, bound)]);
    command::run(&RunRequest {
        overrides: RequestOverrides {
            limits: Some(&limits),
            ..Default::default()
        },
        ..RunRequest::new(request, &crate::negotiation::Fr290)
    })
    .err()
}

/// FR-255-AC-66: on the synthesis route each setting bounds the native join of
/// the checked-package admission. The measured need passes; one unit below it
/// is refused by that admission, as the typed `ClauseRequest` of the
/// `synthesis` member (not the reader's `PackageReadLimit`, which carries a
/// limit).
#[trace("FR-255-AC-66")]
#[test]
fn the_callers_i2_limits_bound_the_native_join_budget_of_synthesis() {
    let directory = tempfile::tempdir().unwrap();
    let request = write_run_request(
        directory.path(),
        PICK,
        ("synthesis", json!({"declaration": "Pick"})),
    );
    for setting in SETTINGS {
        let passes = |bound| {
            run_under(&request, setting, bound).is_ok_and(|(exit, document)| {
                exit == 0 && document["synthesis"]["status"] == "candidate"
            })
        };
        let need = smallest_sufficient(1 << 40, passes);
        assert!(need > 0, "{} bounds the route", setting.name());
        let short = run_error_under(&request, setting, need - 1).expect("one below the need");
        let command::RunCause::ClauseRequest { member, reason } = &short.cause else {
            panic!("{}: {:?}", setting.name(), short.cause);
        };
        assert_eq!(member, "synthesis");
        assert!(
            reason.starts_with("/request/synthesis: package admission:"),
            "{reason}"
        );
        let envelope = short.value().expect("a refusal envelope").clone();
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert_eq!(envelope["stage"], "request", "{envelope}");
    }
}

/// FINDING (observed): the synthesis native-join denial is public as
/// `invalid-request` at stage `request` with empty `details`; the denied
/// setting and its bound survive only as Debug text inside the
/// `ClauseRequest` reason (`fsl-command/src/command/synthesis.rs`, the
/// `admit_checked_package_with_catalog` failure with no `limit`), never as a
/// field. Not AC-66 evidence.
#[test]
fn the_synthesis_denial_names_its_setting_and_bound_only_in_text() {
    let directory = tempfile::tempdir().unwrap();
    let request = write_run_request(
        directory.path(),
        PICK,
        ("synthesis", json!({"declaration": "Pick"})),
    );
    for (setting, spelling) in [
        (Setting::I2WorkUnits, "I2WorkUnits"),
        (Setting::I2NativeJoinStorage, "I2NativeJoinStorage"),
    ] {
        let need = smallest_sufficient(1 << 40, |bound| {
            run_under(&request, setting, bound).is_ok_and(|(exit, _)| exit == 0)
        });
        let short = run_error_under(&request, setting, need - 1).expect("one below the need");
        let envelope = short.value().expect("a refusal envelope").clone();
        assert_eq!(envelope["details"], json!({}), "{envelope}");
        let command::RunCause::ClauseRequest { reason, .. } = &short.cause else {
            panic!("{:?}", short.cause);
        };
        assert!(
            reason.contains(&format!(
                "setting: {spelling}, configured_bound: {}",
                need - 1
            )),
            "{reason}"
        );
    }
}

/// The strict reads one `run` of `request` starts.
fn strict_reads(request: &Path, setting: Setting, bound: u64) -> (usize, (u8, Value)) {
    let before = fsl_package::test_support::strict_read_count();
    let outcome = run_under(request, setting, bound).expect("the run settles");
    (
        fsl_package::test_support::strict_read_count() - before,
        outcome,
    )
}

/// FINDING (observed): the `run` call settle route never sees the caller's
/// native-join limits. A dependency-free `call` with requirement claims
/// settles over the admitted read-back (one strict read; the same call
/// without `requirements` starts none) and passes at 0 and at the wide bound
/// of both settings. The cause is
/// `fsl-command/src/command/overrides.rs` `analyze_limits`, which copies the
/// caller's settings into `observation`, `normalization`, `emit` and
/// `expansion` only, so `settle_call`'s `limits.read.native_join_budget()`
/// (`settle.rs`) is the published default. Not AC-66 evidence.
#[test]
fn the_run_settle_route_native_join_budget_ignores_the_callers_i2_limits() {
    let directory = tempfile::tempdir().unwrap();
    let call = json!({"function": "sq",
        "arguments": [{"parameter": "x", "value": {"type":"integer","value":"3"}}]});
    let plain = write_run_request(directory.path(), SQ, ("call", call));
    let (reads, (exit, document)) = strict_reads(&plain, Setting::I2WorkUnits, 0);
    assert_eq!((reads, exit), (0, 0), "no requirements: no admitted read");
    assert!(document["requirements"].is_null(), "{document}");

    let call = json!({"function": "sq",
        "arguments": [{"parameter": "x", "value": {"type":"integer","value":"3"}}],
        "requirements": {}});
    let request = write_run_request(directory.path(), SQ, ("call", call));
    for setting in SETTINGS {
        for bound in [0, WIDE] {
            let (reads, (exit, document)) = strict_reads(&request, setting, bound);
            assert_eq!(
                reads,
                1,
                "{}={bound}: the admitted read-back",
                setting.name()
            );
            assert_eq!(exit, 0, "{}={bound}: {document}", setting.name());
            assert_eq!(document["requirements"].as_array().map(Vec::len), Some(3));
        }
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

/// FINDING (observed): a source-route `analyze` `simulation` item (an
/// admitted family) passes at the measured `i2.work_units` need and is refused
/// one below it at S4 by the compiled-package admission, `resource_exhausted`
/// with no setting, bound or detail; `i2.native_join_storage` passes at 0 and
/// at the wide bound, so no bound reaches the native join of
/// `settle_over_admitted_package`. Not AC-66 evidence.
#[test]
fn the_source_analyze_route_native_join_budget_is_not_reached_by_either_setting() {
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
    let diagnostic = &refusal["diagnostics"][0];
    assert_eq!(diagnostic["code"], "resource_exhausted", "{refusal}");
    assert_eq!(diagnostic["details"], Value::Null, "{refusal}");
    for bound in [0, 1 << 20, 1 << 40] {
        assert!(
            settles(Setting::I2NativeJoinStorage, bound),
            "storage {bound} is not charged"
        );
    }
}
