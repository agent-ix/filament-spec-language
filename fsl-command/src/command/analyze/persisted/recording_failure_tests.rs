// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real original Source/package acquisition failures, finalized by their private owner.

use super::*;
use crate::command::{self, CommandLimits, RunLimits};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use ix_trace_rs::trace;
use serde_json::json;

pub(super) struct NativeOnly;

impl Negotiate for NativeOnly {
    fn negotiate(
        &mut self,
        _: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
        _bounds: &filament_exact::Bounds,
        _storage: &filament_exact::StorageBudget,
        _cancel: &filament_exact::Cancel,
    ) -> Result<
        (
            fsl_route::routing::RouteDisposition,
            Option<fsl_analyze::analyze::DispositionDiagnostic>,
        ),
        filament_exact::Stop,
    > {
        let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
            panic!("the actual native recording route must be registered");
        };
        let [candidate] = set.candidates() else {
            panic!("the actual native recording route has exactly one candidate");
        };
        Ok((
            fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
            None,
        ))
    }
}

const READ_LIMITS: AnalyzeReadLimits = AnalyzeReadLimits {
    bytes: 16_777_216,
    items: 8,
    replay_cases: 1000,
};

pub(super) fn caller_limits() -> CommandLimits {
    let mut caller = CommandLimits::analyze();
    for setting in [
        fsl_foundation::Setting::I2NativeJoinStorage,
        fsl_foundation::Setting::I2ReadStorageBytes,
    ] {
        let bound = setting
            .default_bound()
            .expect("the test setting has a finite published bound");
        assert!(fsl_foundation::SettingLimits::set_bound(
            &mut caller,
            setting,
            bound,
        ));
    }
    caller
}

// These input bytes are exported by protocol_recording_fixture_handoffs's
// original compiler/package owner. No produced outcome or native facts are fixtures.
pub(super) fn fixture(route: &str) -> tempfile::TempDir {
    let directory = tempfile::tempdir().unwrap();
    macro_rules! stage {
        ($route:literal, $($name:literal),+ $(,)?) => {{
            $(
                let path = directory.path().join($name);
                std::fs::create_dir_all(path.parent().unwrap()).unwrap();
                std::fs::write(path, include_bytes!(concat!("fixtures/", $route, "/", $name))).unwrap();
            )+
        }};
    }
    match route {
        "source" => stage!(
            "source",
            "analyze.json",
            "model.json",
            "program.fsl",
            "recording.json",
            "snapshot-0.json"
        ),
        "package" => stage!(
            "package",
            "analyze.json",
            "model.json",
            "recording.json",
            "snapshot-0.json",
            "handoff/checked-package.json",
            "handoff/dependencies.json",
            "handoff/equality.json",
            "handoff/identities.json",
            "handoff/inventory.json",
            "handoff/models/0.json",
            "handoff/selection.json"
        ),
        _ => panic!("two explicit genuine fixture routes"),
    }
    if route == "package" {
        assert!(!directory.path().join("program.fsl").exists());
        assert!(!directory.path().join("handoff/sources").exists());
    }
    directory
}

#[test]
#[trace("FR-621-AC-35", "FR-621-AC-36", "FR-621-AC-42", "FR-990-AC-20")]
fn genuine_source_and_package_acquisition_failure_retains_original_rows_in_both_views() {
    for route in ["source", "package"] {
        let directory = fixture(route);
        let cancel = Cancel::new();
        let mut executions = 0;
        command::with_analyze_execution(
            &directory.path().join("analyze.json"),
            RunLimits::default(),
            &caller_limits(),
            &mut NativeOnly,
            Vec::new(),
            &ProviderOptions::default(),
            &cancel,
            |execution| {
                let (reader, compute) = execution.into_parts();
                executions += 1;
                let fresh = compute.execute().expect("one genuine original computation");
                let original = fresh.value.as_value();
                let bytes = fresh.value.to_bytes().unwrap();
                reader
                    .read_recording_result(&bytes, READ_LIMITS)
                    .unwrap_or_else(|error| {
                        panic!("{route}: original completion reads: {error:?}")
                    });
                assert_eq!(
                    original["items"][0]["instance_recovery"][0]["outcome"], "recovered",
                    "{route}"
                );
                let owner = reader.session.completion.get().unwrap();
                let [settlement] = owner.recording_settlements.as_slice() else {
                    panic!("one actual native recording settlement");
                };
                assert!(settlement
                    .assessment()
                    .native_facts()
                    .unwrap()
                    .instance_recovery()
                    .is_some());
                let original_terminals: Vec<_> = owner
                    .records
                    .iter()
                    .map(|record| format!("{record:?}"))
                    .collect();

                let error = reader
                    .read_recording_result(
                        &bytes,
                        AnalyzeReadLimits {
                            bytes: 1,
                            ..READ_LIMITS
                        },
                    )
                    .expect_err("real byte admission denies the original produced bytes");
                let AnalyzeReadError::NativePrefix(
                    fsl_replay::NativeProtocolPrefixRefusal::JsonRead(
                        filament_canonical::ReadError::Limit(limit),
                    ),
                ) = &error
                else {
                    panic!("{route}: actual typed canonical read limit: {error:?}");
                };
                assert_eq!(limit.bound, 1);
                assert_eq!(limit.kind, filament_canonical::LimitKind::InputBytes);
                assert_eq!(limit.required, u64::try_from(bytes.len()).unwrap());
                let expected_details = json!({"resource":"input bytes", "bound":"1", "actual":bytes.len().to_string()});
                let failure = reader.recording_result_error(error);
                let legacy = command::output::error(&failure, false).unwrap();
                let native_bytes = crate::outcome_format::outcome_document_bytes(
                    &failure.outcome_document(),
                )
                .unwrap();
                let native: Value = serde_json::from_slice(&native_bytes).unwrap();
                let native_items = native["items"].as_array().unwrap();
                assert_eq!(native_items.len(), 1, "{route}");
                assert_eq!(
                    legacy["details"]["recording"], native["items"],
                    "{route}: both views share safe items"
                );
                assert_eq!(
                    native["category"],
                    "incomplete",
                    "{route}"
                );
                assert_eq!(
                    native["diagnostics"][0]["code"],
                    "stage_limit_exceeded",
                    "{route}"
                );
                assert_eq!(
                    native["diagnostics"][0]["cause"],
                    "input-bytes-exceeded",
                    "{route}"
                );
                assert_eq!(
                    native["diagnostics"][0]["details"],
                    json!(expected_details),
                    "{route}"
                );
                assert_eq!(
                    native["diagnostics"][0]["locus"],
                    Value::Null,
                    "{route}: whole-document denial"
                );
                let retained = &native_items[0];
                for field in ["request_index", "obligations", "closure", "recording"] {
                    assert!(
                        original["items"][0].get(field).is_some(),
                        "{route}: original {field} exists"
                    );
                    assert_eq!(
                        retained[field], original["items"][0][field],
                        "{route}: original {field}"
                    );
                }
                let rows = retained["obligations"].as_array().unwrap();
                let compensation = rows
                    .iter()
                    .find(|row| row["obligation"]["kind"] == "compensation")
                    .unwrap();
                assert_eq!(compensation["witness"], json!([1, 4, 5]), "{route}");
                assert_eq!(
                    compensation["attempt_outcomes"],
                    json!([{"observation":4,"outcome":"successful"}]),
                    "{route}"
                );
                assert_eq!(retained["category"], native["category"], "{route}");
                // FR-621: a disposition record carries its FR-272 diagnostic.
                assert_eq!(
                    retained["record"],
                    json!({"settled_by":"disposition", "diagnostic": {
                        "code": "stage_limit_exceeded",
                        "cause": "input-bytes-exceeded",
                        "detail": {"resource":"input bytes", "bound":"1", "actual":bytes.len().to_string(), "locus":""},
                    }}),
                    "{route}"
                );
                assert_eq!(
                    retained["diagnostic"]["code"], native["diagnostics"][0]["code"],
                    "{route}"
                );
                assert_eq!(
                    retained["diagnostic"]["detail"]["locus"], "",
                    "{route}: no false entry attribution"
                );
                assert!(
                    retained["diagnostic"]["detail"].get("pointer").is_none(),
                    "{route}"
                );
                for field in [
                    "result",
                    "cause",
                    "backend",
                    "tool",
                    "limits",
                    "warnings",
                    "fingerprint",
                    "global",
                    "instance_recovery",
                    "projections",
                    "basis",
                    "certification",
                    "certificate",
                    "evidence",
                    "decisive",
                    "witness",
                    "counterexample",
                    "replay",
                ] {
                    assert!(
                        retained.get(field).is_none(),
                        "{route}: no acquisition {field}: {retained}"
                    );
                }
                fsl_replay::read_outcome_document(&native_bytes).unwrap_or_else(|error| {
                    panic!("{route}: actual carrying failure is readable: {error:?}")
                });
                let mut changed_record = native.clone();
                changed_record["items"][0]["record"]["diagnostic"]["code"] =
                    json!("resource_exhausted");
                assert!(
                    fsl_replay::read_outcome_document(
                        &serde_json::to_vec(&changed_record).unwrap()
                    )
                    .is_err(),
                    "{route}: record and item carry one diagnostic"
                );
                assert_eq!(
                    owner
                        .records
                        .iter()
                        .map(|record| format!("{record:?}"))
                        .collect::<Vec<_>>(),
                    original_terminals,
                    "{route}: original completion is never relabeled"
                );
                assert_eq!(
                    executions, 1,
                    "{route}: no read or failure projection reruns the engine"
                );
            },
        )
        .unwrap_or_else(|error| panic!("{route}: genuine operation admits: {error:?}"));
        assert_eq!(executions, 1, "{route}");
    }
}
