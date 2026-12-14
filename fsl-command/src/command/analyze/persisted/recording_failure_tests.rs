// SPDX-License-Identifier: AGPL-3.0-or-later
//! Real original Source/package acquisition failures, finalized by their private owner.

use super::*;
use crate::command::{self, CommandLimits, RunLimits};
use fsl_analyze::analyze::document::Negotiate;
use fsl_analyze::provider::ProviderOptions;
use ix_trace_rs::trace;
use serde_json::json;

struct NativeOnly;

impl Negotiate for NativeOnly {
    fn negotiate(
        &self,
        _: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        let fsl_route::CandidateOutcome::Candidates(set) = candidates else {
            panic!("the actual native recording route must be registered");
        };
        let [candidate] = set.candidates() else {
            panic!("the actual native recording route has exactly one candidate");
        };
        (
            fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
            None,
        )
    }
}

const READ_LIMITS: AnalyzeReadLimits = AnalyzeReadLimits {
    bytes: 16_777_216,
    items: 8,
    replay_cases: 1000,
};

fn caller_limits() -> CommandLimits {
    let mut caller = CommandLimits::analyze();
    for setting in [
        fsl_foundation::Setting::I2WorkUnits,
        fsl_foundation::Setting::I2NativeJoinStorage,
        fsl_foundation::Setting::I2ReadStorageBytes,
    ] {
        assert!(fsl_foundation::SettingLimits::set_bound(
            &mut caller,
            setting,
            1_000_000_000,
        ));
    }
    caller
}

// These input bytes are exported by protocol_recording_fixture_handoffs's
// original compiler/package owner. No produced outcome or native facts are fixtures.
fn fixture(route: &str) -> tempfile::TempDir {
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
            &NativeOnly,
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
                assert!(
                    settlement.accounting().is_ok(),
                    "the real original accounting is Ok"
                );
                let original_accounting =
                    serde_json::to_value(settlement.accounting().as_ref().unwrap()).unwrap();
                let original_terminals: Vec<_> = owner
                    .records
                    .iter()
                    .map(|record| format!("{record:?}"))
                    .collect();

                let mut omission = original.clone();
                omission["items"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("accounting");
                assert!(
                    reader
                        .read_recording_result(&serde_json::to_vec(&omission).unwrap(), READ_LIMITS)
                        .is_err(),
                    "{route}: original Ok Complete cannot authorize accounting omission"
                );
                assert!(
                    fsl_replay::read_recording_result_entry(&omission["items"][0]).is_err(),
                    "{route}: a naked entry cannot authorize accounting omission"
                );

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
                    &failure.outcome_document(Operation::Analyze),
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
                    retained["accounting"],
                    json!({"request_index":0,"settled_by":"disposition"}),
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
                    serde_json::to_value(settlement.accounting().as_ref().unwrap()).unwrap(),
                    original_accounting,
                    "{route}: acquisition never rewrites actual original accounting"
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

#[test]
#[trace("FR-621-AC-42", "FR-990-AC-17", "FR-990-AC-20")]
fn genuine_source_and_package_partial_ok_accounting_cannot_use_err_omission() {
    for route in ["source", "package"] {
        let directory = fixture(route);
        let path = directory.path().join("recording.json");
        let mut recording: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        // The input's actual lifecycle owner will refuse this inconsistent horizon.
        recording["lifecycle"]["horizon"]["observations"] = json!(5);
        std::fs::write(path, serde_json::to_vec(&recording).unwrap()).unwrap();
        let cancel = Cancel::new();
        let mut executions = 0;
        command::with_analyze_execution(
            &directory.path().join("analyze.json"),
            RunLimits::default(),
            &caller_limits(),
            &NativeOnly,
            Vec::new(),
            &ProviderOptions::default(),
            &cancel,
            |execution| {
                let (reader, compute) = execution.into_parts();
                executions += 1;
                let fresh = compute
                    .execute()
                    .expect("one actual lifecycle-refused original computation");
                let original = fresh.value.as_value();
                let original_item = &original["items"][0];
                assert_eq!(
                    original_item["record"]["diagnostic"]["code"], "invalid_runtime_input",
                    "{route}"
                );
                assert_eq!(
                    original_item["record"]["diagnostic"]["detail"]["pointer"],
                    "/lifecycle/horizon/observations",
                    "{route}"
                );
                let owner = reader.session.completion.get().unwrap();
                let [settlement] = owner.recording_settlements.as_slice() else {
                    panic!("one original recording settlement");
                };
                assert!(settlement
                    .assessment()
                    .native_facts()
                    .unwrap()
                    .evidence_refusal()
                    .is_some());
                let original_accounting = settlement
                    .accounting()
                    .as_ref()
                    .expect("actual partial original Ok accounting")
                    .clone();
                let bytes = fresh.value.to_bytes().unwrap();
                reader
                    .read_recording_result(&bytes, READ_LIMITS)
                    .unwrap_or_else(|error| {
                        panic!("{route}: original partial result reads: {error:?}")
                    });
                let error = reader
                    .read_recording_result(
                        &bytes,
                        AnalyzeReadLimits {
                            bytes: 1,
                            ..READ_LIMITS
                        },
                    )
                    .expect_err("actual byte denial after the genuine partial execution");
                assert!(
                    matches!(
                        &error,
                        AnalyzeReadError::NativePrefix(
                            fsl_replay::NativeProtocolPrefixRefusal::JsonRead(
                                filament_canonical::ReadError::Limit(_)
                            )
                        )
                    ),
                    "{route}: {error:?}"
                );
                let failure = reader.recording_result_error(error);
                let legacy = command::output::error(&failure, false).unwrap();
                let native_bytes = crate::outcome_format::outcome_document_bytes(
                    &failure.outcome_document(Operation::Analyze),
                )
                .unwrap();
                let native: Value = serde_json::from_slice(&native_bytes).unwrap();
                assert_eq!(legacy["details"]["recording"], native["items"], "{route}");
                let retained = &native["items"][0];
                assert_eq!(
                    retained["accounting"],
                    serde_json::to_value(&original_accounting).unwrap(),
                    "{route}: actual Ok accounting stays exact"
                );
                assert_eq!(retained["category"], original_item["category"], "{route}");
                assert_eq!(
                    retained["result"], original_item["record"]["result"],
                    "{route}"
                );
                assert_eq!(
                    retained["cause"], original_item["record"]["cause"],
                    "{route}"
                );
                assert_eq!(
                    retained["diagnostic"], original_item["record"]["diagnostic"],
                    "{route}: acquisition cannot replace original partial evidence diagnostic"
                );
                for member in ["recording", "closure", "obligations"] {
                    assert_eq!(
                        retained[member], original_item[member],
                        "{route}: original {member}"
                    );
                }
                for member in [
                    "global",
                    "instance_recovery",
                    "projections",
                    "certificate",
                    "counterexample",
                    "evidence",
                ] {
                    assert!(
                        retained.get(member).is_none(),
                        "{route}: no partial {member}"
                    );
                }
                fsl_replay::read_outcome_document(&native_bytes).unwrap_or_else(|error| {
                    panic!("{route}: actual partial carrying display reads: {error:?}")
                });
                let mut missing_accounting = native.clone();
                missing_accounting["items"][0]
                    .as_object_mut()
                    .unwrap()
                    .remove("accounting");
                assert!(
                    reader
                        .read_recording_result(
                            &serde_json::to_vec(&missing_accounting).unwrap(),
                            READ_LIMITS
                        )
                        .is_err(),
                    "{route}: carrying byte shape cannot forge original Err over original Ok"
                );
                assert!(
                    fsl_replay::read_recording_result_entry(&missing_accounting["items"][0])
                        .is_err(),
                    "{route}: naked partial entry has no carrying original Err authority"
                );
                assert_eq!(
                    serde_json::to_value(settlement.accounting().as_ref().unwrap()).unwrap(),
                    serde_json::to_value(&original_accounting).unwrap(),
                    "{route}: private original accounting remains unchanged"
                );
                assert_eq!(executions, 1, "{route}: no repair or rerun");
            },
        )
        .unwrap_or_else(|error| {
            panic!("{route}: genuine lifecycle-refused input admits: {error:?}")
        });
        assert_eq!(executions, 1, "{route}");
    }
}

/// What one package-route recording run does under a caller
/// `i2.native_join_storage` bound.
#[derive(Debug)]
enum StorageProbe {
    /// The original computation did not recover the recorded instance.
    Stopped(String),
    /// The original result read back within the bound.
    Read,
    /// The read-back was refused; the legacy view's details.
    Denied(Value),
}

fn storage_probe(bound: u64) -> StorageProbe {
    let directory = fixture("package");
    let mut caller = caller_limits();
    assert!(fsl_foundation::SettingLimits::set_bound(
        &mut caller,
        fsl_foundation::Setting::I2NativeJoinStorage,
        bound
    ));
    command::with_analyze_execution(
        &directory.path().join("analyze.json"),
        RunLimits::default(),
        &caller,
        &NativeOnly,
        Vec::new(),
        &ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, compute) = execution.into_parts();
            let fresh = match compute.execute() {
                Ok(fresh) => fresh,
                Err(error) => return StorageProbe::Stopped(format!("{error:?}")),
            };
            let recovered = &fresh.value.as_value()["items"][0]["instance_recovery"][0];
            if recovered["outcome"] != "recovered" {
                return StorageProbe::Stopped(recovered.to_string());
            }
            let bytes = fresh.value.to_bytes().unwrap();
            match reader.read_recording_result(&bytes, READ_LIMITS) {
                Ok(_) => StorageProbe::Read,
                Err(error) => {
                    let failure = reader.recording_result_error(error);
                    let legacy = command::output::error(&failure, false).unwrap();
                    StorageProbe::Denied(legacy["details"].clone())
                }
            }
        },
    )
    .unwrap_or_else(|error| StorageProbe::Stopped(format!("{error:?}")))
}

/// FR-255-AC-67: a package-route recording reads its original result back
/// at the measured `i2.native_join_storage` need. One unit below it, the
/// computation still recovers the instance and the read-back's native-join
/// storage charge is refused, reporting the setting, the configured bound
/// and the non-zero consumed storage count of the run's `NativeJoinBudget`.
#[test]
#[trace("FR-255-AC-67")]
fn a_recording_storage_refusal_reports_the_native_join_budget_consumed_storage() {
    let storage = fsl_foundation::Setting::I2NativeJoinStorage;
    let (mut low, mut high) = (0_u64, 1_u64 << 40);
    assert!(matches!(storage_probe(high), StorageProbe::Read));
    while high - low > 1 {
        let middle = low + (high - low) / 2;
        if matches!(storage_probe(middle), StorageProbe::Read) {
            high = middle;
        } else {
            low = middle;
        }
    }
    let need = high;
    assert!(matches!(storage_probe(need), StorageProbe::Read), "{need}");
    let StorageProbe::Denied(details) = storage_probe(need - 1) else {
        panic!(
            "one below the read-back need {need}, the read-back refuses: {:?}",
            storage_probe(need - 1)
        );
    };
    assert_eq!(details["setting"], storage.name(), "{details}");
    assert_eq!(details["bound"], (need - 1).to_string(), "{details}");
    let consumed: u64 = details["consumed"]
        .as_str()
        .and_then(|text| text.parse().ok())
        .unwrap_or_else(|| panic!("a consumed storage count: {details}"));
    assert!(consumed > 0, "{details}");
    assert!(consumed <= need - 1, "{details}");
}
