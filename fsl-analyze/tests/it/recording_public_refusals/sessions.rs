// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public one-shot recording result reads retain their original native association.

use filament_exact::Cancel;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, AnalyzeReadError, AnalyzeReadLimits, CommandLimits, CommandRunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::protocol_recording_fixture_handoffs::{
    authored_checkpoint, with_fixture_routes, FinalCheckpoint,
};

use super::original_request;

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

fn expect_native_payload_refusal(error: AnalyzeReadError, member: &str) {
    match error {
        AnalyzeReadError::Outcome(fsl_replay::OutcomeReadError::Recording {
            locus,
            cause: fsl_replay::RecordingResultCause::InvalidValue,
            pointer,
        }) => {
            assert_eq!(locus, "/items/0");
            assert!(
                pointer.starts_with(member),
                "{member}: actual pointer {pointer}"
            );
        }
        other => panic!("{member}: expected original recording mismatch, got {other:?}"),
    }
}

#[test]
#[trace("FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-20", "FR-990-AC-17")]
fn source_and_package_same_session_read_supplied_recording_bytes_and_preserve_wrapper_parity() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        let recording = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let root = crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            fsl_replay::ObservationIdentity {
                authority: "test/public-session-claim".into(),
                identity: "original-caller-root".into(),
            },
        );
        let request = original_request(ws, route, &recording, root);
        ws.write(
            "public-refusal-recording.json",
            &serde_json::to_vec(&recording).unwrap(),
        );
        let path = ws.write(
            "public-session-request.json",
            &serde_json::to_vec(&request).unwrap(),
        );
        let mut executions = 0;
        let original = command::with_analyze_execution(
            &path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                executions += 1;
                let fresh = compute.execute().expect("one actual native computation");
                let original = fresh.value.as_value().clone();
                let bytes = fresh.value.to_bytes().expect("the original public writer");
                let read = reader.read_recording_result(&bytes, READ_LIMITS)
                    .unwrap_or_else(|error| panic!("{route}: same original completion must read: {error:?}"));
                assert_eq!(read.items()[0], original["items"][0], "{route}");
                assert_eq!(read.items()[0]["recording"], recording["identity"], "{route}");
                assert_eq!(read.items()[0]["instance_recovery"][0]["outcome"], "recovered", "{route}");
                let row = original["items"][0]["obligations"].as_array().unwrap().iter()
                    .position(|row| row["obligation"]["kind"] == "compensation")
                    .expect("actual original Refund row");
                assert_eq!(original["items"][0]["obligations"][row]["witness"], json!([1,4,5]), "{route}");
                assert_eq!(original["items"][0]["obligations"][row]["attempt_outcomes"], json!([{"observation":4,"outcome":"successful"}]), "{route}");
                for changed_member in ["obligations", "instance_recovery", "recording"] {
                    let mut changed = original.clone();
                    match changed_member {
                        "obligations" => {
                            changed["items"][0]["obligations"][row]["witness"][1] = json!(3);
                            changed["items"][0]["obligations"][row]["attempt_outcomes"][0]["observation"] = json!(3);
                            if changed["items"][0]["record"].get("obligations").is_some() {
                                changed["items"][0]["record"]["obligations"][row]["witness"][1] = json!(3);
                                changed["items"][0]["record"]["obligations"][row]["attempt_outcomes"][0]["observation"] = json!(3);
                            }
                        }
                        "instance_recovery" => {
                            changed["items"][0]["instance_recovery"][0]["outcome"] = json!("unrecovered");
                            if changed["items"][0]["record"].get("instance_recovery").is_some() {
                                changed["items"][0]["record"]["instance_recovery"][0]["outcome"] = json!("unrecovered");
                            }
                        }
                        "recording" => {
                            changed["items"][0]["recording"]["identity"] = json!("not-the-original-recording");
                            if changed["items"][0]["record"].get("recording").is_some() {
                                changed["items"][0]["record"]["recording"]["identity"] = json!("not-the-original-recording");
                            }
                        }
                        _ => unreachable!("three explicit original payload mutations"),
                    }
                    let bytes = serde_json::to_vec(&changed).unwrap();
                    let structurally_read = fsl_replay::read_outcome_document(&bytes)
                        .unwrap_or_else(|error| panic!("{route}/{changed_member}: valid shape is not original authority: {error}"));
                    assert_eq!(structurally_read.items()[0][changed_member], changed["items"][0][changed_member]);
                    let error = reader.read_recording_result(&bytes, READ_LIMITS)
                        .expect_err("changed supplied bytes cannot use the original recording owner");
                    expect_native_payload_refusal(error, &format!("/{changed_member}"));
                }
                let error = reader.read_recording_result(
                    &bytes,
                    AnalyzeReadLimits { bytes: 1, ..READ_LIMITS },
                ).expect_err("actual reader byte limit is imposed after execution");
                assert!(matches!(
                    error,
                    AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::JsonRead(
                        filament_canonical::ReadError::Limit(_)
                    ))
                ), "{route}: the original canonical byte limit survives: {error:?}");
                assert_eq!(executions, 1, "reading and local denial never execute again");
                original
            },
        ).expect("the real Source/package operation admits");
        assert_eq!(executions, 1, "{route}");
        let wrapped = command::analyze_with_providers_and_limits(
            &path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
        )
        .expect("the existing public wrapper uses the same native result path");
        assert_eq!(
            wrapped.value.as_value(),
            &original,
            "{route}: wrapper and one-shot result agree"
        );
    });
}

#[test]
#[trace("FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-20")]
fn source_and_package_recording_reads_require_execution_and_the_original_selection() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        let original_recording = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let root = crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            fsl_replay::ObservationIdentity {
                authority: "test/public-session-claim".into(),
                identity: "original-caller-root".into(),
            },
        );
        let request = original_request(ws, route, &original_recording, root.clone());
        ws.write(
            "public-refusal-recording.json",
            &serde_json::to_vec(&original_recording).unwrap(),
        );
        let path = ws.write(
            "public-session-request.json",
            &serde_json::to_vec(&request).unwrap(),
        );
        let bytes = command::with_analyze_execution(
            &path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let fresh = compute
                    .execute()
                    .expect("actual original native computation");
                let bytes = fresh.value.to_bytes().expect("the original public writer");
                let read = reader
                    .read_recording_result(&bytes, READ_LIMITS)
                    .expect("the same actual session reads its output");
                assert_eq!(read.items()[0]["recording"], original_recording["identity"]);
                bytes
            },
        )
        .expect("original operation admission");
        command::with_analyze_execution(
            &path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, _unexecuted) = execution.into_parts();
                assert!(
                    matches!(
                        reader.read_recording_result(&bytes, READ_LIMITS),
                        Err(AnalyzeReadError::Context("/owner"))
                    ),
                    "{route}: admitting the request supplies no original native completion"
                );
            },
        )
        .expect("the unexecuted context still admits the actual request");
        let mut foreign_recording = original_recording.clone();
        foreign_recording["identity"]["identity"] = json!("foreign-actual-recording");
        let mut foreign_request = original_request(ws, route, &foreign_recording, root);
        foreign_request["request"]["documents"]
            .as_array_mut()
            .unwrap()
            .last_mut()
            .unwrap()["file"] = json!("foreign-actual-recording.json");
        ws.write(
            "foreign-actual-recording.json",
            &serde_json::to_vec(&foreign_recording).unwrap(),
        );
        let foreign_path = ws.write(
            "foreign-session-request.json",
            &serde_json::to_vec(&foreign_request).unwrap(),
        );
        command::with_analyze_execution(
            &foreign_path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                let foreign = compute.execute().expect("a real distinct native recording selection");
                assert_eq!(foreign.value.as_value()["items"][0]["recording"], foreign_recording["identity"]);
                assert!(matches!(
                    reader.read_recording_result(&bytes, READ_LIMITS),
                    Err(AnalyzeReadError::Context("/items/request"))
                ), "{route}: another recording's real completion cannot authorize the original bytes");
            },
        ).expect("foreign actual recording request admits independently");
    });
}
#[test]
#[trace("FR-621-AC-33", "FR-621-AC-34", "FR-621-AC-35", "FR-990-AC-20")]
fn source_and_package_mixed_session_retains_ordinary_numbers_and_protects_original_recording_position(
) {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        let recording = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let root = crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            fsl_replay::ObservationIdentity {
                authority: "test/public-mixed-claim".into(),
                identity: "original-caller-root".into(),
            },
        );
        let mut request = original_request(ws, route, &recording, root);
        let recorded_item = request["request"]["items"][0].clone();
        let mut ordinary_item = recorded_item.clone();
        for member in [
            "recording",
            "assessed_root",
            "execution_instance",
            "workflow_bindings",
            "population",
            "assessment",
        ] {
            ordinary_item.as_object_mut().unwrap().remove(member);
        }
        // The existing every-behaviour route executes under its actual state
        // bound rather than attempting unbounded search beside the recording.
        ordinary_item["temporal"] = json!({"limits":{"max_states":1}});
        request["request"]["items"] = json!([ordinary_item, recorded_item]);
        ws.write(
            "public-refusal-recording.json",
            &serde_json::to_vec(&recording).unwrap(),
        );
        let path = ws.write(
            "public-mixed-session-request.json",
            &serde_json::to_vec(&request).unwrap(),
        );
        let mut executions = 0;
        command::with_analyze_execution(
            &path,
            CommandRunLimits::default(),
            &caller_limits(),
            &crate::analyze_cli_support::Fr290,
            Vec::new(),
            &ProviderOptions::default(),
            &Cancel::new(),
            |execution| {
                let (reader, compute) = execution.into_parts();
                executions += 1;
                let fresh = compute.execute().expect("one actual mixed native computation");
                let original = fresh.value.as_value();
                let original_items = original["items"].as_array().expect("the two selected items");
                assert_eq!(original_items.len(), 2, "{route}: {original}");
                assert!(original_items[0]["request"].get("recording").is_none(), "{route}: {original}");
                assert!(original_items[0].get("recording").is_none(), "{route}: {original}");
                assert_eq!(original_items[0]["record"]["settled_by"], "result", "{route}: {original}");
                assert_eq!(original_items[0]["record"]["result"], "incomplete", "{route}: actual bounded every-behaviour execution: {original}");
                assert_eq!(original_items[0]["record"]["cause"]["kind"], "limit-reached", "{route}: {original}");
                assert_eq!(original_items[1]["recording"], recording["identity"], "{route}: {original}");
                assert_eq!(original_items[1]["instance_recovery"][0]["outcome"], "recovered", "{route}: {original}");
                let original_bytes = fresh.value.to_bytes().expect("the actual public mixed writer");
                let read = reader.read_recording_result(&original_bytes, READ_LIMITS)
                    .unwrap_or_else(|error| panic!("{route}: original mixed result reads: {error:?}"));
                assert_eq!(read.items(), original_items.as_slice(), "{route}");
                let mut changed = original.clone();
                for detail in [
                    r#"{"ratio":1.25,"small":1e-7}"#,
                    r#"{"ratio":1.5,"small":2.5e-8}"#,
                ] {
                    let detail: Value = serde_json::from_str(detail).unwrap();
                    changed["items"][0]["ordinary_detail"] = detail.clone();
                    let bytes = serde_json::to_vec(&changed).unwrap();
                    let generic = fsl_replay::read_outcome_document(&bytes)
                        .expect("the existing ordinary item contract admits these numeric values");
                    assert_eq!(generic.items()[0]["ordinary_detail"], detail, "{route}");
                    let read = reader.read_recording_result(&bytes, READ_LIMITS)
                        .unwrap_or_else(|error| panic!("{route}: original ordinary policy retains supplied numbers: {error:?}"));
                    assert_eq!(read.items()[0]["ordinary_detail"], detail, "{route}");
                    assert_eq!(read.items()[1], original_items[1], "{route}: recording rows, summaries and terminal remain original");
                }
                let mut protected = changed.clone();
                protected["items"][1]["ordinary_detail"] = json!({"ratio":1.25});
                let protected_bytes = serde_json::to_vec(&protected).unwrap();
                fsl_replay::read_outcome_document(&protected_bytes)
                    .expect("the same open extension has valid result shape at either item");
                assert!(matches!(
                    reader.read_recording_result(&protected_bytes, READ_LIMITS),
                    Err(AnalyzeReadError::NativePrefix(
                        fsl_replay::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer }
                    )) if pointer == "/items/1/ordinary_detail/ratio"
                ), "{route}: original recording position keeps strict numeric ownership");
                changed["items"].as_array_mut().unwrap().swap(0, 1);
                assert!(matches!(
                    reader.read_recording_result(&serde_json::to_vec(&changed).unwrap(), READ_LIMITS),
                    Err(AnalyzeReadError::NativePrefix(
                        fsl_replay::NativeProtocolPrefixRefusal::NumberHintMismatch { pointer }
                    )) if pointer == "/items/1/ordinary_detail/ratio"
                ), "{route}: candidate item order cannot move the original ordinary numeric policy");
                assert_eq!(executions, 1, "supplied bytes never execute the mixed computation again");
            },
        ).expect("the actual Source/package mixed request admits");
        assert_eq!(executions, 1, "{route}");
    });
}

#[test]
#[trace("FR-621-AC-34", "FR-621-AC-35", "FR-621-AC-36", "FR-895-AC-58")]
fn source_and_package_postexecution_read_preserves_actual_requested_and_deadline_sources() {
    use filament_exact::CancelCause;
    with_fixture_routes(|route, ws, system, budget, native_cancel, definition| {
        let recording = authored_checkpoint(
            system,
            budget,
            native_cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let root = crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            fsl_replay::ObservationIdentity {
                authority: "test/read-cancel".into(),
                identity: "original-root".into(),
            },
        );
        let request = original_request(ws, route, &recording, root);
        ws.write(
            "public-refusal-recording.json",
            &serde_json::to_vec(&recording).unwrap(),
        );
        let path = ws.write(
            "read-cancel-request.json",
            &serde_json::to_vec(&request).unwrap(),
        );
        for cause in [CancelCause::Requested, CancelCause::Deadline] {
            let cancel = Cancel::new();
            command::with_analyze_execution(&path, CommandRunLimits::default(), &caller_limits(), &crate::analyze_cli_support::Fr290,
                Vec::new(), &ProviderOptions::default(), &cancel, |operation| {
                let (reader, compute) = operation.into_parts();
                let fresh = compute.execute().expect("one actual native completion before cancellation");
                let bytes = fresh.value.to_bytes().unwrap();
                assert_eq!(fresh.value.as_value()["items"][0]["instance_recovery"][0]["outcome"], "recovered", "{route}");
                cancel.cancel(cause);
                let stopped = reader.read_recording_result(&bytes, AnalyzeReadLimits{bytes:1,..READ_LIMITS})
                    .expect_err("actual original cancellation precedes a candidate byte limit");
                assert!(matches!(&stopped, AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(actual)) if *actual==cause), "{route}: {stopped:?}");
                let original = std::error::Error::source(&stopped).expect("original typed lower source");
                assert!(matches!(original.downcast_ref::<fsl_replay::NativeProtocolPrefixRefusal>(), Some(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(actual)) if *actual==cause));
                cancel.cancel(if cause == CancelCause::Requested {CancelCause::Deadline} else {CancelCause::Requested});
                let again = reader.read_recording_result(&bytes, READ_LIMITS).expect_err("original first cancellation remains authoritative");
                assert!(matches!(again, AnalyzeReadError::NativePrefix(fsl_replay::NativeProtocolPrefixRefusal::Cancelled(actual)) if actual==cause));
            }).expect("the original Source/package recording operation exists");
        }
    });
}
