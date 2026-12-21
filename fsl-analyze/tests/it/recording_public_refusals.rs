// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original recording evidence and invocation refusals at the public command surface.

mod sessions;

use filament_contract_model::{NativeJoinLocus, NativeJoinLocusSource};
use fsl_analyze::protocol_analysis::recording::{recording_assessment_native, RecordingAssessment};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, analyze_under, Workspace};
use crate::protocol_recording_fixture_handoffs::{
    authored_checkpoint, with_fixture_routes, FinalCheckpoint,
};

fn public_rows(assessment: &RecordingAssessment) -> Value {
    let mut rows = serde_json::to_value(assessment.obligations()).unwrap();
    for row in rows.as_array_mut().unwrap() {
        row["basis"] = json!("observed");
        match row["obligation"]["kind"].as_str() {
            Some("causal-edge") => row["obligation"]["kind"] = json!("causal-order"),
            Some("join") => row["obligation"]["kind"] = json!("control"),
            _ => {}
        }
    }
    rows
}

fn original_request(ws: &Workspace, route: &str, recording: &Value, root: Value) -> Value {
    let request_name = if route == "source" {
        "analyze.json"
    } else {
        "package-analyze.json"
    };
    let mut request: Value = serde_json::from_slice(
        &std::fs::read(ws.path(request_name)).expect("the genuine route owns its request"),
    )
    .unwrap();
    request["request"]["items"][0]["recording"] = recording["identity"].clone();
    request["request"]["items"][0]["assessed_root"] = root;
    request["request"]["items"][0]["execution_instance"] = recording["execution_instance"].clone();
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file":"public-refusal-recording.json", "identity":recording["identity"]}));
    request
}

fn absent_conclusions(entry: &Value, context: &str) {
    for member in [
        "global",
        "instance_recovery",
        "projections",
        "certification",
        "certificate",
        "evidence",
        "decisive",
        "counterexample",
        "replay",
    ] {
        assert!(
            entry.get(member).is_none(),
            "{context}: refused evidence carries no {member}: {entry}"
        );
    }
}

#[test]
#[trace(
    "FR-990-AC-16",
    "FR-990-AC-17",
    "FR-990-AC-20",
    "FR-895-AC-58",
    "FSpec-FR-737-AC-8"
)]
fn source_and_package_lifecycle_refusals_publish_original_rows_and_document_diagnostics() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        let original = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let selected: fsl_foundation::WorkflowInstanceKey =
            serde_json::from_value(original["execution_instance"].clone()).unwrap();
        let identity = fsl_semantics::model::observation::DocumentRef {
            authority: original["identity"]["authority"]
                .as_str()
                .unwrap()
                .to_owned(),
            identity: original["identity"]["identity"]
                .as_str()
                .unwrap()
                .to_owned(),
        };
        let root = crate::recording_root_input::caller_root(
            system.model(),
            &crate::fill::key("Cell"),
            &crate::fill::instance("c"),
            fsl_replay::ObservationIdentity {
                authority: "test/public-refusal-claim".into(),
                identity: "original-caller-root".into(),
            },
        );
        // A member name that RFC 6901 escapes, so the refusal pointer through
        // three object members is longer than any other string token of the
        // recording.
        let long_key = "a/b~".repeat(750);
        let long_pointer = format!(
            "/lifecycle/prefix/4/{}",
            long_key.replace('~', "~0").replace('/', "~1")
        );
        for (case, pointer, cause) in [
            (
                "horizon",
                "/lifecycle/horizon/observations",
                "invalid-value",
            ),
            (
                "post-state",
                "/lifecycle/prefix/4/post_state",
                "invalid-value",
            ),
            ("step-member", long_pointer.as_str(), "unknown-member"),
        ] {
            let mut recording = original.clone();
            match case {
                "step-member" => recording["lifecycle"]["prefix"][4][&long_key] = json!(1),
                "horizon" => recording["lifecycle"]["horizon"]["observations"] = json!(5),
                "post-state" => {
                    recording["lifecycle"]["prefix"][4]["post_state"] =
                        original["lifecycle"]["prefix"][3]["post_state"].clone();
                }
                _ => unreachable!("the test's two explicit evidence controls"),
            }
            let assessment = recording_assessment_native(
                system,
                &serde_json::to_vec(&recording).unwrap(),
                &identity,
                fsl_analyze::protocol_analysis::recording::RecordingPackageSelection {
                    compensation_limits: &Default::default(),
                    execution_instance: Some(&selected),
                    workflow_bindings: None,
                },
                budget,
                &mut crate::route::TestRoot::with_cancel(cancel).exec(),
                NativeJoinLocus {
                    source: NativeJoinLocusSource::PreparationOutput(0),
                    form: "public-recording-refusal-original-oracle",
                },
            )
            .unwrap_or_else(|error| {
                std::panic::panic_any((route.to_owned(), case, error))
            });
            let native = assessment
                .native_facts()
                .expect("original assessment owner");
            let refused = native
                .evidence_refusal()
                .expect("the actual evidence refuses");
            assert!(!refused.is_selection(), "{route}/{case}");
            assert_eq!(refused.pointer(), Some(pointer), "{route}/{case}");
            assert_eq!(
                refused.code().code(),
                "invalid_runtime_input",
                "{route}/{case}"
            );
            assert_eq!(refused.cause(), cause, "{route}/{case}");
            assert!(native.instance_recovery().is_none(), "{route}/{case}");
            let expected_rows = public_rows(&assessment);
            let compensation = expected_rows
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["obligation"]["kind"] == "compensation")
                .expect("the actual Refund registration remains decided");
            assert_eq!(compensation["witness"], json!([1, 4, 5]), "{route}/{case}");
            assert_eq!(
                compensation["attempt_outcomes"],
                json!([{"observation":4,"outcome":"successful"}]),
                "{route}/{case}"
            );
            assert_eq!(assessment.closure().state, "open", "{route}/{case}");
            let request = original_request(ws, route, &recording, root.clone());
            ws.write(
                "public-refusal-recording.json",
                &serde_json::to_vec(&recording).unwrap(),
            );
            let path = ws.write(
                "public-refusal-request.json",
                &serde_json::to_vec(&request).unwrap(),
            );
            let run = analyze_under(
                &path,
                &[
                    (fsl_foundation::Setting::I2NativeJoinStorage, 1_000_000_000),
                    (fsl_foundation::Setting::I2ReadStorageBytes, 1_000_000_000),
                ],
            );
            assert_eq!(run.exit, 20, "{route}/{case}: {}", run.document());
            let item = run.item(0);
            assert_eq!(item["obligations"], expected_rows, "{route}/{case}: {item}");
            assert_eq!(
                item["closure"],
                serde_json::to_value(assessment.closure()).unwrap(),
                "{route}/{case}: {item}"
            );
            assert_eq!(
                item["recording"], original["identity"],
                "{route}/{case}: {item}"
            );
            assert!(item["request"].is_object(), "{route}/{case}: {item}");
            assert_eq!(
                item["request"]["recording"], original["identity"],
                "{route}/{case}: the normal item retains its original request: {item}"
            );
            assert!(item["axes"].is_object(), "{route}/{case}: {item}");
            for member in ["result", "cause", "diagnostic"] {
                assert!(
                    item.get(member).is_none(),
                    "{route}/{case}: the normal FR-621 terminal owns {member} inside record: {item}"
                );
            }
            assert_eq!(
                item["record"]["settled_by"], "result",
                "{route}/{case}: {item}"
            );
            assert_eq!(
                item["record"]["result"], "declined",
                "{route}/{case}: {item}"
            );
            assert_eq!(
                item["record"]["cause"]["kind"], "invalid-input",
                "{route}/{case}: {item}"
            );
            let diagnostic = &item["record"]["diagnostic"];
            assert_eq!(
                diagnostic.as_object().unwrap().len(),
                3,
                "{route}/{case}: {item}"
            );
            assert_eq!(
                diagnostic["code"], "invalid_runtime_input",
                "{route}/{case}: {item}"
            );
            assert_eq!(diagnostic["cause"], cause, "{route}/{case}: {item}");
            assert_eq!(
                diagnostic["detail"]["pointer"], pointer,
                "{route}/{case}: {item}"
            );
            let document_diagnostics = item["diagnostics"]
                .as_array()
                .expect("carrying Document diagnostic");
            let correlated: Vec<_> = document_diagnostics
                .iter()
                .filter(|entry| {
                    entry["code"] == diagnostic["code"]
                        && entry["cause"] == diagnostic["cause"]
                        && entry["details"] == diagnostic["detail"]
                        && entry["locus"]["kind"] == "document"
                })
                .collect();
            assert_eq!(correlated.len(), 1, "{route}/{case}: {item}");
            let locus = &correlated[0]["locus"];
            assert_eq!(
                locus["document"], original["identity"],
                "{route}/{case}: {item}"
            );
            assert_eq!(locus["pointer"], pointer, "{route}/{case}: {item}");
            assert!(
                locus["path"].is_null()
                    || locus["path"]
                        == ws
                            .path("public-refusal-recording.json")
                            .to_string_lossy()
                            .as_ref(),
                "{route}/{case}: a retained path names the actual recording: {item}"
            );
            absent_conclusions(&item, &format!("{route}/{case}/item"));
            absent_conclusions(&item["record"], &format!("{route}/{case}/terminal"));
            let read = fsl_replay::read_outcome_document(&run.stdout).unwrap_or_else(|error| {
                panic!("{route}/{case}: actual carrying refusal reads: {error}")
            });
            assert_eq!(read.items()[0], item, "{route}/{case}");
        }
    });
}

#[test]
#[trace("FR-990-AC-20", "FSpec-FR-520-AC-22")]
fn source_and_package_missing_origin_selection_refuses_before_retaining_recording_rows() {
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
                authority: "test/public-refusal-claim".into(),
                identity: "original-caller-root".into(),
            },
        );
        let mut request = original_request(ws, route, &recording, root);
        request["request"]["items"][0]
            .as_object_mut()
            .unwrap()
            .remove("execution_instance");
        ws.write(
            "public-refusal-recording.json",
            &serde_json::to_vec(&recording).unwrap(),
        );
        let path = ws.write(
            "public-refusal-request.json",
            &serde_json::to_vec(&request).unwrap(),
        );
        let run = analyze(&path);
        assert_eq!(run.exit, 20, "{route}: {}", run.document());
        let item = run.item(0);
        assert_eq!(
            item["record"]["settled_by"], "disposition",
            "{route}: {item}"
        );
        assert!(item["record"].get("result").is_none(), "{route}: {item}");
        assert!(item["record"].get("cause").is_none(), "{route}: {item}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{route}: {item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["cause"], "missing-member",
            "{route}: {item}"
        );
        assert_eq!(
            item["record"]["diagnostic"]["detail"]["member"], "execution_instance",
            "{route}: {item}"
        );
        for entry in [&item, &item["record"]] {
            for member in ["obligations", "closure", "recording", "prefixes"] {
                assert!(
                    entry.get(member).is_none(),
                    "{route}: pre-raw refusal retains no {member}: {item}"
                );
            }
            absent_conclusions(entry, route);
        }
    });
}

/// FR-620-AC-17, FSpec FR-071-AC-34: on the source and the package route, a
/// protocol function-target item without its caller-selected invocation or
/// source observation is refused at that member before any item runs.
#[test]
#[trace("FR-620-AC-17", "FSpec-FR-071-AC-34")]
fn source_and_package_function_target_item_without_identities_is_refused_before_any_item_runs() {
    with_fixture_routes(|route, ws, _, _, _, _| {
        for member in ["invocation", "source_observation"] {
            let request_name = if route == "source" {
                "analyze.json"
            } else {
                "package-analyze.json"
            };
            let mut request: Value = serde_json::from_slice(
                &std::fs::read(ws.path(request_name)).expect("the genuine route owns its request"),
            )
            .unwrap();
            request["request"]["items"] = json!([{"claim": "Pay", "kind": "finite-replay",
                "trace": {"authority": "test", "identity": "trace"}}]);
            ws.write("function-target-trace.json", b"{}");
            request["request"]["documents"]
                .as_array_mut()
                .unwrap()
                .push(json!({
                    "file": "function-target-trace.json",
                    "identity": {"authority": "test", "identity": "trace"}
                }));
            assert!(
                member != "invocation" || request["request"][member].is_object(),
                "{route}: the fixture selects {member}"
            );
            request["request"].as_object_mut().unwrap().remove(member);
            let path = ws.write(
                &format!("function-target-without-{member}.json"),
                &serde_json::to_vec(&request).unwrap(),
            );
            let run = analyze(&path);
            let outcome = run.document();
            assert_eq!(run.exit, 20, "{route}/{member}: {outcome}");
            assert_eq!(outcome["items"], json!([]), "{route}/{member}: {outcome}");
            assert_eq!(
                outcome["diagnostics"][0]["code"], "invalid-request",
                "{route}/{member}: {outcome}"
            );
            let message = outcome["diagnostics"][0]["message"]
                .as_str()
                .unwrap_or_default();
            let spelled = member.replace('_', " ");
            assert!(
                message.contains(member) || message.contains(&spelled),
                "{route}/{member}: {outcome}"
            );
        }
    });
}
