// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-644 "Protocol obligations": a protocol stream over the genuine compiler
//! and package inputs settles through the package run's own FR-896 recording
//! item, so its terminal, rows and exit equal the `native-analyze/2` package
//! request's `global-conformance` item over the same recording.

use super::*;
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{
    self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
};
use std::io::BufRead as _;

fn raised(mut limits: CommandLimits) -> CommandLimits {
    for setting in [
        fsl_foundation::Setting::I2WorkUnits,
        fsl_foundation::Setting::I2NativeJoinStorage,
        fsl_foundation::Setting::I2ReadStorageBytes,
    ] {
        assert!(fsl_foundation::SettingLimits::set_bound(
            &mut limits,
            setting,
            1_000_000_000
        ));
    }
    limits
}

fn caller_root(system: &ProtocolSystem<'_, Sc>) -> Value {
    crate::recording_root_input::caller_root(
        system.model(),
        &crate::fill::key("Cell"),
        &crate::fill::instance("c"),
        fsl_replay::ObservationIdentity {
            authority: "test/stream".into(),
            identity: "original-caller".into(),
        },
    )
}

/// The package request's recording item over `recording`: its FR-621 entry
/// and the request's exit code.
fn finite(ws: &Workspace, recording: &Value, root: Option<&Value>) -> (Value, u8) {
    let mut request: Value =
        serde_json::from_slice(&std::fs::read(ws.path("package-analyze.json")).unwrap()).unwrap();
    let item = &mut request["request"]["items"][0];
    item["recording"] = recording["identity"].clone();
    item["execution_instance"] = recording["execution_instance"].clone();
    if let Some(root) = root {
        item["assessed_root"] = root.clone();
    }
    request["request"]["documents"]
        .as_array_mut()
        .unwrap()
        .push(json!({"file": "stream-recording.json", "identity": recording["identity"]}));
    ws.write(
        "stream-recording.json",
        &serde_json::to_vec(recording).unwrap(),
    );
    let path = ws.write("finite.json", &serde_json::to_vec(&request).unwrap());
    let result = command::analyze_with_limits(
        &path,
        RunLimits::default(),
        &raised(CommandLimits::analyze()),
        &crate::analyze_cli_support::Fr290,
        &Cancel::new(),
    )
    .expect("the finite package request settles");
    (
        result.value.as_value()["items"][0].clone(),
        result.exit_code,
    )
}

/// The records that stream `recording`: each observation in array order with
/// the send it correlates with, its closure and lifecycle, and the end.
fn records(recording: &Value) -> Vec<u8> {
    let correlations = recording["correlations"].as_array().unwrap();
    let mut lines = String::new();
    for (index, observation) in recording["observations"]
        .as_array()
        .unwrap()
        .iter()
        .enumerate()
    {
        let mut record = json!({"observation": observation});
        if let Some(link) = correlations.iter().find(|link| link["receive"] == index) {
            record["correlates"] = link["send"].clone();
        }
        lines.push_str(&format!("{record}\n"));
    }
    let mut closure = json!({"closure": recording["closure"]});
    if let Some(lifecycle) = recording.get("lifecycle") {
        closure["lifecycle"] = lifecycle.clone();
    }
    lines.push_str(&format!("{closure}\n"));
    lines.push_str("{\"end\": true}\n");
    lines.into_bytes()
}

/// The protocol stream of `recording` over the source request's program,
/// models, documents, subject and clocks: its events, summary and exit.
fn stream(
    ws: &Workspace,
    name: &str,
    recording: &Value,
    root: Option<&Value>,
) -> (Vec<Value>, Value, u8) {
    let source: Value =
        serde_json::from_slice(&std::fs::read(ws.path("analyze.json")).unwrap()).unwrap();
    let mut request = json!({});
    for member in [
        "models",
        "program",
        "libraries",
        "documents",
        "subject",
        "clocks",
    ] {
        if let Some(value) = source["request"].get(member) {
            request[member] = value.clone();
        }
    }
    request["protocol"] = json!({"name": name, "recording": recording["identity"],
        "execution_instance": recording["execution_instance"]});
    if let Some(root) = root {
        request["protocol"]["assessed_root"] = root.clone();
    }
    let path = ws.write(
        "stream.json",
        &serde_json::to_vec(&json!({"format":"native-monitor/2","accounting_policy":"filament.value.accounting/v2", "request": request})).unwrap(),
    );
    let mut events = Vec::new();
    let summary = command::monitor(
        &path,
        std::io::Cursor::new(records(recording)).split(b'\n'),
        &mut |event| events.push(event.as_value().clone()),
        MonitorProviders {
            negotiate: &crate::analyze_cli_support::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        &raised(CommandLimits::monitor(MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        })),
        &Cancel::new(),
    )
    .expect("the protocol stream summarises");
    (events, summary.as_value().clone(), summary.exit_code)
}

/// The stream equals the finite item over `recording`: terminal record, rows,
/// global result, closure, recovery and exit code. Returns the summary, the
/// stream's events and the finite item.
fn stream_equals_finite_with_events(
    ws: &Workspace,
    name: &str,
    recording: &Value,
    root: Option<&Value>,
) -> (Value, Vec<Value>, Value) {
    let (item, finite_exit) = finite(ws, recording, root);
    let (events, summary, exit) = stream(ws, name, recording, root);
    assert!(
        events.iter().all(|event| event.get("refusal").is_none()),
        "{events:?}"
    );
    assert_eq!(exit, finite_exit, "{summary}\n{item}");
    let streamed = &summary["protocol"]["item"];
    for member in [
        "record",
        "global",
        "obligations",
        "closure",
        "instance_recovery",
    ] {
        assert_eq!(
            streamed.get(member),
            item.get(member),
            "{member}: {summary}\n{item}"
        );
    }
    if let Some(result) = item["record"].get("result") {
        assert_eq!(
            &summary["protocol"]["terminal"]["result"], result,
            "{summary}"
        );
    }
    if let Some(label) = item["global"].get("label") {
        assert_eq!(&summary["protocol"]["global"]["label"], label, "{summary}");
    }
    (summary, events, item)
}

fn stream_equals_finite(
    ws: &Workspace,
    name: &str,
    recording: &Value,
    root: Option<&Value>,
) -> Value {
    stream_equals_finite_with_events(ws, name, recording, root).0
}

/// FR-644-AC-28: a closure and admitted lifecycle prove `Uncertified`, equal
/// to the finite item; with no lifecycle the stream never proves.
#[test]
#[trace("FR-644-AC-28", "FR-895-AC-64")]
fn a_qualified_lifecycle_stream_proves_uncertified_as_the_finite_item_does() {
    with_fixture_routes_for(
        COMPLETE,
        "Complete",
        FixtureModel::Fill,
        None,
        |route, ws, system, _, _, _| {
            if route != "source" {
                return;
            }
            let root = caller_root(system);
            let recording = complete_recording(system);
            let (summary, events, item) =
                stream_equals_finite_with_events(ws, "Complete", &recording, Some(&root));
            // The closure record changes the pending closure row;
            // its event is required before `settled` is read, and its row is
            // the finite item's.
            let closure_rows = |record: Option<usize>| -> Vec<&Value> {
                events
                    .iter()
                    .filter(|event| record.is_none_or(|at| event["record"] == at))
                    .filter(|event| event["row"]["obligation"]["kind"] == "closure")
                    .collect()
            };
            assert!(
                closure_rows(None)
                    .iter()
                    .any(|event| event["row"]["verdict"] == "pending"),
                "{events:?}"
            );
            let at_closure = recording["observations"].as_array().unwrap().len();
            let changed = closure_rows(Some(at_closure));
            assert_eq!(changed.len(), 1, "{events:?}");
            assert_eq!(changed[0]["settled"], true);
            assert_eq!(changed[0]["row"]["verdict"], "satisfied");
            let finite_row = item["obligations"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["obligation"]["kind"] == "closure")
                .expect("the finite closure row");
            for member in ["obligation", "verdict", "witness"] {
                assert_eq!(changed[0]["row"][member], finite_row[member], "{member}");
            }
            assert_eq!(
                summary["protocol"]["terminal"],
                json!({"result": "proved", "certification": "uncertified"}),
                "{summary}"
            );
            assert_eq!(summary["protocol"]["global"]["label"], "proved");

            let mut absent = recording.clone();
            absent.as_object_mut().unwrap().remove("lifecycle");
            let summary = stream_equals_finite(ws, "Complete", &absent, Some(&root));
            assert_ne!(
                summary["protocol"]["terminal"]["result"], "proved",
                "{summary}"
            );
        },
    );
}

/// FR-644-AC-28: a mismatched or invalid lifecycle settles as the finite
/// item settles it, never as a proof.
#[test]
#[trace("FR-644-AC-28")]
fn a_mismatched_or_invalid_lifecycle_settles_as_the_finite_item() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        if route != "source" {
            return;
        }
        let root = caller_root(system);
        let recovered = authored_checkpoint(
            system,
            budget,
            cancel,
            definition,
            FinalCheckpoint::Recovered,
        );
        let mut mismatched = recovered.clone();
        // An authentic earlier full key, supplied at the wrong checkpoint.
        mismatched["lifecycle"]["prefix"][4]["post_state"] =
            recovered["lifecycle"]["prefix"][3]["post_state"].clone();
        let mut invalid = recovered.clone();
        invalid["lifecycle"]["horizon"]["observations"] = 5.into();
        for recording in [mismatched, invalid] {
            let summary = stream_equals_finite(ws, "Pay", &recording, Some(&root));
            assert_ne!(
                summary["protocol"]["terminal"]["result"], "proved",
                "{summary}"
            );
        }
    });
}

/// FR-644-AC-30: a compensation pending, failed and completed (a qualified
/// successful recovery over the original effect, attempt, binding and
/// horizon), each as a stream, gives the finite item's rows and summary.
#[test]
#[trace("FR-644-AC-30")]
fn a_pending_failed_and_complete_compensation_stream_equals_the_finite_item() {
    with_fixture_routes(|route, ws, system, budget, cancel, definition| {
        if route != "source" {
            return;
        }
        let root = caller_root(system);
        // (recording, recovery outcome, compensation verdict, attempt outcomes)
        let cases = [
            (
                authored_checkpoint(
                    system,
                    budget,
                    cancel,
                    definition,
                    FinalCheckpoint::Activated,
                ),
                "pending",
                "pending",
                vec![],
            ),
            (
                authored_checkpoint(
                    system,
                    budget,
                    cancel,
                    definition,
                    FinalCheckpoint::Unrecovered,
                ),
                "unrecovered",
                "satisfied",
                vec!["successful"],
            ),
            (
                authored_checkpoint(
                    system,
                    budget,
                    cancel,
                    definition,
                    FinalCheckpoint::Recovered,
                ),
                "recovered",
                "satisfied",
                vec!["successful"],
            ),
            // A real failed attempt, then the qualified recovery.
            (
                authored_retry_checkpoint(system, budget, cancel, definition),
                "recovered",
                "satisfied",
                vec!["failed", "successful"],
            ),
        ];
        for (recording, recovery, verdict, attempts) in cases {
            let summary = stream_equals_finite(ws, "Pay", &recording, Some(&root));
            let item = &summary["protocol"]["item"];
            assert_eq!(
                item["instance_recovery"][0]["outcome"], recovery,
                "{summary}"
            );
            let compensation = summary["protocol"]["obligations"]
                .as_array()
                .unwrap()
                .iter()
                .find(|row| row["obligation"]["kind"] == "compensation")
                .expect("the Refund registration row");
            assert_eq!(compensation["verdict"], verdict, "{compensation}");
            let outcomes: Vec<&str> = compensation["attempt_outcomes"]
                .as_array()
                .map(|outcomes| {
                    outcomes
                        .iter()
                        .map(|outcome| outcome["outcome"].as_str().unwrap())
                        .collect()
                })
                .unwrap_or_default();
            assert_eq!(outcomes, attempts, "{compensation}");
        }
    });
}

/// FR-644-AC-36: a stream without `assessed_root`, or whose root lacks its
/// `subject`, streams its rows and
/// settles declined `invalid-input` naming the member, as FR-896-AC-12
/// settles the finite item.
#[test]
#[trace("FR-644-AC-36", "FR-896-AC-12")]
fn a_stream_without_an_assessed_root_declines_as_the_finite_item() {
    with_fixture_routes_for(
        COMPLETE,
        "Complete",
        FixtureModel::Fill,
        None,
        |route, ws, system, _, _, _| {
            if route != "source" {
                return;
            }
            let recording = complete_recording(system);
            let mut subjectless = caller_root(system);
            subjectless.as_object_mut().unwrap().remove("subject");
            for (root, member) in [
                (None, "assessed_root"),
                (Some(&subjectless), "assessed_root.subject"),
            ] {
                let summary = stream_equals_finite(ws, "Complete", &recording, root);
                assert_eq!(summary["protocol"]["terminal"]["result"], "declined");
                assert_eq!(summary["protocol"]["terminal"]["cause"], "invalid-input");
                let diagnostic = &summary["protocol"]["item"]["record"]["diagnostic"];
                assert_eq!(diagnostic["code"], "invalid_runtime_input", "{summary}");
                assert_eq!(diagnostic["cause"], "missing-member", "{summary}");
                assert_eq!(diagnostic["detail"]["member"], member, "{summary}");
            }
        },
    );
}
