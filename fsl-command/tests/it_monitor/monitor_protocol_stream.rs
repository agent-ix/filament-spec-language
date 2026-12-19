// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-644 "Protocol obligations": the monitor command over a protocol
//! request streams recording observations and decides them as FR-895 does.

use std::io::BufRead;
use std::path::{Path, PathBuf};
use std::sync::OnceLock;

use filament_exact::{Cancel, CancelCause};
use fsl_analyze::provider::ProviderOptions;
use fsl_command::command::{self, MonitorProviders, RunLimits};
use ix_trace_rs::trace;
use serde_json::{json, Value};

const PROTOCOL: &str = "record Ack { ok: Boolean; }\n\
     protocol Flow using pp over (k: M::Core) on origin {\n\
     role Buyer on M::Cell;\nrole Seller on M::Cell;\n\
     channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
     run sequence Main {\n\
     send Placed via Order as (placed: Ack) { true };\n\
     receive Got via Order of Placed as (got: Ack) { true };\n\
     choice Decide by Seller visible (got.ok) {\n\
       case no when { not got.ok } sequence Cancel { }\n\
       case yes when { got.ok } sequence Ship { }\n\
     } }\n\
     finish Done as (zz: Boolean) { true };\n}\n";

struct Case {
    directory: tempfile::TempDir,
}

impl Case {
    fn new(source: &str) -> Self {
        let directory = tempfile::tempdir().expect("a private working directory");
        let case = Self { directory };
        case.write("program.fsl", crate::litmus::unit_text(source).as_bytes());
        case.write("model.json", &crate::litmus::resulting_document());
        case
    }

    fn write(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let path = self.directory.path().join(name);
        std::fs::write(&path, bytes).expect("the case file is written");
        path
    }

    fn request(&self, extra: Value) -> PathBuf {
        let mut request = json!({
            "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "model.json",
                "authority": "test", "identity": "counter-model", "document": "Counter",
                "formal_revision": 1}}],
            "program": {"source": {"file": "program.fsl", "authority": "test",
                "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
            "protocol": {"name": "Flow", "recording": recording_identity(),
                "execution_instance": key()}
        });
        for (member, value) in extra.as_object().expect("extra members") {
            request[member] = value.clone();
        }
        self.write(
            "monitor.json",
            json!({"format": "native-monitor/1", "request": request})
                .to_string()
                .as_bytes(),
        )
    }
}

fn recording_identity() -> Value {
    json!({"authority": "test", "identity": "recording"})
}

fn key() -> Value {
    serde_json::to_value(
        fsl_foundation::WorkflowInstanceKey::try_new("recording-test".into(), vec![0, 255, 128])
            .unwrap(),
    )
    .unwrap()
}

fn send() -> Value {
    json!({"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer", "instance": key(),
        "keys": {"message": "m-1", "delivery": "d-1"}, "record": {"ok": true}})
}

fn second_send() -> Value {
    json!({"kind": "send", "node": "Flow::Main::Placed", "role": "Buyer", "instance": key(),
        "keys": {"message": "m-2", "delivery": "d-2"}, "record": {"ok": true}})
}

fn receive() -> Value {
    json!({"kind": "receive", "node": "Flow::Main::Got", "role": "Seller", "instance": key(),
        "keys": {"message": "m-1", "delivery": "d-1"}, "record": {"ok": true}})
}

fn decide() -> Value {
    json!({"kind": "case", "node": "Flow::Main::Decide::yes", "role": "Seller",
        "instance": key(), "keys": {}})
}

fn finish() -> Value {
    json!({"kind": "finish", "node": "Flow::Done", "role": "Seller", "instance": key(),
        "keys": {}, "record": {"zz": true}})
}

fn closure(state: &str) -> Value {
    let premises = if state == "closed" {
        json!([
            {"kind": "execution", "node": "Flow::Done"},
            {"kind": "branch", "node": "Flow::Main::Decide::no"},
            {"kind": "branch", "node": "Flow::Main::Decide::yes"}
        ])
    } else {
        json!([])
    };
    json!({"state": state, "premises": premises})
}

fn lines(records: &[Value]) -> Vec<u8> {
    records
        .iter()
        .map(|record| format!("{record}\n"))
        .collect::<String>()
        .into_bytes()
}

fn observe(observation: Value, correlates: Option<usize>) -> Value {
    match correlates {
        Some(send) => json!({"observation": observation, "correlates": send}),
        None => json!({"observation": observation}),
    }
}

/// The records of the complete recording: send, receive, case, finish, the
/// closed closure and the end.
fn complete() -> Vec<Value> {
    vec![
        observe(send(), None),
        observe(receive(), Some(0)),
        observe(decide(), None),
        observe(finish(), None),
        json!({"closure": closure("closed")}),
        json!({"end": true}),
    ]
}

/// The FSpec FR-737 recording `records` stream: its observations in order,
/// each role's local order, the correlations and the closure, `open` when
/// the stream adds none.
fn recording_of(records: &[Value]) -> Value {
    let mut observations = Vec::new();
    let mut local_order = serde_json::Map::new();
    let mut correlations = Vec::new();
    let mut closure = json!({"state": "open", "premises": []});
    for record in records {
        if let Some(observation) = record.get("observation") {
            let at = observations.len();
            let role = observation["role"].as_str().expect("a role").to_owned();
            local_order
                .entry(role)
                .or_insert_with(|| json!([]))
                .as_array_mut()
                .expect("an order")
                .push(json!(at));
            if let Some(send) = record.get("correlates") {
                correlations.push(json!({"send": send, "receive": at}));
            }
            observations.push(observation.clone());
        } else if let Some(closed) = record.get("closure") {
            closure = closed.clone();
        }
    }
    json!({"format": "filament.protocol-recording/1", "protocol": "Flow",
        "execution_instance": key(), "observations": observations,
        "local_order": local_order, "correlations": correlations, "closure": closure})
}

/// The `native-analyze/1` package request's recording item over the
/// recording `records` stream, compiled from the case's own program: its
/// FR-621 entry and the request's exit code.
fn finite(case: &Case, records: &[Value]) -> (Value, u8) {
    let compile = json!({"format": "native-compile/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "model.json",
            "authority": "test", "identity": "counter-model", "document": "Counter",
            "formal_revision": 1}}],
        "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
        "handoff": {"directory": "handoff", "package_name": "analyze-unit",
            "native_join": {"work_units": 1_u64 << 40, "storage": 1_u64 << 24}}}});
    let path = case.write("compile.json", compile.to_string().as_bytes());
    command::compile(&command::CompileRequest::new(&path)).expect("the program compiles");
    case.write(
        "recording.json",
        recording_of(records).to_string().as_bytes(),
    );
    let analyze = json!({"format": "native-analyze/1", "request": {
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "model.json",
            "authority": "test", "identity": "counter-model", "document": "Counter",
            "formal_revision": 1}}],
        "package": {"directory": "handoff"},
        "documents": [{"file": "recording.json", "identity": recording_identity()}],
        "items": [{"claim": "Flow", "kind": "global-conformance",
            "recording": recording_identity(), "execution_instance": key()}]}});
    let path = case.write("analyze.json", analyze.to_string().as_bytes());
    let result = command::analyze(&path, &crate::negotiation::Fr290, &Cancel::new())
        .expect("the finite package request settles");
    (
        result.value.as_value()["items"][0].clone(),
        result.exit_code,
    )
}

/// The stream's summary and exit equal the finite item's over the same
/// recording: exit code, record, closure and global label.
fn equals_finite(case: &Case, records: &[Value], stream: &Stream) {
    let (item, exit) = finite(case, records);
    let (_, summary) = completed(stream, exit);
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
}

#[derive(Debug)]
enum Stream {
    Lines {
        exit: u8,
        events: Vec<Value>,
        summary: Value,
    },
    Refused {
        exit: u8,
        document: Value,
    },
}

fn schema(text: &'static str) -> jsonschema::JSONSchema {
    let value: Value = serde_json::from_str(text).expect("a published schema");
    jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&value)
        .expect("the schema compiles")
}

fn assert_valid(compiled: &jsonschema::JSONSchema, value: &Value) {
    if let Err(errors) = compiled.validate(value) {
        let errors: Vec<String> = errors.map(|error| error.to_string()).collect();
        panic!("{value} is invalid: {errors:?}");
    }
}

fn monitor_limits() -> command::CommandLimits {
    command::CommandLimits::monitor(command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    })
}

fn monitor_under(path: &Path, records: &[u8], cancel: &Cancel) -> Stream {
    monitor_limited(path, records, cancel, &monitor_limits())
}

fn monitor_limited(
    path: &Path,
    records: &[u8],
    cancel: &Cancel,
    caller: &command::CommandLimits,
) -> Stream {
    monitor_records(
        path,
        std::io::Cursor::new(records.to_vec()).split(b'\n'),
        cancel,
        caller,
    )
}

fn monitor_records(
    path: &Path,
    records: impl Iterator<Item = std::io::Result<Vec<u8>>>,
    cancel: &Cancel,
    caller: &command::CommandLimits,
) -> Stream {
    static EVENT: OnceLock<jsonschema::JSONSchema> = OnceLock::new();
    static SUMMARY: OnceLock<jsonschema::JSONSchema> = OnceLock::new();
    let event_schema = EVENT.get_or_init(|| schema(command::monitor::MONITOR_EVENT_SCHEMA_1));
    let summary_schema = SUMMARY.get_or_init(|| schema(command::monitor::MONITOR_SUMMARY_SCHEMA_1));
    let mut events = Vec::new();
    let result = command::monitor(
        path,
        records,
        &mut |event| {
            assert_valid(event_schema, event.as_value());
            events.push(event.as_value().clone());
        },
        MonitorProviders {
            negotiate: &crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        caller,
        cancel,
    );
    match result {
        Ok(summary) => {
            assert_valid(summary_schema, summary.as_value());
            Stream::Lines {
                exit: summary.exit_code,
                events,
                summary: summary.as_value().clone(),
            }
        }
        Err(error) => {
            assert!(events.is_empty(), "a refusal writes no event: {events:?}");
            Stream::Refused {
                exit: error.category().exit_code(),
                document: serde_json::from_slice(
                    &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                        .expect("the outcome serializes"),
                )
                .expect("the outcome is JSON"),
            }
        }
    }
}

fn monitor(path: &Path, records: &[Value]) -> Stream {
    monitor_under(path, &lines(records), &Cancel::new())
}

fn completed(stream: &Stream, exit_code: u8) -> (&[Value], &Value) {
    match stream {
        Stream::Lines {
            exit,
            events,
            summary,
        } => {
            assert_eq!(*exit, exit_code, "{summary}");
            (events, summary)
        }
        Stream::Refused { document, .. } => panic!("refused: {document}"),
    }
}

fn refusal(stream: &Stream) -> (u8, &Value) {
    match stream {
        Stream::Refused { exit, document } => (*exit, document),
        Stream::Lines { summary, .. } => panic!("not refused: {summary}"),
    }
}

fn row_kinds(events: &[Value]) -> Vec<(String, String)> {
    events
        .iter()
        .filter_map(|event| {
            let row = event.get("row")?;
            Some((
                row["obligation"]["kind"].as_str()?.to_owned(),
                row["verdict"].as_str()?.to_owned(),
            ))
        })
        .collect()
}

fn verdict_of<'a>(summary: &'a Value, kind: &str) -> Vec<&'a str> {
    summary["protocol"]["obligations"]
        .as_array()
        .expect("rows")
        .iter()
        .filter(|row| row["obligation"]["kind"] == kind)
        .map(|row| row["verdict"].as_str().expect("a verdict"))
        .collect()
}

/// FR-644-AC-26: `protocol` excludes the temporal members; the declined
/// record kinds are refused one by one and change nothing.
#[test]
#[trace("FR-644-AC-26")]
fn the_protocol_member_excludes_the_temporal_members_and_declines_their_records() {
    let case = Case::new(PROTOCOL);
    for (member, value) in [
        ("clauses", json!([{"name": "C"}])),
        ("trace", json!({"kind": "finite"})),
        ("ledger", json!("ledger.json")),
        ("state", json!("state.json")),
        ("target", json!({"counter": "c"})),
        ("observations", json!({"snapshot": "model.json"})),
        ("observations", json!({})),
    ] {
        let path = case.request(json!({ member: value }));
        let stream = monitor(&path, &[]);
        let (exit, document) = refusal(&stream);
        assert_eq!(exit, 20, "{member}: {document}");
        assert!(
            document.to_string().contains(member),
            "{member}: {document}"
        );
    }
    let path = case.request(json!({}));
    let mut records = vec![observe(send(), None)];
    records.extend([
        json!({"checkpoint": "state.json"}),
        json!({"progress": {"scope": "closed"}}),
        json!({"through": "1"}),
    ]);
    records.push(observe(receive(), Some(0)));
    let stream = monitor(&path, &records);
    let (events, summary) = completed(&stream, 20);
    let refused: Vec<&Value> = events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .collect();
    assert_eq!(refused.len(), 3, "{events:?}");
    for (event, member) in refused.iter().zip(["checkpoint", "progress", "through"]) {
        assert_eq!(event["refusal"]["cause"], "invalid-request");
        assert_eq!(event["refusal"]["member"], member);
    }
    assert_eq!(summary["refused"], 3);
}

#[test]
#[trace("FR-644-AC-27", "FR-895-AC-66")]
fn duplicate_effect_stream_emits_changed_wire_evidence_but_omits_rank_only_updates() {
    let case = Case::new(
        "pre Room using v on M::Cell::add { self.id = 0 and self.v < 2 }\n\
         post AddOne using v on M::Cell::add { self.v - pre(self.v) = 1 }\n\
         protocol Flow using pp over (k: M::Core) on origin {\n\
         role Buyer on M::Cell; role Seller on M::Cell;\n\
         run sequence Main {\n\
         attempt Apply by Seller on M::Cell::add contracts [Room, AddOne] as (applied: Boolean) { true };\n\
         effect Paid of Main::Apply as (paid: M::Cell) { true }; }\n\
         finish Done as (zz: Boolean) { true }; }\n",
    );
    let path = case.request(json!({}));
    let effect = |role: &str, identity: &str| {
        observe(
            json!({"kind":"effect","node":"Flow::Main::Paid","role":role,"instance":key(),
                "keys":{"business_effect":identity,"attempt":"op"},
                "occurrence":{"path":[],"ordinal":0}}),
            None,
        )
    };
    for (first, second, expected) in [
        ("a", "z", json!([[0, 1], [0, 2]])),
        ("z", "a", json!([[0, 1], [2, 0], [2, 1]])),
    ] {
        let records = [
            effect("Seller", first),
            effect("Seller", second),
            effect("Buyer", "m"),
            json!({"end":true}),
        ];
        let stream = monitor(&path, &records);
        let (events, _) = lines_of(&stream);
        let witnesses: Vec<_> = events
            .iter()
            .filter(|event| event["row"]["obligation"]["kind"] == "duplicate-effect")
            .map(|event| &event["row"]["witness"])
            .collect();
        assert_eq!(json!(witnesses), expected, "{events:?}");
    }
}

/// FR-644-AC-27: events per changed row; an open end is `inconclusive`.
#[test]
#[trace("FR-644-AC-27")]
fn a_valid_prefix_gives_row_events_and_an_open_history_summary() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let records = [
        observe(send(), None),
        observe(receive(), Some(0)),
        json!({"end": true}),
    ];
    let stream = monitor(&path, &records);
    equals_finite(&case, &records, &stream);
    let (events, summary) = completed(&stream, 20);
    assert!(!events.is_empty());
    assert!(events.iter().all(|event| event["protocol"] == "Flow"));
    assert!(events.iter().any(|event| event["record"] == 1));
    assert_eq!(summary["protocol"]["global"]["label"], "inconclusive");
    assert_eq!(summary["protocol"]["global"]["cause"], "open-history");
    assert_eq!(summary["protocol"]["closure"], "open");
    assert_eq!(summary["records"], 3);
}

/// FR-644-AC-28, FR-644-AC-36: a closed stream with no lifecycle and no
/// `assessed_root` settles as the finite item does, declined `invalid-input`
/// naming `assessed_root` (FR-896-AC-12), never a proof.
#[test]
#[trace("FR-644-AC-28", "FR-644-AC-36", "FR-895-AC-64")]
fn a_closure_stream_without_a_root_or_lifecycle_settles_as_the_finite_item() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let stream = monitor(&path, &complete());
    equals_finite(&case, &complete(), &stream);
    let (events, summary) = completed(&stream, 20);
    assert_eq!(summary["protocol"]["global"]["label"], "proved");
    assert_eq!(summary["protocol"]["terminal"]["result"], "declined");
    assert_eq!(summary["protocol"]["terminal"]["cause"], "invalid-input");
    let diagnostic = &summary["protocol"]["item"]["record"]["diagnostic"];
    assert_eq!(diagnostic["cause"], "missing-member", "{summary}");
    assert_eq!(diagnostic["detail"]["member"], "assessed_root", "{summary}");
    assert!(summary["protocol"]["terminal"]
        .get("certification")
        .is_none());
    // The closure record changes the pending closure row: its event is
    // required before `settled` is read, and its row is the summary's row,
    // the assessment of the whole recording.
    let closure_rows = |record: Option<u64>| -> Vec<&Value> {
        events
            .iter()
            .filter(|event| record.is_none_or(|at| event["record"] == at))
            .filter(|event| event["row"]["obligation"]["kind"] == "closure")
            .collect()
    };
    assert!(closure_rows(None)
        .iter()
        .any(|event| event["row"]["verdict"] == "pending"));
    let changed = closure_rows(Some(4));
    assert_eq!(changed.len(), 1, "{events:?}");
    assert_eq!(changed[0]["settled"], true);
    assert_eq!(changed[0]["row"]["verdict"], "satisfied");
    let summary_row = summary["protocol"]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .find(|row| row["obligation"]["kind"] == "closure")
        .expect("the summary's closure row");
    assert_eq!(&changed[0]["row"], summary_row);
}

/// FR-644-AC-29: a node repeated outside a repeat settles violated on its
/// record; the summary's terminal and exit are the finite item's.
#[test]
#[trace("FR-644-AC-29")]
fn a_node_repeated_outside_a_repeat_is_a_settled_violation_as_the_finite_item() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let records = [
        observe(send(), None),
        observe(second_send(), None),
        json!({"end": true}),
    ];
    let stream = monitor(&path, &records);
    equals_finite(&case, &records, &stream);
    let (events, summary) = completed(&stream, 20);
    assert!(
        events
            .iter()
            .any(|event| event["settled"] == true && event["row"]["verdict"] == "violated"),
        "{events:?}"
    );
    assert_eq!(summary["protocol"]["global"]["label"], "refuted");
}

/// The admitted violation keeps its native terminal when the next fetch is cancelled.
#[test]
#[trace("FR-289-AC-3", "FR-644-AC-29", "FR-644-AC-34", "FR-895-AC-68")]
fn cancellation_after_the_second_send_retains_the_admitted_refutation() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let cancel = Cancel::new();
    let records = [
        observe(send(), None),
        observe(second_send(), None),
        json!({"end": true}),
    ];
    let bytes = lines(&records);
    let records = bytes
        .split(|byte| *byte == b'\n')
        .filter(|line| !line.is_empty())
        .map(|line| Ok(line.to_vec()));
    let mut events = Vec::new();
    let summary = run_with(&path, records, &cancel, &mut |event| {
        events.push(event.clone());
        if event["settled"] == true && event["row"]["verdict"] == "violated" {
            cancel.cancel(CancelCause::Requested);
        }
    })
    .expect("the admitted violation survives cancellation of the next fetch");
    assert_eq!(summary["records"], 2, "{summary}");
    assert_eq!(summary["refused"], 0, "{summary}");
    assert_eq!(summary["cancelled"], "requested", "{summary}");
    assert_eq!(
        summary["protocol"]["global"]["label"], "refuted",
        "{summary}"
    );
    assert_eq!(
        summary["protocol"]["terminal"]["result"], "refuted",
        "{summary}"
    );
    assert!(
        summary["protocol"].get("item").is_none(),
        "no later finite run: {summary}"
    );
    let violated: Vec<_> = events
        .iter()
        .filter(|event| event["row"]["verdict"] == "violated")
        .collect();
    assert!(
        !violated.is_empty(),
        "the actual second send admitted the violation: {events:?}"
    );
    assert!(
        violated.iter().all(|event| event["record"] == 1),
        "the second admitted send: {violated:?}"
    );
    let original_row = &violated
        .iter()
        .find(|event| event["row"]["witness"] == json!([1]))
        .expect("enabledness keeps the second observation's own witness")["row"];
    assert!(
        summary["protocol"]["obligations"]
            .as_array()
            .unwrap()
            .iter()
            .any(|row| row == original_row),
        "the exact admitted row/witness is retained"
    );
}

/// FR-644-AC-32: one refusal event; the rest equals the stream without it.
#[test]
#[trace("FR-644-AC-32", "FR-644-AC-2")]
fn a_malformed_observation_is_one_refusal_event_and_changes_nothing() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let malformed = json!({"observation": {"kind": "send", "node": "Flow::Main::Nowhere",
        "role": "Buyer", "instance": key(), "keys": {}}});
    let with = monitor(
        &path,
        &[
            observe(send(), None),
            malformed,
            observe(receive(), Some(0)),
        ],
    );
    let without = monitor(&path, &[observe(send(), None), observe(receive(), Some(0))]);
    let (with_events, with_summary) = completed(&with, 20);
    let (without_events, without_summary) = completed(&without, 20);
    let refusals: Vec<&Value> = with_events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .collect();
    assert_eq!(refusals.len(), 1);
    assert_eq!(refusals[0]["record"], 1);
    assert_eq!(refusals[0]["refusal"]["category"], "refusal");
    assert!(refusals[0]["refusal"]["message"]
        .as_str()
        .is_some_and(|message| message.contains("Nowhere")));
    let rows = |events: &[Value]| -> Vec<Value> {
        events
            .iter()
            .filter(|event| event.get("row").is_some())
            .map(|event| event["row"].clone())
            .collect()
    };
    assert_eq!(rows(with_events), rows(without_events));
    assert_eq!(with_summary["protocol"], without_summary["protocol"]);
    assert_eq!(with_summary["refused"], 1);
}

/// FR-644-AC-33: missing evidence is pending open and violated once closed.
#[test]
#[trace("FR-644-AC-33", "FR-895-AC-52")]
fn missing_evidence_is_pending_while_open_and_missing_once_closed() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let open = monitor(&path, &[observe(send(), None), observe(receive(), Some(0))]);
    let (_, summary) = completed(&open, 20);
    assert!(
        verdict_of(summary, "closure").contains(&"pending"),
        "{summary}"
    );
    let closed = monitor(
        &path,
        &[
            observe(send(), None),
            observe(receive(), Some(0)),
            json!({"closure": closure("closed")}),
        ],
    );
    let (events, summary) = completed(&closed, 20);
    assert!(
        verdict_of(summary, "closure").contains(&"violated"),
        "{summary}"
    );
    assert!(row_kinds(events).contains(&("closure".to_owned(), "violated".to_owned())));
    assert!(summary["protocol"]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .any(|row| row["verdict"] == "violated" && row["cause"] == "missing"));
}

/// Cancellation during typed package admission precedes the protocol session.
/// No record can have been read, and no stream summary exists yet.
#[test]
#[trace("FR-276-AC-1", "FR-285-AC-3")]
fn a_cancel_before_protocol_admission_preserves_the_typed_stop() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    for (cause, name) in [
        (CancelCause::Requested, "requested"),
        (CancelCause::Deadline, "deadline"),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let records = std::iter::from_fn(|| panic!("read before protocol admission"));
        let stream = monitor_records(&path, records, &cancel, &monitor_limits());
        let (exit, document) = refusal(&stream);
        assert_eq!(exit, 22, "{document}");
        assert_eq!(document["operation"], "monitor");
        assert_eq!(document["category"], "incomplete");
        assert_eq!(document["diagnostics"][0]["code"], "cancelled");
        assert_eq!(document["diagnostics"][0]["cause"], name);
        assert_eq!(document["result"], Value::Null);
    }
}

/// FR-644-AC-34: fire on the first fetch, after protocol admission and open.
#[test]
#[trace("FR-644-AC-34")]
fn a_cancelled_stream_summarises_the_admitted_prefix_and_makes_up_no_row() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let cancel = Cancel::new();
    let records = std::io::Cursor::new(lines(&complete()))
        .split(b'\n')
        .inspect(|_| cancel.cancel(CancelCause::Requested));
    let stream = monitor_records(&path, records, &cancel, &monitor_limits());
    let (events, summary) = completed(&stream, 22);
    assert!(events.is_empty(), "{events:?}");
    assert_eq!(summary["cancelled"], "requested");
    assert_eq!(summary["records"], 0);
    assert_eq!(summary["refused"], 0);
    assert!(summary["protocol"].get("item").is_none(), "{summary}");
    assert!(summary["protocol"]["obligations"]
        .as_array()
        .unwrap()
        .iter()
        .all(|row| row["verdict"] != "satisfied"));
}

/// FR-644-AC-35: refusals at open, before any record, and no event.
#[test]
#[trace("FR-644-AC-35")]
fn an_unemittable_or_unknown_protocol_is_refused_at_open() {
    let case = Case::new(PROTOCOL);
    // The otherwise valid selection with only its name changed.
    let unknown = case.request(json!({"protocol": {"name": "Absent",
        "recording": recording_identity(), "execution_instance": key()}}));
    let stream = monitor(&unknown, &complete());
    let (exit, document) = refusal(&stream);
    assert_eq!(exit, 20, "{document}");
    let diagnostic = &document["diagnostics"][0];
    assert_eq!(diagnostic["code"], "invalid-request", "{document}");
    assert_eq!(
        diagnostic["message"],
        "invalid clause request member protocol: protocol `Absent` is not held by the checked package"
    );
    assert_eq!(document["category"], "refusal");

    let clocks =
        case.request(json!({"clocks": {"events": {"kind": "timed", "unit": "no-such-unit"}}}));
    let stream = monitor(&clocks, &complete());
    let (exit, document) = refusal(&stream);
    assert_eq!(exit, 20, "{document}");
}

/// FR-644-AC-32: a record is exactly one of its shapes, repeats no member,
/// and stays within the observation byte bound.
#[test]
#[trace("FR-644-AC-32")]
fn a_record_with_an_extra_or_repeated_member_is_refused_and_changes_nothing() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let mut bytes = lines(&[json!({"observation": send(), "stamp": "1"})]);
    bytes.extend(br#"{"observation":1,"observation":2}"#);
    bytes.push(b'\n');
    bytes.extend(lines(&[json!({"end": true, "closure": {}})]));
    let stream = monitor_under(&path, &bytes, &Cancel::new());
    let (events, summary) = completed(&stream, 20);
    let refusals = events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .count();
    assert_eq!(refusals, 3, "{events:?}");
    assert_eq!(summary["refused"], 3);
    assert_eq!(summary["records"], 3, "{summary}");
}

fn run_with(
    path: &Path,
    records: impl Iterator<Item = std::io::Result<Vec<u8>>>,
    cancel: &Cancel,
    sink: &mut dyn FnMut(&Value),
) -> Result<Value, Box<command::RunError>> {
    command::monitor(
        path,
        records,
        &mut |event| sink(event.as_value()),
        MonitorProviders {
            negotiate: &crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &ProviderOptions::default(),
        },
        RunLimits::default(),
        &command::CommandLimits::monitor(command::MonitorPreparationLimits {
            work: 16_777_216,
            storage: 268_435_456,
        }),
        cancel,
    )
    .map(|summary| summary.as_value().clone())
}

/// SR-002 FND-005: an empty `observations` object is present, and is refused
/// before the program source is read.
#[test]
#[trace("FR-644-AC-26")]
fn an_empty_observations_member_is_refused_before_any_source_is_read() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({"observations": {}}));
    std::fs::remove_file(case.directory.path().join("program.fsl")).unwrap();
    let stream = monitor(&path, &[]);
    let (exit, document) = refusal(&stream);
    assert_eq!(exit, 20, "{document}");
    assert!(document.to_string().contains("observations"), "{document}");
}

/// SR-002 FND-008: a record that cannot be read ends the command with an
/// error; nothing after it is consumed and no success summary is written.
#[test]
#[trace("FR-644-AC-32")]
fn an_unreadable_record_ends_the_stream_with_an_error_and_consumes_nothing_more() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::Arc;
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let consumed = Arc::new(AtomicUsize::new(0));
    let seen = consumed.clone();
    let records = vec![
        Ok(observe(send(), None).to_string().into_bytes()),
        Err(std::io::Error::other("the record file failed")),
        Ok(json!({"closure": closure("closed")})
            .to_string()
            .into_bytes()),
    ]
    .into_iter()
    .inspect(move |_| {
        seen.fetch_add(1, Ordering::SeqCst);
    });
    let result = run_with(&path, records, &Cancel::new(), &mut |_| {});
    assert!(result.is_err(), "no success summary: {result:?}");
    assert_eq!(consumed.load(Ordering::SeqCst), 2);
}

/// SR-002 FND-007: only completed steps are counted, and a cancel that fires
/// after a record stops the stream before the next one.
#[test]
#[trace("FR-644-AC-34", "FR-644-AC-37")]
fn a_cancel_after_the_first_record_counts_one_completed_step() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    for (cause, label) in [
        (CancelCause::Requested, "requested"),
        (CancelCause::Deadline, "deadline"),
    ] {
        let cancel = Cancel::new();
        let records = lines(&complete())
            .split(|byte| *byte == b'\n')
            .filter(|line| !line.is_empty())
            .map(|line| Ok(line.to_vec()))
            .collect::<Vec<_>>()
            .into_iter();
        let summary = run_with(&path, records, &cancel, &mut |_| {
            cancel.cancel(cause);
        })
        .expect("a cancelled stream still summarises");
        assert_eq!(summary["records"], 1, "{summary}");
        assert_eq!(summary["cancelled"], label, "{summary}");
        assert!(summary["protocol"].get("item").is_none(), "{summary}");
    }
}

#[cfg(feature = "test-support")]
#[test]
#[trace("FR-644-AC-34", "FR-644-AC-37")]
fn protocol_deadlines_at_record_commit_and_final_settlement_preserve_the_prefix() {
    use command::{DeadlineCheckpoint, RunRequest};
    use std::sync::{
        atomic::{AtomicBool, Ordering},
        Arc,
    };
    use std::time::Duration;

    let case = Case::new(PROTOCOL);
    let records = complete();
    let path = case.request(json!({}));
    let prefix_cancel = Cancel::new();
    let prefix = run_with(
        &path,
        records
            .iter()
            .map(|record| Ok(record.to_string().into_bytes())),
        &prefix_cancel,
        &mut |_| prefix_cancel.cancel(CancelCause::Requested),
    )
    .unwrap();
    assert_eq!(prefix["records"], 1);

    case.write("records.jsonl", &lines(&records));
    let path = case.request(json!({"records":"records.jsonl", "deadline_ms":100}));
    let run = |target: DeadlineCheckpoint, expire: bool| {
        let reached = Arc::new(AtomicBool::new(false));
        let observed = reached.clone();
        let cancel = Cancel::new();
        let result = command::run_with_test_clock(
            &RunRequest {
                cancel: Some(&cancel),
                ..RunRequest::new(&path, &crate::negotiation::Fr290)
            },
            Arc::new(move |checkpoint| {
                if checkpoint == target {
                    observed.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                    100
                } else {
                    0
                })
            }),
        )
        .expect("the admitted protocol has a summary");
        assert!(reached.load(Ordering::Relaxed), "reached {target:?}");
        assert_eq!(cancel.cause(), expire.then_some(CancelCause::Deadline));
        result
    };
    let control = run(DeadlineCheckpoint::ProtocolSettlement, false);
    let complete = control.value.as_value();
    assert_eq!(complete["summary"]["records"], records.len());
    assert!(
        complete["summary"]["protocol"].get("item").is_some(),
        "{complete}"
    );

    let stopped = run(DeadlineCheckpoint::ProtocolRecord(1), true);
    let value = stopped.value.as_value();
    assert_eq!(value["summary"]["records"], 1, "{value}");
    assert_eq!(value["summary"]["refused"], 0);
    assert_eq!(value["summary"]["cancelled"], "deadline");
    assert_eq!(
        value["summary"]["protocol"], prefix["protocol"],
        "the first admitted step is unchanged"
    );
    assert!(value["summary"]["protocol"].get("item").is_none());
    let prior_events: Vec<_> = complete["events"]
        .as_array()
        .unwrap()
        .iter()
        .filter(|event| event["record"] == 0)
        .cloned()
        .collect();
    assert!(!prior_events.is_empty());
    assert_eq!(
        value["events"],
        json!(prior_events),
        "no event from the unfinished second record"
    );

    let stopped = run(DeadlineCheckpoint::ProtocolSettlement, true);
    let value = stopped.value.as_value();
    assert_eq!(value["summary"]["records"], records.len());
    assert_eq!(value["summary"]["cancelled"], "deadline");
    assert_eq!(value["events"], complete["events"]);
    assert!(
        value["summary"]["protocol"].get("item").is_none(),
        "{value}"
    );
    assert_ne!(value["summary"]["protocol"]["terminal"]["result"], "proved");
}

/// FR-644-AC-36: a protocol request without `recording` is refused before
/// any record, naming the member.
#[test]
#[trace("FR-644-AC-36")]
fn a_protocol_request_without_a_recording_is_refused_before_any_record() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({"protocol": {"name": "Flow", "execution_instance": key()}}));
    let stream = monitor(&path, &complete());
    let (exit, document) = refusal(&stream);
    assert_eq!(exit, 20, "{document}");
    assert!(
        document.to_string().contains("/request/protocol/recording"),
        "{document}"
    );
}

fn limited(setting: fsl_foundation::setting::Setting, bound: u64) -> command::CommandLimits {
    let mut limits = monitor_limits();
    limits
        .set(fsl_foundation::setting::SettingName::Stage(setting), bound)
        .expect("monitor exposes the setting");
    limits
}

fn lines_of(stream: &Stream) -> (&[Value], &Value) {
    match stream {
        Stream::Lines {
            events, summary, ..
        } => (events, summary),
        Stream::Refused { document, .. } => panic!("refused: {document}"),
    }
}

fn row_events(events: &[Value]) -> Vec<&Value> {
    events
        .iter()
        .filter(|event| event.get("row").is_some())
        .collect()
}

/// FR-895-AC-69: at `monitor.retained_positions` 2 the third observation
/// settles the stream; the command reads nothing after it, so a malformed
/// line and a closure change no count, row or closure and emit no event.
#[test]
#[trace("FR-895-AC-69", "FR-644-AC-32")]
fn the_retention_limit_stops_the_command_before_any_later_record() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let mut bytes = lines(&[
        observe(send(), None),
        observe(receive(), Some(0)),
        observe(decide(), None),
    ]);
    bytes.extend(b"{not json\n");
    bytes.extend(lines(&[
        json!({"closure": closure("closed")}),
        json!({"end": true}),
    ]));
    let capped = limited(
        fsl_foundation::setting::Setting::MonitorRetainedPositions,
        2,
    );
    let stream = monitor_limited(&path, &bytes, &Cancel::new(), &capped);
    let (events, summary) = lines_of(&stream);
    let limits: Vec<&Value> = events
        .iter()
        .filter(|event| event.get("limit").is_some())
        .collect();
    assert_eq!(limits.len(), 1, "{events:?}");
    assert_eq!(limits[0]["record"], 2);
    assert_eq!(limits[0]["settled"], true);
    assert_eq!(
        limits[0]["limit"],
        json!({"limit": "node count", "value": 2, "setting": "monitor.retained_positions"})
    );
    assert_eq!(events.last(), Some(limits[0]), "no event after the limit");
    assert!(events.iter().all(|event| event.get("refusal").is_none()));
    assert_eq!(summary["records"], 3, "{summary}");
    assert_eq!(summary["refused"], 0, "{summary}");
    assert_eq!(summary["protocol"]["closure"], "open");
    assert_eq!(summary["protocol"]["terminal"]["result"], "incomplete");
    let two = monitor(&path, &[observe(send(), None), observe(receive(), Some(0))]);
    let (two_events, two_summary) = lines_of(&two);
    assert_eq!(
        summary["protocol"]["obligations"],
        two_summary["protocol"]["obligations"]
    );
    assert_eq!(row_events(events), row_events(two_events));
}

/// FR-644-AC-32: `end` is admitted only as `{"end": true}`. An `end` of
/// another value, alone or beside an observation or a closure, and a nested
/// member repeated so that its last value alone would be valid, each refuse
/// that record; the stream continues and its rows are those of the good
/// records alone.
#[test]
#[trace("FR-644-AC-32")]
fn every_mixed_or_repeated_record_is_refused_and_the_stream_continues() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let mut bytes = lines(&[
        json!({"observation": send(), "end": false}),
        json!({"closure": closure("closed"), "end": null}),
        json!({"end": false}),
    ]);
    let send_text = send().to_string();
    let repeated = send_text.replacen(
        "\"node\":\"Flow::Main::Placed\"",
        "\"node\":\"Flow::Main::Nowhere\",\"node\":\"Flow::Main::Placed\"",
        1,
    );
    assert_ne!(repeated, send_text, "the nested member is repeated");
    bytes.extend(format!("{{\"observation\":{repeated}}}\n").into_bytes());
    let good = [observe(send(), None), observe(receive(), Some(0))];
    bytes.extend(lines(&good));
    let stream = monitor_under(&path, &bytes, &Cancel::new());
    let (events, summary) = lines_of(&stream);
    let refusals: Vec<(u64, &Value)> = events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .map(|event| {
            (
                event["record"].as_u64().unwrap(),
                &event["refusal"]["member"],
            )
        })
        .collect();
    assert_eq!(
        refusals,
        [
            (0, &json!("end")),
            (1, &json!("end")),
            (2, &json!("end")),
            (3, &json!("record")),
        ],
        "{events:?}"
    );
    assert_eq!(summary["refused"], 4);
    let without = monitor(&path, &good);
    let (without_events, without_summary) = lines_of(&without);
    assert_eq!(
        summary["protocol"]["obligations"],
        without_summary["protocol"]["obligations"]
    );
    let rows = |events: &[Value]| -> Vec<Value> {
        row_events(events)
            .iter()
            .map(|event| event["row"].clone())
            .collect()
    };
    assert_eq!(rows(events), rows(without_events));
}

/// FR-895-AC-69: a raw line at `observation.input_bytes` is admitted; one
/// whitespace byte over is refused `stage_limit_exceeded` naming the setting,
/// with the state unchanged, and the next good record is admitted.
#[test]
#[trace("FR-895-AC-69", "FR-644-AC-32")]
fn a_raw_line_one_byte_over_the_bound_is_refused_with_the_setting() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let receive_line = observe(receive(), Some(0)).to_string();
    let send_line = observe(send(), None).to_string();
    // Pad the first record with whitespace to exactly the bound, the longer
    // of the two records, so the next record fits.
    let width = send_line.len().max(receive_line.len());
    let exact = send_line.replacen(':', &format!(":{}", " ".repeat(width - send_line.len())), 1);
    assert_eq!(exact.len(), width);
    let bound = u64::try_from(width).unwrap();
    let over = exact.replacen(':', ": ", 1);
    assert_eq!(over.len(), exact.len() + 1);
    let bytes = format!("{exact}\n{over}\n{receive_line}\n").into_bytes();
    let capped = limited(
        fsl_foundation::setting::Setting::ObservationInputBytes,
        bound,
    );
    let stream = monitor_limited(&path, &bytes, &Cancel::new(), &capped);
    let (events, summary) = lines_of(&stream);
    let refusals: Vec<&Value> = events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .collect();
    assert_eq!(refusals.len(), 1, "{events:?}");
    assert_eq!(refusals[0]["record"], 1);
    let refusal = &refusals[0]["refusal"];
    assert_eq!(refusal["cause"], "stage_limit_exceeded");
    assert_eq!(refusal["setting"], "observation.input_bytes");
    assert_eq!(refusal["bound"], bound);
    assert_eq!(refusal["actual"], bound + 1);
    assert!(events
        .iter()
        .any(|event| event["record"] == 2 && event.get("row").is_some()));
    let without = monitor_limited(
        &path,
        format!("{exact}\n{receive_line}\n").as_bytes(),
        &Cancel::new(),
        &capped,
    );
    let (_, without_summary) = lines_of(&without);
    assert_eq!(
        summary["protocol"]["obligations"],
        without_summary["protocol"]["obligations"]
    );
    assert_eq!(summary["records"], 3);
    assert_eq!(summary["refused"], 1);
}

/// FR-644-AC-34: the handle is read after a record is fetched. A handle that
/// fires while `end` is fetched gives the cancelled prefix summary and no
/// settlement; one that fires while a malformed line is fetched emits no
/// refusal.
#[test]
#[trace("FR-644-AC-34")]
fn a_record_fetched_after_cancellation_is_neither_dispatched_nor_refused() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    for last in [
        json!({"end": true}).to_string().into_bytes(),
        b"{not json".to_vec(),
    ] {
        let cancel = Cancel::new();
        let trip = cancel.clone();
        let records = vec![observe(send(), None).to_string().into_bytes(), last]
            .into_iter()
            .enumerate()
            .map(move |(index, line)| {
                if index == 1 {
                    trip.cancel(CancelCause::Requested);
                }
                Ok(line)
            });
        let mut events = Vec::new();
        let summary = run_with(&path, records, &cancel, &mut |event| {
            events.push(event.clone());
        })
        .expect("a cancelled stream still summarises");
        assert_eq!(summary["cancelled"], "requested", "{summary}");
        assert_eq!(summary["records"], 1, "{summary}");
        assert_eq!(summary["refused"], 0, "{summary}");
        assert!(summary["protocol"].get("item").is_none(), "{summary}");
        assert!(
            events
                .iter()
                .all(|event| event["record"] == 0 && event.get("refusal").is_none()),
            "{events:?}"
        );
    }
}

/// FR-644-AC-32: an observation without its role is refused `missing-member`
/// at `observation/role`, an unknown correlation names `correlates`; after a
/// closure, a second closure and an
/// observation are each refused `invalid-request` naming the record kind.
#[test]
#[trace("FR-644-AC-32")]
fn a_refusal_carries_its_full_location_and_cause_and_a_closed_stream_refuses_by_kind() {
    let case = Case::new(PROTOCOL);
    let path = case.request(json!({}));
    let mut roleless = send();
    roleless.as_object_mut().unwrap().remove("role");
    let stream = monitor(
        &path,
        &[
            observe(roleless, None),
            observe(send(), None),
            observe(receive(), Some(7)),
            json!({"closure": closure("closed")}),
            json!({"closure": closure("closed")}),
            observe(receive(), Some(1)),
            json!({"end": true}),
        ],
    );
    let (events, _) = lines_of(&stream);
    let refusals: Vec<(u64, &Value, &Value)> = events
        .iter()
        .filter(|event| event.get("refusal").is_some())
        .map(|event| {
            (
                event["record"].as_u64().unwrap(),
                &event["refusal"]["member"],
                &event["refusal"]["cause"],
            )
        })
        .collect();
    assert_eq!(
        refusals,
        [
            (0, &json!("observation/role"), &json!("missing-member")),
            (2, &json!("correlates"), &json!("invalid-value")),
            (4, &json!("closure"), &json!("invalid-request")),
            (5, &json!("observation"), &json!("invalid-request")),
        ],
        "{events:?}"
    );
}
