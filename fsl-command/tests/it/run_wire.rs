// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-640, FR-641, FR-644, FR-645: clock selections, every temporal trace
//! kind, the carried progress ledger, trace refusals and the monitor stream
//! through the library `command` over request files.
//!
//! Every unit here declares its clauses over a record trace subject, so the
//! traces are inline record samples and no domain package is needed.

use crate::command_harness::{compile_file, run_file};
use fsl_eval::temporal::evidence::TraceBinding;
use fsl_semantics::check::capability_wire;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::path::{Path, PathBuf};

const VALUE: &str = "filament.value.complete/v1";
const EVENTS: &str = "filament.temporal.event-position.false-extension/v1";
const SAMPLED: &str = "filament.temporal.fixed-sample.false-extension/v1";
const STAMPED: &str = "filament.temporal.timestamped-event.finite-window/v1";
const INFINITE: &str = "filament.temporal.infinite-trace/v1";
const TIMED: &str = "filament.temporal.timed/v1";

/// One unit with a clause per profile over `r: Reading`.
fn unit() -> String {
    format!(
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"{VALUE}\";\n\
         profile e = \"{EVENTS}\";\n\
         profile f = \"{SAMPLED}\";\n\
         profile w = \"{STAMPED}\";\n\
         profile i = \"{INFINITE}\";\n\
         profile t = \"{TIMED}\";\n\
         dimension Time;\n\
         unit s : Time = rational(1, 1);\n\
         unit ms : Time = rational(1, 1000) * s;\n\
         record Reading {{ level: Int[0, 9]; }}\n\
         temporal E using e over (r: Reading) clock \"events\" on origin {{ eventually[0,2] holds(r.level = 2) }}\n\
         temporal S using f over (r: Reading) clock \"sample\" on origin {{ eventually[0,3] holds(r.level = 2) }}\n\
         temporal T using w over (r: Reading) clock \"plant-ms\" on origin {{ eventually[0,5] holds(r.level > 0) }}\n\
         temporal Reaches using i over (r: Reading) clock \"steps\" on origin {{ eventually holds(r.level = 2) }}\n\
         temporal Never using i over (r: Reading) clock \"steps\" on origin {{ always holds(r.level < 2) }}\n\
         temporal Ack using t over (r: Reading) clock \"plant\" on origin {{ eventually[0 ms, 200 ms] holds(r.level = 1) }}\n"
    )
}

fn clocks() -> Value {
    json!({
        "events": {"kind": "event_position", "sequence_authority": "events"},
        "sample": {"kind": "fixed_sample",
            "epoch": {"kind": "integer", "decimal": "0"},
            "period": {"kind": "integer", "decimal": "1"}, "unit": "s"},
        "plant-ms": {"kind": "timestamped_event", "timestamp_unit": "ms"},
        "plant": {"kind": "timed", "unit": "ms"},
    })
}

fn program() -> Value {
    json!({"source": {"file": "unit.native", "authority": "agent-ix",
        "identity": "test:run-wire", "document": "RunWire", "formal_revision": 1}})
}

fn sample(level: i64) -> Value {
    json!({"sample": {"level": {"integer": level.to_string()}}})
}

fn samples(levels: &[i64]) -> Vec<Value> {
    levels.iter().copied().map(sample).collect()
}

/// Writes the unit and `request` (as `name`) into `directory`.
fn write(directory: &Path, name: &str, request: &Value) -> PathBuf {
    std::fs::write(directory.join("unit.native"), unit()).unwrap();
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

fn compile_request(clocks: Value) -> Value {
    json!({"format": "native-compile/1", "request": {
        "models": [], "program": program(), "clocks": clocks}})
}

/// A clause-run request over the temporal selection `temporal`.
fn run_request(temporal: Value) -> Value {
    json!({"format": "native-run/1", "request": {
        "models": [], "program": program(), "clocks": clocks(),
        "clause": {"selection": {"temporal": temporal}, "observations": {}}}})
}

/// The unit of the trace-wire tests: `unit()` without its timed clause.
///
/// These tests exercise the request wire for every trace kind and the carried
/// ledger. The timed clock kind (QSL-2254) and a timed clause over a trace
/// subject (QSL-2136) are other tickets', so the unit and the clock
/// selections here use the clock kinds that exist and clauses that check.
fn trace_unit() -> String {
    let full = unit();
    let kept: Vec<&str> = full
        .lines()
        .filter(|line| !line.starts_with("profile t =") && !line.starts_with("temporal Ack"))
        .collect();
    kept.join("\n") + "\n"
}

/// `clocks()` without the timed `plant` clock.
fn trace_clocks() -> Value {
    let mut selection = clocks();
    selection.as_object_mut().unwrap().remove("plant");
    selection
}

/// [`write`] for a trace-wire test: the unit is [`trace_unit`].
fn write_trace(directory: &Path, name: &str, request: &Value) -> PathBuf {
    std::fs::write(directory.join("unit.native"), trace_unit()).unwrap();
    let path = directory.join(name);
    std::fs::write(&path, serde_json::to_vec(request).unwrap()).unwrap();
    path
}

/// [`run_request`] for a trace-wire test: the clocks are [`trace_clocks`].
fn trace_request(temporal: Value) -> Value {
    json!({"format": "native-run/1", "request": {
        "models": [], "program": program(), "clocks": trace_clocks(),
        "clause": {"selection": {"temporal": temporal}, "observations": {}}}})
}

/// The binding row of `clock` under `profile`, as the trace asserts it.
fn binding(profile: &str, clock: &str) -> Value {
    json!({"profile": profile, "clock": clock, "parameters": clocks()[clock].clone()})
}

fn progress(watermark: u64) -> Value {
    json!({"watermark": watermark, "completeness": {"complete": {"through": watermark}},
        "scope": "open", "execution": "open"})
}

/// The first value under `key` anywhere in `value`, depth first.
fn find<'a>(value: &'a Value, key: &str) -> Option<&'a Value> {
    match value {
        Value::Object(members) => members
            .get(key)
            .or_else(|| members.values().find_map(|member| find(member, key))),
        Value::Array(items) => items.iter().find_map(|item| find(item, key)),
        _ => None,
    }
}

fn result(output: &crate::command_harness::Output) -> Value {
    assert!(
        output.stderr.is_empty(),
        "expected a result document, got the refusal {}",
        String::from_utf8_lossy(&output.stderr)
    );
    serde_json::from_slice(&output.stdout).expect("a result document")
}

fn refusal(output: &crate::command_harness::Output) -> Value {
    assert!(output.stdout.is_empty(), "expected a refusal envelope");
    serde_json::from_slice(&output.stderr).expect("a refusal envelope")
}

/// FR-640-AC-1 (TC-1660): `clocks` configures every trace-subject clock by
/// name and the package carries one binding row per clock-bearing clause.
#[test]
#[trace("TC-1660", "FR-640-AC-1", "FSpec-TC-1160", "FSpec-FR-540-AC-1")]
fn clocks_member_compiles_event_position_fixed_sample_and_timestamped_clauses() {
    let directory = tempfile::tempdir().unwrap();
    let path = write(directory.path(), "compile.json", &compile_request(clocks()));
    let output = compile_file(&path);
    assert_eq!(
        output.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&output.stderr)
    );
    let package: Value = serde_json::from_slice(&output.stdout).expect("package JSON");
    let rows = find(&package, "temporal_bindings")
        .and_then(Value::as_array)
        .expect("temporal binding rows");
    for (clock, kind) in [
        ("events", "event_position"),
        ("sample", "fixed_sample"),
        ("plant-ms", "timestamped_event"),
        ("plant", "timed"),
    ] {
        let row = rows
            .iter()
            .find(|row| row["clock_name"] == clock)
            .unwrap_or_else(|| panic!("a row for {clock}"));
        assert_eq!(row["clock"]["kind"], kind, "{row}");
        assert_eq!(row["clock"], clocks()[clock], "{row}");
    }
}

/// FR-640-AC-5 (TC-1660): the selection enters the package identity, and
/// member order does not.
#[test]
#[trace("TC-1660", "FR-640-AC-5", "FSpec-TC-1160", "FSpec-FR-540-AC-3")]
fn clock_configuration_changes_package_identity_and_member_order_does_not() {
    let directory = tempfile::tempdir().unwrap();
    let base = compile_file(&write(
        directory.path(),
        "a.json",
        &compile_request(clocks()),
    ));
    let mut other = clocks();
    other["events"]["sequence_authority"] = json!("elsewhere");
    let changed = compile_file(&write(directory.path(), "b.json", &compile_request(other)));
    let reordered: serde_json::Map<String, Value> = clocks()
        .as_object()
        .unwrap()
        .iter()
        .rev()
        .map(|(key, value)| (key.clone(), value.clone()))
        .collect();
    let same = compile_file(&write(
        directory.path(),
        "c.json",
        &compile_request(Value::Object(reordered)),
    ));
    assert_eq!(base.status.code(), Some(0));
    assert_ne!(base.stdout, changed.stdout);
    assert_eq!(base.stdout, same.stdout);
}

/// FR-640-AC-3 (TC-1661): a missing, an unused and a mismatched selection
/// each refuse at stage `emit` with their cause and the clock's name.
#[test]
#[trace("TC-1661", "FR-640-AC-3", "FSpec-TC-1160", "FSpec-FR-540-AC-2")]
fn missing_unused_and_mismatched_clock_selections_refuse_naming_the_clock() {
    let directory = tempfile::tempdir().unwrap();
    let mut missing = clocks();
    missing.as_object_mut().unwrap().remove("plant-ms");
    let mut unused = clocks();
    unused["spare"] = json!({"kind": "timestamped_event", "timestamp_unit": "ms"});
    let mut mismatched = clocks();
    mismatched["events"] = json!({"kind": "timestamped_event", "timestamp_unit": "ms"});
    for (index, (selection, cause, clock)) in [
        (missing, "missing-clock-selection", "plant-ms"),
        (unused, "unused-clock-selection", "spare"),
        (mismatched, "clock-kind-mismatch", "events"),
    ]
    .into_iter()
    .enumerate()
    {
        let path = write(
            directory.path(),
            &format!("compile-{index}.json"),
            &compile_request(selection),
        );
        let output = compile_file(&path);
        assert_eq!(output.status.code(), Some(20));
        let envelope = refusal(&output);
        assert_eq!(envelope["stage"], "emit", "{envelope}");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert_eq!(envelope["details"]["cause"], cause, "{envelope}");
        assert_eq!(envelope["details"]["clock"], clock, "{envelope}");
        assert!(
            envelope["message"]
                .as_str()
                .is_some_and(|message| message.contains(clock)),
            "{envelope}"
        );
    }
}

/// One FR-501-AC-4 input: the levels at stamps 0, 2 and 5, the `(position,
/// atom)` valuations absent, and whether the run is `Indeterminate`.
type TimestampedCase = ([i64; 3], Vec<(u64, u64)>, bool);

/// The sample of `level` as the canonical text a typed position carries.
fn typed_sample(level: i64) -> fsl_replay::DocumentRef {
    fsl_replay::spine::sample_position(&format!("{{\"level\":{{\"integer\":\"{level}\"}}}}"))
}

/// The clause `T` over `stamped` `(stamp, level)` observations, built as a
/// typed value rather than read from a request file: watermark 5, complete
/// through 5, scope and execution `closed`, an authoritative origin and the
/// clause's timestamped-event binding.
fn typed_timestamped(
    stamped: &[(u64, i64)],
    missing: &[(u64, u64)],
) -> fsl_replay_spine::spine::ClauseRunSelection {
    use fsl_foundation::progress::{ProgressAssertion, ProgressClosure, ProgressCompleteness};
    use fsl_replay::spine::{TimestampedMissingValuation, TimestampedObservation};
    use fsl_replay_spine::spine::{ClauseRunSelection, TimestampedWindow, TraceInput};
    ClauseRunSelection::SampledTemporal {
        name: "T".to_owned(),
        trace: TraceInput::Timestamped {
            observations: stamped
                .iter()
                .map(|(stamp, level)| TimestampedObservation {
                    document: typed_sample(*level),
                    stamp: *stamp,
                    order_key: None,
                })
                .collect(),
            progress: ProgressAssertion {
                watermark: 5,
                completeness: ProgressCompleteness::Complete { through: 5 },
                scope: ProgressClosure::Closed,
                execution: ProgressClosure::Closed,
            },
            window: Box::new(TimestampedWindow {
                binding: Some(TraceBinding {
                    profile: STAMPED.into(),
                    clock_name: "plant-ms".into(),
                    parameters: serde_json::from_value(trace_clocks()["plant-ms"].clone())
                        .expect("the clock configuration"),
                }),
                authoritative_origin: true,
                cover: None,
                missing_valuations: missing
                    .iter()
                    .map(|(position, atom)| TimestampedMissingValuation {
                        position: *position,
                        atom: *atom,
                    })
                    .collect(),
                late: Default::default(),
            }),
        },
        ledger: None,
    }
}

/// FR-640-AC-2, FR-641-AC-1 (TC-1660, TC-1662): the timestamped clause runs
/// over a request-file `timestamped` trace and reports what the same input
/// built as a typed `ClauseRunRequest` reports, byte for byte, with the
/// outcomes FR-501-AC-4 states, and the result carries the ledger.
#[test]
#[trace(
    "TC-1662",
    "FR-641-AC-1",
    "FR-640-AC-2",
    "FR-267-AC-21",
    "FSpec-TC-1163",
    "FSpec-FR-352-AC-18"
)]
fn a_timestamped_trace_runs_from_a_request_file_and_returns_the_ledger() {
    use fsl_replay::spine::{TemporalIndeterminateReason, TemporalVerdict};
    let directory = tempfile::tempdir().unwrap();
    // FR-501-AC-4: stamps 0, 2, 5 with `p` (`level > 0`) false at 0 and 5 and
    // its valuation absent at stamp 2 is `Indeterminate`; true at 5 it is
    // `Completed(true)`.
    let cases: [TimestampedCase; 3] = [
        ([0, 0, 0], vec![(1, 1)], true),
        ([0, 0, 1], vec![(1, 1)], false),
        ([0, 0, 1], vec![], false),
    ];
    for (index, (levels, missing, indeterminate)) in cases.into_iter().enumerate() {
        let observations: Vec<Value> = [0_u64, 2, 5]
            .into_iter()
            .zip(levels)
            .map(|(stamp, level)| json!({"position": sample(level), "stamp": stamp}))
            .collect();
        let missing_members: Vec<Value> = missing
            .iter()
            .map(|(position, atom)| json!({"position": position, "atom": atom}))
            .collect();
        let request = trace_request(json!({"name": "T", "trace": {"timestamped": {
            "observations": observations,
            "progress": {"watermark": 5, "completeness": {"complete": {"through": 5}},
                "scope": "closed", "execution": "closed"},
            "lower_boundary": "authoritative-origin",
            "binding": binding(STAMPED, "plant-ms"),
            "missing": missing_members}}}));
        let path = write_trace(directory.path(), &format!("run-{index}.json"), &request);
        let output = run_file(&path);
        let document = result(&output);
        assert_eq!(document["disposition"]["stage"], "evaluate", "{document}");
        assert_eq!(
            document["ledger"]["format"], "filament.progress-ledger/1",
            "{document}"
        );

        // The same input built as a typed request: the envelope is the
        // file's, the selection is built by hand.
        let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
            limits: Default::default(),
            ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
        })
        .unwrap_or_else(|error| panic!("the request prepares: {error:?}"));
        let fsl_command::command::PreparedRun::Clause(mut typed) = prepared else {
            panic!("a clause run");
        };
        let stamped: Vec<(u64, i64)> = [0_u64, 2, 5].into_iter().zip(levels).collect();
        typed.selection = typed_timestamped(&stamped, &missing);
        let request = *typed.into_request();
        let cancel = request.cancel.clone();
        let (report, selection) =
            fsl_replay_clause::spine::clause::run_clause_retaining_selection(request, &cancel)
                .expect("a report with its original selection");
        let typed_bytes = fsl_replay::spine::write_clause_run_result_for(&report, Some(&selection))
            .expect("the report writes");
        let typed_document: Value = serde_json::from_slice(&typed_bytes).unwrap();
        assert_eq!(typed_document, document, "run {index}");
        assert_eq!(
            output.status.code(),
            Some(i32::from(report.disposition.exit_code()))
        );
        if indeterminate {
            let fsl_replay::spine::ClauseDisposition::Temporal(TemporalVerdict::Indeterminate {
                at,
                reason: TemporalIndeterminateReason::MissingValuation { position, .. },
            }) = &report.disposition
            else {
                panic!("{:?}", report.disposition);
            };
            assert_eq!((*at, *position), (0, 1));
            assert_eq!(output.status.code(), Some(11));
        } else {
            assert!(
                matches!(
                    report.disposition,
                    fsl_replay::spine::ClauseDisposition::Temporal(TemporalVerdict::Holds)
                ),
                "{:?}",
                report.disposition
            );
            assert_eq!(output.status.code(), Some(0));
        }
    }
}

/// FR-641-AC-2, FR-330-AC-17 (TC-1662): a violated finite record-sample trace
/// of an event-position clause, which the trace-subject route evaluates,
/// writes its counterexample, reads back and exits 10.
#[test]
#[trace("TC-1662", "FR-641-AC-2", "FR-330-AC-17")]
fn a_violated_finite_sample_trace_writes_its_counterexample() {
    let directory = tempfile::tempdir().unwrap();
    let request = trace_request(json!({"name": "E", "trace": {"finite": samples(&[0, 0, 0])}}));
    let output = run_file(&write_trace(directory.path(), "finite.json", &request));
    let document = result(&output);
    assert_eq!(output.status.code(), Some(10), "{document}");
    assert_eq!(
        document["disposition"]["temporal"]["kind"], "violated",
        "{document}"
    );
    assert!(
        find(&document, "counterexample").is_some(),
        "the violation carries its counterexample: {document}"
    );
    fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&document).unwrap())
        .expect("the violated record reads back");
}

/// The result document of clause `name` over one `progressed` sample at
/// level 0 under `profile` and `clock`, asserting `watermark`, complete
/// through `through`, with scope and execution `closure`.
fn progressed_run(
    directory: &Path,
    (name, profile, clock): (&str, &str, &str),
    (watermark, through, closure): (u64, u64, &str),
) -> Value {
    let request = trace_request(json!({"name": name, "trace": {"progressed": {
        "positions": samples(&[0]),
        "progress": {"watermark": watermark, "completeness": {"complete": {"through": through}},
            "scope": closure, "execution": closure},
        "lower_boundary": "authoritative-origin",
        "binding": binding(profile, clock)}}}));
    let document = result(&run_file(&write_trace(
        directory,
        &format!("progressed-{name}-{watermark}-{through}-{closure}.json"),
        &request,
    )));
    assert_eq!(
        document["ledger"]["format"], "filament.progress-ledger/1",
        "{document}"
    );
    document
}

/// FR-641-AC-2 (TC-1662): a `progressed` trace of a fixed-sample clause and of
/// an event-position clause reports the outcomes FR-504-AC-1 and AC-2 state,
/// and the result carries a `ledger` member. A fixed-sample deadline settles
/// through silence; an event-position deadline waits for the next event.
#[test]
#[trace("TC-1662", "FR-641-AC-2", "FR-504-AC-1", "FR-504-AC-2", "TC-1299")]
fn a_progressed_trace_settles_a_fixed_sample_deadline_through_silence() {
    let directory = tempfile::tempdir().unwrap();
    let fixed = ("S", SAMPLED, "sample");
    let events = ("E", EVENTS, "events");

    // FR-504-AC-1: watermark 0 leaves `eventually[0,3]` pending on tick 3.
    let pending = progressed_run(directory.path(), fixed, (0, 0, "open"));
    assert_eq!(
        pending["disposition"]["temporal"]["kind"], "pending-window",
        "{pending}"
    );
    assert_eq!(
        pending["disposition"]["temporal"]["deadline"], 3,
        "{pending}"
    );
    // Watermark 3, with no new observation, settles it as false whether the
    // scope is open or closed (the basis is TC-1299's own table).
    let open = progressed_run(directory.path(), fixed, (3, 3, "open"));
    assert_eq!(
        open["disposition"]["temporal"]["kind"], "violated",
        "{open}"
    );
    // The violation carries its counterexample over the samples, and the
    // record reads back.
    fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&open).unwrap())
        .expect("the violated record reads back");
    let closed = progressed_run(directory.path(), fixed, (3, 3, "closed"));
    assert_eq!(
        closed["disposition"]["temporal"]["kind"], "violated",
        "{closed}"
    );

    // FR-504-AC-2: under event position the same trace does not advance in
    // silence, and a closed scope reads it by false extension.
    let next = progressed_run(directory.path(), events, (3, 3, "open"));
    assert_eq!(
        next["disposition"]["temporal"]["kind"], "pending-next-event",
        "{next}"
    );
    let extended = progressed_run(directory.path(), events, (0, 0, "closed"));
    assert_eq!(
        extended["disposition"]["temporal"]["kind"], "violated",
        "{extended}"
    );
}

/// FR-641-AC-2, AC-3 (TC-1662, TC-1663): a `progressed` event-position
/// trace returns a ledger; carried into the next request, a regressing
/// watermark is refused with the ledger unchanged and a later one advances.
#[test]
#[trace(
    "TC-1663",
    "FR-641-AC-2",
    "FR-641-AC-3",
    "FSpec-TC-1162",
    "FSpec-FR-114-AC-5"
)]
fn a_carried_ledger_refuses_a_regressing_watermark_and_advances_on_a_later_one() {
    let directory = tempfile::tempdir().unwrap();
    let progressed = |watermark: u64, ledger: Option<&str>| {
        let mut temporal = json!({"name": "E", "trace": {"progressed": {
            "positions": samples(&[0, 1]),
            "progress": progress(watermark),
            "lower_boundary": "authoritative-origin",
            "binding": binding(EVENTS, "events")}}});
        if let Some(ledger) = ledger {
            temporal["ledger"] = json!(ledger);
        }
        trace_request(temporal)
    };
    let first = result(&run_file(&write_trace(
        directory.path(),
        "first.json",
        &progressed(3, None),
    )));
    let ledger = first["ledger"].clone();
    assert_eq!(ledger["format"], "filament.progress-ledger/1", "{first}");
    std::fs::write(
        directory.path().join("ledger.json"),
        serde_json::to_vec(&ledger).unwrap(),
    )
    .unwrap();

    let regress = result(&run_file(&write_trace(
        directory.path(),
        "regress.json",
        &progressed(1, Some("ledger.json")),
    )));
    assert_eq!(regress["disposition"]["stage"], "evaluate", "{regress}");
    assert_eq!(regress["disposition"]["category"], "refusal", "{regress}");
    assert_eq!(
        find(&regress, "contradicted_dimension"),
        Some(&json!("Watermark")),
        "{regress}"
    );
    assert_eq!(
        regress["ledger"], ledger,
        "the refused run returns the ledger unchanged"
    );

    let advance = result(&run_file(&write_trace(
        directory.path(),
        "advance.json",
        &progressed(9, Some("ledger.json")),
    )));
    assert_ne!(advance["disposition"]["category"], "refusal", "{advance}");
    assert_eq!(advance["ledger"]["entries"][0]["watermark"], 9, "{advance}");
}

/// The trace refusal fields FR-645 adds, read from a result document.
fn trace_refusal(document: &Value) -> (&Value, &Value, &Value) {
    let reason = find(document, "reason").expect("a reason field");
    let pointer = find(document, "request_pointer").expect("a request pointer");
    let message = find(document, "message").expect("a message");
    (reason, pointer, message)
}

/// FR-645-AC-1, AC-2 (TC-1670): an empty lasso loop and an empty finite
/// trace each refuse with a reason, the request pointer, a message and the
/// clause's locus.
#[test]
#[trace("TC-1670", "FR-645-AC-1", "FR-645-AC-2")]
fn empty_traces_refuse_with_a_reason_message_and_locus() {
    let directory = tempfile::tempdir().unwrap();
    for (index, (trace, reason, pointer)) in [
        (
            json!({"lasso": {"prefix": [], "loop": []}}),
            "empty-lasso-loop",
            "selection.temporal.trace.lasso.loop",
        ),
        (
            json!({"finite": []}),
            "empty-finite-trace",
            "selection.temporal.trace.finite",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let request = trace_request(json!({"name": "Reaches", "trace": trace}));
        let output = run_file(&write_trace(
            directory.path(),
            &format!("empty-{index}.json"),
            &request,
        ));
        assert_eq!(output.status.code(), Some(20));
        let document = result(&output);
        assert_eq!(document["disposition"]["stage"], "evaluate", "{document}");
        assert_eq!(document["disposition"]["category"], "refusal", "{document}");
        let (found, found_pointer, message) = trace_refusal(&document);
        assert_eq!(found, reason, "{document}");
        assert_eq!(found_pointer, pointer, "{document}");
        assert!(
            message.as_str().is_some_and(|text| !text.is_empty()),
            "{document}"
        );
        assert!(find(&document, "locus").is_some(), "{document}");
    }
}

/// The refusal a trace kind the clause's profile does not read reports for the
/// request file `path`: stage `admit`, the reason, the profile, the expected
/// and the supplied kinds, and a message naming the clause and the profile.
fn assert_kind_mismatch(
    path: &Path,
    (name, profile, expected, supplied): (&str, &str, Value, &str),
) {
    let output = run_file(path);
    assert_eq!(output.status.code(), Some(20));
    let document = result(&output);
    assert_eq!(document["disposition"]["stage"], "admit", "{document}");
    assert_eq!(
        find(&document, "reason"),
        Some(&json!("trace-kind-mismatch")),
        "{document}"
    );
    assert_eq!(
        find(&document, "profile"),
        Some(&json!(profile)),
        "{document}"
    );
    assert_eq!(find(&document, "expected"), Some(&expected), "{document}");
    assert_eq!(
        find(&document, "supplied"),
        Some(&json!(supplied)),
        "{document}"
    );
    let message = find(&document, "message")
        .and_then(Value::as_str)
        .unwrap_or_default();
    assert!(
        message.contains(profile) && message.contains(name),
        "{document}"
    );
}

/// FR-645-AC-3 (TC-1671): a trace kind the clause's profile does not read
/// refuses at stage `admit` naming the profile and the expected and supplied
/// kinds.
#[test]
#[trace("TC-1671", "FR-645-AC-3")]
fn a_trace_kind_the_profile_does_not_read_refuses_with_profile_and_kinds() {
    let directory = tempfile::tempdir().unwrap();
    for (index, (name, trace, profile, expected, supplied)) in [
        (
            "E",
            json!({"lasso": {"prefix": [], "loop": samples(&[0, 1])}}),
            EVENTS,
            json!(["finite", "progressed"]),
            "lasso",
        ),
        (
            "T",
            json!({"finite": samples(&[0, 1])}),
            STAMPED,
            json!(["timestamped"]),
            "finite",
        ),
    ]
    .into_iter()
    .enumerate()
    {
        let request = trace_request(json!({"name": name, "trace": trace}));
        let path = write_trace(directory.path(), &format!("kind-{index}.json"), &request);
        assert_kind_mismatch(&path, (name, profile, expected, supplied));
    }
}

/// FR-645-AC-4, FR-642-AC-5 (TC-1671, TC-1665): a timed clause over a trace
/// without stamps is the documented case: positions are not time.
#[test]
#[trace(
    "TC-1671",
    "FR-645-AC-4",
    "FR-642-AC-5",
    "FSpec-TC-1161",
    "FSpec-FR-541-AC-3"
)]
#[trace("TC-1665", "FR-642-AC-5")]
fn a_timed_clause_over_untimed_samples_refuses_with_profile_and_kinds() {
    let directory = tempfile::tempdir().unwrap();
    let request = run_request(json!({"name": "Ack", "trace": {"finite": samples(&[0, 1])}}));
    let path = write(directory.path(), "kind-timed.json", &request);
    assert_kind_mismatch(&path, ("Ack", TIMED, json!(["timed"]), "finite"));
}

/// FR-644-AC-5, FR-643-AC-1 (TC-1668, TC-1666): a `native-monitor/1`
/// request over a record file gives, after each observation, the status a
/// clause run over the samples received so far gives, and a summary equal
/// to the run over all of them. Both clauses settle at record 2: `Never`
/// `violation` and `Reaches` `success` at its witness (FR-643-AC-6,
/// FR-330-AC-2; FR-644-AC-5's "stays pending" is stale, amended by W45).
#[test]
#[trace(
    "TC-1668",
    "FR-644-AC-5",
    "FR-643-AC-1",
    "FSpec-TC-1162",
    "FSpec-FR-114-AC-5"
)]
fn the_monitor_stream_equals_a_clause_run_over_each_prefix() {
    let directory = tempfile::tempdir().unwrap();
    let levels = [0, 1, 2, 1];
    let mut records: Vec<String> = levels
        .iter()
        .map(|level| json!({"observation": sample(*level)}).to_string())
        .collect();
    records.push(json!({"end": true}).to_string());
    std::fs::write(directory.path().join("records.jsonl"), records.join("\n")).unwrap();
    let request = json!({"format": "native-monitor/1", "request": {
        "models": [], "program": program(), "clocks": trace_clocks(),
        "clauses": [{"name": "Reaches"}, {"name": "Never"}],
        "trace": {"kind": "finite"},
        "records": "records.jsonl"}});
    let output = run_file(&write_trace(directory.path(), "monitor.json", &request));
    assert_eq!(output.status.code(), Some(10));
    let run = result(&output);
    assert_eq!(run["format"], "filament.monitor-run/1", "{run}");
    let events = run["events"].as_array().expect("events");

    for clause in ["Reaches", "Never"] {
        let mut status = Value::Null;
        let mut decided = 0;
        let batch_of = |upto: usize| {
            let prefix = trace_request(json!({"name": clause,
                "trace": {"finite": samples(&levels[..=upto])}}));
            result(&run_file(&write_trace(
                directory.path(),
                &format!("{clause}-{upto}.json"),
                &prefix,
            )))
        };
        for record in 0..levels.len() {
            if let Some(event) = events
                .iter()
                .find(|event| event["record"] == record && event["clause"] == clause)
            {
                status = event["disposition"].clone();
                decided = record;
                // Both clauses settle at record 2 (FR-643-AC-6).
                assert_eq!(
                    event["settled"],
                    record >= 2,
                    "{clause} settled at record {record}"
                );
                // `settlement` is present exactly when `settled` is true.
                if record >= 2 {
                    // `Never` fails at its activation, position 0; the
                    // infinite-trace `Reaches` success has no FR-501 decision
                    // support, so its position is `null` (FR-643 "Settlement").
                    let position = if clause == "Never" {
                        json!("0")
                    } else {
                        Value::Null
                    };
                    assert_eq!(
                        event["settlement"],
                        json!({"step": "3", "trigger": "decided",
                            "basis": batch_of(2)["basis"], "horizon": "2", "position": position}),
                        "{event}"
                    );
                } else {
                    assert!(event.get("settlement").is_none(), "{event}");
                }
            }
            // A settled result never changes (FR-643-AC-3), so the status
            // equals the clause run at the record that decided it; its
            // category equals the clause run over every sample so far.
            let batch = batch_of(record);
            assert_eq!(
                status["category"], batch["disposition"]["category"],
                "{clause} after record {record}"
            );
            assert_eq!(
                status,
                batch_of(decided)["disposition"],
                "{clause} as decided at record {decided}"
            );
        }
        let summary = run["summary"]["clauses"]
            .as_array()
            .and_then(|clauses| clauses.iter().find(|entry| entry["clause"] == clause))
            .expect("a summary entry");
        assert_eq!(summary["disposition"], status, "{clause} summary");
        assert_eq!(summary["settled"], true, "{clause} settled in the summary");
        assert_eq!(summary["settlement"]["step"], "3", "{summary}");
        assert_eq!(summary["settlement"]["trigger"], "decided", "{summary}");
        assert!(
            run["summary"]["ledger"].is_null(),
            "a finite summary has no ledger: {run}"
        );
    }
}

/// FR-644-AC-7 (TC-2340): a `finite` stream of `E` over levels 0, 1, 2 gives
/// at record 2 an event settled with `B(3)`'s disposition and a settlement
/// naming the deciding reading; the earlier events carry none, and the
/// summary repeats the settlement and has no ledger.
#[test]
#[trace("TC-2340", "FR-644-AC-7")]
fn a_settled_event_carries_the_reading_that_decided_it() {
    let directory = tempfile::tempdir().unwrap();
    let mut records = observations(&[0, 1, 2]);
    records.push(json!({"end": true}));
    let output = monitor_run(
        directory.path(),
        "settlement",
        monitor_request(json!([{"name": "E"}]), json!({"kind": "finite"})),
        &records,
    );
    let run = result(&output);
    let events = run["events"].as_array().expect("events");
    let batch = result(&run_file(&write_trace(
        directory.path(),
        "batch.json",
        &trace_request(json!({"name": "E", "trace": {"finite": samples(&[0, 1, 2])}})),
    )));
    let settlement = json!({"step": "3", "trigger": "decided",
        "basis": "decisive-witness", "horizon": "2", "position": "2"});
    for event in events {
        if event["record"] == 2 {
            assert_eq!(event["settled"], true, "{event}");
            assert_eq!(event["disposition"], batch["disposition"], "{event}");
            assert_eq!(event["disposition"]["category"], "success", "{event}");
            assert_eq!(event["basis"], "closed-scope", "{event}");
            assert!(
                event["disposition"].get("finite_window").is_none(),
                "{event}"
            );
            assert_eq!(event["settlement"], settlement, "{event}");
        } else {
            assert_eq!(event["settled"], false, "{event}");
            assert!(event.get("settlement").is_none(), "{event}");
        }
    }
    let summary = &run["summary"];
    assert_eq!(summary["clauses"][0]["settlement"], settlement, "{summary}");
    assert!(summary["ledger"].is_null(), "{summary}");
}

/// FR-640-AC-4, AC-6 (TC-1661): a malformed configuration refuses at stage
/// `request` naming the member, and a member named after a model binding is
/// refused as a reserved clock name.
#[test]
#[trace("TC-1661", "FR-640-AC-4", "FR-640-AC-6")]
fn malformed_and_reserved_clock_members_refuse() {
    let directory = tempfile::tempdir().unwrap();
    let mut unknown = clocks();
    unknown["events"] = json!({"kind": "wall_clock", "sequence_authority": "events"});
    let mut zero = clocks();
    zero["sample"]["period"] = json!({"kind": "integer", "decimal": "0"});
    for (index, (selection, member)) in [(unknown, "events"), (zero, "sample")]
        .into_iter()
        .enumerate()
    {
        let output = compile_file(&write(
            directory.path(),
            &format!("malformed-{index}.json"),
            &compile_request(selection),
        ));
        assert_eq!(output.status.code(), Some(20));
        let envelope = refusal(&output);
        assert_eq!(envelope["stage"], "request", "{envelope}");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert!(envelope.to_string().contains(member), "{envelope}");
    }
    for (index, name) in ["model-steps", "model-time"].into_iter().enumerate() {
        let mut reserved = clocks();
        reserved[name] = json!({"kind": "event_position", "sequence_authority": "events"});
        let output = compile_file(&write(
            directory.path(),
            &format!("reserved-{index}.json"),
            &compile_request(reserved),
        ));
        assert_eq!(output.status.code(), Some(20));
        let envelope = refusal(&output);
        assert_eq!(envelope["stage"], "emit", "{envelope}");
        assert_eq!(
            envelope["details"]["cause"], "reserved-clock-name",
            "{envelope}"
        );
        assert_eq!(envelope["details"]["clock"], name, "{envelope}");
    }
}

/// FR-641-AC-4, FR-312-AC-8 (TC-1663, TC-1160): position forms that do not
/// fit the selection, a `timestamped` observation without `stamp`, an empty
/// `timestamped` member and a ledger repeating a binding refuse at stage
/// `request` naming the member; a lasso of samples reaches evaluation.
#[test]
#[trace("TC-1663", "FR-641-AC-4", "TC-1160", "FR-312-AC-8")]
fn malformed_trace_members_refuse_at_the_request_stage() {
    let directory = tempfile::tempdir().unwrap();
    let over = json!({"reference": {"population": "P", "key": "c1"}});
    let duplicate = json!({"format": "filament.progress-ledger/1", "entries": [
        {"binding": {"package": "p", "clause": "c", "occurrence": 0, "clock": "events",
            "profile": EVENTS}, "watermark": 1, "completeness": "incomplete",
            "scope": "open", "execution": "open", "covered": []},
        {"binding": {"package": "p", "clause": "c", "occurrence": 0, "clock": "events",
            "profile": EVENTS}, "watermark": 2, "completeness": "incomplete",
            "scope": "open", "execution": "open", "covered": []}]});
    std::fs::write(
        directory.path().join("duplicate.json"),
        serde_json::to_vec(&duplicate).unwrap(),
    )
    .unwrap();
    let cases = [
        (
            json!({"name": "Reaches", "trace": {"finite": [json!("s0"), sample(1)]}}),
            "trace",
        ),
        (
            json!({"name": "Reaches", "trace": {"finite": samples(&[1])}, "over": over}),
            "over",
        ),
        (
            json!({"name": "T", "trace": {"timestamped": {
                "observations": [{"position": sample(1)}],
                "progress": progress(1), "lower_boundary": "authoritative-origin",
                "binding": binding(STAMPED, "plant-ms")}}}),
            "stamp",
        ),
        (
            json!({"name": "T", "trace": {"timestamped": {}}}),
            "observations",
        ),
        (
            json!({"name": "E", "trace": {"progressed": {
                "positions": samples(&[1]), "progress": progress(1),
                "lower_boundary": "authoritative-origin", "binding": binding(EVENTS, "events")}},
                "ledger": "duplicate.json"}),
            "ledger",
        ),
    ];
    for (index, (temporal, member)) in cases.into_iter().enumerate() {
        let output = run_file(&write_trace(
            directory.path(),
            &format!("malformed-trace-{index}.json"),
            &trace_request(temporal),
        ));
        assert_eq!(output.status.code(), Some(20));
        let envelope = refusal(&output);
        assert_eq!(envelope["stage"], "request", "{envelope}");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert!(
            envelope.to_string().contains(member),
            "{member}: {envelope}"
        );
    }
    let lasso = trace_request(json!({"name": "Reaches",
        "trace": {"lasso": {"prefix": samples(&[0]), "loop": samples(&[1, 2])}}}));
    let document = result(&run_file(&write_trace(
        directory.path(),
        "lasso.json",
        &lasso,
    )));
    assert_eq!(document["disposition"]["category"], "success", "{document}");
}

/// FR-641-AC-5 (TC-1663): a ledger read from a file and written back by a run
/// that adds nothing reproduces its bytes.
#[test]
#[trace("TC-1663", "FR-641-AC-5")]
fn a_ledger_round_trips_through_a_run_that_changes_nothing() {
    let directory = tempfile::tempdir().unwrap();
    let request = |ledger: Option<&str>| {
        let mut temporal = json!({"name": "E", "trace": {"progressed": {
            "positions": samples(&[0, 1]), "progress": progress(3),
            "lower_boundary": "authoritative-origin", "binding": binding(EVENTS, "events")}}});
        if let Some(ledger) = ledger {
            temporal["ledger"] = json!(ledger);
        }
        trace_request(temporal)
    };
    let first = result(&run_file(&write_trace(
        directory.path(),
        "first.json",
        &request(None),
    )));
    let bytes = serde_json::to_vec(&first["ledger"]).unwrap();
    std::fs::write(directory.path().join("ledger.json"), &bytes).unwrap();
    let again = result(&run_file(&write_trace(
        directory.path(),
        "again.json",
        &request(Some("ledger.json")),
    )));
    assert_eq!(serde_json::to_vec(&again["ledger"]).unwrap(), bytes);
}

/// FR-645-AC-5 (TC-1671): the refusal of the same trace built in process
/// carries the same reason, without a request pointer.
#[test]
#[trace("TC-1671", "FR-645-AC-5")]
fn an_in_process_trace_refusal_carries_no_request_pointer() {
    let directory = tempfile::tempdir().unwrap();
    let path = write_trace(
        directory.path(),
        "lasso.json",
        &trace_request(json!({"name": "Reaches", "trace": {"lasso": {"prefix": [], "loop": []}}})),
    );
    let prepared = fsl_command::command::prepare_run(&fsl_command::command::RunRequest {
        limits: Default::default(),
        ..fsl_command::command::RunRequest::new(&path, &mut crate::negotiation::Fr290)
    })
    .unwrap_or_else(|error| panic!("the request prepares: {error:?}"));
    let fsl_command::command::PreparedRun::Clause(request) = prepared else {
        panic!("a clause run");
    };
    let report = fsl_replay::spine::run_clause(*request.into_request()).expect("a report");
    let text = format!("{report:?}");
    assert!(text.contains("empty-lasso-loop"), "{text}");
    assert!(!text.contains("request_pointer"), "{text}");
}

/// The `native-monitor/1` request over `records`, run through `command::run`.
fn monitor_run(
    directory: &Path,
    name: &str,
    request: Value,
    records: &[Value],
) -> crate::command_harness::Output {
    let lines: Vec<String> = records.iter().map(Value::to_string).collect();
    std::fs::write(directory.join(format!("{name}.jsonl")), lines.join("\n")).unwrap();
    let mut request = request;
    request["request"]["records"] = json!(format!("{name}.jsonl"));
    run_file(&write_trace(directory, &format!("{name}.json"), &request))
}

fn monitor_request(clauses: Value, trace: Value) -> Value {
    json!({"format": "native-monitor/1", "request": {
        "models": [], "program": program(), "clocks": trace_clocks(),
        "clauses": clauses, "trace": trace}})
}

fn observations(levels: &[i64]) -> Vec<Value> {
    levels
        .iter()
        .map(|level| json!({"observation": sample(*level)}))
        .collect()
}

/// FR-643-AC-2, FR-643-AC-5 (TC-1666, TC-1667): a timestamped stream with
/// progress after each observation ends with the batch run's verdict and
/// ledger; a stamp at the retained watermark is refused and the stream goes on.
#[test]
#[trace("TC-1666", "FR-643-AC-2", "TC-1667", "FR-643-AC-5")]
fn a_timestamped_stream_matches_the_batch_run_and_refuses_a_regressing_stamp() {
    let directory = tempfile::tempdir().unwrap();
    let trace = json!({"kind": "timestamped", "lower_boundary": "authoritative-origin",
        "binding": binding(STAMPED, "plant-ms")});
    let mut records = Vec::new();
    for (stamp, level) in [(0, 0), (2, 0), (5, 1)] {
        records.push(json!({"observation": sample(level), "stamp": stamp}));
        records.push(json!({"progress": progress(stamp)}));
    }
    records.insert(4, json!({"observation": sample(1), "stamp": 2}));
    records.push(json!({"end": true}));
    let output = monitor_run(
        directory.path(),
        "stamped",
        monitor_request(json!([{"name": "T"}]), trace),
        &records,
    );
    let run = result(&output);
    let events = run["events"].as_array().expect("events");
    assert!(
        events
            .iter()
            .any(|event| event["record"] == 4 && event["category"] == "refusal"),
        "the regressing stamp is refused: {run}"
    );
    let batch = request_batch(directory.path());
    assert_eq!(
        run["summary"]["clauses"][0]["disposition"], batch["disposition"],
        "{run}"
    );
    assert_eq!(run["summary"]["ledger"], batch["ledger"], "{run}");
}

/// The batch timestamped run FR-641-AC-1 states, open at the end.
fn request_batch(directory: &Path) -> Value {
    let observations: Vec<Value> = [(0, 0), (2, 0), (5, 1)]
        .into_iter()
        .map(|(stamp, level)| json!({"position": sample(level), "stamp": stamp}))
        .collect();
    let request = trace_request(json!({"name": "T", "trace": {"timestamped": {
        "observations": observations, "progress": progress(5),
        "lower_boundary": "authoritative-origin", "binding": binding(STAMPED, "plant-ms")}}}));
    result(&run_file(&write_trace(directory, "batch.json", &request)))
}

/// FR-643-AC-3, FR-644-AC-1 (TC-1666, TC-1668): a settled violation is
/// reported once, at the observation that decides it, and never changes.
#[test]
#[trace("TC-1666", "FR-643-AC-3", "TC-1668", "FR-644-AC-1")]
fn a_settled_result_is_reported_once_and_never_changes() {
    let directory = tempfile::tempdir().unwrap();
    let mut records = observations(&[0, 1, 2, 1, 0]);
    records.push(json!({"end": true}));
    let output = monitor_run(
        directory.path(),
        "settled",
        monitor_request(json!([{"name": "Never"}]), json!({"kind": "finite"})),
        &records,
    );
    assert_eq!(output.status.code(), Some(10));
    let run = result(&output);
    let events: Vec<&Value> = run["events"]
        .as_array()
        .expect("events")
        .iter()
        .filter(|event| event["clause"] == "Never")
        .collect();
    let settled: Vec<&&Value> = events
        .iter()
        .filter(|event| event["category"] == "violation")
        .collect();
    assert_eq!(settled.len(), 1, "{run}");
    assert_eq!(settled[0]["record"], 2, "{run}");
    assert!(
        events
            .iter()
            .all(|event| event["record"].as_u64() <= Some(2)),
        "{run}"
    );
}

/// FR-643-AC-4, FR-644-AC-3 (TC-1667, TC-1669): a checkpoint record and a
/// resumed request give the later events of the uninterrupted stream.
#[test]
#[trace("TC-1667", "FR-643-AC-4", "TC-1669", "FR-644-AC-3")]
fn a_checkpointed_stream_resumes_to_the_same_events() {
    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        json!({"kind": "finite"}),
    );
    let mut whole = observations(&[0, 1, 2, 1, 0]);
    whole.push(json!({"end": true}));
    let full = result(&monitor_run(
        directory.path(),
        "whole",
        request.clone(),
        &whole,
    ));

    let mut head = observations(&[0, 1]);
    head.push(json!({"checkpoint": "state.json"}));
    head.push(json!({"end": true}));
    monitor_run(directory.path(), "head", request.clone(), &head);
    let mut resumed_request = request;
    resumed_request["request"]["state"] = json!("state.json");
    let mut tail = observations(&[2, 1, 0]);
    tail.push(json!({"end": true}));
    let resumed = result(&monitor_run(
        directory.path(),
        "tail",
        resumed_request,
        &tail,
    ));
    assert_eq!(
        resumed["summary"]["clauses"], full["summary"]["clauses"],
        "{resumed}"
    );
    let decision_positions = |run: &Value| {
        run["events"]
            .as_array()
            .expect("events")
            .iter()
            .filter(|event| matches!(event["category"].as_str(), Some("success" | "violation")))
            .map(|event| {
                (
                    event["clause"].as_str().expect("clause").to_owned(),
                    event["position"].as_u64().expect("global position"),
                )
            })
            .collect::<Vec<_>>()
    };
    let expected = vec![("Reaches".to_owned(), 2), ("Never".to_owned(), 2)];
    assert_eq!(decision_positions(&full), expected, "{full}");
    assert_eq!(decision_positions(&resumed), expected, "{resumed}");
}

#[test]
#[trace("FR-643-AC-23", "FR-644-AC-40")]
fn temporal_summary_counts_breaches_and_gaps_across_checkpoint() {
    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(json!([{"name": "Never"}]), json!({"kind": "finite"}));
    let levels: Vec<i64> = (0..100)
        .map(|position| if [2, 32, 86].contains(&position) { 2 } else { 0 })
        .collect();
    let mut records = observations(&levels);
    records.insert(10, json!({"unknown-record": true}));
    let full = result(&monitor_run(directory.path(), "counts", request.clone(), &records));

    let mut head = records[..50].to_vec();
    head.push(json!({"checkpoint": "counts.state"}));
    let _ = result(&monitor_run(directory.path(), "head", request.clone(), &head));
    let mut resumed_request = request;
    resumed_request["request"]["state"] = json!("counts.state");
    let resumed = result(&monitor_run(
        directory.path(),
        "tail",
        resumed_request,
        &records[50..],
    ));
    for run in [&full, &resumed] {
        let summary = &run["summary"];
        assert_eq!(summary["checked"], 100, "{summary}");
        assert_eq!(summary["violations"], 3, "{summary}");
        assert_eq!(summary["gaps"], 1, "{summary}");
        assert_eq!(summary["clauses"][0]["breaches"], 3, "{summary}");
        assert_eq!(summary["clauses"][0]["breaches_complete"], true, "{summary}");
    }
    assert_eq!(full["summary"]["records"], 101);
    assert_eq!(full["summary"]["refused"], 1);
    assert_eq!(resumed["summary"]["records"], 51);
    assert_eq!(resumed["summary"]["refused"], 0);
    assert_eq!(full["summary"]["clauses"], resumed["summary"]["clauses"]);
}

#[test]
#[trace("FR-644-AC-40")]
fn a_timestamped_observation_with_missing_valuations_counts_as_one_gap() {
    let directory = tempfile::tempdir().unwrap();
    let trace = json!({"kind": "timestamped", "lower_boundary": "authoritative-origin",
        "binding": binding(STAMPED, "plant-ms")});
    let records = [
        json!({"observation": sample(0), "stamp": 0, "missing": []}),
        json!({"progress": progress(0)}),
        json!({"observation": sample(0), "stamp": 2,
            "missing": [{"position": 1, "atom": 1}, {"position": 1, "atom": 1}]}),
        json!({"progress": progress(2)}),
    ];
    let run = result(&monitor_run(
        directory.path(),
        "missing-count",
        monitor_request(json!([{"name": "T"}]), trace),
        &records,
    ));
    assert_eq!(run["summary"]["checked"], 2, "{run}");
    assert_eq!(run["summary"]["gaps"], 1, "{run}");
    assert_eq!(run["summary"]["refused"], 0, "{run}");
}

/// FR-644-AC-2, AC-4 (TC-1668, TC-1669): a malformed record is reported as a
/// refusal event and the stream goes on; a request naming a missing clause
/// returns the command-error envelope before any record.
#[test]
#[trace("TC-1668", "FR-644-AC-2", "TC-1669", "FR-644-AC-4")]
fn a_bad_record_is_an_event_and_a_bad_request_is_refused() {
    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(json!([{"name": "Never"}]), json!({"kind": "finite"}));
    let mut good = observations(&[0, 1, 2]);
    good.push(json!({"end": true}));
    let clean = result(&monitor_run(
        directory.path(),
        "clean",
        request.clone(),
        &good,
    ));
    let mut bad = good.clone();
    bad.insert(1, json!({"observation": sample(0), "colour": "red"}));
    let noisy = result(&monitor_run(directory.path(), "noisy", request, &bad));
    let refusals: Vec<&Value> = noisy["events"]
        .as_array()
        .expect("events")
        .iter()
        .filter(|event| event["category"] == "refusal")
        .collect();
    assert_eq!(refusals.len(), 1, "{noisy}");
    assert_eq!(refusals[0]["record"], 1, "{noisy}");
    assert_eq!(
        noisy["summary"]["clauses"], clean["summary"]["clauses"],
        "{noisy}"
    );

    let missing = monitor_request(json!([{"name": "Absent"}]), json!({"kind": "finite"}));
    let output = monitor_run(directory.path(), "missing", missing, &good);
    assert_eq!(output.status.code(), Some(20));
    let envelope = refusal(&output);
    assert!(envelope.to_string().contains("Absent"), "{envelope}");
}

/// FR-640-AC-8 (TC-2182): the `clocks` object rebuilt from a package's
/// `temporal_bindings` rows compiles the same program to the same bytes; it
/// is the selection list the replay recompile builds from the package.
#[test]
#[trace("TC-2182", "FR-640-AC-8")]
fn clocks_rebuilt_from_package_rows_compile_the_same_package() {
    let directory = tempfile::tempdir().unwrap();
    let first = compile_file(&write(
        directory.path(),
        "first.json",
        &compile_request(clocks()),
    ));
    assert_eq!(
        first.status.code(),
        Some(0),
        "{}",
        String::from_utf8_lossy(&first.stderr)
    );
    let package: Value = serde_json::from_slice(&first.stdout).expect("package JSON");
    let rows = find(&package, "temporal_bindings")
        .and_then(Value::as_array)
        .expect("temporal binding rows");
    let mut rebuilt = serde_json::Map::new();
    for row in rows {
        let name = row["clock_name"].as_str().expect("a clock name").to_owned();
        rebuilt.insert(name, row["clock"].clone());
    }
    let second = compile_file(&write(
        directory.path(),
        "second.json",
        &compile_request(Value::Object(rebuilt)),
    ));
    assert_eq!(second.status.code(), Some(0));
    assert_eq!(first.stdout, second.stdout);
}

/// FR-767-AC-10 (TC-2196): a `native-monitor/1` request's `integer_division`
/// member supplies the law its program's `div` needs.
#[test]
#[trace("TC-2196", "FR-767-AC-10")]
fn a_monitor_request_supplies_the_integer_division_law() {
    let directory = tempfile::tempdir().unwrap();
    let mut records = observations(&[0, 1, 2]);
    records.push(json!({"end": true}));
    let lines: Vec<String> = records.iter().map(Value::to_string).collect();
    std::fs::write(directory.path().join("half.jsonl"), lines.join("\n")).unwrap();
    let program = "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         profile i = \"filament.temporal.infinite-trace/v1\";\n\
         record Reading { level: Int[0, 9]; }\n\
         function half using v(a: Int[0, 9]): Int[0, 9] pure { a div 2 }\n\
         temporal Half using i over (r: Reading) clock \"steps\" on origin { always holds(half(r.level) < 5) }\n".to_owned();
    let div_start = program
        .find("a div 2")
        .expect("the program's div expression") as u64;
    let run = |law: Option<&str>| {
        let mut request = monitor_request(json!([{"name": "Half"}]), json!({"kind": "finite"}));
        request["request"]["records"] = json!("half.jsonl");
        request["request"]["clocks"] = json!({});
        if let Some(law) = law {
            request["request"]["integer_division"] = json!(law);
        }
        let path = directory.path().join("half.json");
        std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
        std::fs::write(directory.path().join("unit.native"), &program).unwrap();
        if law.is_none() {
            // The missing law must refuse before the records file is read.
            std::fs::remove_file(directory.path().join("half.jsonl")).unwrap();
        }
        run_file(&path)
    };

    let output = run(Some("floor"));
    let monitored = result(&output);
    assert_eq!(monitored["format"], "filament.monitor-run/1", "{monitored}");
    let clauses = monitored["summary"]["clauses"]
        .as_array()
        .expect("a monitor summary with clause results");
    assert_eq!(clauses.len(), 1, "{monitored}");
    assert_eq!(clauses[0]["clause"], "Half", "{monitored}");

    let output = run(None);
    assert_eq!(output.status.code(), Some(20));
    let refused = refusal(&output);
    assert_eq!(
        find(&refused, "cause").and_then(Value::as_str),
        Some("missing-selection"),
        "{refused}"
    );
    let span = find(&refused, "span").expect("the missing law is located at `div`");
    assert_eq!(span["start"]["byte"], div_start, "{refused}");
    assert_eq!(span["end"]["byte"], div_start + 7, "{refused}");
}

/// A position window has the same definite value on a progressed trace.
#[test]
#[trace("FR-194-AC-2")]
fn a_window_aggregate_over_a_progressed_sample_trace_matches_the_finite_verdict() {
    let directory = tempfile::tempdir().unwrap();
    let unit = trace_unit()
        + "temporal Count using e over (r: Reading) clock \"events\" on origin \
           { always[0,2] (count where holds(r.level > 1) over past[0,2] min_count 0 <= 5) }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    for trace in [
        json!({"progressed": {
            "positions": samples(&[0, 2, 3]),
            "progress": progress(3),
            "lower_boundary": "authoritative-origin",
            "binding": binding(EVENTS, "events")}}),
        json!({"finite": samples(&[0, 2, 3])}),
    ] {
        let path = directory.path().join("count.json");
        std::fs::write(
            &path,
            serde_json::to_vec(&trace_request(json!({"name": "Count", "trace": trace}))).unwrap(),
        )
        .unwrap();
        let output = run_file(&path);
        let document = result(&output);
        let category = &document["disposition"]["category"];
        assert_ne!(category, "internal-failure", "{document}");
        assert_eq!(output.status.code(), Some(0), "{document}");
        assert_eq!(
            document["disposition"]["temporal"]["kind"], "holds",
            "{document}"
        );
    }
}

#[test]
#[trace("FR-194-AC-2", "FR-194-AC-14")]
fn progressed_position_windows_read_every_aggregate_kind_with_closed_ends() {
    let directory = tempfile::tempdir().unwrap();
    for (atom, expected) in [
        ("count over past[0,2] = 3", "holds"),
        ("sum of r.level over past[0,2] = 7", "holds"),
        ("min of r.level over past[0,2] = 1", "holds"),
        ("max of r.level over past[0,2] = 4", "holds"),
        ("fraction holds(r.level > 1) over past[0,2] = 2/3", "holds"),
        ("quantile 0.5 of r.level over past[0,2] = 2", "holds"),
        ("quantile 0.95 of r.level over past[0,2] <= 2", "violated"),
        ("sum of r.level over past[1,2] min_count 0 = 5", "holds"),
    ] {
        let unit = trace_unit()
            + &format!("temporal Aggregate using e over (r: Reading) clock \"events\" on origin {{ always[2,2] ({atom}) }}\n");
        std::fs::write(directory.path().join("unit.native"), unit).unwrap();
        for trace in [
            json!({"finite": samples(&[1,4,2])}),
            json!({"progressed": {"positions": samples(&[1,4,2]),
                "progress": progress(2), "lower_boundary": "authoritative-origin",
                "binding": binding(EVENTS, "events")}}),
            json!({"progressed": {"positions": samples(&[1,4,2]),
                "progress": {"watermark": 2, "completeness": "incomplete",
                    "scope": "open", "execution": "open"},
                "lower_boundary": "authoritative-origin", "binding": binding(EVENTS, "events")}}),
        ] {
            let request = trace_request(json!({"name": "Aggregate", "trace": trace}));
            let path = directory.path().join("aggregate.json");
            std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
            let output = run_file(&path);
            let document = result(&output);
            assert_eq!(
                document["disposition"]["temporal"]["kind"], expected,
                "{atom}: {document}"
            );
            assert_eq!(
                output.status.code(),
                Some(if expected == "holds" { 0 } else { 10 }),
                "{document}"
            );
        }
    }
}

#[test]
#[trace("FR-194-AC-3", "FR-194-AC-9")]
fn progressed_windows_keep_the_default_min_count_undefined_at_the_origin() {
    let directory = tempfile::tempdir().unwrap();
    let unit = trace_unit() + "temporal Missing using e over (r: Reading) clock \"events\" on origin { always[0,2] (sum of r.level over past[1,2] >= 0) }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let trace = json!({"progressed": {"positions": samples(&[1,4,2]),
        "progress": {"watermark": 2, "completeness": "incomplete", "scope": "open", "execution": "open"},
        "lower_boundary": "authoritative-origin", "binding": binding(EVENTS, "events")}});
    let path = directory.path().join("missing-count.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&trace_request(json!({"name": "Missing", "trace": trace}))).unwrap(),
    )
    .unwrap();
    let output = run_file(&path);
    let document = result(&output);
    assert_eq!(output.status.code(), Some(10), "{document}");
    let temporal = &document["disposition"]["temporal"];
    assert_eq!(temporal["kind"], "insufficient-data", "{document}");
    assert_eq!(temporal["position"], 0);
    assert_eq!(temporal["count"], 0);
    assert_eq!(temporal["min_count"], 1);
}

/// FR-642, FR-641-AC-4 (TC-1664): a `timed` trace of exact rational stamps
/// reaches FR-330 and a timed clause is answered: `Ack` holds when level 1
/// is read at stamp 0.
#[test]
#[trace("TC-1664", "FR-641-AC-4", "FR-642-AC-1")]
fn a_timed_trace_answers_a_timed_clause() {
    let directory = tempfile::tempdir().unwrap();
    let request = run_request(json!({"name": "Ack", "trace": {"timed": {
        "prefix": [{"position": sample(1), "stamp": "0"}]}}}));
    let output = run_file(&write(directory.path(), "timed.json", &request));
    assert_eq!(output.status.code(), Some(0), "{:?}", output.stderr);
    let document = result(&output);
    assert_eq!(document["disposition"]["truth"], true, "{document}");
}

/// FR-644-AC-1, AC-4 (TC-1668, TC-1669): `command::monitor` hands the sink
/// each event before reading the next record, gives the events and summary
/// the batch form gives, and refuses a request naming no clause before any
/// record is read.
#[test]
#[trace("TC-1668", "FR-644-AC-1", "TC-1669", "FR-644-AC-4")]
fn command_monitor_streams_events_to_its_sink() {
    use fsl_command::command::{monitor, MonitorEvent, RunLimits};

    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        json!({"kind": "finite"}),
    );
    let path = write_trace(directory.path(), "stream.json", &request);
    let mut lines: Vec<String> = observations(&[0, 1, 2, 1, 0])
        .iter()
        .map(Value::to_string)
        .collect();
    lines.push(json!({"end": true}).to_string());
    let mut seen: Vec<MonitorEvent> = Vec::new();
    let handed = std::cell::Cell::new(0_usize);
    let records = lines.iter().enumerate().map(|(index, line)| {
        // The events of records 0 to 2 are with the sink before record 3 is read.
        if index == 3 {
            assert!(handed.get() >= 3, "{}", handed.get());
        }
        Ok(line.clone().into_bytes())
    });
    let summary = monitor(
        &path,
        records,
        &mut |event| {
            handed.set(handed.get() + 1);
            seen.push(event.clone());
        },
        fsl_command::command::MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &fsl_command::command::CommandLimits::monitor(
            fsl_command::command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            },
        ),
        &filament_exact::Cancel::new(),
    )
    .expect("the stream runs");
    assert_eq!(summary.exit_code, 10);
    assert!(
        seen.iter()
            .any(|event| event.as_value()["clause"] == "Never"
                && event.as_value()["category"] == "violation"
                && event.as_value()["record"] == 2),
        "{seen:?}"
    );
    assert_eq!(
        summary.as_value()["clauses"][1]["category"],
        "violation",
        "{}",
        summary.as_value()
    );

    let missing = write_trace(
        directory.path(),
        "missing.json",
        &monitor_request(json!([{"name": "Absent"}]), json!({"kind": "finite"})),
    );
    let mut nothing = 0;
    let refused = monitor(
        &missing,
        lines.iter().map(|line| Ok(line.clone().into_bytes())),
        &mut |_| nothing += 1,
        fsl_command::command::MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &fsl_command::command::CommandLimits::monitor(
            fsl_command::command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            },
        ),
        &filament_exact::Cancel::new(),
    );
    let error = refused.expect_err("an unknown clause is refused");
    assert_eq!(error.category().exit_code(), 20);
    assert!(error.to_string().contains("Absent"), "{error}");
    assert_eq!(nothing, 0);
}

/// A process provider that answers no item; `command::monitor` only
/// registers it.
#[derive(Debug)]
struct Silent;

impl fsl_analyze::provider::ExternalProvider for Silent {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        panic!("monitor sent the provider {} items", request.items().len())
    }
}

/// The `Silent` process provider under `backend`, advertising
/// `value-validity` `unbounded`.
fn silent_provider(backend: &str) -> fsl_analyze::analyze::Engine {
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(backend)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(
                filament_checked::model::capability::Capability::ValueValidity,
            )),
            Some(fsl_route::Mode::Unbounded.to_wire()),
        )],
        fsl_route::ManifestMembers {
            domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
            fairness_kinds: None,
            evidence_kinds: None,
            memory_models: None,
            reductions: None,
        },
    )
    .expect("the descriptor advertises the external value arm");
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("silent-provider", "1").expect("a tool"),
        Box::new(Silent),
    )
    .expect("the descriptor is unbounded")
}

/// "One rule for every provider-routing entry": `command::monitor`
/// takes the started process providers and builds the registry from
/// `Engines::fsl()` and them before the request is read. A configured
/// provider leaves the events and summary of the stream with none, and a
/// provider repeating a registered `BackendId` refuses `invalid-request`
/// naming `providers`, exit 20, before any record is read.
#[test]
fn command_monitor_takes_the_started_providers() {
    use fsl_command::command::{monitor, MonitorEvent, RunLimits};

    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        json!({"kind": "finite"}),
    );
    let path = write_trace(directory.path(), "stream.json", &request);
    let mut lines: Vec<String> = observations(&[0, 1, 2, 1, 0])
        .iter()
        .map(Value::to_string)
        .collect();
    lines.push(json!({"end": true}).to_string());
    let run = |providers: Vec<fsl_analyze::analyze::Engine>| {
        let mut seen: Vec<Value> = Vec::new();
        let read = std::cell::Cell::new(0_usize);
        let summary = monitor(
            &path,
            lines.iter().map(|line| {
                read.set(read.get() + 1);
                Ok(line.clone().into_bytes())
            }),
            &mut |event: &MonitorEvent| seen.push(event.as_value().clone()),
            fsl_command::command::MonitorProviders {
                negotiate: &mut crate::negotiation::Fr290,
                providers,
                options: &fsl_analyze::provider::ProviderOptions::default(),
            },
            RunLimits::default(),
            &fsl_command::command::CommandLimits::monitor(
                fsl_command::command::MonitorPreparationLimits {
                    work: 16_777_216,
                    storage: 268_435_456,
                },
            ),
            &filament_exact::Cancel::new(),
        );
        (summary, seen, read.get())
    };
    let (without, events_without, _) = run(Vec::new());
    let without = without.expect("the stream runs with no provider");
    let (with, events_with, _) = run(vec![silent_provider("monitor-plugin")]);
    let with = with.expect("the stream runs with a started provider");
    assert_eq!(events_with, events_without);
    assert_eq!(with.as_value(), without.as_value());
    assert_eq!(with.exit_code, 10);

    let (repeated, events, read) = run(vec![
        silent_provider("monitor-plugin"),
        silent_provider("monitor-plugin"),
    ]);
    let error = repeated.expect_err("a repeated BackendId refuses");
    assert_eq!(error.category().exit_code(), 20);
    let value = error.value().expect("a refusal envelope");
    assert_eq!(value["code"], "invalid-request", "{value}");
    assert!(value.to_string().contains("providers"), "{value}");
    assert_eq!((events.len(), read), (0, 0), "refused before any record");
}

/// Run `command::monitor` over the `levels` observations of `clauses`,
/// tripping `cancel` with `cause` once the records are read and then ending
/// the iterator, as the driver's reader does on a signal (FR-853).
fn cancelled_monitor(
    clauses: Value,
    levels: &[i64],
    cause: Option<filament_exact::CancelCause>,
    cancel: &filament_exact::Cancel,
) -> (
    Vec<fsl_command::command::MonitorEvent>,
    fsl_command::command::MonitorSummary,
) {
    let (seen, summary, _) = monitor_records(clauses, observations(levels), cause, cancel);
    (
        seen,
        summary.expect("a cancelled stream returns its summary"),
    )
}

/// Run `command::monitor` over `records` of `clauses`, tripping `cancel` with
/// `cause` when the stream asks for the record after the last one; the
/// iterator then ends. Also returns the number of records the stream pulled.
fn monitor_records(
    clauses: Value,
    records: Vec<Value>,
    cause: Option<filament_exact::CancelCause>,
    cancel: &filament_exact::Cancel,
) -> (
    Vec<fsl_command::command::MonitorEvent>,
    Result<fsl_command::command::MonitorSummary, Box<fsl_command::command::RunError>>,
    usize,
) {
    use fsl_command::command::{monitor, RunLimits};

    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(clauses, json!({"kind": "finite"}));
    let path = write_trace(directory.path(), "cancelled.json", &request);
    let pulled = std::cell::Cell::new(0_usize);
    let lines = records
        .iter()
        .map(|record| {
            pulled.set(pulled.get() + 1);
            Ok(record.to_string().into_bytes())
        })
        .chain(std::iter::from_fn(|| {
            if let Some(cause) = cause {
                cancel.cancel(cause);
            }
            None
        }));
    let mut seen = Vec::new();
    let summary = monitor(
        &path,
        lines,
        &mut |event| seen.push(event.clone()),
        fsl_command::command::MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &fsl_command::command::CommandLimits::monitor(
            fsl_command::command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            },
        ),
        cancel,
    );
    (seen, summary, pulled.get())
}

/// FR-853-AC-1 (TC-2413): a stream cancelled with `Requested` after two
/// records reports both open clauses `incomplete` with the `cancelled`
/// settlement, makes no `finish`, and exits 22.
#[test]
#[trace("TC-2413", "FR-853-AC-1")]
fn a_cancelled_stream_reports_its_open_clauses_incomplete() {
    let cancel = filament_exact::Cancel::new();
    let (_, summary) = cancelled_monitor(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        &[0, 1],
        Some(filament_exact::CancelCause::Requested),
        &cancel,
    );
    let value = summary.as_value();
    for index in 0..2 {
        let clause = &value["clauses"][index];
        assert_eq!(clause["settled"], false, "{value}");
        assert_eq!(clause["category"], "incomplete", "{value}");
        assert_eq!(
            clause["settlement"],
            json!({"step": "2", "trigger": "cancelled", "cause": "requested"}),
            "{value}"
        );
        assert_eq!(clause["basis"], "unsettled", "{value}");
        assert_eq!(
            clause["disposition"]["temporal"]["kind"], "incomplete",
            "{value}"
        );
    }
    assert_eq!(value["cancelled"], "requested", "{value}");
    assert_eq!(value["records"], 2, "{value}");
    assert_eq!(summary.exit_code, 22);

    let mut ended = observations(&[0, 1]);
    ended.push(json!({"end": true}));
    let (_, finished, _) = monitor_records(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        ended,
        None,
        &filament_exact::Cancel::new(),
    );
    let finished = finished.expect("an ended stream returns its summary");
    let value = finished.as_value();
    for index in 0..2 {
        assert_eq!(
            value["clauses"][index]["settlement"]["trigger"], "finish",
            "{value}"
        );
    }
    assert!(value.get("cancelled").is_none(), "{value}");
}

/// FR-853-AC-2 (TC-2413): clauses settled before a `Deadline` cancellation
/// keep their settlements; an open one is cancelled with cause `deadline`.
#[test]
#[trace("TC-2413", "FR-853-AC-2")]
fn a_deadline_cancellation_keeps_settled_clauses() {
    let cancel = filament_exact::Cancel::new();
    let (_, settled) = cancelled_monitor(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        &[0, 2],
        Some(filament_exact::CancelCause::Deadline),
        &cancel,
    );
    let value = settled.as_value();
    assert_eq!(
        value["clauses"][0]["settlement"]["trigger"], "decided",
        "{value}"
    );
    assert_eq!(value["clauses"][1]["category"], "violation", "{value}");
    assert_eq!(value["cancelled"], "deadline", "{value}");
    assert_eq!(settled.exit_code, 10);

    let cancel = filament_exact::Cancel::new();
    let (_, open) = cancelled_monitor(
        json!([{"name": "Never"}]),
        &[0, 1],
        Some(filament_exact::CancelCause::Deadline),
        &cancel,
    );
    let value = open.as_value();
    assert_eq!(value["clauses"][0]["category"], "incomplete", "{value}");
    assert_eq!(
        value["clauses"][0]["settlement"]["cause"], "deadline",
        "{value}"
    );
    assert_eq!(open.exit_code, 22);
}

/// FR-853-AC-3 (TC-2413): an already cancelled handle stops before opening.
#[test]
#[trace("TC-2413", "FR-853-AC-3")]
fn an_already_cancelled_stream_reads_no_record() {
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let (seen, summary, pulled) = monitor_records(
        json!([{"name": "Reaches"}]),
        observations(&[0, 1]),
        None,
        &cancel,
    );
    let error = summary.expect_err("a cancelled request cannot open a stream");
    let value = error.value().unwrap();
    assert_eq!(pulled, 0, "{value}");
    assert!(seen.is_empty(), "{seen:?}");
    assert_eq!(value["code"], "cancelled", "{value}");
    assert!(value.to_string().contains("requested"), "{value}");
    assert_eq!(error.category().exit_code(), 22);

    // Intake does not look up a selected clause after cancellation.
    let (seen, refused, pulled) = monitor_records(
        json!([{"name": "Absent"}]),
        observations(&[0, 1]),
        None,
        &cancel,
    );
    let error = refused.expect_err("the cancelled open stops first");
    assert_eq!(error.category().exit_code(), 22);
    let envelope = error.value().expect("a refusal envelope");
    assert_eq!(envelope["code"], "cancelled", "{envelope}");
    assert_eq!((seen.len(), pulled), (0, 0));
}

/// FR-644-AC-6 (TC-2324), refusal half: `{"end": "closed"}`, `{"end": "open"}`
/// and `{"through": X}` on a finite stream each give a `refusal` event naming
/// `end` or `through`, and leave the session unchanged.
#[test]
#[trace("TC-2324", "FR-644-AC-6")]
fn end_with_a_closure_and_through_are_refused_as_events() {
    let directory = tempfile::tempdir().unwrap();
    let request = monitor_request(json!([{"name": "Never"}]), json!({"kind": "finite"}));
    let mut clean = observations(&[0, 1, 2]);
    clean.push(json!({"end": true}));
    let clean = result(&monitor_run(
        directory.path(),
        "clean",
        request.clone(),
        &clean,
    ));
    let mut noisy = observations(&[0, 1]);
    noisy.push(json!({"end": "closed"}));
    noisy.push(json!({"through": 250}));
    noisy.push(json!({"end": "open"}));
    noisy.extend(observations(&[2]));
    noisy.push(json!({"end": true}));
    let noisy = result(&monitor_run(directory.path(), "noisy", request, &noisy));
    let members: Vec<(u64, String)> = noisy["events"]
        .as_array()
        .expect("events")
        .iter()
        .filter(|event| event["category"] == "refusal")
        .map(|event| {
            (
                event["record"].as_u64().expect("a record"),
                event["disposition"]["member"]
                    .as_str()
                    .expect("a member")
                    .to_owned(),
            )
        })
        .collect();
    assert_eq!(
        members,
        vec![
            (2, "end".to_owned()),
            (3, "through".to_owned()),
            (4, "end".to_owned())
        ],
        "{noisy}"
    );
    assert_eq!(
        noisy["summary"]["clauses"], clean["summary"]["clauses"],
        "{noisy}"
    );
}

/// FR-643 (TC-2321): a fixed-sample clause on a `Progressed` stream
/// reads under the session's latest assertion. After one sample, a
/// watermark-only assertion W 3 complete through 3 settles `S`
/// (`eventually[0,3]`) `violation` on its own, naming the horizon 3; W 2
/// leaves it pending.
#[test]
#[trace("TC-2321", "FR-643-AC-7")]
fn a_watermark_assertion_alone_settles_a_fixed_sample_deadline() {
    let directory = tempfile::tempdir().unwrap();
    for (name, watermark, settles) in [("deadline", 3, true), ("short", 2, false)] {
        let trace = json!({"kind": "progressed", "lower_boundary": "authoritative-origin",
            "binding": binding(SAMPLED, "sample")});
        let records = [
            json!({"observation": sample(0)}),
            json!({"progress": progress(watermark)}),
            json!({"end": true}),
        ];
        let output = monitor_run(
            directory.path(),
            name,
            monitor_request(json!([{"name": "S"}]), trace),
            &records,
        );
        let run = result(&output);
        let event = run["events"]
            .as_array()
            .and_then(|events| events.iter().rev().find(|event| event["clause"] == "S"))
            .expect("an event for S");
        assert_eq!(event["settled"], settles, "W {watermark}: {run}");
        if settles {
            assert_eq!(event["category"], "violation", "{event}");
            assert_eq!(event["record"], 1, "{event}");
            assert_eq!(event["settlement"]["trigger"], "decided", "{event}");
            assert_eq!(
                event["settlement"]["basis"], "decisive-counterexample",
                "{event}"
            );
            assert_eq!(event["settlement"]["horizon"], "3", "{event}");
        } else {
            assert!(event.get("settlement").is_none(), "{event}");
        }
    }
}

/// FR-641-AC-10, FR-993-AC-2 (TC-2811): through `command::run`, a
/// `progressed` record-sample run over levels 1, 2 with `Complete { through:
/// 1 }` writes a ledger whose covered entries carry the index `identity`,
/// `stamp` and a `sha256:` fingerprint, and no sample text or value; a run
/// carrying that ledger file refuses levels 1, 5, 3 `Completeness` and
/// accepts levels 1, 2, 3; the ledger file round-trips its bytes; a
/// record-sample entry without its fingerprint and another entry with one
/// each refuse `invalid-request` at stage `request` naming `ledger`.
#[test]
#[trace("TC-2811", "FR-641-AC-10", "FR-993-AC-2", "FR-502-AC-10")]
fn a_record_sample_ledger_file_carries_each_covered_fingerprint() {
    let directory = tempfile::tempdir().unwrap();
    let request = |levels: &[i64], through: u64, ledger: Option<&str>| {
        let mut temporal = json!({"name": "E", "trace": {"progressed": {
            "positions": samples(levels), "progress": progress(through),
            "lower_boundary": "authoritative-origin", "binding": binding(EVENTS, "events")}}});
        if let Some(ledger) = ledger {
            temporal["ledger"] = json!(ledger);
        }
        trace_request(temporal)
    };
    let first = result(&run_file(&write_trace(
        directory.path(),
        "first.json",
        &request(&[1, 2], 1, None),
    )));
    let ledger = first["ledger"].clone();
    let covered = ledger["entries"][0]["covered"]
        .as_array()
        .expect("covered entries")
        .clone();
    assert_eq!(covered.len(), 2, "{ledger}");
    for (index, entry) in covered.iter().enumerate() {
        let members: Vec<&str> = entry
            .as_object()
            .expect("an entry")
            .keys()
            .map(String::as_str)
            .collect();
        assert_eq!(members, ["fingerprint", "identity", "stamp"], "{entry}");
        assert_eq!(
            entry["identity"],
            format!("13:record-sample{}:{index}", index.to_string().len()),
            "{entry}"
        );
        let fingerprint = entry["fingerprint"].as_str().expect("a fingerprint");
        let digits = fingerprint.strip_prefix("sha256:").expect("sha256:");
        assert_eq!(digits.len(), 64, "{entry}");
        assert!(
            digits
                .bytes()
                .all(|byte| byte.is_ascii_digit() || (b'a'..=b'f').contains(&byte)),
            "{entry}"
        );
    }
    assert!(!ledger.to_string().contains("\"level\""), "{ledger}");
    let bytes = serde_json::to_vec(&ledger).unwrap();
    std::fs::write(directory.path().join("ledger.json"), &bytes).unwrap();

    let changed = result(&run_file(&write_trace(
        directory.path(),
        "changed.json",
        &request(&[1, 5, 3], 2, Some("ledger.json")),
    )));
    assert_eq!(changed["disposition"]["category"], "refusal", "{changed}");
    assert_eq!(
        find(&changed, "contradicted_dimension"),
        Some(&json!("Completeness")),
        "{changed}"
    );
    assert_eq!(serde_json::to_vec(&changed["ledger"]).unwrap(), bytes);
    let same = result(&run_file(&write_trace(
        directory.path(),
        "same.json",
        &request(&[1, 2, 3], 2, Some("ledger.json")),
    )));
    assert_ne!(same["disposition"]["category"], "refusal", "{same}");
    assert!(!same["ledger"].to_string().contains("\"level\""), "{same}");

    let unfingerprinted = {
        let mut edited = ledger.clone();
        edited["entries"][0]["covered"][0]
            .as_object_mut()
            .unwrap()
            .remove("fingerprint");
        edited
    };
    let foreign = {
        let mut edited = ledger.clone();
        edited["entries"][0]["covered"][0]["identity"] = json!("8:ix://doc3:s-0");
        edited
    };
    for (index, edited) in [unfingerprinted, foreign].into_iter().enumerate() {
        let name = format!("edited-{index}.json");
        std::fs::write(
            directory.path().join(&name),
            serde_json::to_vec(&edited).unwrap(),
        )
        .unwrap();
        let output = run_file(&write_trace(
            directory.path(),
            &format!("edited-run-{index}.json"),
            &request(&[1, 2], 1, Some(&name)),
        ));
        assert_eq!(output.status.code(), Some(20));
        let envelope = refusal(&output);
        assert_eq!(envelope["stage"], "request", "{envelope}");
        assert_eq!(envelope["code"], "invalid-request", "{envelope}");
        assert!(envelope.to_string().contains("ledger"), "{envelope}");
    }
}

/// A process provider that counts its `settle` calls, the items it is sent,
/// and the events handed to the sink before its first call, and answers
/// every item `verdict`.
#[derive(Debug)]
enum FixtureVerdict {
    Proved,
    Unknown,
}

impl FixtureVerdict {
    fn answer(&self) -> fsl_analyze::provider::ProviderVerdict {
        match self {
            Self::Proved => fsl_analyze::provider::ProviderVerdict::Proved,
            Self::Unknown => fsl_analyze::provider::ProviderVerdict::Unknown,
        }
    }
}

#[derive(Debug)]
struct CountingProvider {
    verdict: FixtureVerdict,
    /// How long each `settle` call takes before it answers.
    delay: std::time::Duration,
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    items: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events_before: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl fsl_analyze::provider::ExternalProvider for CountingProvider {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        _cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use std::sync::atomic::Ordering;
        if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
            self.events_before
                .store(self.events.load(Ordering::SeqCst), Ordering::SeqCst);
        }
        self.items
            .fetch_add(request.items().len(), Ordering::SeqCst);
        std::thread::sleep(self.delay);
        provider_answers(request, &self.verdict)
    }
}

fn provider_answers(
    request: &fsl_analyze::provider::ProviderRequest<'_>,
    verdict: &FixtureVerdict,
) -> Result<
    Vec<fsl_analyze::provider::ProviderAnswer>,
    fsl_foundation::budget::OutputAdmissionFailure,
> {
    let answers = request
        .items()
        .iter()
        .map(|item| {
            fsl_analyze::provider::ProviderAnswer::new(item.index(), item.kind(), verdict.answer())
                .expect("a routed fixture index is an FR-331-safe count")
        })
        .collect();
    Ok(answers)
}

/// The recording provider FR-644-AC-8 names.
const RECORDING: &str = "fsl.test-recording-provider";

/// The counters one monitor run's recording provider reports.
#[derive(Clone, Default)]
struct Recorded {
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    items: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events_before: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl Recorded {
    fn new() -> Self {
        let recorded = Self::default();
        recorded
            .events_before
            .store(usize::MAX, std::sync::atomic::Ordering::SeqCst);
        recorded
    }

    fn calls(&self) -> usize {
        self.calls.load(std::sync::atomic::Ordering::SeqCst)
    }

    fn items(&self) -> usize {
        self.items.load(std::sync::atomic::Ordering::SeqCst)
    }

    fn events_before(&self) -> usize {
        self.events_before.load(std::sync::atomic::Ordering::SeqCst)
    }

    /// The recording provider, advertising `value-validity` `unbounded`
    /// over integers and answering every item `verdict`.
    fn provider(&self, verdict: FixtureVerdict) -> fsl_analyze::analyze::Engine {
        self.slow_provider(verdict, std::time::Duration::ZERO)
    }

    /// [`Self::provider`] taking `delay` to answer each request.
    fn slow_provider(
        &self,
        verdict: FixtureVerdict,
        delay: std::time::Duration,
    ) -> fsl_analyze::analyze::Engine {
        let descriptor = fsl_route::descriptor_from_manifest(
            fsl_route::Candidate::new(fsl_foundation::BackendId::new(RECORDING)),
            fsl_route::ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            vec![(
                Some(capability_wire(
                    filament_checked::model::capability::Capability::ValueValidity,
                )),
                Some(fsl_route::Mode::Unbounded.to_wire()),
            )],
            fsl_route::ManifestMembers {
                domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
                fairness_kinds: None,
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("the descriptor advertises the external value arm");
        fsl_analyze::analyze::Engine::external(
            descriptor,
            fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
            Box::new(CountingProvider {
                verdict,
                delay,
                calls: std::sync::Arc::clone(&self.calls),
                items: std::sync::Arc::clone(&self.items),
                events_before: std::sync::Arc::clone(&self.events_before),
                events: std::sync::Arc::clone(&self.events),
            }),
        )
        .expect("the descriptor is unbounded")
    }

    /// The recording provider blocks after publishing its in-flight cancel
    /// handle, so a test can expire the item's deadline without elapsed time.
    fn blocking_provider(
        &self,
        verdict: FixtureVerdict,
        entered: std::sync::mpsc::SyncSender<filament_exact::Cancel>,
        released: std::sync::Arc<(std::sync::Mutex<bool>, std::sync::Condvar)>,
    ) -> fsl_analyze::analyze::Engine {
        let descriptor = fsl_route::descriptor_from_manifest(
            fsl_route::Candidate::new(fsl_foundation::BackendId::new(RECORDING)),
            fsl_route::ProviderOrigin::Process,
            fsl_route::ProviderParty::ThirdParty,
            vec![(
                Some(capability_wire(
                    filament_checked::model::capability::Capability::ValueValidity,
                )),
                Some(fsl_route::Mode::Unbounded.to_wire()),
            )],
            fsl_route::ManifestMembers {
                domains: Some(&[fsl_foundation::bound::DomainKind::Integer.to_wire()]),
                fairness_kinds: None,
                evidence_kinds: None,
                memory_models: None,
                reductions: None,
            },
        )
        .expect("the descriptor advertises the external value arm");
        fsl_analyze::analyze::Engine::external(
            descriptor,
            fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
            Box::new(BlockingProvider {
                verdict,
                entered,
                released,
                calls: std::sync::Arc::clone(&self.calls),
                items: std::sync::Arc::clone(&self.items),
                events_before: std::sync::Arc::clone(&self.events_before),
                events: std::sync::Arc::clone(&self.events),
            }),
        )
        .expect("the descriptor is unbounded")
    }
}

#[derive(Debug)]
struct BlockingProvider {
    verdict: FixtureVerdict,
    entered: std::sync::mpsc::SyncSender<filament_exact::Cancel>,
    released: std::sync::Arc<(std::sync::Mutex<bool>, std::sync::Condvar)>,
    calls: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    items: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events_before: std::sync::Arc<std::sync::atomic::AtomicUsize>,
    events: std::sync::Arc<std::sync::atomic::AtomicUsize>,
}

impl fsl_analyze::provider::ExternalProvider for BlockingProvider {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &filament_exact::Cancel,
        output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        use std::sync::atomic::Ordering;
        if self.calls.fetch_add(1, Ordering::SeqCst) == 0 {
            self.events_before
                .store(self.events.load(Ordering::SeqCst), Ordering::SeqCst);
        }
        self.items
            .fetch_add(request.items().len(), Ordering::SeqCst);
        self.entered
            .send(cancel.clone())
            .expect("the test observes the in-flight request");
        let (released, changed) = &*self.released;
        let mut released = released.lock().expect("the provider release lock");
        while !*released {
            released = changed
                .wait(released)
                .expect("the provider release lock is not poisoned");
        }
        provider_answers(request, &self.verdict)
    }
}

/// The unit of FR-644-AC-8: the trace unit with `Even`. AC-8 states `n` as
/// `Int[0, 9]`, which the checker refuses (`n * 2 - n` is proved only
/// within [-9, 18]); `Integer` is the type the driver's analyze tests give it.
fn even_unit() -> String {
    trace_unit() + "function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n"
}

/// FR-644-AC-1's stream: levels 0, 1, 2, 1, 0 then `{"end": true}`.
fn ac1_lines() -> Vec<String> {
    let mut lines: Vec<String> = observations(&[0, 1, 2, 1, 0])
        .iter()
        .map(Value::to_string)
        .collect();
    lines.push(json!({"end": true}).to_string());
    lines
}

/// One `command::monitor` run of `clauses` over AC-1's stream with `items`
/// (none when `None`), the unit [`even_unit`], `providers` and `cancel`:
/// the summary or refusal, and every event handed to the sink.
fn monitor_with_items(
    clauses: Value,
    items: Option<Value>,
    providers: Vec<fsl_analyze::analyze::Engine>,
    recorded: &Recorded,
    cancel: &filament_exact::Cancel,
) -> (
    Result<fsl_command::command::MonitorSummary, Box<fsl_command::command::RunError>>,
    Vec<Value>,
) {
    let members = items.map_or_else(|| json!({}), |items| json!({"items": items}));
    monitor_with_members(clauses, members, providers, recorded, cancel)
}

/// [`monitor_with_items`] with the request members `members` (`items` and
/// what is read beside it) added to the request.
fn monitor_with_members(
    clauses: Value,
    members: Value,
    providers: Vec<fsl_analyze::analyze::Engine>,
    recorded: &Recorded,
    cancel: &filament_exact::Cancel,
) -> (
    Result<fsl_command::command::MonitorSummary, Box<fsl_command::command::RunError>>,
    Vec<Value>,
) {
    use fsl_command::command::{monitor, MonitorEvent, MonitorProviders, RunLimits};

    let directory = tempfile::tempdir().unwrap();
    let mut request = monitor_request(clauses, json!({"kind": "finite"}));
    for (name, value) in members.as_object().into_iter().flatten() {
        request["request"][name] = value.clone();
    }
    let path = write_trace(directory.path(), "items.json", &request);
    std::fs::write(directory.path().join("unit.native"), even_unit()).unwrap();
    let lines = ac1_lines();
    let mut seen: Vec<Value> = Vec::new();
    let summary = monitor(
        &path,
        lines.iter().map(|line| Ok(line.clone().into_bytes())),
        &mut |event: &MonitorEvent| {
            recorded
                .events
                .fetch_add(1, std::sync::atomic::Ordering::SeqCst);
            seen.push(event.as_value().clone());
        },
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers,
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &fsl_command::command::CommandLimits::monitor(
            fsl_command::command::MonitorPreparationLimits {
                work: 16_777_216,
                storage: 268_435_456,
            },
        ),
        cancel,
    );
    (summary, seen)
}

/// `analyze_with_providers` over the `package` request equivalent to
/// FR-644-AC-8's clocked monitor request (FR-644 "Provider-routed items"):
/// the handoff directory of the `native-compile/1` request with the monitor
/// request's `models`, `program` and `clocks`, selected as `package`.
fn equivalent_package_analyze(items: Value, providers: Vec<fsl_analyze::analyze::Engine>) -> Value {
    let directory = tempfile::tempdir().unwrap();
    std::fs::write(directory.path().join("unit.native"), even_unit()).unwrap();
    let compile = json!({"format": "native-compile/1", "request": {
        "models": [], "program": program(), "clocks": trace_clocks(),
        "handoff": {"directory": "handoff", "package_name": "test:run-wire",
            "native_join": {"storage": 1_u64 << 24}}}});
    let compile_path = directory.path().join("compile.json");
    std::fs::write(&compile_path, serde_json::to_vec(&compile).unwrap()).unwrap();
    fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the monitor program compiles");
    let path = directory.path().join("analyze.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-analyze/1", "request": {
            "models": [], "package": {"directory": "handoff"}, "items": items}}))
        .unwrap(),
    )
    .unwrap();
    let result = fsl_command::command::analyze_with_providers(
        &path,
        &mut crate::negotiation::Fr290,
        providers,
        &fsl_analyze::provider::ProviderOptions::default(),
        &filament_exact::Cancel::new(),
    )
    .expect("the equivalent package request runs");
    result.value.as_value().clone()
}

/// FR-644-AC-8 (TC-2984): a monitor request carrying `clocks` settles its
/// `items` as the equivalent `package` analyze request over the handoff of
/// the same clocked compile settles them, the item `Even` well typed over
/// `Integer` and of kind `value-validity`.
#[test]
#[trace("TC-2984", "FR-644-AC-8")]
fn command_monitor_items_equal_the_package_route_of_its_clocked_compile() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let items = json!([{"claim": "Even", "kind": "value-validity", "backend": RECORDING}]);
    let recorded = Recorded::new();
    let (summary, _) = monitor_with_items(
        clauses,
        Some(items.clone()),
        vec![recorded.provider(FixtureVerdict::Proved)],
        &recorded,
        &filament_exact::Cancel::new(),
    );
    let summary = summary.expect("the stream runs");
    let value = summary.as_value();
    let analyzed = Recorded::new();
    let document =
        equivalent_package_analyze(items, vec![analyzed.provider(FixtureVerdict::Proved)]);
    assert_eq!(
        analyzed.calls(),
        1,
        "the package route sends Even's items once"
    );
    assert_eq!(value["items"], document["items"], "{document}");
    assert_eq!(value["registry"], document["registry"], "{document}");
    assert_eq!(summary.exit_code, 10);
}

/// A routed provider-item request under one emitter ceiling.
fn routed_monitor_item_limit(
    setting: fsl_foundation::Setting,
    bound: u64,
) -> (fsl_command::command::MonitorSummary, Recorded) {
    use fsl_command::command::{monitor, CommandLimits, MonitorEvent, MonitorProviders, RunLimits};

    let directory = tempfile::tempdir().unwrap();
    let mut request = monitor_request(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        json!({"kind": "finite"}),
    );
    request["request"]["items"] =
        json!([{"claim": "Even", "kind": "value-validity", "backend": RECORDING}]);
    let path = write_trace(directory.path(), "limited-items.json", &request);
    std::fs::write(directory.path().join("unit.native"), even_unit()).unwrap();
    let mut caller = CommandLimits::monitor(fsl_command::command::MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    caller.set(setting, bound).unwrap();
    let recorded = Recorded::new();
    let summary = monitor(
        &path,
        ac1_lines().iter().map(|line| Ok(line.clone().into_bytes())),
        &mut |_: &MonitorEvent| {},
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: vec![recorded.provider(FixtureVerdict::Proved)],
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        &filament_exact::Cancel::new(),
    )
    .expect("item emission limit is recorded in the monitor summary");
    (summary, recorded)
}

/// FR-283-AC-20, FR-644-AC-8, FR-286-AC-20: item limits retain their details,
/// and whole-request projection preserves its emission locus and S4 stage.
#[test]
#[trace("FR-283-AC-20", "FR-644-AC-8", "FR-286-AC-20")]
fn command_monitor_provider_item_emission_limit_is_preserved() {
    use fsl_foundation::Setting;

    let (summary, recorded) = routed_monitor_item_limit(Setting::EmitOutputBytes, 1);
    assert_eq!(
        recorded.calls(),
        0,
        "the incomplete item never reaches its provider"
    );
    let diagnostic = &summary.as_value()["items"][0]["record"]["diagnostic"];
    assert_eq!(diagnostic["code"], "stage_limit_exceeded", "{diagnostic}");
    assert_eq!(diagnostic["cause"], "input-bytes-exceeded", "{diagnostic}");
    assert_eq!(
        diagnostic["detail"]["setting"],
        "emit.output_bytes",
        "{diagnostic}"
    );
    assert_eq!(diagnostic["detail"]["bound"], "1", "{diagnostic}");
    assert_eq!(diagnostic["detail"]["actual"], "2", "{diagnostic}");
    assert_eq!(summary.outcome().operation(), fsl_replay::Operation::Monitor);
    assert_eq!(
        summary.outcome().last_stage(),
        Some(fsl_replay::OutcomeStage::S6a)
    );

    let projected = fsl_command::command::RunError::new(
        fsl_replay::Operation::Monitor,
        fsl_command::command::RunCause::MonitorEmissionLimit {
            limit: Box::new(fsl_foundation::diagnostic::LimitExceeded::new(
                Setting::EmitUseLocationStorage,
                0,
                64,
            )),
            locus: Some(fsl_semantics::check::SourceUseLocus::Root(0)),
        },
        fsl_command::Sources::default(),
    );
    let envelope = projected.value().expect("emission limit envelope");
    assert_eq!(envelope["stage"], "emit");
    assert_eq!(envelope["cause"], "logical-storage-exceeded");
    assert_eq!(envelope["details"]["setting"], "emit.use_location_storage");
    assert_eq!(envelope["details"]["bound"], "0");
    assert_eq!(envelope["details"]["actual"], "64");
    let expected_locus = json!({"kind": "root", "index": 0});
    assert_eq!(envelope["details"]["locus"], expected_locus);
    let projected_outcome = projected.outcome_document();
    assert_eq!(
        projected_outcome.last_stage(),
        Some(fsl_replay::OutcomeStage::S4)
    );
    let projected_details: Value = serde_json::to_value(
        projected_outcome.diagnostics()[0]
            .details()
            .expect("projected use-location details"),
    )
    .expect("details serialize");
    assert_eq!(projected_details["locus"], envelope["details"]["locus"]);

    let (summary, recorded) = routed_monitor_item_limit(Setting::EmitUseLocationStorage, 0);
    assert_eq!(
        recorded.calls(),
        0,
        "the incomplete item never reaches its provider"
    );
    let item = &summary.as_value()["items"][0];
    let cause = &item["record"]["cause"];
    assert_eq!(cause["kind"], "limit-reached", "{item}");
    assert_eq!(cause["field"], "use_location_storage", "{item}");
    assert_eq!(
        cause["setting"], "emit.use_location_storage",
        "{item}"
    );
    assert_eq!(cause["bound"], "0", "{item}");
    assert_eq!(cause["counter"], "64", "{item}");
    assert_eq!(
        summary.outcome().last_stage(),
        Some(fsl_replay::OutcomeStage::S6a)
    );
}

/// Emitter stops use the emit stage; cancellation leaves the outcome stage
/// unset while preserving the native emission stage.
#[test]
#[trace("FR-286-AC-20")]
fn command_monitor_provider_item_emission_stop_stages() {
    use filament_exact::{CancelCause, LimitKind, Needed, Stop};
    use fsl_command::command::{RunCause, RunError};

    let stop = RunError::new(
        fsl_replay::Operation::Monitor,
        RunCause::MonitorEmissionStop {
            stop: Stop::ValueLimit {
                limit: LimitKind::LiveOccurrences,
                bound: 0,
                needed: Needed::Exact(1),
            },
        },
        fsl_command::Sources::default(),
    );
    let envelope = stop.value().unwrap();
    assert_eq!(envelope["stage"], "emit");
    assert_eq!(envelope["message"], "monitor package emission stopped");
    assert_eq!(envelope["details"]["setting"], "evaluation.live_occurrences");
    assert_eq!(envelope["details"]["bound"], "0");
    assert_eq!(envelope["details"]["needed"], json!({"kind": "exact", "amount": "1"}));
    assert_eq!(
        stop.outcome_document().last_stage(),
        Some(fsl_replay::OutcomeStage::S4)
    );
    let stop_details: Value = serde_json::to_value(
        stop.outcome_document().diagnostics()[0]
            .details()
            .expect("kernel-stop outcome details"),
    )
    .expect("details serialize");
    assert_eq!(stop_details["setting"], envelope["details"]["setting"]);
    assert_eq!(stop_details["bound"], envelope["details"]["bound"]);
    assert_eq!(stop_details["needed"], envelope["details"]["needed"]);

    let cancelled = RunError::new(
        fsl_replay::Operation::Monitor,
        RunCause::MonitorEmissionStop {
            stop: Stop::Cancelled {
                cause: CancelCause::Requested,
            },
        },
        fsl_command::Sources::default(),
    );
    let cancelled_envelope = cancelled.value().unwrap();
    assert_eq!(cancelled_envelope["stage"], "emit");
    assert_eq!(cancelled_envelope["message"], "monitor package emission cancelled");
    assert_eq!(cancelled.outcome_document().last_stage(), None);
}

/// FR-1052 (TC-3240): under `require_certified` a monitor request's routed
/// provider items, trusted by default, settle `inconclusive`; without
/// `items` the member is refused.
#[test]
#[trace("TC-3240", "FR-1052-AC-14")]
fn require_certified_withholds_a_monitor_s_trusted_items() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let recorded = Recorded::new();
    let (summary, _) = monitor_with_members(
        clauses.clone(),
        json!({"items": [{"claim": "Even", "kind": "value-validity", "backend": RECORDING}],
            "require_certified": true}),
        vec![recorded.provider(FixtureVerdict::Proved)],
        &recorded,
        &filament_exact::Cancel::new(),
    );
    let value = summary.expect("the stream runs");
    let items = value.as_value()["items"].as_array().expect("items");
    assert!(!items.is_empty(), "{}", value.as_value());
    for item in items {
        assert_eq!(item["record"]["result"], "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "proof-not-certified",
            "{item}"
        );
        assert_eq!(
            item["record"]["cause"]["certification"], "trusted",
            "{item}"
        );
        assert!(item["record"].get("certification").is_none(), "{item}");
    }

    let alone = Recorded::new();
    let (refused, _) = monitor_with_members(
        clauses,
        json!({"require_certified": true}),
        Vec::new(),
        &alone,
        &filament_exact::Cancel::new(),
    );
    let refusal = match refused {
        Ok(summary) => panic!("the member alone is refused: {}", summary.as_value()),
        Err(refusal) => format!("{refusal:?}"),
    };
    assert!(refusal.contains("require_certified"), "{refusal}");
}

/// The summary with the members `items` adds removed.
fn clause_summary(summary: &Value) -> Value {
    let mut summary = summary.clone();
    if let Some(members) = summary.as_object_mut() {
        members.remove("items");
        members.remove("registry");
    }
    summary
}

/// FR-644-AC-8, FR-635-AC-5 (TC-2984): a monitor request's `items` settle
/// through the started providers before the first record, the summary
/// reports them and the registry as the equivalent analyze request does,
/// and the monitored clauses stay with the session.
#[test]
#[trace("TC-2984", "FR-644-AC-8")]
#[trace("TC-2984", "FR-635-AC-5")]
fn command_monitor_settles_its_items_through_the_started_providers() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let items = json!([{"claim": "Even", "kind": "value-validity", "backend": RECORDING}]);
    let recorded = Recorded::new();
    let (summary, seen) = monitor_with_items(
        clauses.clone(),
        Some(items.clone()),
        vec![recorded.provider(FixtureVerdict::Proved)],
        &recorded,
        &filament_exact::Cancel::new(),
    );
    let summary = summary.expect("the stream runs");
    assert_eq!(recorded.calls(), 1, "one settle call");
    assert!(recorded.items() > 0, "the items of Even are sent");
    assert_eq!(
        recorded.events_before(),
        0,
        "the items settle before the first event"
    );
    let value = summary.as_value();
    let settled = value["items"]
        .as_array()
        .unwrap_or_else(|| panic!("a summary `items` member: {value}"));
    assert!(!settled.is_empty(), "{value}");
    for item in settled {
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["backend"], RECORDING, "{item}");
        assert_eq!(item["record"]["certification"], "trusted", "{item}");
    }
    // FR-635-AC-5: only `Even`'s items reach the provider, never a clause.
    assert_eq!(recorded.items(), settled.len(), "{value}");
    let registry = value["registry"].as_array().expect("a summary registry");
    for backend in ["en-1", "en-7", RECORDING] {
        assert!(
            registry.iter().any(|row| row["backend"] == backend),
            "{backend}: {value}"
        );
    }
    assert!(
        seen.iter()
            .any(|event| event["clause"] == "Never" && event["category"] == "violation"),
        "{seen:?}"
    );
    let plain = Recorded::new();
    let (without, events_without) = monitor_with_items(
        clauses,
        None,
        Vec::new(),
        &plain,
        &filament_exact::Cancel::new(),
    );
    let without = without.expect("the stream runs without items");
    assert_eq!(seen, events_without);
    assert_eq!(clause_summary(value), *without.as_value());
    assert_eq!(summary.exit_code, 10);
}

/// FR-644-AC-9 (TC-2984): a provider registered and no `items` calls no
/// provider, and the events and summary are byte-equal to the run with no
/// provider.
#[test]
#[trace("TC-2984", "FR-644-AC-9")]
fn command_monitor_without_items_calls_no_provider() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let recorded = Recorded::new();
    let (with, events_with) = monitor_with_items(
        clauses.clone(),
        None,
        vec![recorded.provider(FixtureVerdict::Proved)],
        &recorded,
        &filament_exact::Cancel::new(),
    );
    let plain = Recorded::new();
    let (without, events_without) = monitor_with_items(
        clauses,
        None,
        Vec::new(),
        &plain,
        &filament_exact::Cancel::new(),
    );
    let (with, without) = (with.expect("runs"), without.expect("runs"));
    assert_eq!(recorded.calls(), 0);
    assert!(
        with.as_value().get("items").is_none(),
        "{}",
        with.as_value()
    );
    assert!(with.as_value().get("registry").is_none());
    assert_eq!(
        serde_json::to_vec(&events_with).unwrap(),
        serde_json::to_vec(&events_without).unwrap()
    );
    assert_eq!(
        serde_json::to_vec(with.as_value()).unwrap(),
        serde_json::to_vec(without.as_value()).unwrap()
    );
}

/// FR-644-AC-10 (TC-2984): an unregistered backend settles its item
/// `invalid-request` `unknown-backend` with no provider call and exit 20,
/// while every record still streams; an `unknown` answer settles
/// `inconclusive` `solver-inconclusive`, which outranks the violation (FR-285
/// order: exit 22) and exits 22 when every clause succeeds; two providers of one
/// `BackendId` refuse before any record.
#[test]
#[trace("TC-2984", "FR-644-AC-10")]
fn command_monitor_settles_unknown_backends_and_unknown_answers() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let plain = Recorded::new();
    let (_, ac1_events) = monitor_with_items(
        clauses.clone(),
        None,
        Vec::new(),
        &plain,
        &filament_exact::Cancel::new(),
    );

    let absent = Recorded::new();
    let (summary, seen) = monitor_with_items(
        clauses.clone(),
        Some(json!([{"claim": "Even", "kind": "value-validity", "backend": "fsl.absent"}])),
        vec![absent.provider(FixtureVerdict::Proved)],
        &absent,
        &filament_exact::Cancel::new(),
    );
    let summary = summary.expect("the stream runs");
    let value = summary.as_value();
    assert_eq!(absent.calls(), 0, "{value}");
    assert_eq!(seen, ac1_events);
    let item = &value["items"][0];
    assert_eq!(item["category"], "refusal", "{value}");
    assert!(item.to_string().contains("unknown-backend"), "{item}");
    assert_eq!(summary.exit_code, 20);

    let items = json!([{"claim": "Even", "kind": "value-validity", "backend": RECORDING}]);
    let unknown = Recorded::new();
    let (summary, _) = monitor_with_items(
        clauses,
        Some(items.clone()),
        vec![unknown.provider(FixtureVerdict::Unknown)],
        &unknown,
        &filament_exact::Cancel::new(),
    );
    let summary = summary.expect("the stream runs");
    let value = summary.as_value();
    for item in value["items"].as_array().expect("items") {
        assert_eq!(item["record"]["result"], "inconclusive", "{item}");
        assert!(item.to_string().contains("solver-inconclusive"), "{item}");
    }
    // FR-285-AC-2: an inconclusive item (22) outranks the violation (10).
    assert_eq!(summary.exit_code, 22);

    let successful = Recorded::new();
    let (summary, _) = monitor_with_items(
        json!([{"name": "Reaches"}]),
        Some(items.clone()),
        vec![successful.provider(FixtureVerdict::Unknown)],
        &successful,
        &filament_exact::Cancel::new(),
    );
    let summary = summary.expect("the stream runs");
    assert_eq!(
        summary.as_value()["clauses"][0]["category"],
        "success",
        "{}",
        summary.as_value()
    );
    assert_eq!(summary.exit_code, 22, "{}", summary.as_value());

    let repeated = Recorded::new();
    let (refused, seen) = monitor_with_items(
        json!([{"name": "Never"}]),
        Some(items),
        vec![
            repeated.provider(FixtureVerdict::Proved),
            repeated.provider(FixtureVerdict::Proved),
        ],
        &repeated,
        &filament_exact::Cancel::new(),
    );
    let error = refused.expect_err("a repeated BackendId refuses");
    assert_eq!(error.category().exit_code(), 20);
    let envelope = error.value().expect("a refusal envelope");
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(envelope.to_string().contains("providers"), "{envelope}");
    assert!(seen.is_empty());
    assert_eq!(repeated.calls(), 0);
}

/// FR-644-AC-11 (TC-2984), library half: `cancel` fired before `monitor` is
/// called stops opening with the direct cause and sends no provider request.
#[test]
#[trace("TC-2984", "FR-644-AC-11")]
fn a_cancelled_monitor_stops_before_provider_items() {
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let recorded = Recorded::new();
    let (summary, events) = monitor_with_items(
        json!([{"name": "Reaches"}, {"name": "Never"}]),
        Some(json!([{"claim": "Even", "kind": "value-validity", "backend": RECORDING}])),
        vec![
            recorded.provider(FixtureVerdict::Proved),
            recorded.provider(FixtureVerdict::Proved),
        ],
        &recorded,
        &cancel,
    );
    assert_eq!(recorded.calls(), 0);
    assert_eq!(recorded.items(), 0, "no item reaches a provider");
    let error = summary.expect_err("cancellation precedes even a repeated provider registration");
    assert_eq!(error.category().exit_code(), 22);
    let value = error.value().unwrap();
    assert_eq!(value["code"], "cancelled", "{value}");
    assert!(value.to_string().contains("requested"));
    assert!(events.is_empty());
}

/// FR-644-AC-37: deadline zero stops the open window even with routed items.
#[test]
#[trace("FR-644-AC-37")]
fn an_expired_open_deadline_sends_no_provider_request_or_event() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);
    let recorded = Recorded::new();
    let (summary, seen) = monitor_with_members(
        clauses,
        json!({"items": [{"claim": "Even", "kind": "value-validity", "backend": RECORDING}],
            "deadline_ms": 0}),
        vec![recorded.provider(FixtureVerdict::Proved)],
        &recorded,
        &filament_exact::Cancel::new(),
    );
    let error = summary.expect_err("deadline expiry stops the whole open window");
    let value = error.value().unwrap();
    assert_eq!(recorded.calls(), 0, "{value}");
    assert!(seen.is_empty());
    assert_eq!(value["code"], "cancelled", "{value}");
    assert!(value.to_string().contains("deadline"), "{value}");
    assert_eq!(error.category().exit_code(), 22);
}

/// FR-644-AC-37: a deadline while a provider is answering stops opening.
#[test]
#[trace("FR-644-AC-37")]
fn a_deadline_expiring_mid_settlement_stops_opening() {
    let clauses = json!([{"name": "Reaches"}, {"name": "Never"}]);

    let recorded = Recorded::new();
    let (entered, in_flight) = std::sync::mpsc::sync_channel(1);
    let released = std::sync::Arc::new((std::sync::Mutex::new(false), std::sync::Condvar::new()));
    let provider = recorded.blocking_provider(
        FixtureVerdict::Proved,
        entered,
        std::sync::Arc::clone(&released),
    );
    let cancel = filament_exact::Cancel::new();
    let run_recorded = recorded.clone();
    let run_cancel = cancel.clone();
    let (finished, completed) = std::sync::mpsc::sync_channel(1);
    let run = std::thread::spawn(move || {
        let (result, seen) = monitor_with_members(
            clauses,
            json!({"items": [{"claim": "Even", "kind": "value-validity", "backend": RECORDING}],
                "deadline_ms": 600_000}),
            vec![provider],
            &run_recorded,
            &run_cancel,
        );
        let result = result.map_err(|error| (error.category().exit_code(), error.value().unwrap()));
        let _ = finished.send(());
        (result, seen)
    });
    let items_cancel = match in_flight.recv_timeout(std::time::Duration::from_secs(10)) {
        Ok(cancel) => cancel,
        Err(error) => {
            cancel.cancel(filament_exact::CancelCause::Deadline);
            release_blocked_provider(&released);
            match completed.recv_timeout(std::time::Duration::from_secs(10)) {
                Ok(()) | Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    let _ = run.join();
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {}
            }
            panic!(
                "provider request did not enter settlement before the watchdog elapsed: {error}"
            );
        }
    };
    items_cancel.cancel(filament_exact::CancelCause::Deadline);
    release_blocked_provider(&released);
    match completed.recv_timeout(std::time::Duration::from_secs(10)) {
        Ok(()) | Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {}
        Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
            cancel.cancel(filament_exact::CancelCause::Deadline);
            match completed.recv_timeout(std::time::Duration::from_secs(10)) {
                Ok(()) | Err(std::sync::mpsc::RecvTimeoutError::Disconnected) => {
                    let _ = run.join();
                    panic!(
                        "monitor worker finished only after the completion watchdog cancelled it"
                    );
                }
                Err(std::sync::mpsc::RecvTimeoutError::Timeout) => {
                    panic!("monitor worker remains stuck after cancellation and the completion watchdog");
                }
            }
        }
    }
    let (summary, seen) = run.join().expect("the monitor thread completes");
    let (exit, value) = summary.expect_err("deadline expiry during settlement stops opening");
    assert_eq!(recorded.calls(), 1, "the provider request was in flight");
    assert!(seen.is_empty());
    assert_eq!(value["code"], "cancelled", "{value}");
    assert!(value.to_string().contains("deadline"), "{value}");
    assert_eq!(exit, 22);
}

fn release_blocked_provider(
    released: &std::sync::Arc<(std::sync::Mutex<bool>, std::sync::Condvar)>,
) {
    let (ready, changed) = &**released;
    *ready.lock().expect("the provider release lock") = true;
    changed.notify_one();
}

/// FR-255-AC-25: a monitor request whose routed item states `limits.max_states`
/// while the caller also passes `exact_prob.max_states` is refused
/// `invalid-request` before any record is read.
#[test]
#[trace("FR-255-AC-25")]
fn a_monitor_routed_item_and_the_caller_may_not_both_state_a_limit() {
    use fsl_command::command::{
        monitor, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
    };
    use fsl_foundation::Setting;

    let directory = tempfile::tempdir().unwrap();
    let mut request = monitor_request(json!([{"name": "Reaches"}]), json!({"kind": "finite"}));
    request["request"]["items"] = json!([{"claim": "Even", "kind": "probabilistic-satisfaction",
        "probabilistic": {"evidence": "exact", "limits": {"max_states": 5}}}]);
    let path = write_trace(directory.path(), "items.json", &request);
    std::fs::write(directory.path().join("unit.native"), even_unit()).unwrap();
    let mut caller = CommandLimits::monitor(MonitorPreparationLimits {
        work: 16_777_216,
        storage: 268_435_456,
    });
    caller
        .set(Setting::ExactProbMaxStates, 2)
        .expect("monitor accepts it beside routed items");
    let mut events = 0;
    let refused = monitor(
        &path,
        ac1_lines().iter().map(|line| Ok(line.clone().into_bytes())),
        &mut |_| events += 1,
        MonitorProviders {
            negotiate: &mut crate::negotiation::Fr290,
            providers: Vec::new(),
            options: &fsl_analyze::provider::ProviderOptions::default(),
        },
        RunLimits::default(),
        &caller,
        &filament_exact::Cancel::new(),
    );
    let error = refused.expect_err("the duplicate bound is refused");
    assert_eq!(error.category().exit_code(), 20);
    assert!(
        error.to_string().contains("exact_prob.max_states"),
        "{error}"
    );
    assert_eq!(events, 0);
}
