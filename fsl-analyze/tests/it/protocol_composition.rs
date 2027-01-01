// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-636 (TC-1596): a supplied finite protocol trace replays through
//! `fsl analyze`, and channel capacity under a parallel join is analyzed.

mod shape;
mod strict;

use base64::Engine as _;
use fsl_eval::model_subject::RoleBinding;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::protocol::{ProtocolSystem, Sc, StepKind};
use fsl_eval::simulation::{SubjectSystem, TransitionSystem};
use ix_trace_rs::trace;
use serde_json::{json, Value};

use crate::analyze_cli_support::{analyze, label, litmus_request, order_protocol, Workspace};

/// The steps of the order protocol's run that follow `kinds` from the
/// initial state, spelled as FSpec FR-433 spells a counterexample's steps:
/// each step's transition identity, the key of its post-state and, for a
/// `send`, its send record.
pub(crate) fn order_steps(kinds: &[StepKind]) -> Vec<Value> {
    let package = crate::litmus::package_called("analyze-unit", &order_protocol(true));
    order_steps_over(&package, kinds)
}

/// [`order_steps`] over `package`, which declares the protocol `Flow`.
pub(crate) fn order_steps_over(
    package: &fsl_package::CheckedPackage,
    kinds: &[StepKind],
) -> Vec<Value> {
    order_steps_with_roles(package, &["Buyer", "Seller"], kinds)
}

/// [`order_steps_over`] with the static roles `roles` bound.
pub(crate) fn order_steps_with_roles(
    package: &fsl_package::CheckedPackage,
    roles: &[&str],
    kinds: &[StepKind],
) -> Vec<Value> {
    order_steps_for_protocol_with_roles(package, "Flow", roles, kinds)
}

/// [`order_steps_with_roles`] for a selected protocol in an exact checked unit.
pub(crate) fn order_steps_for_protocol_with_roles(
    package: &fsl_package::CheckedPackage,
    protocol: &str,
    roles: &[&str],
    kinds: &[StepKind],
) -> Vec<Value> {
    order_steps_for_protocol_with_roles_selecting(package, protocol, roles, kinds, |_| true)
}

/// [`order_steps_for_protocol_with_roles`] with an additional predicate for
/// selecting a concrete transition of each requested kind.
pub(crate) fn order_steps_for_protocol_with_roles_selecting(
    package: &fsl_package::CheckedPackage,
    protocol: &str,
    roles: &[&str],
    kinds: &[StepKind],
    mut select: impl FnMut(&fsl_eval::simulation::protocol::ProtocolTransition) -> bool,
) -> Vec<Value> {
    let documents = crate::litmus::Documents::new();
    let mut subject = documents.subject(package, protocol, &[]);
    subject.roles = roles
        .iter()
        .map(|role| RoleBinding {
            role: (*role).to_owned(),
            model: crate::litmus::PACKAGE.to_owned(),
        })
        .collect();
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let model =
        ModelSystem::new(subject.model.simulation.clone(), &mut exec).expect("the subject admits");
    let system =
        ProtocolSystem::new(model, &subject, Sc, &mut exec).expect("the protocol system builds");
    let mut state = system
        .try_initial(&mut exec)
        .expect("initial states settle")
        .remove(0);
    let mut steps = Vec::new();
    for kind in kinds {
        let (transition, post) = system
            .successors(&state, &mut exec)
            .expect("the state expands")
            .successors
            .into_iter()
            .find(|(transition, _)| transition.kind() == *kind && select(transition))
            .expect("the step is enabled");
        let key = system
            .canonical_state_key(&post, &exec)
            .expect("the key encodes");
        let mut step = json!({
            "transition": fsl_replay::shared_wire::protocol_transition_wire(&transition)
                .expect("the identity is spelled"),
            "post_state": {"key": base64::engine::general_purpose::URL_SAFE_NO_PAD
                .encode(key.as_bytes())},
        });
        if let Some(record) = transition.send_record() {
            step["send_record"] = fsl_replay::shared_wire::protocol_send_record_wire(record)
                .expect("the record is spelled");
        }
        if let Some(summary) = transition.finished_recovery_summary() {
            step["recovery_summary"] = json!(summary);
        }
        steps.push(step);
        state = post;
    }
    steps
}

pub(crate) fn trace_document(identity: &str, steps: &[Value]) -> Value {
    json!({"format": "filament.protocol-trace/v1",
        "identity": {"authority": "test", "identity": identity},
        "prefix": steps})
}

/// FR-286-AC-41: a supplied step that holds an object reference in the
/// engine's text spelling is not refused at read; it is stale at its position
/// and the item settles `declined` `invalid-input`, `invalid-value` there.
#[trace("TC-2066", "FR-286-AC-41")]
#[test]
fn a_supplied_step_holding_the_engine_text_is_stale_at_its_position() {
    fn engine_text(value: &mut Value) -> bool {
        match value {
            Value::Object(members) => {
                if members.get("type") == Some(&json!("reference")) {
                    let hex = members["identity"].as_str().expect("identity").to_owned();
                    let bytes: Vec<u8> = (0..hex.len())
                        .step_by(2)
                        .map(|at| u8::from_str_radix(&hex[at..at + 2], 16).expect("hex"))
                        .collect();
                    members["identity"] = json!(String::from_utf8(bytes).expect("utf-8 key"));
                    return true;
                }
                members.values_mut().any(engine_text)
            }
            Value::Array(elements) => elements.iter_mut().any(engine_text),
            _ => false,
        }
    }
    let body = order_protocol(true).replace(
        "role Buyer on M::Cell;",
        "role Buyer each M::Cell from cells max 2 lifetime workflow;",
    );
    let package = crate::litmus::package_called("analyze-unit", &body);
    let steps = order_steps_with_roles(
        &package,
        &["Seller"],
        &[
            StepKind::Spawn,
            StepKind::Send,
            StepKind::Receive,
            StepKind::Finish,
        ],
    );
    let mut changed = steps.clone();
    let position = changed
        .iter_mut()
        .position(engine_text)
        .expect("a step of the replicated order protocol holds an object reference");
    let item = replay_item_over(
        "engine-text",
        &body,
        &trace_document("engine-text", &changed),
    )
    .item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], position,
        "{item}"
    );
    let good = replay_item_over("hex-text", &body, &trace_document("hex-text", &steps)).item(0);
    assert_eq!(label(&good), "proved", "{good}");
}

/// The analyze outcome of one `finite-replay` item over the order protocol
/// and the trace document `trace`.
fn replay_item(identity: &str, trace: &Value) -> crate::analyze_cli_support::Run {
    let (ws, path) = prepare_replay_item(identity, trace);
    let run = analyze(&path);
    drop(ws);
    run
}

/// Write [`replay_item`]'s request and trace; returns the workspace and the
/// request path so a test can prepare multiple requests before analyzing them.
fn prepare_replay_item(identity: &str, trace: &Value) -> (Workspace, std::path::PathBuf) {
    let ws = Workspace::new(&format!("protocol-trace-{identity}"));
    let path = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": identity}}]}),
    );
    ws.write("trace.json", trace.to_string().as_bytes());
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    document["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "trace.json"}));
    ws.write("analyze.json", document.to_string().as_bytes());
    (ws, path)
}

fn prepared_protocol_replay_cases() -> [(&'static str, Vec<Value>, &'static str, Option<usize>); 3]
{
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let mut malformed = vec![steps[1].clone(), steps[0].clone(), steps[2].clone()];
    malformed[2].as_object_mut().unwrap().remove("post_state");
    [
        ("malformed-later", malformed, "declined", Some(2)),
        ("stale-first", steps[1..2].to_vec(), "declined", Some(0)),
        ("bare-prefix", steps[..2].to_vec(), "proved", None),
    ]
}

#[trace("FR-1076-AC-3", "FR-941-AC-1", "FR-941-AC-2", "FR-941-AC-3")]
#[test]
fn prepared_protocol_replay_keeps_native_bytes_after_all_files_are_removed() {
    use crate::analyze_cli_support::Fr290;
    use filament_exact::Cancel;
    use fsl_command::command::{analyze, prepare_protocol_replay, RunLimits};

    for (name, prefix, expected, position) in prepared_protocol_replay_cases() {
        let trace = trace_document(name, &prefix);
        let (workspace, path) = prepare_replay_item(name, &trace);
        let serial = analyze(&path, &mut Fr290, &Cancel::new()).expect("native analyze record");
        let item = &serial.value.as_value()["items"][0];
        assert_eq!(label(item), expected);
        if let Some(position) = position {
            assert_eq!(item["record"]["diagnostic"]["detail"]["position"], position);
        } else {
            assert_eq!(item["record"]["steps"], 2);
        }
        let parent = Cancel::new();
        let frozen = prepare_protocol_replay(&path, RunLimits::default(), 4 << 20, &parent)
            .expect("owned source and trace");
        workspace.write("trace.json", b"changed after admission");
        drop(workspace);
        let result = std::thread::spawn(move || {
            let run = frozen
                .execute(&mut Fr290, &parent)
                .expect("native fileless replay");
            (run.exit_code, run.value.to_bytes().unwrap())
        })
        .join()
        .expect("the worker keeps its Analyze result owner");
        assert_eq!(
            result,
            (serial.exit_code, serial.value.to_bytes().unwrap()),
            "{name}"
        );
    }
}

#[trace("FR-1076-AC-3", "FR-941-AC-1", "FR-941-AC-2", "FR-941-AC-3")]
#[test]
fn replay_corpus_protocol_keeps_native_bytes_and_fixed_ordinals() {
    use std::num::NonZeroUsize;

    use crate::analyze_cli_support::Fr290;
    use filament_exact::Cancel;
    use fsl_command::command::corpus_replay::{
        replay_corpus, CorpusLimits, CorpusOutcome, CorpusRefusal, ProtocolCorpusRevision,
        ReplayCorpusRevision,
    };
    use fsl_command::command::{analyze, prepare_protocol_replay, RunLimits};

    let parent = Cancel::new();
    let cases = prepared_protocol_replay_cases();
    let mut serial = Vec::new();
    for (name, steps, _, _) in &cases {
        let (_workspace, path) = prepare_replay_item(name, &trace_document(name, steps));
        let run = analyze(&path, &mut Fr290, &parent).expect("ordinary Analyze settles");
        serial.push((run.exit_code, run.value.to_bytes().unwrap()));
    }
    let prepare = || {
        cases
            .iter()
            .enumerate()
            .rev()
            .map(|(index, (name, steps, _, _))| {
                let (workspace, path) = prepare_replay_item(name, &trace_document(name, steps));
                let request =
                    prepare_protocol_replay(&path, RunLimits::default(), 4 << 20, &parent)
                        .expect("frozen replay source");
                drop(workspace);
                ReplayCorpusRevision::Protocol(ProtocolCorpusRevision {
                    ordinal: index as u64 + 1,
                    revision: (*name).to_owned(),
                    after: (index == 2).then_some(1),
                    request,
                })
            })
            .collect()
    };
    let allowance = NonZeroUsize::new(64 << 10).unwrap();
    let mut limits = CorpusLimits {
        rows: 3,
        input_bytes: 4 << 20,
        result_bytes: 3 * allowance.get(),
        row_result_bytes: allowance,
        wave_rows: NonZeroUsize::new(3).unwrap(),
        workers: NonZeroUsize::MIN,
    };
    for width in [1, 2, 4] {
        limits.workers = NonZeroUsize::new(width).unwrap();
        let actual = replay_corpus(prepare(), &limits, &parent, || Fr290).unwrap();
        assert_eq!(actual.len(), serial.len());
        for (index, (row, (exit_code, document))) in actual.iter().zip(&serial).enumerate() {
            assert_eq!(row.ordinal, index as u64 + 1);
            assert_eq!(row.revision, cases[index].0);
            let CorpusOutcome::PublishedProtocol(publication) = &row.outcome else {
                panic!("native protocol bytes at width {width}: {row:?}");
            };
            assert_eq!(publication.exit_code, *exit_code);
            assert_eq!(publication.document, *document);
            assert!(publication.diagnostic.is_none());
        }
    }

    limits.row_result_bytes = NonZeroUsize::MIN;
    limits.result_bytes = 3;
    let refused = replay_corpus(prepare(), &limits, &parent, || Fr290).unwrap();
    assert!(refused
        .iter()
        .all(|row| row.outcome == CorpusOutcome::ResultBudget));
    limits.input_bytes = 1;
    assert_eq!(
        replay_corpus(prepare(), &limits, &parent, || Fr290),
        Err(CorpusRefusal::InputBytes { limit: 1 })
    );
}

#[trace("FR-1076-AC-3", "FR-941-AC-1", "FR-941-AC-2", "FR-941-AC-3")]
#[test]
#[ignore = "paired end-to-end native corpus timing"]
fn paired_native_protocol_corpus_replay() {
    use std::num::NonZeroUsize;
    use std::time::Instant;

    use crate::analyze_cli_support::Fr290;
    use filament_exact::Cancel;
    use fsl_command::command::corpus_replay::{
        replay_corpus, CorpusLimits, CorpusOutcome, CorpusResult, ProtocolCorpusRevision,
        ReplayCorpusRevision,
    };
    use fsl_command::command::{analyze, prepare_protocol_replay, CommandLimits, RunLimits};

    const PAIRS: usize = 11;
    const INPUT_CAP: usize = 4 << 20;
    let intake = RunLimits::default();
    let setup_started = Instant::now();
    let cases = prepared_protocol_replay_cases();
    let files: Vec<_> = (0..12)
        .map(|index| {
            let (kind, prefix, _, _) = &cases[index % cases.len()];
            let revision = format!("{kind}-{index}");
            let (workspace, path) =
                prepare_replay_item(&revision, &trace_document(&revision, prefix));
            (workspace, path, revision)
        })
        .collect();
    eprintln!("protocol fixture setup_us={} profile=filament.protocol.finite-global/v1 native_intake={intake:?} deadline_ms={} available_workers={:?} debug_assertions={}",
        setup_started.elapsed().as_micros(), CommandLimits::analyze().deadline_ms(),
        std::thread::available_parallelism(), cfg!(debug_assertions));
    eprintln!("protocol warm timings include reading every request and selected document/source, native checking/replay, located declines and canonical Analyze bytes; fixture creation and comparisons are outside timing");

    for count in [3, 12] {
        let files = &files[..count];
        let serial = || {
            let start = Instant::now();
            let output = files
                .iter()
                .map(|(_, path, _)| {
                    let run = analyze(path, &mut Fr290, &Cancel::new()).unwrap();
                    (run.exit_code, run.value.to_bytes().unwrap())
                })
                .collect::<Vec<_>>();
            (output, start.elapsed().as_micros())
        };
        let (expected, first_us) = serial();
        let assert_equal = |rows: &[CorpusResult], native: &[(u8, Vec<u8>)]| {
            assert_eq!(rows.len(), native.len());
            for (index, (row, (exit_code, bytes))) in rows.iter().zip(native).enumerate() {
                assert_eq!(row.ordinal, index as u64);
                assert_eq!(row.revision, files[index].2);
                let CorpusOutcome::PublishedProtocol(publication) = &row.outcome else {
                    panic!("complete native protocol publication at row {index}: {row:?}");
                };
                assert_eq!(publication.exit_code, *exit_code);
                assert_eq!(publication.document, *bytes);
                assert!(publication.diagnostic.is_none());
            }
        };
        let output_bytes = expected.iter().map(|(_, bytes)| bytes.len()).sum::<usize>();
        eprintln!("protocol rows={count} supplied_steps={} length_distribution=1..3_uniform document_bytes={output_bytes} first_serial_us={first_us}", 2 * count);

        for width in [1, 2, 4] {
            let allowance = NonZeroUsize::new(64 << 10).unwrap();
            let limits = CorpusLimits {
                rows: count,
                input_bytes: INPUT_CAP,
                result_bytes: count * allowance.get(),
                row_result_bytes: allowance,
                wave_rows: NonZeroUsize::new(4).unwrap(),
                workers: NonZeroUsize::new(width).unwrap(),
            };
            let batch = || {
                let start = Instant::now();
                let cancel = Cancel::new();
                let mut input_bytes = 0usize;
                let rows = files
                    .iter()
                    .enumerate()
                    .rev()
                    .map(|(index, (_, path, revision))| {
                        let request =
                            prepare_protocol_replay(path, intake, INPUT_CAP - input_bytes, &cancel)
                                .unwrap();
                        input_bytes += request.input_bytes();
                        ReplayCorpusRevision::Protocol(ProtocolCorpusRevision {
                            ordinal: index as u64,
                            revision: revision.clone(),
                            after: None,
                            request,
                        })
                    })
                    .collect();
                let capture_us = start.elapsed().as_micros();
                let output = replay_corpus(rows, &limits, &cancel, || Fr290).unwrap();
                (output, start.elapsed().as_micros(), capture_us, input_bytes)
            };
            let (primed, first_batch_us, first_capture_us, input_bytes) = batch();
            assert_equal(&primed, &expected);
            let mut samples = Vec::new();
            for pair in 0..PAIRS {
                let ((native, serial_us), (rows, batch_us, capture_us, admitted)) = if pair % 2 == 0
                {
                    (serial(), batch())
                } else {
                    let batch = batch();
                    (serial(), batch)
                };
                assert_eq!(admitted, input_bytes);
                assert_eq!(native, expected);
                assert_equal(&rows, &native);
                samples.push((serial_us, batch_us, capture_us));
            }
            let median = |column: fn(&(u128, u128, u128)) -> u128| {
                let mut sorted: Vec<_> = samples.iter().map(column).collect();
                sorted.sort_unstable();
                sorted[PAIRS / 2]
            };
            eprintln!("protocol rows={count} width={width} wave_rows={} input_bytes={input_bytes} input_cap={INPUT_CAP} row_output_cap={} first_batch_us={first_batch_us} first_capture_us={first_capture_us} serial_median_us={} batch_median_us={} capture_median_us={} dispatch_and_output_median_us={} (serial,batch,capture)_us={samples:?}",
                limits.wave_rows, limits.row_result_bytes, median(|row| row.0), median(|row| row.1), median(|row| row.2), median(|row| row.1 - row.2));
        }
    }
    if let Ok(status) = std::fs::read_to_string("/proc/self/status") {
        if let Some(peak) = status.lines().find(|line| line.starts_with("VmHWM:")) {
            eprintln!("protocol whole benchmark process {peak}");
        }
    }
}

#[trace("FR-1076-AC-3", "FR-941-AC-1")]
#[test]
fn replay_corpus_protocol_keeps_one_rows_deadline_local() {
    use std::num::NonZeroUsize;

    use crate::analyze_cli_support::Fr290;
    use filament_exact::Cancel;
    use fsl_command::command::corpus_replay::{
        replay_corpus, CorpusLimits, CorpusOutcome, ProtocolCorpusRevision, ReplayCorpusRevision,
    };
    use fsl_command::command::{
        analyze_with_limits, prepare_protocol_replay, CommandLimits, RunLimits,
    };

    let steps = order_steps(&[StepKind::Send, StepKind::Receive]);
    let (workspace, path) = prepare_replay_item("deadline", &trace_document("deadline", &steps));
    let cancel = Cancel::new();
    let mut rows = Vec::new();
    let mut expected = Vec::new();
    for (index, (deadline_ms, settlement)) in [(Some(0), "incomplete"), (None, "proved")]
        .into_iter()
        .enumerate()
    {
        let limits = RunLimits {
            deadline_ms,
            ..RunLimits::default()
        };
        let native = analyze_with_limits(
            &path,
            limits,
            &CommandLimits::analyze(),
            &mut Fr290,
            &Cancel::new(),
        )
        .expect("the native request has an item to settle");
        assert_eq!(label(&native.value.as_value()["items"][0]), settlement);
        expected.push((native.exit_code, native.value.to_bytes().unwrap()));
        let request = prepare_protocol_replay(&path, limits, 4 << 20, &cancel)
            .expect("preserve open item at a reached deadline");
        rows.push(ReplayCorpusRevision::Protocol(ProtocolCorpusRevision {
            ordinal: index as u64,
            revision: settlement.to_owned(),
            after: None,
            request,
        }));
    }
    drop(workspace);
    let limits = CorpusLimits {
        rows: 2,
        input_bytes: 4 << 20,
        result_bytes: 128 << 10,
        row_result_bytes: NonZeroUsize::new(64 << 10).unwrap(),
        wave_rows: NonZeroUsize::new(2).unwrap(),
        workers: NonZeroUsize::new(2).unwrap(),
    };
    let results = replay_corpus(rows, &limits, &cancel, || Fr290).unwrap();
    assert!(cancel.cause().is_none());
    for (result, (exit_code, bytes)) in results.into_iter().zip(expected) {
        let CorpusOutcome::PublishedProtocol(publication) = result.outcome else {
            panic!("native deadline item: {result:?}");
        };
        assert_eq!(
            (publication.exit_code, publication.document),
            (exit_code, bytes)
        );
    }
}

#[trace("FR-1076-AC-3")]
#[test]
fn replay_corpus_protocol_capture_meters_repeated_source_occurrences() {
    use filament_exact::Cancel;
    use fsl_command::command::{prepare_protocol_replay, IntakeLimitKind, RunCause, RunLimits};

    let (workspace, path) = prepare_replay_item("empty", &trace_document("empty", &[]));
    let mut envelope: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    envelope["request"]["libraries"] = json!([
        {"identity": "alpha", "source": {"file": "program.fsl", "authority": "test", "identity": "alpha", "document": "Alpha", "formal_revision": 1}},
        {"identity": "beta", "source": {"file": "program.fsl", "authority": "test", "identity": "beta", "document": "Beta", "formal_revision": 1}}
    ]);
    let request = envelope.to_string().into_bytes();
    workspace.write("analyze.json", &request);
    let bytes = |name| std::fs::read(workspace.path(name)).unwrap().len();
    let dependent = 3 * bytes("program.fsl")
        + bytes("model.json")
        + envelope["request"]["documents"]
            .as_array()
            .unwrap()
            .iter()
            .map(|document| bytes(document["file"].as_str().unwrap()))
            .sum::<usize>();
    let total = request.len() + dependent;
    let cancel = Cancel::new();
    let native_limits = RunLimits {
        dependent_bytes: dependent,
        ..RunLimits::default()
    };
    let prepared = prepare_protocol_replay(&path, native_limits, total, &cancel)
        .expect("all selected occurrences exactly fit");
    assert_eq!(prepared.input_bytes(), total);
    let error = prepare_protocol_replay(&path, native_limits, total - 1, &cancel)
        .err()
        .expect("a repeated occurrence exceeds the capture ceiling");
    assert!(
        matches!(error.cause, RunCause::Limit(IntakeLimitKind::DependentBytes { maximum }) if maximum == total - 1)
    );
    let native_limits = RunLimits {
        dependent_bytes: dependent - 1,
        ..native_limits
    };
    let error = prepare_protocol_replay(&path, native_limits, total, &cancel)
        .err()
        .expect("the native ceiling also counts every selection");
    assert!(
        matches!(error.cause, RunCause::Limit(IntakeLimitKind::DependentBytes { maximum }) if maximum == dependent - 1)
    );
}

/// Reusing a trace identity for separate requests must keep each request's
/// input files isolated until its analyze call reads them.
#[trace("TC-2621", "FR-941-AC-2")]
#[test]
fn replay_requests_with_the_same_trace_identity_keep_their_own_files() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let mut missing_post_state = steps.clone();
    missing_post_state[2]
        .as_object_mut()
        .expect("a step")
        .remove("post_state");
    let mut missing_send_record = vec![steps[1].clone(), steps[0].clone()];
    missing_send_record[1]
        .as_object_mut()
        .expect("a step")
        .remove("send_record");

    let first_trace = trace_document("shared", &missing_post_state);
    let second_trace = trace_document("shared", &missing_send_record);
    let (_first_workspace, first_path) = prepare_replay_item("shared", &first_trace);
    let (_second_workspace, second_path) = prepare_replay_item("shared", &second_trace);

    let first_item = analyze(&first_path).item(0);
    assert_eq!(label(&first_item), "declined", "{first_item}");
    assert_eq!(
        first_item["record"]["diagnostic"]["detail"]["position"], 2,
        "{first_item}"
    );
    assert_eq!(
        first_item["record"]["diagnostic"]["detail"]["path"], "/prefix/2/post_state",
        "{first_item}"
    );

    let second_item = analyze(&second_path).item(0);
    assert_eq!(label(&second_item), "declined", "{second_item}");
    assert_eq!(
        second_item["record"]["diagnostic"]["detail"]["position"], 1,
        "{second_item}"
    );
    assert_eq!(
        second_item["record"]["diagnostic"]["detail"]["path"], "/prefix/1/send_record",
        "{second_item}"
    );
}

#[trace("FR-941-AC-9", "FR-217-AC-12")]
#[test]
fn a_supplied_finish_replays_only_with_its_pre_state_recovery_summary() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    assert!(steps[2]["transition"].get("recovery_summary").is_none());
    assert_eq!(steps[2]["recovery_summary"], "untriggered");
    let trace = trace_document("finish", &steps);
    let item = replay_item("finish", &trace).item(0);
    assert_eq!(label(&item), "proved", "{item}");
    for (name, position, replacement, cause) in [
        ("missing", 2, None, "missing-member"),
        ("stray", 1, Some(json!("untriggered")), "unknown-member"),
        ("null", 2, Some(Value::Null), "wrong-value-kind"),
        ("stale", 2, Some(json!("recovered")), "invalid-value"),
    ] {
        let mut altered = steps.clone();
        let step = &mut altered[position];
        if let Some(value) = replacement {
            step["recovery_summary"] = value;
        } else {
            step.as_object_mut().unwrap().remove("recovery_summary");
        }
        let item = replay_item(name, &trace_document(name, &altered)).item(0);
        assert_eq!(label(&item), "declined", "{item}");
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(diagnostic["cause"], cause, "{item}");
        assert_eq!(diagnostic["detail"]["position"], position, "{item}");
        if name != "stale" {
            assert_eq!(
                diagnostic["detail"]["path"],
                format!("/prefix/{position}/recovery_summary")
            );
            assert!(fsl_replay::outcome::read_protocol_step(&altered[position], "/step").is_err());
        }
    }
}

/// FR-636-AC-3: a supplied trace of `Placed`, `Got` and `Ship` settles
/// `proved`; a supplied trace beginning with `Got` settles `declined`
/// `invalid-input` naming step 0. The steps are spelled as FSpec FR-433
/// spells them (FR-636 "Decision").
#[trace("TC-1596", "FR-636-AC-3")]
#[trace("FR-217-AC-12", "FR-941-AC-9")]
#[test]
fn a_supplied_trace_replays_or_is_declined_at_its_step() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let sent = &steps[0]["transition"];
    let received = &steps[1]["transition"];
    assert!(sent["record"].is_object() && sent["message"].is_object());
    assert_eq!(sent["record"], steps[0]["send_record"]["payload"]);
    assert_eq!(received["record"], sent["record"]);
    assert_eq!(received["message"], sent["message"]);
    assert_eq!(received["delivery"], "0");
    assert!(steps[2]["transition"].get("recovery_summary").is_none());
    assert_eq!(steps[2]["recovery_summary"], "untriggered");
    let good = replay_item("good", &trace_document("good", &steps));
    let item = good.item(0);
    assert_eq!(label(&item), "proved", "{item}");

    let stale = replay_item("stale", &trace_document("stale", &steps[1..2]));
    assert_eq!(stale.exit, 20);
    let item = stale.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["code"], "invalid_runtime_input",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 0,
        "{item}"
    );
}

/// FR-636-AC-4: a parallel join over a capacity-1 channel overflows, and a
/// message budget stops the run incomplete.
#[trace("TC-1596", "FR-636-AC-4")]
#[test]
fn parallel_join_overflow_and_message_budget() {
    let body = "record Ack { ok: Boolean; }\n\
        protocol Burst using pp over (k: M::Core) on origin {\n\
        role Buyer on M::Cell;\nrole Seller on M::Cell;\n\
        channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 1 overflow reject;\n\
        run parallel Both { branch left sequence L { send A via Order as (a: Ack) { true }; } \
        branch right sequence R { send B via Order as (b: Ack) { true }; } } join all [left, right];\n\
        finish Done as (zz: Boolean) { true };\n}\n";
    let ws = Workspace::new("protocol-overflow");
    let run = analyze(&litmus_request(
        &ws,
        body,
        json!({"items": [
            {"claim": "Burst", "kind": "global-conformance"},
            {"claim": "Burst", "kind": "global-conformance",
             "temporal": {"limits": {"max_messages": 1}}},
        ]}),
    ));
    assert_eq!(label(&run.item(0)), "refuted");
    assert_eq!(label(&run.item(1)), "incomplete");
    assert_eq!(run.item(1)["record"]["cause"]["limit"], "max_messages");
}

/// FR-636 "Supplied trace refusals": a step whose recorded post-state is not
/// the one the replay reaches declines `invalid-value` at that step. A `send`
/// step without its `send_record` declines `missing-member`, a non-`send` step
/// with one `unknown-member`, before any step replays (FSpec FR-433-AC-8), so
/// a stale step ahead of the defect is not what is reported. A document with
/// an extra member declines `invalid-input`, and a document naming no
/// provisioned trace refuses the request.
#[trace("TC-1596", "FR-636-AC-3")]
#[test]
fn a_stale_or_malformed_supplied_trace_is_declined_and_an_unprovisioned_one_refused() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);

    let mut moved = steps.clone();
    moved[1]["post_state"]["key"] = json!("AAAA");
    let run = replay_item("moved", &trace_document("moved", &moved));
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 1,
        "{item}"
    );

    let mut bare = steps.clone();
    bare[0]
        .as_object_mut()
        .expect("a step")
        .remove("send_record");
    let run = replay_item("bare", &trace_document("bare", &bare));
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "missing-member",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 0,
        "{item}"
    );

    // A stale step 0 ahead of a bare `send` at step 1: the wire defect is
    // found before replay reaches step 0.
    let mut late = vec![steps[1].clone(), steps[0].clone()];
    late[1]
        .as_object_mut()
        .expect("a step")
        .remove("send_record");
    let run = replay_item("late", &trace_document("late", &late));
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "missing-member",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 1,
        "{item}"
    );

    let mut stray = steps.clone();
    stray[2]["send_record"] = steps[0]["send_record"].clone();
    let run = replay_item("stray", &trace_document("stray", &stray));
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "unknown-member",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 2,
        "{item}"
    );

    let mut extra = trace_document("extra", &steps);
    extra["unread"] = json!(true);
    let run = replay_item("extra", &extra);
    let item = run.item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert!(
        item["record"]["diagnostic"]
            .get("detail")
            .is_none_or(|detail| detail.get("position").is_none()),
        "{item}"
    );

    let ws = Workspace::new("protocol-trace-unprovisioned");
    let path = litmus_request(
        &ws,
        &order_protocol(true),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "nowhere"}}]}),
    );
    let run = analyze(&path);
    assert_eq!(run.exit, 20);
    assert_eq!(run.document()["diagnostics"][0]["code"], "invalid-request");
    let message = run.document()["diagnostics"][0]["message"].to_string();
    assert!(message.contains("nowhere"), "{message}");
}

/// FR-941-AC-1: a bare protocol claim is proved over a supplied trace when
/// every step replays, naming the trace and the steps replayed; a prefix
/// that stops before `Seller`'s choice is proved too.
#[trace("TC-2621", "FR-941-AC-1")]
#[test]
fn a_bare_claim_is_proved_when_every_step_replays() {
    let whole = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    for (identity, steps) in [("whole", &whole[..]), ("prefix", &whole[..2])] {
        let run = replay_item(identity, &trace_document(identity, steps));
        let item = run.item(0);
        assert_eq!(label(&item), "proved", "{identity}: {item}");
        assert_eq!(
            item["record"]["steps"],
            steps.len(),
            "{identity}: the replayed step count"
        );
        assert_eq!(
            item["record"]["trace"],
            json!({"authority": "test", "identity": identity}),
            "{identity}: {item}"
        );
    }
}

/// FR-941-AC-2: the trace document is read before replay. A `send` step
/// without its `send_record` declines `missing-member` at
/// `/prefix/0/send_record`; a `receive` step with one declines
/// `unknown-member` at that step; a trace whose step 0 is stale and whose
/// step 2 lacks a required member reports the step-2 shape defect.
#[trace("TC-2621", "FR-941-AC-2")]
#[test]
fn a_trace_is_read_before_it_is_replayed() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let declined = |identity: &str, steps: &[Value]| {
        let item = replay_item(identity, &trace_document(identity, steps)).item(0);
        assert_eq!(label(&item), "declined", "{identity}: {item}");
        assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
        assert_eq!(
            item["record"]["diagnostic"]["code"], "invalid_runtime_input",
            "{item}"
        );
        item
    };

    let mut bare = steps.clone();
    bare[0]
        .as_object_mut()
        .expect("a step")
        .remove("send_record");
    let item = declined("bare", &bare);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["cause"], "missing-member", "{item}");
    assert_eq!(
        diagnostic["detail"]["path"], "/prefix/0/send_record",
        "{item}"
    );
    assert_eq!(diagnostic["detail"]["position"], 0, "{item}");

    let mut stray = steps.clone();
    stray[1]["send_record"] = steps[0]["send_record"].clone();
    let item = declined("stray", &stray);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["cause"], "unknown-member", "{item}");
    assert_eq!(diagnostic["detail"]["position"], 1, "{item}");
    assert_eq!(
        diagnostic["detail"]["path"], "/prefix/1/send_record",
        "{item}"
    );

    let mut late = vec![steps[1].clone(), steps[0].clone(), steps[2].clone()];
    late[2]
        .as_object_mut()
        .expect("a step")
        .remove("post_state");
    let item = declined("late", &late);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(diagnostic["cause"], "missing-member", "{item}");
    assert_eq!(diagnostic["detail"]["position"], 2, "{item}");
    assert_eq!(
        diagnostic["detail"]["path"], "/prefix/2/post_state",
        "{item}"
    );
}

/// FR-941-AC-6: a `post_state.key` that is not the canonical unpadded
/// base64url of any octets is a shape defect of the trace document, read
/// before replay. `AB` has non-zero unused trailing bits.
#[trace("TC-2621", "FR-941-AC-6")]
#[test]
fn a_non_canonical_post_state_key_is_invalid_value_at_its_member() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let declined = |identity: &str, steps: &[Value], position: u64, path: &str| {
        let item = replay_item(identity, &trace_document(identity, steps)).item(0);
        assert_eq!(label(&item), "declined", "{identity}: {item}");
        assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
        let diagnostic = &item["record"]["diagnostic"];
        assert_eq!(diagnostic["code"], "invalid_runtime_input", "{item}");
        assert_eq!(diagnostic["cause"], "invalid-value", "{item}");
        assert_eq!(diagnostic["detail"]["position"], position, "{item}");
        assert_eq!(diagnostic["detail"]["path"], path, "{item}");
    };

    let mut changed = steps.clone();
    changed[1]["post_state"]["key"] = json!("AB");
    declined("bad-key", &changed, 1, "/prefix/1/post_state/key");

    let mut late = vec![steps[1].clone(), steps[0].clone(), steps[2].clone()];
    late[2]["post_state"]["key"] = json!("AB");
    declined("late-bad-key", &late, 2, "/prefix/2/post_state/key");
}

/// FR-941-AC-3: a well-formed trace beginning with `Got` declines
/// `invalid-value` at position 0.
#[trace("TC-2621", "FR-941-AC-3")]
#[test]
fn a_stale_first_step_is_declined_at_position_zero() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive]);
    let item = replay_item("got-first", &trace_document("got-first", &steps[1..])).item(0);
    assert_eq!(label(&item), "declined", "{item}");
    assert_eq!(item["record"]["cause"]["kind"], "invalid-input", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 0,
        "{item}"
    );
    assert!(
        item["record"]["diagnostic"]["detail"].get("path").is_none(),
        "{item}"
    );
}

/// FSpec FR-785 over a supplied trace: without a symbolic capacity binding,
/// analyze returns the requires-bound disposition naming that capacity and
/// each channel that uses it, never the broken-invariant fault it settled
/// before.
#[trace("FSpec-TC-1911")]
#[test]
fn a_supplied_trace_over_a_symbolic_capacity_requires_a_bound() {
    let ws = Workspace::new("protocol-trace-symbolic");
    let path = litmus_request(
        &ws,
        &order_protocol(true).replace("capacity 4", "capacity symbolic(Bound)"),
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": "symbolic"}}]}),
    );
    ws.write(
        "trace.json",
        trace_document("symbolic", &[]).to_string().as_bytes(),
    );
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    document["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "trace.json"}));
    ws.write("analyze.json", document.to_string().as_bytes());
    let item = analyze(&path).item(0);
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(
        (diagnostic["code"].as_str(), diagnostic["cause"].as_str()),
        (Some("requires_bound"), Some("requires-bound")),
        "{item}"
    );
    assert_eq!(
        diagnostic["detail"]["capacities"],
        json!([{"name": "Bound", "channels": ["Flow::Order"]}]),
        "the diagnostic names the unbound capacity and channel: {item}"
    );
}

/// [`replay_item`] over the protocol unit body `body` in place of the order
/// fixture.
fn replay_item_over(identity: &str, body: &str, trace: &Value) -> crate::analyze_cli_support::Run {
    let ws = Workspace::new(&format!("protocol-trace-over-{identity}"));
    let path = litmus_request(
        &ws,
        body,
        json!({"items": [{"claim": "Flow", "kind": "finite-replay",
            "trace": {"authority": "test", "identity": identity}}]}),
    );
    ws.write("trace.json", trace.to_string().as_bytes());
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(&path).expect("request")).expect("json");
    document["request"]["documents"]
        .as_array_mut()
        .expect("documents")
        .push(json!({"file": "trace.json"}));
    ws.write("analyze.json", document.to_string().as_bytes());
    analyze(&path)
}

/// The order fixture requiring the temporal clauses `clauses`, each a
/// `(name, formula)` over `k: M::Core` under the infinite-trace profile,
/// in `requires` order.
pub(crate) fn order_requiring(clauses: &[(&str, &str)]) -> String {
    let mut declarations = String::new();
    let mut requirements = String::new();
    for (name, formula) in clauses {
        declarations.push_str(&format!(
            "temporal {name} using t0 over (k: M::Core) clock \"model-steps\" on origin {{ {formula} }}\n"
        ));
        requirements.push_str(&format!("requires temporal {name};\n"));
    }
    let protocol = order_protocol(true).replacen(
        "run sequence Main {",
        &format!("{requirements}run sequence Main {{"),
        1,
    );
    format!("{declarations}{protocol}")
}

/// FR-941-AC-4: a protocol clause that requires temporal clauses is decided
/// over the replayed behaviour by the one temporal evaluator, reporting the
/// deciding clause's FSpec FR-352 disposition: `violated`
/// and `undefined` refute with a replayed counterexample, `pending` is
/// inconclusive with exit 0, and the first refuting requirement decides.
#[trace("TC-2965", "FR-941-AC-4")]
#[test]
fn a_claim_with_a_formula_is_decided_over_the_replayed_behaviour() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let run_with = |identity: &str, clauses: &[(&str, &str)]| {
        replay_item_over(
            identity,
            &order_requiring(clauses),
            &trace_document(identity, &steps),
        )
    };

    let violated = run_with("formula-violated", &[("R", "always holds(k.r1 != k.r1)")]);
    let item = violated.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(
        item["disposition"]["temporal"]["kind"], "violated",
        "{item}"
    );
    assert_eq!(item["disposition"]["temporal"]["position"], 0, "{item}");
    assert_eq!(item["counterexample"]["kind"], "formula", "{item}");
    assert_eq!(item["replay"]["reproduced"], true, "{item}");

    let pending = run_with("formula-pending", &[("R", "always holds(k.r1 = k.r1)")]);
    let item = pending.item(0);
    assert_eq!(label(&item), "inconclusive", "{item}");
    assert_eq!(item["disposition"]["temporal"]["kind"], "pending", "{item}");
    assert_eq!(item["disposition"]["category"], "pending", "{item}");
    assert_eq!(item["disposition"]["basis"], "unsettled", "{item}");
    assert_eq!(pending.exit, 0);

    let first_refuting = run_with(
        "formula-order",
        &[
            ("P", "always holds(k.r1 = k.r1)"),
            ("R", "always holds(k.r1 != k.r1)"),
        ],
    );
    let item = first_refuting.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(
        item["disposition"]["temporal"]["kind"], "violated",
        "{item}"
    );
}

/// The order protocol with a Kernel-checked function `q` (FR-952) called by
/// the `receive` constraint over a capture equal to 0: Linked admits the
/// call, and the body's `6 mod x` is undefined at run time, so the
/// constraint has no value at the state after the send.
pub(crate) fn undefined_receive_unit() -> String {
    format!(
        "function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{}",
        order_protocol(true)
            .replacen(
                "role Buyer on M::Cell;",
                "capture c: Integer = 0;\nrole Buyer on M::Cell;",
                1
            )
            .replacen(
                "receive Got via Order of Placed as (got: Ack) { true }",
                "receive Got via Order of Placed as (got: Ack) { q(c) = 0 }",
                1,
            )
    )
}

/// The in-process `finite-replay` item over the Kernel-checked `body` and
/// the trace document `trace`: the settled outcome items.
pub(crate) fn kernel_replay_items(body: &str, identity: &str, trace: &Value) -> Vec<Value> {
    kernel_replay_items_without(body, identity, trace, None)
}

/// [`kernel_replay_items`] over a subject whose universes omit the population
/// `unbounded`, which leaves it without a bound.
fn kernel_replay_items_without(
    body: &str,
    identity: &str,
    trace: &Value,
    unbounded: Option<&str>,
) -> Vec<Value> {
    use filament_checked::model::capability::Capability;
    use filament_semantic_value::provenance::OccurrenceKey;
    use fsl_analyze::analyze::document::{settle_run, AnalyzeRun, ResolvedClaim, ResolvedItem};
    use fsl_analyze::analyze::DeadlineSupply;
    use fsl_analyze::analyze::{
        AnalyzeLimits, ClaimItem, Engines, ItemOptions, SourceProvision, SubjectBinding,
    };
    use fsl_foundation::RequestIndex;
    use fsl_route::request::ExtentClassification;
    use fsl_semantics::model::observation::DocumentRef;

    let package = crate::litmus::package_kernel(body);
    let mut documents = crate::litmus::Documents::new();
    let reference = DocumentRef {
        authority: "test".to_owned(),
        identity: identity.to_owned(),
    };
    documents
        .snapshots
        .insert(reference.clone(), trace.to_string().into_bytes());
    let anchor = package
        .checked()
        .protocol_node_keys("Flow")
        .and_then(|keys| keys.clause().cloned())
        .expect("the protocol's clause node");
    let claim = OccurrenceKey::new(
        anchor,
        fsl_replay_base::test_support::fixture_origin("declaration", 0),
    );
    let invocation = filament_semantic_value::value_path::InvocationDocumentRef {
        authority: "test".to_owned(),
        identity: "analyze".to_owned(),
        revision_namespace: "test".to_owned(),
        revision: "1".to_owned(),
    };
    let source_observation = DocumentRef {
        authority: "test".to_owned(),
        identity: "ix://test/analyze-source-pre".to_owned(),
    };
    let subject =
        fsl_analyze::analyze::document::SubjectSelection::default_over(&documents.snapshots);
    for bytes in fsl_replay::test_support::function_source_documents(
        &invocation,
        &filament_semantic_value::value_path::ObservationIdentity {
            authority: source_observation.authority.clone(),
            identity: source_observation.identity.clone(),
        },
    ) {
        let document: Value = serde_json::from_slice(&bytes).expect("shared source document JSON");
        let identity = &document["identity"];
        let reference = DocumentRef {
            authority: identity["authority"]
                .as_str()
                .expect("source document authority")
                .to_owned(),
            identity: identity["identity"]
                .as_str()
                .expect("source document identity")
                .to_owned(),
        };
        documents.snapshots.insert(reference, bytes);
    }
    let engines = Engines::fsl().expect("the manifests register");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("a unique backend");
    }
    let candidates = registry.candidates_for_evidence(
        Capability::FiniteReplay,
        &fsl_route::ItemEvidence::Absent,
        None,
    );
    let fsl_route::CandidateOutcome::Candidates(set) = &candidates else {
        panic!("finite-replay has a candidate");
    };
    let item = ClaimItem {
        request_index: RequestIndex::new(0),
        claim,
        kind: Capability::FiniteReplay,
        extent: ExtentClassification::Bounded,
        backend: None,
        candidates: set.candidates().to_vec(),
        options: ItemOptions {
            required: true,
            trace: Some(reference),
            ..ItemOptions::default()
        },
        form: None,
    };
    let mut settled = crate::analyze_cli_support::settle_run_for_test(
        AnalyzeRun {
            source_observation: Some(source_observation),
            selections: &[],
            package: &package,
            binding: SubjectBinding {
                universe_selectors: Vec::new(),
                packages: &documents.packages,
                snapshots: &documents.snapshots,
                initial: vec![documents.initial.clone()],
                universes: documents
                    .universes()
                    .into_iter()
                    .filter(|universe| {
                        unbounded.is_none_or(|name| universe.population != crate::litmus::key(name))
                    })
                    .collect(),
            },
            provision: SourceProvision::single(
                package.checker_record().source(),
                crate::litmus::unit_text(body).as_bytes(),
            ),
            items: vec![ResolvedItem::Claim(Box::new(ResolvedClaim {
                item,
                claim_name: "Flow".to_owned(),
                candidates,
                subject,
                unrouted: false,
            }))],
            engines: &engines,
            limits: AnalyzeLimits::published(DeadlineSupply::Unbounded),
            certification: Default::default(),
            evidence_mode: fsl_foundation::evidence::EvidenceMode::Checked,
            invocation: Some(invocation),
        },
        &mut crate::analyze_cli_support::Fr290,
        &filament_exact::Cancel::new(),
    )
    .expect("a settled run");
    settled.take_items()
}

/// FR-125-AC-13 (FR-941 over FR-125 "Instancing"): the `over` population of a
/// finite-replay protocol that has no universe is refused `requires-bound`
/// before any step replays, the way every other route reads it: the item takes
/// `analyze`'s requires-bound row (`unbounded-extent`, FSpec FR-785), never the
/// broken-invariant fault it settled before. No admission before the
/// instancing refuses first: the subject admits (`ModelSystem::new`) and the
/// trace is read.
#[trace("TC-2621", "FR-125-AC-13")]
#[test]
fn a_finite_replay_over_a_population_with_no_universe_requires_a_bound() {
    let body = order_protocol(true);
    let items = kernel_replay_items_without(
        &body,
        "no-universe",
        &trace_document("no-universe", &[]),
        Some("cores"),
    );
    let item = &items[0];
    let diagnostic = &item["record"]["diagnostic"];
    assert_eq!(
        (diagnostic["code"].as_str(), diagnostic["cause"].as_str()),
        (Some("unsupported_projection"), Some("unbounded-extent")),
        "{item}"
    );
}

/// FR-941-AC-5: a protocol expression undefined at a replayed state refutes
/// the item there, cause `undefined-evaluation` with locus `protocol`, with
/// a replayed counterexample, before a later stale step; a stale first step
/// still declines at position 0. The function's Kernel check (FR-952) is
/// selected through the in-process analyze entry point, as the CLI checks
/// authored source Linked only.
#[trace("TC-2965", "FR-941-AC-5")]
#[test]
fn an_undefined_protocol_expression_refutes_at_its_state() {
    let body = undefined_receive_unit();
    let package = crate::litmus::package_kernel(&body);
    let sent = order_steps_over(&package, &[StepKind::Send]);

    let refuted_at_one = |item: &Value| {
        assert_eq!(item["record"]["result"], "refuted", "{item}");
        let cause = &item["record"]["cause"];
        assert_eq!(cause["kind"], "undefined-evaluation", "{item}");
        assert_eq!(cause["where"]["position"], 1, "{item}");
        assert_eq!(cause["where"]["locus"], "protocol", "{item}");
        assert_eq!(
            item["counterexample"]["kind"]["type"], "undefined-evaluation",
            "{item}"
        );
        assert_eq!(
            item["counterexample"]["kind"]["cause"], "division-by-zero",
            "{item}"
        );
    };

    let items = kernel_replay_items(
        &body,
        "undefined-step",
        &trace_document("undefined-step", &sent),
    );
    let item = &items[0];
    refuted_at_one(item);
    assert_eq!(
        item["counterexample"]["prefix"].as_array().map(Vec::len),
        Some(1),
        "{item}"
    );
    assert_eq!(item["replay"]["reproduced"], true, "{item}");

    let mut stale_later = sent.clone();
    let mut bogus = sent[0].clone();
    bogus["post_state"]["key"] = json!("AAAA");
    stale_later.push(bogus);
    let items = kernel_replay_items(
        &body,
        "undefined-before-stale",
        &trace_document("undefined-before-stale", &stale_later),
    );
    refuted_at_one(&items[0]);

    let mut stale_first = sent.clone();
    stale_first[0]["post_state"]["key"] = json!("AAAA");
    let items = kernel_replay_items(
        &body,
        "undefined-stale-first",
        &trace_document("undefined-stale-first", &stale_first),
    );
    let item = &items[0];
    assert_eq!(item["record"]["result"], "declined", "{item}");
    assert_eq!(
        item["record"]["diagnostic"]["cause"], "invalid-value",
        "{item}"
    );
    assert_eq!(
        item["record"]["diagnostic"]["detail"]["position"], 0,
        "{item}"
    );
}

/// FR-941-AC-4's `undefined` row: a required clause whose atom reads the
/// Kernel-checked function at a zero divisor is undefined at the position
/// the evaluator names, and the item refutes with that reading.
#[trace("TC-2965", "FR-941-AC-4")]
#[test]
fn a_required_clause_over_an_undefined_atom_is_refuted_as_undefined() {
    let body = format!(
        "function q using v(x: Integer): Integer pure {{ 6 mod x }}\n{}",
        order_requiring(&[("R", "always holds(q(k.r1 - k.r1) >= 0)")])
    );
    let package = crate::litmus::package_kernel(&body);
    let steps = order_steps_over(
        &package,
        &[StepKind::Send, StepKind::Receive, StepKind::Finish],
    );
    let items = kernel_replay_items(
        &body,
        "formula-undefined",
        &trace_document("formula-undefined", &steps),
    );
    let item = &items[0];
    assert_eq!(item["record"]["result"], "refuted", "{item}");
    assert_eq!(
        item["disposition"]["temporal"]["kind"], "undefined",
        "{item}"
    );
    assert_eq!(
        item["record"]["cause"]["kind"], "undefined-evaluation",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["kind"]["cause"], "division-by-zero",
        "{item}"
    );
    assert_eq!(
        item["counterexample"]["kind"]["where"]["position"], 0,
        "{item}"
    );
}

/// FR-941-AC-4's `holds` row: `eventually holds(k.r1 = k.r1)` under the
/// infinite-trace profile `t0` over the replayed `Placed`, `Got`, `Ship`
/// settles `proved` with kind `holds` and 3 replayed steps.
#[trace("TC-2965", "FR-941-AC-4")]
#[test]
fn an_eventually_clause_satisfied_by_the_replayed_prefix_holds_under_the_infinite_trace_profile() {
    let steps = order_steps(&[StepKind::Send, StepKind::Receive, StepKind::Finish]);
    let run = replay_item_over(
        "formula-holds",
        &order_requiring(&[("R", "eventually holds(k.r1 = k.r1)")]),
        &trace_document("formula-holds", &steps),
    );
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
    assert_eq!(item["disposition"]["temporal"]["kind"], "holds", "{item}");
    assert_eq!(item["record"]["steps"], 3, "{item}");
}

/// FR-828-AC-9: a request checks the identity-reading clause over the protocol
/// it names, with the incoming send identity available at that position.
#[trace("FSpec-FR-828-AC-3")]
#[test]
fn request_claim_reads_the_message_identity_at_the_position_entered_by_send() {
    let echo = order_protocol(true)
        .replace("protocol Flow", "protocol Echo")
        .replace("record Ack", "record EchoAck")
        .replace("carries Ack", "carries EchoAck")
        .replace(": Ack", ": EchoAck")
        .replace(" via Order", " via EchoOrder")
        .replace("channel Order", "channel EchoOrder");
    let body = format!(
        "temporal R using t0 over (k: M::Core) clock \"model-steps\" on origin {{ always holds(not present(filament::protocol::message(Echo::Main::Placed))) }}\n{}",
        echo,
    );
    let ws = Workspace::new("protocol-step-identity-request");
    let run = analyze(&litmus_request(
        &ws,
        &body,
        json!({
            "subject": {"protocol": {
                "protocol": "Echo",
                "over": {"reference": {"population": "ix://test/litmus/cores", "key": "core"}},
                "roles": {
                    "Buyer": {"type": "model-binding", "selection": "test/litmus"},
                    "Seller": {"type": "model-binding", "selection": "test/litmus"}
                }
            }},
            "items": [{"claim": "R"}]
        }),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "refuted", "{item}");
    assert_eq!(item["counterexample"]["trace_position"], 1, "{item}");
}

/// FR-225-AC-6 (TC-2986): `max_messages` also bounds each channel's occupancy,
/// counted per channel, so over a protocol with no RA access it cuts the second send on the
/// capacity-1 channel before its overflow policy applies; at 2 the overflow
/// refutes; unset, the record states 4, not reached.
#[trace("TC-2986", "FR-225-AC-6", "FR-636-AC-4")]
#[test]
fn max_messages_bounds_each_channels_occupancy() {
    let body = "record Ack { ok: Boolean; }\n\
        protocol Burst using pp over (k: M::Core) on origin {\n\
        role Buyer on M::Cell;\nrole Seller on M::Cell;\n\
        channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 1 overflow reject;\n\
        run parallel Both { branch left sequence L { send A via Order as (a: Ack) { true }; } \
        branch right sequence R { send B via Order as (b: Ack) { true }; } } join all [left, right];\n\
        finish Done as (zz: Boolean) { true };\n}\n";
    let ws = Workspace::new("protocol-message-bound");
    let run = analyze(&litmus_request(
        &ws,
        body,
        json!({"items": [
            {"claim": "Burst", "kind": "global-conformance",
             "temporal": {"limits": {"max_messages": 1}}},
            {"claim": "Burst", "kind": "global-conformance",
             "temporal": {"limits": {"max_messages": 2}}},
            {"claim": "Burst", "kind": "global-conformance"},
        ]}),
    ));
    assert_eq!(label(&run.item(0)), "incomplete");
    assert_eq!(run.item(0)["record"]["cause"]["limit"], "max_messages");
    assert_eq!(run.item(0)["record"]["max_messages"]["value"], 1);
    assert!(run.item(0)["record"]["max_messages"]["reached"]
        .as_bool()
        .unwrap_or(false));
    assert_eq!(label(&run.item(1)), "refuted");
    assert_eq!(run.item(1)["record"]["max_messages"]["value"], 2);
    assert!(!run.item(1)["record"]["max_messages"]["reached"]
        .as_bool()
        .unwrap_or(true));
    assert_eq!(run.item(2)["record"]["max_messages"]["value"], 4);
    assert!(!run.item(2)["record"]["max_messages"]["reached"]
        .as_bool()
        .unwrap_or(true));
}

/// FR-225-AC-6 (TC-2986): the message bound applies to each channel
/// independently; one queued message on each of two channels fits a bound
/// of one per channel.
#[trace("TC-2986", "FR-225-AC-6")]
#[test]
fn max_messages_does_not_sum_occupancy_across_channels() {
    let body = "record Ack { ok: Boolean; }\n\
        protocol Separate using pp over (k: M::Core) on origin {\n\
        role Buyer on M::Cell;\nrole Seller on M::Cell;\n\
        channel First from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 2 overflow reject;\n\
        channel Second from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 2 overflow reject;\n\
        run parallel Both { branch left sequence L { send A via First as (a: Ack) { true }; receive AReceived via First of A as (ar: Ack) { true }; } \
        branch right sequence R { send B via Second as (b: Ack) { true }; receive BReceived via Second of B as (br: Ack) { true }; } } join all [left, right];\n\
        finish Done as (zz: Boolean) { true };\n}\n";
    let ws = Workspace::new("protocol-per-channel-message-bound");
    let run = analyze(&litmus_request(
        &ws,
        body,
        json!({"items": [{"claim": "Separate", "kind": "global-conformance",
            "temporal": {"limits": {"max_messages": 1}}}]}),
    ));
    let item = run.item(0);
    assert_eq!(label(&item), "proved", "{item}");
}
