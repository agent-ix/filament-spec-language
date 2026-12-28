// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-960 to FR-964 (TC-2700, TC-2701, TC-2703, TC-2704): a run call names
//! the backends of its requirement items, `command::run` and plain
//! `command::run` settle them, and the run outcome reports them.

use fsl_semantics::check::capability_wire;
use std::path::{Path, PathBuf};

use fsl_command::command;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex};

use crate::negotiation::Fr290;
use ix_trace_rs::trace;
use serde_json::{json, Value};

const SQ: &str = "language \"ix:native\" edition \"1-draft\";\n\
    profile v = \"filament.value.complete/v1\";\n\
    function sq using v(x: Int[0, 9]): Integer pure { (x + 1) * (x + 1) }\n\
    function Even using v(n: Integer): Boolean pure { n * 2 - n = n }\n\
    function seven using v(): Int[0, 9] pure { 7 }\n";

const PROVIDER: &str = "fsl.test-recording-provider";

fn source() -> Value {
    json!({"file": "unit.native", "authority": "agent-ix", "identity": "test:requirements",
        "document": "Requirements", "formal_revision": 1})
}

/// A native-run/1 request calling `function` with `arguments` and, when
/// given, `requirements`.
fn write(
    directory: &Path,
    function: &str,
    arguments: Value,
    requirements: Option<Value>,
) -> PathBuf {
    std::fs::write(directory.join("unit.native"), SQ).unwrap();
    let mut call = json!({"function": function, "arguments": arguments});
    if let Some(requirements) = requirements {
        call["requirements"] = requirements;
    }
    let request = json!({"format": "native-run/1",
        "request": {"models": [], "program": {"source": source()}, "call": call}});
    let path = directory.join("run.json");
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    path
}

fn sq(directory: &Path, requirements: Option<Value>) -> PathBuf {
    write(
        directory,
        "sq",
        json!([{"parameter": "x", "value": {"type":"integer","value":"3"}}]),
        requirements,
    )
}

/// The `spine-run-result/1` document of a run that completed, and its
/// `execute` outcome document.
fn documents(result: &command::RunResult) -> (Value, Value) {
    let value: Value = serde_json::from_str(&result.value.to_string()).expect("a JSON result");
    let outcome = result
        .outcome
        .as_ref()
        .map(|document| {
            serde_json::from_slice(
                &fsl_command::outcome_format::outcome_document_bytes(document)
                    .expect("the outcome serializes"),
            )
            .expect("one JSON document")
        })
        .unwrap_or(Value::Null);
    (value, outcome)
}

fn compile_handoff(directory: &Path) -> Vec<u8> {
    compile_handoff_unit(directory, SQ)
}

fn compile_handoff_unit(directory: &Path, unit: &str) -> Vec<u8> {
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let request = json!({"format":"native-compile/1", "request": {
        "models": [], "program": {"source": source()},
        "handoff": {"directory":"handoff", "package_name":"test:requirements",
            "native_join": {"storage":1_u64 << 24}}
    }});
    let path = directory.join("compile.json");
    std::fs::write(&path, request.to_string()).unwrap();
    command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the requirement package emits")
}

fn entries(document: &Value) -> Vec<Value> {
    document["requirements"]
        .as_array()
        .cloned()
        .unwrap_or_else(|| panic!("a `requirements` member: {document}"))
}

/// The `execute` document with FR-963 requirement items (FR-621 item spelling,
/// no top-level item `result`) validates against the published schema
/// (FR-286-AC-31).
fn assert_execute_document_valid(document: &Value) {
    let schema: Value = serde_json::from_str(fsl_replay::outcome::OUTCOME_SCHEMA_1).unwrap();
    let compiled = jsonschema::JSONSchema::options()
        .with_draft(jsonschema::Draft::Draft202012)
        .compile(&schema)
        .expect("schema compiles");
    let result = compiled.validate(document);
    if let Err(errors) = result {
        let errors: Vec<String> = errors
            .map(|error| format!("{error} at {}", error.instance_path))
            .collect();
        panic!("the execute document fails the published schema: {errors:?}\n{document}");
    }
}

#[test]
#[trace("FR-100-AC-12", "FR-276-AC-4", "FR-963-AC-1")]
fn a_required_call_stopped_at_publication_uses_the_closed_cancelled_error_and_retains_items() {
    use command::{DeadlineCheckpoint, RunRequest};
    use filament_exact::{Cancel, CancelCause};
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;

    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({})));
    let run = |expire: bool| {
        let reached = Arc::new(AtomicBool::new(false));
        let observed = reached.clone();
        let cancel = Cancel::new();
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.cancel = Some(&cancel);
        request.limits.deadline_ms = Some(100);
        let result = command::run_with_test_clock(
            &mut request,
            Arc::new(move |checkpoint| {
                if checkpoint == DeadlineCheckpoint::RunPublication {
                    observed.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                    100
                } else {
                    0
                })
            }),
        );
        assert!(
            reached.load(Ordering::Relaxed),
            "the call and its requirements reached publication"
        );
        assert_eq!(cancel.cause(), expire.then_some(CancelCause::Deadline));
        result
    };
    let control = run(false).unwrap();
    let (_, completed) = documents(&control);
    assert_eq!(control.exit_code, 0);
    assert_eq!(completed["items"].as_array().unwrap().len(), 3);

    let stopped = run(true).expect_err("the cancelled call must not publish a spine-run-result");
    assert_eq!(stopped.category().exit_code(), 22);
    let envelope = stopped.value().unwrap();
    assert_eq!(envelope["code"], "cancelled", "{envelope}");
    assert_eq!(envelope["cause"], "deadline", "{envelope}");
    assert!(matches!(
        fsl_replay::spine::read_native_run_result(&serde_json::to_vec(&envelope).unwrap()).unwrap(),
        fsl_replay::spine::NativeRunResult::CommandError(_)
    ));

    let retained = stopped
        .requirements()
        .expect("the already-settled requirements remain typed");
    assert_eq!(retained.records.len(), 3);
    assert!(retained
        .records
        .iter()
        .all(|record| record.value().category().exit_code() == 0));
    let document = stopped.outcome_document();
    let bytes = fsl_command::outcome_format::outcome_document_bytes(&document).unwrap();
    let outcome: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(outcome["category"], "incomplete", "{outcome}");
    assert_eq!(outcome["diagnostics"][0]["cause"], "deadline", "{outcome}");
    assert!(outcome["result"].is_null(), "{outcome}");
    assert_eq!(outcome["items"], completed["items"]);
    assert_eq!(outcome["registry"], completed["registry"]);
    assert_execute_document_valid(&outcome);
    fsl_replay::read_outcome_document(&bytes)
        .expect("the cancelled outcome has the existing closed lifecycle shape");
}

fn assert_stopped_call(error: &command::RunError, cause: &str, item_count: usize) {
    assert_eq!(error.category().exit_code(), 22, "{error:?}");
    let refusal = error.value().unwrap();
    assert_eq!(refusal["code"], "cancelled", "{refusal}");
    assert_eq!(refusal["cause"], cause, "{refusal}");
    let bytes =
        fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document()).unwrap();
    let outcome: Value = serde_json::from_slice(&bytes).unwrap();
    assert_eq!(outcome["category"], "incomplete", "{outcome}");
    assert_eq!(outcome["diagnostics"][0]["cause"], cause, "{outcome}");
    assert_eq!(outcome["result"], Value::Null, "{outcome}");
    let items = outcome["items"].as_array().map_or(&[][..], Vec::as_slice);
    assert_eq!(items.len(), item_count, "{outcome}");
    if item_count == 0 {
        assert!(error.requirements().is_none(), "{error:?}");
        assert!(error.sources().is_empty());
    } else {
        assert_eq!(error.requirements().unwrap().records.len(), item_count);
        for item in items {
            assert_eq!(item["record"]["result"], "incomplete", "{item}");
            assert_eq!(
                item["record"]["cause"],
                json!({"kind": "cancelled", "source": cause}),
                "{item}"
            );
        }
    }
    assert_execute_document_valid(&outcome);
}

#[test]
#[trace("FR-296-AC-8", "FR-296-AC-9", "FR-961-AC-5")]
fn a_stopped_call_classifies_the_retained_request_after_file_replacement() {
    use filament_exact::{Cancel, CancelCause};
    use fsl_analyze::provider::ProviderVerdict;

    let directory = tempfile::tempdir().unwrap();
    let requirements = || Some(json!({"backend": PROVIDER}));
    for (before, after, item_count) in [(None, requirements(), 0), (requirements(), None, 3)] {
        let path = sq(directory.path(), before);
        let cancel = Cancel::new();
        let selection = command::preflight_execution(
            fsl_replay::ExecutionBackendChoice::Interpreter,
            &path,
            command::RunLimits::default(),
            &cancel,
        )
        .unwrap();
        assert_eq!(sq(directory.path(), after), path);
        cancel.cancel(CancelCause::Requested);
        let seen = Arc::new(Mutex::new(Seen::default()));
        let mut negotiator = Counting {
            negotiations: AtomicUsize::new(0),
        };
        let mut request = command::RunRequest::new(&path, &mut negotiator);
        request.execution = Some(selection.execution());
        request.providers = vec![recording_provider(&seen, ProviderVerdict::Proved)];
        let error = command::run(&mut request).unwrap_err();
        assert_stopped_call(&error, "requested", item_count);
        assert_eq!(seen.lock().unwrap().settle_calls, 0);
        assert_eq!(negotiator.negotiations.load(Ordering::Relaxed), 0);
    }
}

#[test]
#[trace("FR-296-AC-9", "FR-961-AC-5")]
fn an_intake_deadline_does_not_admit_a_required_call() {
    use command::{DeadlineCheckpoint, RunRequest};
    use filament_exact::{Cancel, CancelCause};
    use fsl_analyze::provider::ProviderVerdict;
    use std::time::Duration;

    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({"backend": PROVIDER})));
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Deadline);
    let seen = Arc::new(Mutex::new(Seen::default()));
    let mut negotiator = Counting {
        negotiations: AtomicUsize::new(0),
    };
    let mut request = RunRequest::new(&path, &mut negotiator);
    request.cancel = Some(&cancel);
    request.providers = vec![recording_provider(&seen, ProviderVerdict::Proved)];
    let error = command::run_with_test_clock(
        &mut request,
        Arc::new(|checkpoint| {
            assert_ne!(checkpoint, DeadlineCheckpoint::RunRequiredCallAdmission);
            Duration::ZERO
        }),
    )
    .unwrap_err();
    assert_stopped_call(&error, "deadline", 0);
    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    assert_eq!(seen.lock().unwrap().settle_calls, 0);
    assert_eq!(negotiator.negotiations.load(Ordering::Relaxed), 0);
}

#[test]
#[trace("FR-296-AC-9", "FR-961-AC-4", "FR-961-AC-5", "FR-961-AC-6")]
fn a_requested_call_keeps_its_first_stop_across_item_admission() {
    use command::{DeadlineCheckpoint, RunRequest};
    use filament_exact::{Cancel, CancelCause};
    use fsl_analyze::provider::ProviderVerdict;
    use fsl_foundation::Setting;
    use std::sync::atomic::AtomicBool;
    use std::time::Duration;

    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({"backend": PROVIDER})));
    let mut authored: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    authored["request"]["deadline_ms"] = json!(100);
    std::fs::write(&path, authored.to_string()).unwrap();
    let settings = std::collections::BTreeMap::from([(Setting::S1Nodes, 1)]);
    let run = |expire, limit_compile| {
        let cancel = Cancel::new();
        cancel.cancel(CancelCause::Requested);
        let seen = Arc::new(Mutex::new(Seen::default()));
        let mut negotiator = Counting {
            negotiations: AtomicUsize::new(0),
        };
        let mut request = RunRequest::new(&path, &mut negotiator);
        request.cancel = Some(&cancel);
        request.limits.deadline_ms = Some(160);
        request.providers = vec![recording_provider(&seen, ProviderVerdict::Proved)];
        if limit_compile {
            request.overrides.limits = Some(&settings);
        }
        let intake = Arc::new(AtomicUsize::new(0));
        let samples = intake.clone();
        let reached = Arc::new(AtomicBool::new(false));
        let observed = reached.clone();
        let error = command::run_with_test_clock(
            &mut request,
            Arc::new(move |checkpoint| {
                if checkpoint == DeadlineCheckpoint::Intake {
                    let prior = samples.fetch_add(1, Ordering::Relaxed);
                    return Duration::from_millis(if prior == 0 { 10 } else { 40 });
                }
                if checkpoint == DeadlineCheckpoint::RunRequiredCallAdmission {
                    observed.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                    110
                } else {
                    40
                })
            }),
        )
        .unwrap_err();
        assert_eq!(intake.load(Ordering::Relaxed), 1);
        assert!(
            reached.load(Ordering::Relaxed),
            "the call reached admission"
        );
        assert_eq!(cancel.cause(), Some(CancelCause::Requested));
        assert_eq!(seen.lock().unwrap().settle_calls, 0);
        assert_eq!(negotiator.negotiations.load(Ordering::Relaxed), 0);
        error
    };

    assert_stopped_call(&run(false, false), "requested", 3);
    assert_stopped_call(&run(true, false), "requested", 0);
    let limited = run(false, true);
    assert_eq!(limited.category().exit_code(), 22);
    assert!(limited.requirements().is_none());
    let refusal = limited.value().unwrap();
    assert_eq!(refusal["code"], "stage_limit_exceeded", "{refusal}");
    let command::RunCause::Spine(failure) = &limited.cause else {
        panic!("the source compile owns this limit: {limited:?}");
    };
    let limit = failure.refusal.limit().unwrap();
    assert_eq!(limit.setting(), Setting::S1Nodes);
    assert_eq!(limit.configured_bound(), 1);
}

/// FR-960-AC-1, FR-960-AC-2, FR-960-AC-4, FR-963-AC-1, FR-963-AC-3,
/// FR-963-AC-4: `call.requirements` asks for settlement and names each
/// item's backend; the three outcome forms report the items.
#[trace("TC-2700", "FR-960-AC-1")]
#[trace("TC-2700", "FR-960-AC-2")]
#[trace("TC-2700", "FR-960-AC-4")]
#[trace("TC-2703", "FR-963-AC-1")]
#[trace("TC-2703", "FR-963-AC-3")]
#[trace("TC-2703", "FR-963-AC-4")]
#[trace("TC-3110", "FR-286-AC-31")]
#[test]
fn a_run_call_names_the_backend_of_its_requirement_items() {
    let directory = tempfile::tempdir().unwrap();
    // Settlement asked for, no backend named: three items on value-checker.
    let result = command::run(&mut fsl_command::command::RunRequest::new(
        &sq(directory.path(), Some(json!({}))),
        &mut Fr290,
    ))
    .expect("the run completes");
    let (value, outcome) = documents(&result);
    assert_eq!(
        value["outcome"],
        json!({"kind": "completed", "value": {"type":"integer", "value":"16"}})
    );
    let items = entries(&value);
    assert_eq!(items.len(), 3, "{value}");
    for item in &items {
        assert_eq!(item["claim_name"], "sq", "{item}");
        assert!(item["request"].get("backend").is_none(), "{item}");
        assert_eq!(
            item["request"]["candidates"]["backends"],
            json!(["value-checker"]),
            "{item}"
        );
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["backend"], "value-checker", "{item}");
    }
    assert!(
        value["registry"].as_array().is_some_and(|r| !r.is_empty()),
        "{value}"
    );
    assert_eq!(
        outcome["items"],
        json!(items),
        "the execute items equal the entries"
    );
    assert_execute_document_valid(&outcome);
    assert_eq!(result.exit_code, 0);
    let first_claim = items[0]["request"]["claim"].clone();

    // The call-level backend names value-checker for every item.
    let named = documents(
        &command::run(&mut fsl_command::command::RunRequest::new(
            &sq(directory.path(), Some(json!({"backend": "value-checker"}))),
            &mut Fr290,
        ))
        .unwrap(),
    )
    .0;
    for item in entries(&named) {
        assert_eq!(item["request"]["backend"], "value-checker", "{item}");
    }

    // An unregistered backend settles each item unknown-backend; a per-item
    // entry naming value-checker settles its item there.
    let absent = command::run(&mut fsl_command::command::RunRequest::new(&sq(
        directory.path(),
        Some(json!({"backend": "fsl.absent", "items": [{"claim": first_claim, "backend": "value-checker"}]})),
    ), &mut Fr290))
    .unwrap();
    assert_eq!(absent.exit_code, 20, "category refusal");
    let absent_items = entries(&documents(&absent).0);
    assert_eq!(
        absent_items[0]["record"]["backend"], "value-checker",
        "{}",
        absent_items[0]
    );
    assert_eq!(absent_items[0]["request"]["backend"], "value-checker");
    for item in &absent_items[1..] {
        assert!(item.to_string().contains("unknown-backend"), "{item}");
        assert!(item["record"].get("backend").is_none(), "{item}");
        assert!(item["record"].get("cause").is_none(), "{item}");
    }
    assert_eq!(
        documents(&absent).0["outcome"]["kind"],
        "completed",
        "the call's value is unchanged"
    );

    // An unpublished option refuses each item and leaves the value.
    let option = documents(
        &command::run(&mut fsl_command::command::RunRequest::new(
            &sq(
                directory.path(),
                Some(json!({"backend": "value-checker", "options": {"unknown": "1"}})),
            ),
            &mut Fr290,
        ))
        .unwrap(),
    )
    .0;
    for item in entries(&option) {
        let text = item.to_string();
        assert!(text.contains("invalid_capability"), "{item}");
        assert!(text.contains("unknown-option"), "{item}");
        assert!(!text.contains("invalid_runtime_input"), "{item}");
        assert!(
            item["record"].get("result").is_none(),
            "an invalid-request record: {item}"
        );
    }

    // Without `requirements`, no member and no items.
    let plain = command::run(&mut fsl_command::command::RunRequest::new(
        &write(directory.path(), "seven", json!([]), None),
        &mut Fr290,
    ))
    .unwrap();
    let (value, outcome) = documents(&plain);
    assert!(
        value.get("requirements").is_none() && value.get("registry").is_none(),
        "{value}"
    );
    assert_eq!(outcome["items"], json!([]));
}

/// FR-960-AC-3: malformed `requirements` refuse at stage `request`, and a
/// claim of no item of the call at stage `call` with `missing_declaration`.
#[trace("TC-2700", "FR-960-AC-3")]
#[test]
fn malformed_requirements_refuse_before_the_call() {
    let directory = tempfile::tempdir().unwrap();
    let claim = json!({"node": {"package": "x", "path": [], "ordinal": 0}, "occurrence": 0});
    for (requirements, pointer) in [
        (json!([]), "/call/requirements"),
        (json!({"backend": ""}), "/call/requirements/backend"),
        (json!({"options": {"k": "v"}}), "/call/requirements/options"),
        (
            json!({"backend": "value-checker", "options": {"k": 1}}),
            "/call/requirements/options/k",
        ),
        (json!({"extra": 1}), "/call/requirements/extra"),
        (json!({"items": [{}]}), "/call/requirements/items/0"),
        (
            json!({"items": [{"claim": claim}, {"claim": claim}]}),
            "/call/requirements/items/1",
        ),
    ] {
        let error = command::run(&mut fsl_command::command::RunRequest::new(
            &sq(directory.path(), Some(requirements.clone())),
            &mut Fr290,
        ))
        .expect_err("a malformed member refuses");
        let envelope = error.value().expect("refusal envelope");
        assert_eq!(envelope["stage"], "request", "{requirements}: {envelope}");
        assert!(
            envelope.to_string().contains(pointer),
            "{requirements}: {envelope}"
        );
        assert_eq!(error.category().exit_code(), 20);
    }
    let error = command::run(&mut fsl_command::command::RunRequest::new(
        &sq(directory.path(), Some(json!({"items": [{"claim": claim}]}))),
        &mut Fr290,
    ))
    .expect_err("a claim of no item of the call refuses");
    let envelope = error.value().expect("refusal envelope");
    assert_eq!(envelope["stage"], "call", "{envelope}");
    assert!(
        envelope.to_string().contains("missing_declaration"),
        "{envelope}"
    );
}

/// FR-961-AC-2: plain `command::run` settles the items with the linked
/// engines alone: an item named for an unregistered provider settles
/// unknown-backend, and the call's value is unchanged.
#[trace("TC-2701", "FR-961-AC-2")]
#[test]
fn plain_run_settles_with_the_linked_engines_only() {
    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let result = command::run(&mut fsl_command::command::RunRequest::new(
        &request, &mut Fr290,
    ))
    .expect("the run completes");
    let (value, _) = documents(&result);
    assert_eq!(
        value["outcome"],
        json!({"kind": "completed", "value": {"type":"boolean", "value":true}})
    );
    let items = entries(&value);
    assert!(!items.is_empty(), "Even has requirement items: {value}");
    for item in items {
        assert!(item.to_string().contains("unknown-backend"), "{item}");
        assert!(item.to_string().contains(PROVIDER), "{item}");
    }
}

/// What `command::run` returned and what its recording provider saw.
struct ProviderRun {
    document: Value,
    settle_calls: usize,
    negotiations: usize,
    deadline_ms: u64,
    max_frame_bytes: u64,
    options: Vec<Value>,
}

/// What the recording provider saw: its `settle` calls and the limits of
/// the last request.
#[derive(Debug, Default)]
struct Seen {
    settle_calls: usize,
    deadline_ms: u64,
    max_frame_bytes: u64,
    /// The FR-331 `options` of every request item the provider received.
    options: Vec<Value>,
    requests: Vec<Value>,
    facts: Vec<(
        filament_exact::NodeKey,
        Option<fsl_replay::OccurrenceKey>,
        Vec<fsl_semantics::check::PathGuard>,
    )>,
}

/// A process provider that records each request and answers every item
/// with `verdict`.
#[derive(Debug)]
struct Recording {
    seen: Arc<Mutex<Seen>>,
    verdict: fsl_analyze::provider::ProviderVerdict,
}

impl fsl_analyze::provider::ExternalProvider for Recording {
    fn settle(
        &self,
        request: &fsl_analyze::provider::ProviderRequest<'_>,
        cancel: &filament_exact::Cancel,
        _output_admission: &mut fsl_foundation::budget::OutputAdmission,
    ) -> Result<
        Vec<fsl_analyze::provider::ProviderAnswer>,
        fsl_foundation::budget::OutputAdmissionFailure,
    > {
        Ok({
            let mut seen = self.seen.lock().expect("the record lock");
            seen.settle_calls += 1;
            seen.deadline_ms = request.deadline_ms();
            seen.max_frame_bytes = request.limits().max_frame_bytes;
            let wire = serde_json::to_value(request).expect("the request serializes");
            seen.requests.push(wire.clone());
            seen.facts.extend(request.items().iter().map(|item| {
                (
                    item.result_bound().clone(),
                    item.conversion_context().cloned(),
                    item.path_condition().to_vec(),
                )
            }));
            seen.options.extend(
                wire["items"]
                    .as_array()
                    .into_iter()
                    .flatten()
                    .map(|item| item.get("options").cloned().unwrap_or(Value::Null)),
            );
            use fsl_analyze::provider::ProviderVerdict;
            let fixture =
                fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
            request
                .items()
                .iter()
                .map(|item| {
                    let verdict = match &self.verdict {
                        ProviderVerdict::Proved => ProviderVerdict::Proved,
                        ProviderVerdict::Refuted { counterexample } => ProviderVerdict::Refuted {
                            counterexample: counterexample
                                .iter()
                                .map(|value| {
                                    value
                                        .checked_copy(fixture.bounds(), fixture.storage())
                                        .expect("the fixture provider's assignment fits")
                                })
                                .collect(),
                        },
                        ProviderVerdict::Failed { limit, cause } => ProviderVerdict::Failed {
                            limit: *limit,
                            cause: *cause,
                        },
                        _ => panic!("the recording provider fixture has no such verdict"),
                    };
                    fsl_analyze::provider::ProviderAnswer::new(item.index(), item.kind(), verdict)
                        .expect("the actual routed item index")
                })
                .collect()
        })
    }
}

/// The recording provider, advertising `value-validity` `unbounded` as a
/// process plugin.
fn recording_provider(
    seen: &Arc<Mutex<Seen>>,
    verdict: fsl_analyze::provider::ProviderVerdict,
) -> fsl_analyze::analyze::Engine {
    publishing_provider(seen, verdict, &[])
}

/// The real run requirement consumer reads scalar records from admitted bytes,
/// retaining guards, bounds, row indices, candidate order and provider requests.
#[trace("FR-940-AC-13", "FR-961-AC-1")]
#[test]
fn package_scalar_requirement_records_equal_the_source_run() {
    use fsl_analyze::provider::ProviderVerdict;
    let unit = "language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\nfunction Guarded using v(x: Int[0, 9], p: Boolean): Integer pure { if p then x + 1 else x * 2 }\nfunction Other using v(x: Int[0, 9]): Integer pure { x + 1 }\n";
    for provider in [false, true] {
        let directory = tempfile::tempdir().unwrap();
        let path = write(
            directory.path(),
            "Guarded",
            json!([
                {"parameter": "x", "value": {"type": "integer", "value": "3"}},
                {"parameter": "p", "value": {"type": "boolean", "value": true}}
            ]),
            Some(json!({"backend": "value-checker"})),
        );
        std::fs::write(directory.path().join("unit.native"), unit).unwrap();
        let seen = Arc::new(Mutex::new(Seen::default()));
        let execute = |path: &Path| {
            if provider {
                command::run(&mut fsl_command::command::RunRequest {
                    providers: vec![recording_provider(&seen, ProviderVerdict::Proved)],
                    options: fsl_analyze::provider::ProviderOptions::default(),
                    cancel: Some(&filament_exact::Cancel::new()),
                    ..fsl_command::command::RunRequest::new(path, &mut Fr290)
                })
                .unwrap()
            } else {
                command::run(&mut fsl_command::command::RunRequest::new(path, &mut Fr290)).unwrap()
            }
        };
        let source_run = execute(&path);
        let source_requests = std::mem::take(&mut seen.lock().unwrap().requests);
        let source_facts = std::mem::take(&mut seen.lock().unwrap().facts);
        assert!(
            source_requests.is_empty(),
            "Guarded's bounded items settle on the linked value-checker"
        );
        assert!(source_facts.is_empty());
        let compile = json!({"format": "native-compile/1", "request": {
            "models": [], "program": {"source": source()},
            "handoff": {"directory": "handoff", "package_name": "test:requirements",
                "native_join": {"storage": 1_u64 << 24}}
        }});
        let compile_path = directory.path().join("compile.json");
        std::fs::write(&compile_path, compile.to_string()).unwrap();
        command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .unwrap();
        let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
        request["request"]
            .as_object_mut()
            .unwrap()
            .remove("program");
        request["request"]["package"] = json!({"directory": "handoff"});
        std::fs::write(&path, request.to_string()).unwrap();
        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        let package = execute(&path);
        let (source_value, source_outcome) = documents(&source_run);
        let (package_value, package_outcome) = documents(&package);
        assert_eq!(
            package_value["requirements"], source_value["requirements"],
            "{package_value}"
        );
        assert_eq!(
            package_value["registry"], source_value["registry"],
            "{package_value}"
        );
        assert_eq!(
            package_value["outcome"], source_value["outcome"],
            "{package_value}"
        );
        assert_eq!(
            package_outcome["items"], source_outcome["items"],
            "{package_outcome}"
        );
        assert_eq!(package.exit_code, source_run.exit_code);
        let items = entries(&package_value);
        assert_eq!(
            items.len(),
            2,
            "only Guarded's two scalar operations: {items:?}"
        );
        assert!(
            items
                .iter()
                .all(|item| item["request"]["claim"]["occurrence"]["role"] == "expression"),
            "{items:?}"
        );
        assert!(
            items.iter().all(|item| {
                item["request"]["candidates"]["backends"] == json!(["value-checker"])
                    && item["record"]["backend"] == "value-checker"
            }),
            "{items:?}"
        );
        let seen = seen.lock().unwrap();
        assert!(seen.requests.is_empty());
        assert!(seen.facts.is_empty());
    }

    // FR-961-AC-1's unbounded Even item is the provider-routed case. Preserve
    // one complete source/package provider request and its requirement facts.
    let directory = tempfile::tempdir().unwrap();
    let path = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type": "integer", "value": "4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let seen = Arc::new(Mutex::new(Seen::default()));
    let mut options = fsl_analyze::provider::ProviderOptions::default();
    options.provider_limits.deadline_ms = 250;
    let execute = |path: &Path| {
        command::run(&mut fsl_command::command::RunRequest {
            providers: vec![recording_provider(&seen, ProviderVerdict::Proved)],
            options,
            cancel: Some(&filament_exact::Cancel::new()),
            ..fsl_command::command::RunRequest::new(path, &mut Fr290)
        })
        .unwrap()
    };
    let source_run = execute(&path);
    let source_requests = std::mem::take(&mut seen.lock().unwrap().requests);
    let source_facts = std::mem::take(&mut seen.lock().unwrap().facts);
    let source_value = documents(&source_run).0;
    let source_items = entries(&source_value);
    assert_eq!(source_requests.len(), 1);
    assert_eq!(
        source_requests[0]["items"].as_array().map(Vec::len),
        Some(source_items.len())
    );
    assert_eq!(source_facts.len(), source_items.len());
    {
        let seen = seen.lock().unwrap();
        assert_eq!(seen.settle_calls, 1);
        assert_eq!(seen.deadline_ms, 250);
    }

    let compile = json!({"format": "native-compile/1", "request": {
        "models": [], "program": {"source": source()},
        "handoff": {"directory": "handoff", "package_name": "test:requirements",
            "native_join": {"storage": 1_u64 << 24}}
    }});
    let compile_path = directory.path().join("compile.json");
    std::fs::write(&compile_path, compile.to_string()).unwrap();
    command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .unwrap();
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    request["request"]["package"] = json!({"directory": "handoff"});
    std::fs::write(&path, request.to_string()).unwrap();
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let package = execute(&path);
    let (package_value, package_outcome) = documents(&package);
    let (_, source_outcome) = documents(&source_run);
    assert_eq!(package_value["requirements"], source_value["requirements"]);
    assert_eq!(package_value["registry"], source_value["registry"]);
    assert_eq!(package_value["outcome"], source_value["outcome"]);
    assert_eq!(package_outcome["items"], source_outcome["items"]);
    assert_eq!(package.exit_code, source_run.exit_code);
    let package_items = entries(&package_value);
    let seen = seen.lock().unwrap();
    assert_eq!(seen.requests, source_requests);
    assert_eq!(seen.requests.len(), 1);
    assert_eq!(seen.settle_calls, 2);
    assert_eq!(seen.deadline_ms, 250);
    assert_eq!(
        seen.requests[0]["items"].as_array().map(Vec::len),
        Some(package_items.len())
    );
    assert_eq!(seen.facts, source_facts);
    assert_eq!(seen.facts.len(), package_items.len());

    // FR-961-AC-5: a checked package call whose handle is already cancelled
    // settles the same items and is not evaluated.
    let cancel = filament_exact::Cancel::new();
    cancel.cancel(filament_exact::CancelCause::Requested);
    let stopped_seen = Arc::new(Mutex::new(Seen::default()));
    let stopped = command::run(&mut fsl_command::command::RunRequest {
        providers: vec![recording_provider(&stopped_seen, ProviderVerdict::Proved)],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&path, &mut Fr290)
    })
    .expect_err("a stopped call publishes no value");
    assert_eq!(stopped.category().exit_code(), 22);
    let retained = stopped.requirements().expect("the settled items");
    assert_eq!(retained.records.len(), package_items.len());
    assert!(retained
        .records
        .iter()
        .all(|record| record.value().category().exit_code() == 22));
    assert_eq!(stopped_seen.lock().unwrap().settle_calls, 0);
}

/// Held aliases retain per-item selection and diagnostics; invalid calls
/// refuse before any external provider receives requirement work.
#[trace("FR-940-AC-13", "FR-961-AC-1", "FR-960-AC-4")]
#[test]
fn package_scalar_held_claims_and_bad_calls_preserve_admission() {
    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({})));
    let baseline = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .unwrap();
    let held = entries(&documents(&baseline).0)[0]["request"]["claim"].clone();
    let bytes = compile_handoff(directory.path());
    let graph = crate::read_wire_graph(&bytes);
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let mut structural = held.clone();
    structural["node"] = graph
        .structural_value_bounded(&held["node"], context.bounds(), context.storage())
        .expect("the held claim resolves to its structural form");
    assert_ne!(structural, held, "the fixture must exercise a held operand");
    let original: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    let paired = |call: Value, provider: bool| {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let run = |path: &Path| {
            if provider {
                command::run(&mut fsl_command::command::RunRequest {
                    providers: vec![recording_provider(
                        &seen,
                        fsl_analyze::provider::ProviderVerdict::Proved,
                    )],
                    options: fsl_analyze::provider::ProviderOptions::default(),
                    cancel: Some(&filament_exact::Cancel::new()),
                    ..fsl_command::command::RunRequest::new(path, &mut Fr290)
                })
            } else {
                command::run(&mut fsl_command::command::RunRequest::new(path, &mut Fr290))
            }
        };
        let mut request = original.clone();
        request["request"]["call"] = call;
        std::fs::write(directory.path().join("unit.native"), SQ).unwrap();
        std::fs::write(&path, request.to_string()).unwrap();
        let source_run = run(&path);
        request["request"]
            .as_object_mut()
            .unwrap()
            .remove("program");
        request["request"]["package"] = json!({"directory":"handoff"});
        std::fs::write(&path, request.to_string()).unwrap();
        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        let package_run = run(&path);
        let provider_calls = seen.lock().unwrap().settle_calls;
        (source_run, package_run, provider_calls)
    };
    for claim in [&held, &structural] {
        let mut call = original["request"]["call"].clone();
        call["requirements"] = json!({"backend":"missing-backend", "items":[{"claim":claim,"backend":"value-checker"}]});
        let (source_run, package_run, _) = paired(call, false);
        let source_run = source_run.unwrap();
        let package_run = package_run.unwrap();
        assert_eq!(
            documents(&package_run).0["requirements"],
            documents(&source_run).0["requirements"]
        );
        assert_eq!(package_run.exit_code, source_run.exit_code);
    }
    let mut invalid = held.clone();
    let segment = invalid["node"]["path"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|segment| segment.get("node").is_some())
        .unwrap();
    segment["node"] = json!(u64::MAX);
    for (requirements, expected_pointer) in [
        (
            json!({"items":[{"claim":held},{"claim":structural}]}),
            "/call/requirements/items/1",
        ),
        (
            json!({"items":[{"claim":invalid}]}),
            "/call/requirements/items/0/claim/node/path/",
        ),
    ] {
        let mut call = original["request"]["call"].clone();
        call["requirements"] = requirements;
        let (source_run, package_run, calls) = paired(call, true);
        let source_error = source_run.expect_err("source rejects malformed claim");
        let package_error = package_run.expect_err("package rejects malformed claim");
        assert_eq!(package_error.cause.code(), source_error.cause.code());
        let command::RunCause::ClauseRequest {
            member: source_member,
            ..
        } = &source_error.cause
        else {
            panic!("{source_error}")
        };
        let command::RunCause::ClauseRequest {
            member: package_member,
            ..
        } = &package_error.cause
        else {
            panic!("{package_error}")
        };
        assert_eq!(package_member, source_member);
        assert!(package_member.starts_with(expected_pointer));
        assert_eq!(calls, 0);
    }
    for (function, arguments) in [
        ("Missing", json!([])),
        (
            "sq",
            json!([{"parameter":"x","value":{"type":"boolean","value":true}}]),
        ),
    ] {
        let call = json!({"function":function, "arguments":arguments, "requirements":{"backend":PROVIDER}});
        let (source_run, package_run, calls) = paired(call, true);
        let source_error = source_run.expect_err("source rejects the call");
        let package_error = package_run.expect_err("package rejects the call");
        assert_eq!(
            package_error.cause.code(),
            source_error.cause.code(),
            "{package_error}"
        );
        assert_eq!(
            package_error.category().exit_code(),
            source_error.category().exit_code()
        );
        assert_eq!(calls, 0, "no provider sees a call that did not admit");
    }
}

/// Genuine scalar records settle through the provider as on the source
/// route; malformed calls and held claims still refuse before provider work.
#[trace("FR-940-AC-13", "FR-961-AC-1")]
#[test]
fn package_scalar_records_preserve_provider_parity_and_admission() {
    let directory = tempfile::tempdir().unwrap();
    let path = write(
        directory.path(),
        "Even",
        json!([{"parameter":"n", "value":{"type":"integer", "value":"3"}}]),
        Some(json!({"backend":PROVIDER})),
    );
    let seen = Arc::new(Mutex::new(Seen::default()));
    let run = |path: &Path| {
        command::run(&mut fsl_command::command::RunRequest {
            providers: vec![recording_provider(
                &seen,
                fsl_analyze::provider::ProviderVerdict::Proved,
            )],
            options: fsl_analyze::provider::ProviderOptions::default(),
            cancel: Some(&filament_exact::Cancel::new()),
            ..fsl_command::command::RunRequest::new(path, &mut Fr290)
        })
    };
    let source_run = run(&path).expect("the source settles its scalar records");
    let source_seen = std::mem::take(&mut *seen.lock().unwrap());
    assert_eq!(entries(&documents(&source_run).0).len(), 3);
    assert_eq!(source_seen.settle_calls, 1);
    assert_eq!(source_seen.facts.len(), 3);
    let bytes = compile_handoff(directory.path());
    let artifact: Value = serde_json::from_slice(&bytes).unwrap();
    let scalar_rows: Vec<_> = artifact["requirement_items"]
        .as_array()
        .expect("emission carries its requirement rows")
        .iter()
        .filter(|row| row["kind"] == "value-validity")
        .collect();
    assert!(!scalar_rows.is_empty());
    assert!(scalar_rows.iter().all(|row| row["record"].is_object()));
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]
        .as_object_mut()
        .unwrap()
        .remove("program");
    request["request"]["package"] = json!({"directory":"handoff"});
    request["request"]["call"]["requirements"] = json!({"backend":PROVIDER});
    std::fs::write(&path, request.to_string()).unwrap();
    std::fs::remove_file(directory.path().join("unit.native")).unwrap();
    let package_run = run(&path).expect("the package settles its emitted scalar records");
    let package_seen = std::mem::take(&mut *seen.lock().unwrap());
    let (source_value, source_outcome) = documents(&source_run);
    let (package_value, package_outcome) = documents(&package_run);
    assert_eq!(
        package_value["requirements"], source_value["requirements"],
        "{package_value}"
    );
    assert_eq!(package_value["registry"], source_value["registry"]);
    assert_eq!(package_value["outcome"], source_value["outcome"]);
    assert_eq!(package_outcome["items"], source_outcome["items"]);
    assert_eq!(package_run.exit_code, source_run.exit_code);
    assert_eq!(package_seen.settle_calls, source_seen.settle_calls);
    assert_eq!(package_seen.requests, source_seen.requests);
    assert_eq!(package_seen.facts, source_seen.facts);
    assert_eq!(
        seen.lock().unwrap().settle_calls,
        0,
        "the malformed-call controls begin with no provider work"
    );
    let held = entries(&documents(&source_run).0)[0]["request"]["claim"].clone();
    let graph = crate::read_wire_graph(&bytes);
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let mut structural = held.clone();
    structural["node"] = graph
        .structural_value_bounded(&held["node"], context.bounds(), context.storage())
        .expect("the held claim resolves to its structural form");
    assert_ne!(held, structural);
    let mut invalid = held.clone();
    invalid["node"]["path"]
        .as_array_mut()
        .unwrap()
        .iter_mut()
        .find(|segment| segment.get("node").is_some())
        .unwrap()["node"] = json!(u64::MAX);
    let mut duplicate_call = request["request"]["call"].clone();
    duplicate_call["requirements"] = json!({"items":[{"claim":held},{"claim":structural}]});
    let mut invalid_call = request["request"]["call"].clone();
    invalid_call["requirements"] = json!({"items":[{"claim":invalid}]});
    for (call, pointer) in [
        (
            json!({"function":"Missing","arguments":[],"requirements":{"backend":PROVIDER}}),
            None,
        ),
        (
            json!({"function":"sq","arguments":[{"parameter":"x","value":{"type":"boolean","value":true}}],"requirements":{"backend":PROVIDER}}),
            None,
        ),
        (duplicate_call, Some("/call/requirements/items/1")),
        (
            invalid_call,
            Some("/call/requirements/items/0/claim/node/path/"),
        ),
    ] {
        request["request"]["call"] = call;
        let run = |path: &Path| {
            command::run(&mut fsl_command::command::RunRequest {
                providers: vec![recording_provider(
                    &seen,
                    fsl_analyze::provider::ProviderVerdict::Proved,
                )],
                options: fsl_analyze::provider::ProviderOptions::default(),
                cancel: Some(&filament_exact::Cancel::new()),
                ..fsl_command::command::RunRequest::new(path, &mut Fr290)
            })
        };
        let mut source_request = request.clone();
        source_request["request"]
            .as_object_mut()
            .unwrap()
            .remove("package");
        source_request["request"]["program"] = json!({"source":source()});
        std::fs::write(directory.path().join("unit.native"), SQ).unwrap();
        std::fs::write(&path, source_request.to_string()).unwrap();
        let source_error = run(&path).expect_err("the Source call does not admit");
        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        std::fs::write(&path, request.to_string()).unwrap();
        let package_error = run(&path).expect_err("the package call does not admit");
        assert_eq!(
            package_error.cause.code(),
            source_error.cause.code(),
            "{package_error}"
        );
        assert_eq!(
            package_error.category().exit_code(),
            source_error.category().exit_code()
        );
        if let Some(pointer) = pointer {
            let command::RunCause::ClauseRequest {
                member: source_member,
                ..
            } = &source_error.cause
            else {
                panic!("{source_error}")
            };
            let command::RunCause::ClauseRequest {
                member: package_member,
                ..
            } = &package_error.cause
            else {
                panic!("{package_error}")
            };
            assert_eq!(package_member, source_member);
            assert!(package_member.starts_with(pointer));
        }
        assert_eq!(seen.lock().unwrap().settle_calls, 0);
    }
}

/// FR-940-AC-32: call requirements for both cases of a payload-bearing source
/// union settle alike over source and checked-package runs.
#[trace("TC-2958", "FR-940-AC-32")]
#[test]
fn package_call_union_parameter_requirement_items_match_the_source() {
    const UNIT: &str = "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        union Shape { Empty, Circle(Boolean) }\n\
        function isCircle using v(s: Shape): Boolean pure {\
          case s { Empty: false; Circle(payload): payload; }\
        }\
        function shape using v(): Shape pure { Shape::Circle(true) }\
        function emptyShape using v(): Shape pure { Shape::Empty }\n";
    let directory = tempfile::tempdir().unwrap();
    let bytes = compile_handoff_unit(directory.path(), UNIT);
    assert!(!bytes.is_empty());
    let path = directory.path().join("run.json");
    let mut canonical_arguments = Vec::new();
    for function in ["shape", "emptyShape"] {
        let probe_request = json!({"format":"native-run/1", "request": {
            "models": [], "program":{"source":source()},
            "call":{"function":function, "arguments":[]}
        }});
        std::fs::write(directory.path().join("unit.native"), UNIT).unwrap();
        std::fs::write(&path, probe_request.to_string()).unwrap();
        let probe = command::run(&mut fsl_command::command::RunRequest::new(
            &path, &mut Fr290,
        ))
        .expect("source union value establishes its canonical argument form");
        let (probe_value, _) = documents(&probe);
        canonical_arguments.push(probe_value["outcome"]["value"].clone());
    }
    for (argument, expected) in canonical_arguments.into_iter().zip([true, false]) {
        let call = json!({"function":"isCircle", "arguments":[
            {"parameter":"s", "value":argument}],
            "requirements":{"backend":PROVIDER}});
        let source_request = json!({"format":"native-run/1", "request": {
            "models": [], "program":{"source":source()}, "call":call
        }});
        std::fs::write(directory.path().join("unit.native"), UNIT).unwrap();
        std::fs::write(&path, source_request.to_string()).unwrap();
        let source_seen = Arc::new(Mutex::new(Seen::default()));
        let source_run = command::run(&mut fsl_command::command::RunRequest { providers: vec![recording_provider(
                &source_seen,
                fsl_analyze::provider::ProviderVerdict::Proved,
            )], options: fsl_analyze::provider::ProviderOptions::default(), cancel: Some(&filament_exact::Cancel::new()), ..fsl_command::command::RunRequest::new(&path, &mut Fr290) })
        .unwrap_or_else(|error| panic!("source call with argument {argument} settles the union parameter's requirement: {error}"));
        let source_arguments = source_request["request"]["call"]["arguments"].clone();
        let mut package_request = source_request;
        package_request["request"]
            .as_object_mut()
            .unwrap()
            .remove("program");
        package_request["request"]["package"] = json!({"directory":"handoff"});
        assert_eq!(
            package_request["request"]["call"]["arguments"],
            source_arguments
        );
        std::fs::write(&path, package_request.to_string()).unwrap();
        std::fs::remove_file(directory.path().join("unit.native")).unwrap();
        let package_seen = Arc::new(Mutex::new(Seen::default()));
        let package_run = command::run(&mut fsl_command::command::RunRequest {
            providers: vec![recording_provider(
                &package_seen,
                fsl_analyze::provider::ProviderVerdict::Proved,
            )],
            options: fsl_analyze::provider::ProviderOptions::default(),
            cancel: Some(&filament_exact::Cancel::new()),
            ..fsl_command::command::RunRequest::new(&path, &mut Fr290)
        })
        .expect("package call settles the union parameter's requirement");
        let (source_value, source_outcome) = documents(&source_run);
        let (package_value, package_outcome) = documents(&package_run);
        assert_eq!(source_run.exit_code, package_run.exit_code);
        assert_eq!(
            source_value["outcome"]["value"],
            json!({"type":"boolean", "value":expected})
        );
        assert_eq!(package_value["requirements"], source_value["requirements"]);
        assert_eq!(package_value["registry"], source_value["registry"]);
        assert_eq!(package_value["outcome"], source_value["outcome"]);
        assert_eq!(package_outcome, source_outcome);
        let source_seen = source_seen.lock().unwrap();
        let package_seen = package_seen.lock().unwrap();
        assert_eq!(package_seen.requests, source_seen.requests);
        assert_eq!(package_seen.facts, source_seen.facts);
    }
}

/// The recording provider whose manifest publishes the option `published`.
fn publishing_provider(
    seen: &Arc<Mutex<Seen>>,
    verdict: fsl_analyze::provider::ProviderVerdict,
    published: &[&str],
) -> fsl_analyze::analyze::Engine {
    use filament_checked::model::capability::Capability;
    let descriptor = fsl_route::descriptor_from_manifest(
        fsl_route::Candidate::new(fsl_foundation::BackendId::new(PROVIDER)),
        fsl_route::ProviderOrigin::Process,
        fsl_route::ProviderParty::ThirdParty,
        vec![(
            Some(capability_wire(Capability::ValueValidity)),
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
    .expect("the descriptor advertises the external value arm")
    .with_options(
        published
            .iter()
            .map(|name| ((*name).to_owned(), "1".to_owned())),
    );
    fsl_analyze::analyze::Engine::external(
        descriptor,
        fsl_analyze::analyze::BackendTool::new("test-provider", "1").expect("a tool"),
        Box::new(Recording {
            seen: Arc::clone(seen),
            verdict,
        }),
    )
    .expect("the descriptor is unbounded")
}

/// FR-290's negotiation, counting the items it negotiates.
struct Counting {
    negotiations: AtomicUsize,
}

impl fsl_analyze::analyze::document::Negotiate for Counting {
    fn negotiate(
        &mut self,
        item: &fsl_analyze::analyze::ClaimItem,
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
        self.negotiations.fetch_add(1, Ordering::SeqCst);
        fsl_analyze::analyze::document::Negotiate::negotiate(
            &mut Fr290, item, candidates, _bounds, _storage, _cancel,
        )
    }
}

/// `fsl_command::command::run` over (request, negotiate, providers,
/// options, cancel)` (FR-961) with a counting negotiator and the recording
/// provider set up as `scenario` says. The document is the run's
/// `spine-run-result/1` document, or its refusal envelope.
fn run_with_providers(request: &Path, scenario: Scenario) -> Option<ProviderRun> {
    use fsl_analyze::provider::ProviderVerdict;
    let seen = Arc::new(Mutex::new(Seen::default()));
    let mut options = fsl_analyze::provider::ProviderOptions::default();
    let cancel = filament_exact::Cancel::new();
    let providers = match scenario {
        Scenario::Limits {
            deadline_ms,
            max_frame_bytes,
        } => {
            options.provider_limits.deadline_ms = deadline_ms;
            options.provider_limits.max_frame_bytes = max_frame_bytes;
            vec![recording_provider(&seen, ProviderVerdict::Proved)]
        }
        Scenario::RepeatedProvider => vec![
            recording_provider(&seen, ProviderVerdict::Proved),
            recording_provider(&seen, ProviderVerdict::Proved),
        ],
        Scenario::UnreproducedRefutation => vec![recording_provider(
            &seen,
            ProviderVerdict::Refuted {
                counterexample: vec![fsl_replay::Value::Integer(
                    fsl_replay_base::test_support::fixture_integer_value(4),
                )],
            },
        )],
        Scenario::FrameFailure => vec![recording_provider(
            &seen,
            ProviderVerdict::Failed {
                limit: fsl_analyze::provider::ProviderLimit::MaxFrameBytes,
                cause: fsl_replay::ToolFailure::FrameLength {
                    limit: 1_048_576,
                    value: 1_048_577,
                },
            },
        )],
        Scenario::TotalBytesFailure => vec![recording_provider(
            &seen,
            ProviderVerdict::Failed {
                limit: fsl_analyze::provider::ProviderLimit::MaxTotalBytes,
                cause: fsl_replay::ToolFailure::TotalBytes {
                    limit: 2_097_152,
                    value: 2_097_153,
                },
            },
        )],
        Scenario::Cancelled => {
            cancel.cancel(filament_exact::CancelCause::Requested);
            vec![recording_provider(&seen, ProviderVerdict::Proved)]
        }
        Scenario::PublishesDepth => vec![publishing_provider(
            &seen,
            ProviderVerdict::Proved,
            &["depth"],
        )],
    };
    let mut negotiate = Counting {
        negotiations: AtomicUsize::new(0),
    };
    let document = match command::run(&mut fsl_command::command::RunRequest {
        providers,
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(request, &mut negotiate)
    }) {
        Ok(result) => documents(&result).0,
        // A call stopped before its value keeps its items on its lifecycle
        // document, not on the refusal envelope.
        Err(error) if error.requirements().is_some() => serde_json::from_slice(
            &fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .expect("a lifecycle document"),
        )
        .expect("one JSON document"),
        Err(error) => error.value().expect("refusal envelope"),
    };
    let seen = seen.lock().expect("the record lock");
    Some(ProviderRun {
        document,
        settle_calls: seen.settle_calls,
        negotiations: negotiate.negotiations.load(Ordering::SeqCst),
        deadline_ms: seen.deadline_ms,
        max_frame_bytes: seen.max_frame_bytes,
        options: seen.options.clone(),
    })
}

/// How the recording provider and the run are set up.
enum Scenario {
    /// One recording provider under these limits.
    Limits {
        deadline_ms: u64,
        max_frame_bytes: u64,
    },
    /// Two providers with one `BackendId`.
    RepeatedProvider,
    /// The provider reports `refuted` at `n = 4`, which the evaluator does not violate.
    UnreproducedRefutation,
    /// The provider reports an oversize transport frame.
    FrameFailure,
    /// The provider reports an oversize transport run total.
    TotalBytesFailure,
    /// The handle is cancelled before the run.
    Cancelled,
    /// The provider's manifest publishes the option `depth`.
    PublishesDepth,
}

/// FR-1052 (TC-3240): under `require_certified` a call's provider-proved
/// items, trusted by default, settle `inconclusive`.
#[trace("TC-3240", "FR-1052-AC-10")]
#[test]
fn require_certified_withholds_a_call_s_trusted_items() {
    let directory = tempfile::tempdir().unwrap();
    let path = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let default = run_with_providers(
        &path,
        Scenario::Limits {
            deadline_ms: 250,
            max_frame_bytes: 1_048_576,
        },
    )
    .expect("the run-side provider entry");
    let defaults = entries(&default.document);
    assert!(!defaults.is_empty(), "{}", default.document);
    for item in defaults {
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["certification"], "trusted", "{item}");
    }
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["require_certified"] = json!(true);
    std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
    let run = run_with_providers(
        &path,
        Scenario::Limits {
            deadline_ms: 250,
            max_frame_bytes: 1_048_576,
        },
    )
    .expect("the run-side provider entry");
    let items = entries(&run.document);
    assert!(!items.is_empty(), "{}", run.document);
    for item in items {
        assert_eq!(item["record"]["result"], "inconclusive", "{item}");
        assert_eq!(
            item["record"]["cause"]["kind"], "proof-not-certified",
            "{item}"
        );
        assert!(item["record"].get("certification").is_none(), "{item}");
    }
}

/// FR-961-AC-1, FR-961-AC-3, FR-963-AC-2, FR-964-AC-1, FR-964-AC-2: the run
/// entry negotiates every item, then calls the provider once with every item
/// under the run's limits, and reports each item proved on it.
#[trace("TC-2701", "FR-961-AC-1")]
#[trace("TC-2701", "FR-961-AC-3")]
#[trace("TC-2703", "FR-963-AC-2")]
#[trace("TC-2704", "FR-964-AC-1")]
#[trace("TC-2704", "FR-964-AC-2")]
#[test]
fn run_with_providers_settles_the_call_s_items_after_negotiation() {
    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let run = run_with_providers(
        &request,
        Scenario::Limits {
            deadline_ms: 250,
            max_frame_bytes: 1_048_576,
        },
    )
    .expect("the run-side provider entry");
    let items = entries(&run.document);
    assert_eq!(run.negotiations, items.len(), "one negotiation per item");
    assert_eq!(run.settle_calls, 1, "one request for the one provider");
    assert_eq!(run.deadline_ms, 250);
    assert_eq!(run.max_frame_bytes, 1_048_576);
    assert_eq!(
        run.document["outcome"],
        json!({"kind": "completed", "value": {"type":"boolean", "value":true}})
    );
    for item in items {
        assert_eq!(item["record"]["result"], "proved", "{item}");
        assert_eq!(item["record"]["backend"], PROVIDER, "{item}");
        assert_eq!(item["record"]["certification"], "trusted", "{item}");
    }
    assert!(run.document["registry"].to_string().contains(PROVIDER));

    // Without `requirements`, neither the negotiator nor the provider runs.
    let bare = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        None,
    );
    let run = run_with_providers(
        &bare,
        Scenario::Limits {
            deadline_ms: 250,
            max_frame_bytes: 1_048_576,
        },
    )
    .expect("the run-side provider entry");
    assert_eq!((run.negotiations, run.settle_calls), (0, 0));
}

/// FR-950 / QSL-2375: the provider-backed entry uses caller-selected byte
/// ceilings and applies the same request overrides as plain `run`.
#[trace("TC-2701", "FR-950-AC-5")]
#[test]
fn provider_run_accepts_run_limits_and_request_overrides() {
    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let request_bytes = std::fs::metadata(&request).unwrap().len() as usize;
    let dependent_bytes = std::fs::metadata(directory.path().join("unit.native"))
        .unwrap()
        .len() as usize;
    let limits = command::RunLimits {
        request_bytes,
        dependent_bytes,
        ..command::RunLimits::default()
    };
    let clocks = serde_json::value::RawValue::from_string("{}".to_owned()).unwrap();
    let overrides = command::RequestOverrides {
        clocks: Some(&clocks),
        ..command::RequestOverrides::default()
    };
    let seen = Arc::new(Mutex::new(Seen::default()));
    let options = fsl_analyze::provider::ProviderOptions::default();
    let cancel = filament_exact::Cancel::new();
    let result = command::run(&mut fsl_command::command::RunRequest {
        limits,
        overrides,
        providers: vec![recording_provider(
            &seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect("the exact request and dependent-file ceilings admit the provider run");
    assert_eq!(
        documents(&result).0["outcome"]["value"],
        json!({"type":"boolean", "value":true})
    );
    assert_eq!(seen.lock().unwrap().settle_calls, 1);

    let below_request_size = command::RunLimits {
        request_bytes: request_bytes - 1,
        dependent_bytes,
        ..command::RunLimits::default()
    };
    let error = command::run(&mut fsl_command::command::RunRequest {
        limits: below_request_size,
        overrides,
        providers: vec![recording_provider(
            &seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect_err("the provider run enforces the caller's request byte ceiling");
    assert!(error.to_string().contains("request_bytes"), "{error}");
    assert_eq!(
        seen.lock().unwrap().settle_calls,
        1,
        "refusal sends no request"
    );

    let below_dependent_size = command::RunLimits {
        request_bytes,
        dependent_bytes: dependent_bytes - 1,
        ..command::RunLimits::default()
    };
    let error = command::run(&mut fsl_command::command::RunRequest {
        limits: below_dependent_size,
        overrides,
        providers: vec![recording_provider(
            &seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect_err("the provider run enforces the caller's dependent-file byte ceiling");
    assert!(matches!(
        error.cause,
        command::RunCause::Limit(command::IntakeLimitKind::DependentBytes { maximum })
            if maximum == dependent_bytes - 1
    ));
    assert_eq!(
        seen.lock().unwrap().settle_calls,
        1,
        "a dependent-file limit refusal sends no request"
    );

    let unused_clock = serde_json::value::RawValue::from_string(
        json!({"spare": {"kind": "event_position", "sequence_authority": "spare"}}).to_string(),
    )
    .unwrap();
    let clock_override = command::RequestOverrides {
        clocks: Some(&unused_clock),
        ..command::RequestOverrides::default()
    };
    let error = command::run(&mut fsl_command::command::RunRequest {
        limits,
        overrides: clock_override,
        providers: vec![recording_provider(
            &seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect_err("the non-default clock override is applied to the provider run");
    assert!(
        error
            .to_string()
            .contains("names a clock no temporal declaration uses"),
        "{error}"
    );
    assert_eq!(
        seen.lock().unwrap().settle_calls,
        1,
        "the unused clock refuses before provider settlement"
    );
}

/// FR-961-AC-6: a provider-backed run applies the caller's S1 node limit to
/// compilation, so an incomplete compile settles no requirement items.
#[trace("TC-2701", "FR-961-AC-6")]
#[test]
fn provider_run_applies_s1_node_limit_before_requirement_settlement() {
    use fsl_foundation::Setting;

    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let stage_limits = std::collections::BTreeMap::from([(Setting::S1Nodes, 1)]);
    let overrides = command::RequestOverrides {
        limits: Some(&stage_limits),
        ..command::RequestOverrides::default()
    };
    let limits = command::RunLimits::default();

    let plain_error = command::run(&mut fsl_command::command::RunRequest {
        limits,
        overrides,
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect_err("the caller's S1 node limit prevents compilation");

    let seen = Arc::new(Mutex::new(Seen::default()));
    let mut negotiate = Counting {
        negotiations: AtomicUsize::new(0),
    };
    let options = fsl_analyze::provider::ProviderOptions::default();
    let cancel = filament_exact::Cancel::new();
    let provider_error = command::run(&mut fsl_command::command::RunRequest {
        limits,
        overrides,
        providers: vec![recording_provider(
            &seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut negotiate)
    })
    .expect_err("the provider-backed run applies the caller's S1 node limit");

    assert_eq!(
        provider_error.cause.code(),
        fsl_foundation::Code::StageLimitExceeded
    );
    assert!(provider_error.cause.is_incomplete());
    assert_eq!(provider_error.category().exit_code(), 22);
    let outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&provider_error.outcome_document())
            .unwrap(),
    )
    .unwrap();
    let plain_outcome: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&plain_error.outcome_document())
            .unwrap(),
    )
    .unwrap();
    assert_eq!(
        outcome, plain_outcome,
        "the typed limit outcome matches plain run"
    );
    assert_eq!(outcome["category"], "incomplete");
    assert_eq!(outcome["diagnostics"][0]["code"], "stage_limit_exceeded");
    assert!(outcome["diagnostics"][0].to_string().contains("s1.nodes"));
    assert!(
        outcome["diagnostics"][0]["message"]
            .as_str()
            .is_some_and(|message| message.contains("limit 1 reached")),
        "the typed limit names configured bound 1: {outcome}"
    );
    assert_eq!(negotiate.negotiations.load(Ordering::SeqCst), 0);
    assert_eq!(seen.lock().unwrap().settle_calls, 0);

    let default_limits = std::collections::BTreeMap::new();
    let default_overrides = command::RequestOverrides {
        limits: Some(&default_limits),
        ..command::RequestOverrides::default()
    };
    let default_seen = Arc::new(Mutex::new(Seen::default()));
    let default_result = command::run(&mut fsl_command::command::RunRequest {
        limits,
        overrides: default_overrides,
        providers: vec![recording_provider(
            &default_seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options,
        cancel: Some(&cancel),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect("the provider run with default caller limits settles its items");
    let (default_document, default_outcome) = documents(&default_result);

    let ac1_seen = Arc::new(Mutex::new(Seen::default()));
    let ac1_result = command::run(&mut fsl_command::command::RunRequest {
        providers: vec![recording_provider(
            &ac1_seen,
            fsl_analyze::provider::ProviderVerdict::Proved,
        )],
        options: fsl_analyze::provider::ProviderOptions::default(),
        cancel: Some(&filament_exact::Cancel::new()),
        ..fsl_command::command::RunRequest::new(&request, &mut Fr290)
    })
    .expect("FR-961-AC-1 result");
    let (ac1_document, ac1_outcome) = documents(&ac1_result);
    assert_eq!(
        default_document, ac1_document,
        "the default-limit result equals AC-1"
    );
    assert_eq!(
        default_outcome, ac1_outcome,
        "the default-limit outcome equals AC-1"
    );
    assert_eq!(
        default_seen.lock().unwrap().settle_calls,
        1,
        "the default-bound provider run settles every item"
    );
}

/// FR-961-AC-4, FR-961-AC-5: negative cases of the run-side entry: a repeated
/// provider identity, a refused compile, a counterexample replay does not
/// reproduce, and a cancelled handle.
#[trace("TC-2701", "FR-961-AC-4")]
#[trace("TC-2701", "FR-961-AC-5")]
#[test]
fn run_with_providers_refuses_and_settles_the_negative_cases() {
    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let repeated =
        run_with_providers(&request, Scenario::RepeatedProvider).expect("the run-side entry");
    assert!(
        repeated.document.to_string().contains("providers"),
        "a repeated BackendId refuses naming `providers`: {}",
        repeated.document
    );
    assert_eq!((repeated.negotiations, repeated.settle_calls), (0, 0));

    let parity =
        run_with_providers(&request, Scenario::UnreproducedRefutation).expect("the run-side entry");
    for item in entries(&parity.document) {
        assert_eq!(item["record"]["result"], "inconclusive", "{item}");
        assert!(item.to_string().contains("replay-parity"), "{item}");
    }

    let failed = run_with_providers(&request, Scenario::FrameFailure).expect("the run-side entry");
    for item in entries(&failed.document) {
        assert_eq!(item["record"]["result"], "failed", "{item}");
        assert_eq!(item["record"]["cause"]["kind"], "tool-failure", "{item}");
        assert_eq!(item["record"]["cause"]["defect"], "frame-length", "{item}");
        assert_eq!(item["record"]["cause"]["limit"], 1_048_576, "{item}");
        assert_eq!(item["record"]["cause"]["value"], 1_048_577, "{item}");
    }

    let cancelled = run_with_providers(&request, Scenario::Cancelled).expect("the run-side entry");
    assert_eq!(cancelled.settle_calls, 0, "no request after cancellation");
    let outcome = &cancelled.document;
    assert_eq!(outcome["category"], "incomplete", "{outcome}");
    assert_eq!(outcome["diagnostics"][0]["cause"], "requested", "{outcome}");
    assert!(
        outcome["result"].is_null(),
        "a call stopped before the run is not evaluated and publishes no value: {outcome}"
    );
    let items = outcome["items"].as_array().expect("the settled items");
    assert!(!items.is_empty(), "{outcome}");
    for item in items {
        assert_eq!(item["record"]["result"], "incomplete", "{item}");
        assert!(item.to_string().contains("cancelled"), "{item}");
    }

    std::fs::write(directory.path().join("unit.native"), "not a program").unwrap();
    let refused = run_with_providers(
        &request,
        Scenario::Limits {
            deadline_ms: 600_000,
            max_frame_bytes: 67_108_864,
        },
    )
    .expect("the run-side entry");
    assert_eq!(
        (refused.negotiations, refused.settle_calls),
        (0, 0),
        "a refused compile settles no item"
    );
}

/// FR-961-AC-7: when request preparation and provider registration both
/// refuse, the request-stage refusal comes first.
#[trace("TC-2701", "FR-961-AC-7")]
#[test]
fn run_prepares_the_request_before_registering_providers() {
    let directory = tempfile::tempdir().unwrap();
    let request = directory.path().join("run.json");
    std::fs::write(&request, "{}").unwrap();

    let result = run_with_providers(&request, Scenario::RepeatedProvider)
        .expect("the run-side entry returns a refusal envelope");
    assert_eq!(
        result.document["code"], "invalid-request",
        "{}",
        result.document
    );
    assert_eq!(result.document["stage"], "request", "{}", result.document);
    assert_eq!(
        result.document["details"]["missing"],
        json!(["/format", "/request"]),
        "{}",
        result.document
    );
    assert_eq!((result.negotiations, result.settle_calls), (0, 0));
}

/// FR-287-AC-12: a provider's over-limit run total settles as `failed` with
/// the exact typed `total-bytes` transport cause.
#[trace("TC-2701", "FR-291-AC-1")]
#[test]
fn provider_total_byte_limit_settles_failed_with_typed_cause() {
    let directory = tempfile::tempdir().unwrap();
    let request = write(
        directory.path(),
        "Even",
        json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
        Some(json!({"backend": PROVIDER})),
    );
    let result = run_with_providers(&request, Scenario::TotalBytesFailure)
        .expect("the provider-backed run returns a settled result");
    let items = entries(&result.document);
    assert!(!items.is_empty(), "the call has requirement items");
    for item in items {
        assert_eq!(item["record"]["result"], "failed", "{item}");
        assert_eq!(
            item["record"]["cause"],
            json!({
                "kind": "tool-failure",
                "defect": "total-bytes",
                "limit": 2_097_152,
                "value": 2_097_153
            }),
            "{item}"
        );
    }
    assert_eq!(result.settle_calls, 1);
}

/// FR-962-AC-4: with the recording provider (advertising `value-validity`)
/// registered, an unnamed `sq` item has two candidates and no tie row, so it
/// settles `ambiguous-backend`; naming `value-checker` settles it there.
#[trace("TC-2702", "FR-962-AC-4")]
#[test]
fn an_unnamed_run_item_with_two_value_validity_candidates_is_ambiguous() {
    let directory = tempfile::tempdir().unwrap();
    let limits = || Scenario::Limits {
        deadline_ms: 600_000,
        max_frame_bytes: 67_108_864,
    };
    let unnamed = run_with_providers(&sq(directory.path(), Some(json!({}))), limits())
        .expect("the run-side entry");
    for item in entries(&unnamed.document) {
        let text = item.to_string();
        assert!(text.contains("ambiguous-backend"), "{item}");
        assert!(
            text.contains("value-checker") && text.contains(PROVIDER),
            "{item}"
        );
    }
    let named = run_with_providers(
        &sq(directory.path(), Some(json!({"backend": "value-checker"}))),
        limits(),
    )
    .expect("the run-side entry");
    for item in entries(&named.document) {
        assert_eq!(item["record"]["backend"], "value-checker", "{item}");
    }
}

/// FR-967-AC-2, its published-option half, through the run's requirement
/// items: with the recording provider's manifest publishing `depth`, an
/// item naming it with `{"depth": "3"}` reaches the provider with that
/// option in its FSpec FR-331 request item, and `{"depth": "3", "width":
/// "1"}` settles `invalid_capability`/`unknown-option` naming `width` and
/// sends the provider no request.
#[trace("TC-2724", "FR-967-AC-2")]
#[test]
fn a_published_option_reaches_the_provider_and_an_unpublished_one_settles() {
    let directory = tempfile::tempdir().unwrap();
    let even = |options: Value| {
        write(
            directory.path(),
            "Even",
            json!([{"parameter": "n", "value": {"type":"integer","value":"4"}}]),
            Some(json!({"backend": PROVIDER, "options": options})),
        )
    };
    let published = run_with_providers(&even(json!({"depth": "3"})), Scenario::PublishesDepth)
        .expect("the run-side entry");
    let items = entries(&published.document);
    assert_eq!(published.settle_calls, 1, "{}", published.document);
    assert_eq!(published.options.len(), items.len());
    for options in &published.options {
        assert_eq!(options, &json!({"depth": "3"}));
    }
    for item in &items {
        assert_eq!(item["record"]["result"], "proved", "{item}");
    }

    let unpublished = run_with_providers(
        &even(json!({"depth": "3", "width": "1"})),
        Scenario::PublishesDepth,
    )
    .expect("the run-side entry");
    assert_eq!(unpublished.settle_calls, 0, "no request is sent");
    assert_eq!(unpublished.negotiations, 0, "no item is negotiated");
    for item in entries(&unpublished.document) {
        let text = item.to_string();
        assert!(text.contains("invalid_capability"), "{item}");
        assert!(text.contains("unknown-option"), "{item}");
        assert!(text.contains("\"width\""), "{item}");
        assert!(text.contains(PROVIDER), "{item}");
        let detail = &item["record"]["diagnostic"]["detail"];
        assert_eq!(detail["request_index"], item["request_index"], "{item}");
        assert_eq!(detail["option"], "width", "{item}");
    }
    assert_eq!(
        unpublished.document["outcome"],
        json!({"kind": "completed", "value": {"type":"boolean", "value":true}}),
        "the call's value is unchanged"
    );
}

/// The claims a result wrote for the items of `sq`, in the document-held form
/// FSL FR-621 gives (operands as `{"node": i}` segments).
fn held_claims(directory: &Path) -> Vec<Value> {
    let result = command::run(&mut fsl_command::command::RunRequest::new(
        &sq(directory, Some(json!({}))),
        &mut Fr290,
    ))
    .expect("the run completes");
    let claims: Vec<Value> = entries(&documents(&result).0)
        .iter()
        .map(|item| item["request"]["claim"].clone())
        .collect();
    for claim in &claims {
        assert!(
            claim["node"]["path"]
                .as_array()
                .is_some_and(|path| path.iter().any(|segment| segment.get("node").is_some())),
            "the claim is held: {claim}"
        );
    }
    claims
}

fn held_first_claim(directory: &Path) -> Value {
    held_claims(directory).remove(0)
}

/// `held` in FSpec FR-331's structural spelling, resolved through the graph of
/// the package the request's source compiles to.
fn structural(directory: &Path, held: &Value) -> Value {
    let request = json!({"models": [], "program": {"source": source()},
        "handoff": {"directory": "handoff", "package_name": "test:requirements",
            "native_join": {"storage": 1_u64 << 24}}});
    let path = directory.join("compile.json");
    std::fs::write(
        &path,
        serde_json::to_vec(&json!({"format": "native-compile/1", "request": request})).unwrap(),
    )
    .unwrap();
    command::compile(&fsl_command::command::CompileRequest::new(&path))
        .map(|outcome| outcome.package_bytes().to_vec())
        .expect("the unit compiles");
    let bytes = std::fs::read(directory.join("handoff/checked-package.json")).unwrap();
    let graph = crate::read_wire_graph(&bytes);
    let context = fsl_replay_base::test_support::FixtureContext::new();
    let mut claim = held.clone();
    claim["node"] = graph
        .structural_value_bounded(&held["node"], context.bounds(), context.storage())
        .expect("the held claim resolves to its structural form");
    assert!(
        !claim["node"]["path"]
            .as_array()
            .unwrap()
            .iter()
            .any(|segment| segment.get("node").is_some()),
        "the claim is structural: {claim}"
    );
    claim
}

/// Run `sq` with `requirements` and return its item entries.
fn settled(directory: &Path, requirements: Value) -> Vec<Value> {
    let result = command::run(&mut fsl_command::command::RunRequest::new(
        &sq(directory, Some(requirements)),
        &mut Fr290,
    ))
    .unwrap();
    entries(&documents(&result).0)
}

/// The refusal envelope of `sq` run with `requirements`.
fn refusal(directory: &Path, requirements: Value) -> (Value, u8) {
    let error = command::run(&mut fsl_command::command::RunRequest::new(
        &sq(directory, Some(requirements)),
        &mut Fr290,
    ))
    .expect_err("the request refuses");
    (
        error.value().expect("refusal envelope").clone(),
        error.category().exit_code(),
    )
}

/// FR-960 "Inputs", FSL FR-621 "Node ids in an item": a claim a result wrote
/// names its item when supplied back, and settles it on the named backend.
#[trace("TC-2700", "FR-621-AC-31", "FR-960-AC-5")]
#[test]
fn an_unused_temporal_declaration_keeps_run_requirements_and_held_selection() {
    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({})));
    let unit = SQ.replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.value.complete/v1\";\nprofile ep = \"filament.temporal.event-position.false-extension/v1\";",
    ) + "\nrecord Sample { ok: Boolean; }\ntemporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";
    std::fs::write(directory.path().join("unit.native"), unit).unwrap();
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    request["request"]["clocks"] =
        json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    std::fs::write(&path, request.to_string()).unwrap();
    let selected = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("the explicit clock permits complete emission");
    let expected = entries(&documents(&selected).0);
    assert!(!expected.is_empty());
    assert!(expected
        .iter()
        .all(|item| item["record"]["result"] == "proved"));
    request["request"].as_object_mut().unwrap().remove("clocks");
    std::fs::write(&path, request.to_string()).unwrap();
    let independent = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("unused declaration does not refuse requirements");
    assert_eq!(entries(&documents(&independent).0), expected);
    request["request"]["call"]["requirements"] = json!({"items": [{
        "claim": expected[0]["request"]["claim"], "backend": "value-checker"}]});
    std::fs::write(&path, request.to_string()).unwrap();
    let held = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("held selection uses the original full graph");
    let actual = entries(&documents(&held).0);
    assert_eq!(
        actual[0]["request"]["claim"],
        expected[0]["request"]["claim"]
    );
    assert_eq!(actual[0]["record"], expected[0]["record"]);
    request["request"]["clocks"] =
        json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    let call = request["request"]
        .as_object_mut()
        .unwrap()
        .remove("call")
        .unwrap();
    request["request"]["items"] = json!({"selections": [{"call": call}, {"call": call}]});
    std::fs::write(&path, request.to_string()).unwrap();
    let batch = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("shared compilation retains configured selections");
    let batch = documents(&batch).0;
    let items = batch["items"].as_array().expect("batch items");
    assert_eq!(items.len(), 2, "{batch}");
    for item in items {
        let records = entries(&item["result"]);
        assert_eq!(
            records[0]["request"]["claim"],
            actual[0]["request"]["claim"]
        );
        assert_eq!(records[0]["record"], actual[0]["record"]);
    }
}

/// A result's held claim can be selected again with a named backend.
#[trace("TC-2700", "FR-960-AC-5")]
#[test]
fn a_claim_written_by_a_result_names_its_item_when_supplied_back() {
    let directory = tempfile::tempdir().unwrap();
    let claim = held_first_claim(directory.path());
    let items = settled(
        directory.path(),
        json!({"backend": "fsl.absent", "items": [{"claim": claim, "backend": "value-checker"}]}),
    );
    assert_eq!(
        items[0]["record"]["backend"], "value-checker",
        "{}",
        items[0]
    );
    assert_eq!(items[0]["record"]["result"], "proved", "{}", items[0]);
}

/// FR-960 "Inputs": a claim in FSpec FR-331's structural spelling names its
/// item and settles it on its named backend.
#[trace("TC-2700", "FR-960-AC-5")]
#[test]
fn a_structural_claim_names_its_item() {
    let directory = tempfile::tempdir().unwrap();
    let claim = structural(directory.path(), &held_first_claim(directory.path()));
    let items = settled(
        directory.path(),
        json!({"backend": "fsl.absent", "items": [{"claim": claim, "backend": "value-checker"}]}),
    );
    assert_eq!(
        items[0]["record"]["backend"], "value-checker",
        "{}",
        items[0]
    );
    assert!(
        items[1].to_string().contains("unknown-backend"),
        "{}",
        items[1]
    );
}

/// FR-960 "Inputs": a held entry and a structural entry naming two different
/// items each settle on their own backend.
#[trace("TC-2700", "FR-960-AC-5")]
#[test]
fn a_held_entry_and_a_structural_entry_name_their_own_items() {
    let directory = tempfile::tempdir().unwrap();
    let claims = held_claims(directory.path());
    let second = structural(directory.path(), &claims[1]);
    let items = settled(
        directory.path(),
        json!({"backend": "fsl.absent", "items": [
            {"claim": claims[0], "backend": "value-checker"},
            {"claim": second, "backend": "value-checker"}]}),
    );
    assert_eq!(
        items[0]["record"]["backend"], "value-checker",
        "{}",
        items[0]
    );
    assert_eq!(
        items[1]["record"]["backend"], "value-checker",
        "{}",
        items[1]
    );
    assert!(
        items[2].to_string().contains("unknown-backend"),
        "{}",
        items[2]
    );
}

/// FR-960 "Refusals before the call": one claim written in both forms is two
/// entries naming one claim, refused at the later entry.
#[trace("TC-2700", "FR-960-AC-6")]
#[test]
fn one_claim_written_in_both_forms_refuses_as_a_duplicate() {
    let directory = tempfile::tempdir().unwrap();
    let held = held_first_claim(directory.path());
    let structural = structural(directory.path(), &held);
    let (envelope, exit) = refusal(
        directory.path(),
        json!({"items": [{"claim": held}, {"claim": structural}]}),
    );
    assert_eq!(envelope["stage"], "request", "{envelope}");
    assert_eq!(envelope["code"], "invalid-request", "{envelope}");
    assert!(
        envelope.to_string().contains("/call/requirements/items/1"),
        "{envelope}"
    );
    assert_eq!(exit, 20);
}

/// A held claim whose index segment the package graph does not have, or that
/// is no index, refuses `invalid-request` at stage `request`, naming that
/// segment's `node` member.
#[trace("TC-2700", "FR-960-AC-7")]
#[test]
fn a_held_claim_with_a_bad_index_refuses_at_its_node_member() {
    let directory = tempfile::tempdir().unwrap();
    let held = held_first_claim(directory.path());
    let position = held["node"]["path"]
        .as_array()
        .unwrap()
        .iter()
        .position(|segment| segment.get("node").is_some())
        .unwrap();
    for bad in [json!(999_999), json!("3"), json!(-1)] {
        let mut claim = held.clone();
        claim["node"]["path"][position] = json!({"node": bad});
        let (envelope, exit) = refusal(directory.path(), json!({"items": [{"claim": claim}]}));
        assert_eq!(envelope["stage"], "request", "{bad}: {envelope}");
        assert_eq!(envelope["code"], "invalid-request", "{bad}: {envelope}");
        assert!(
            envelope.to_string().contains(&format!(
                "/call/requirements/items/0/claim/node/path/{position}/node"
            )),
            "{bad}: {envelope}"
        );
        assert_eq!(exit, 20);
    }
}

/// A held claim that resolves but names no item of the call stays
/// `missing_declaration` at stage `call`, and the diagnostic names the claim
/// as the caller supplied it.
#[trace("TC-2700", "FR-960-AC-8")]
#[test]
fn a_held_claim_naming_no_item_of_the_call_is_an_unknown_claim() {
    let directory = tempfile::tempdir().unwrap();
    let mut claim = held_first_claim(directory.path());
    claim["occurrence"]["ordinal"] = json!(99);
    let (envelope, exit) = refusal(directory.path(), json!({"items": [{"claim": claim}]}));
    assert_eq!(envelope["stage"], "call", "{envelope}");
    assert_eq!(envelope["code"], "missing_declaration", "{envelope}");
    assert_eq!(envelope["details"]["claim"], claim, "{envelope}");
    assert_eq!(exit, 20);
}

/// `sq` plus a temporal declaration no item uses, whose clock selection the
/// request supplies only when `with_clock` (FR-940-AC-61).
fn unused_temporal_request(directory: &Path, with_clock: bool) -> PathBuf {
    let path = sq(directory, Some(json!({})));
    let unit = SQ.replace(
        "profile v = \"filament.value.complete/v1\";",
        "profile v = \"filament.value.complete/v1\";\nprofile ep = \"filament.temporal.event-position.false-extension/v1\";",
    ) + "\nrecord Sample { ok: Boolean; }\ntemporal Unused using ep over (s: Sample) clock \"events\" on origin { always[0, 1] holds(s.ok) }\n";
    std::fs::write(directory.join("unit.native"), unit).unwrap();
    let mut request: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    if with_clock {
        request["request"]["clocks"] =
            json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    }
    std::fs::write(&path, request.to_string()).unwrap();
    path
}

/// FR-940-AC-66, FR-621-AC-31: a program call whose package emits completely
/// is strictly read back once and settled over that read-back; a call whose
/// emission survives as its graph alone settles on the checked source graph
/// and starts no strict read. The branch is observed by the strict reads each
/// run starts, and both give the item the same result.
#[trace("FR-940-AC-66", "FR-621-AC-31")]
#[test]
fn a_program_call_settles_over_its_read_back_and_a_graph_only_one_over_the_source() {
    let directory = tempfile::tempdir().unwrap();
    let reads = || fsl_package::test_support::strict_read_count();

    let path = unused_temporal_request(directory.path(), true);
    let before = reads();
    let complete = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("a complete emission settles");
    let complete_reads = reads() - before;
    let expected = entries(&documents(&complete).0);

    let path = unused_temporal_request(directory.path(), false);
    let before = reads();
    let graph_only = command::run(&mut fsl_command::command::RunRequest::new(
        &path, &mut Fr290,
    ))
    .expect("a graph-only emission settles");
    let graph_only_reads = reads() - before;

    assert_eq!(
        complete_reads, 1,
        "one strict read, reused by the settlement"
    );
    assert_eq!(
        graph_only_reads, 0,
        "no admitted read: the source graph settles"
    );
    assert_eq!(entries(&documents(&graph_only).0), expected);
}

/// FR-940-AC-66: a genuine refusal of the program's own emission stops the
/// whole request at its stage with the original code and no items, on the
/// call route as on the other routes.
#[trace("FR-940-AC-66")]
#[test]
fn a_refused_emission_stops_a_program_call_with_its_original_code_and_no_items() {
    let directory = tempfile::tempdir().unwrap();
    let path = sq(directory.path(), Some(json!({})));
    let bounds = std::collections::BTreeMap::from([(fsl_foundation::Setting::EmitOutputBytes, 1)]);
    let overrides = command::RequestOverrides {
        limits: Some(&bounds),
        ..Default::default()
    };
    let error = command::run(&mut fsl_command::command::RunRequest {
        overrides,
        ..fsl_command::command::RunRequest::new(&path, &mut Fr290)
    })
    .expect_err("a one-byte emission bound refuses");
    let envelope = error.value().expect("a refusal envelope").clone();
    assert_eq!(envelope["code"], "stage_limit_exceeded", "{envelope}");
    assert!(
        envelope.get("requirements").is_none() && envelope.get("items").is_none(),
        "no item runs: {envelope}"
    );
    assert!(
        envelope.to_string().contains("emit.output_bytes"),
        "{envelope}"
    );
}
