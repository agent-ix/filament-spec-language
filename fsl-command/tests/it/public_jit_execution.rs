// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public source calls through the linked execution factory and command::run.

use crate::support::canonical_reference::config_version;
use crate::support::config_version_spine::{spine, Case};
use filament_eval::{ExecutionBackendChoice as Choice, UnsupportedCause, UntranslatableConstruct};
use filament_exact::{Cancel, CancelCause, ValueType};
use fsl_analyze::analyze::Engine;
use fsl_command::command::{self, ExportSelection, RunError, RunExecution, RunRequest, RunResult};
use fsl_command::outcome_format::outcome_document_bytes;
use fsl_eval::execution::{Interpreter, SuppliedBackends};
use fsl_foundation::Setting;
use fsl_jit::take_integer_arithmetic_calls_for_test as arithmetic;
use fsl_replay::spine::RunRefusal;
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};

fn write(directory: &Path, job: &Value) -> PathBuf {
    let path = directory.join("request.json");
    std::fs::write(&path, serde_json::to_vec(job).unwrap()).unwrap();
    path
}

fn source(file: &str) -> Value {
    json!({"file":file, "authority":"agent-ix", "identity":format!("test:jit:{file}"),
        "document":"JitExecution", "formal_revision":1})
}

fn add(directory: &Path, requirements: bool) -> PathBuf {
    std::fs::write(
        directory.join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\n\
         profile v = \"filament.value.complete/v1\";\n\
         function add using v(a: Integer, b: Integer): Integer pure { a + b }\n\
         function stamped using v(t: Timestamp): Boolean pure { true }\n",
    )
    .unwrap();
    let mut call = json!({"function":"add", "arguments":[
        {"parameter":"a","value":{"type":"integer","value":"1"}},
        {"parameter":"b","value":{"type":"integer","value":"2"}}]});
    if requirements {
        call["requirements"] = json!({});
    }
    write(
        directory,
        &json!({"format":"native-run/1","request":{
        "models":[],"program":{"source":source("unit.native")},"call":call}}),
    )
}

fn linked(mut request: RunRequest<'_>, choice: Choice) -> Result<RunResult, Box<RunError>> {
    let cancel = request.cancel.cloned().unwrap_or_default();
    let selection = command::preflight_execution(choice, request.path, request.limits, &cancel)?;
    command::run(&mut RunRequest {
        negotiate: &mut *request.negotiate,
        execution: Some(selection.execution()),
        cancel: Some(&cancel),
        ..request
    })
}

fn completion(result: &RunResult, backend: &str, expected: Value) -> Vec<u8> {
    let outer = result.value.as_value();
    assert_eq!(outer["backend"], backend, "{outer}");
    assert_eq!(
        outer["outcome"],
        json!({"kind":"completed", "value":expected}),
        "{outer}"
    );
    outcome_document_bytes(result.outcome.as_ref().unwrap()).unwrap()
}

fn check_add(result: &RunResult) -> Vec<u8> {
    assert_eq!(
        arithmetic(),
        vec![(
            filament_checked::node::Arithmetic::Add,
            "1".to_owned(),
            "2".to_owned(),
        )]
    );
    completion(result, "jit", json!({"type":"integer","value":"3"}))
}

fn refusal(error: &RunError, exit: u8, code: &str, cause: &str) -> Value {
    assert_eq!(error.category().exit_code(), exit, "{error:?}");
    let document: Value =
        serde_json::from_slice(&outcome_document_bytes(&error.outcome_document()).unwrap())
            .unwrap();
    assert_eq!(document.get("result"), Some(&Value::Null), "{document}");
    assert_eq!(document["diagnostics"].as_array().unwrap().len(), 1);
    let diagnostic = &document["diagnostics"][0];
    let expected_locus = match &error.cause {
        command::RunCause::InputCancelled { operand, .. } => {
            json!({"kind":"input", "operand":operand, "member":null, "pointer":null})
        }
        _ => Value::Null,
    };
    assert_eq!(diagnostic.get("locus"), Some(&expected_locus), "{document}");
    assert_eq!(diagnostic["code"], code, "{document}");
    assert_eq!(diagnostic["cause"], cause, "{document}");
    let envelope = error.value().unwrap();
    for member in ["code", "cause"] {
        assert_eq!(
            envelope[member], diagnostic[member],
            "{envelope} vs {document}"
        );
    }
    if code == "cancelled" {
        assert_eq!(envelope["details"], json!({}));
        assert_eq!(diagnostic["details"], Value::Null);
    } else {
        assert_eq!(envelope["details"], diagnostic["details"]);
    }
    document
}

#[trace("FR-296-AC-7", "FR-100-AC-27", "FR-295-AC-4")]
#[test]
fn linked_jit_executes_add_and_preserves_the_semantic_document() {
    let directory = tempfile::tempdir().unwrap();
    for requirements in [false, true] {
        let path = add(directory.path(), requirements);
        let request = || RunRequest::new(&path, crate::negotiation::fr290());
        arithmetic();
        let default = command::run(&mut request()).unwrap();
        let interpreter = linked(request(), Choice::Interpreter).unwrap();
        let value = json!({"type":"integer", "value":"3"});
        let expected = completion(&default, "interpreter", value.clone());
        assert_eq!(completion(&interpreter, "interpreter", value), expected);
        assert!(arithmetic().is_empty());
        let result = linked(request(), Choice::Jit).unwrap();
        assert_eq!(result.requirements.is_some(), requirements);
        assert_eq!(default.requirements.is_some(), requirements);
        assert_eq!(interpreter.requirements.is_some(), requirements);
        assert_eq!(check_add(&result), expected);
    }
}

#[trace("FR-296-AC-10", "FR-295-AC-3", "FR-286-AC-45")]
#[test]
fn public_jit_prepare_limits() {
    let directory = tempfile::tempdir().unwrap();
    let bytes = Setting::PrepareCodeBytes;
    for requirements in [false, true] {
        let path = add(directory.path(), requirements);
        let setting = bytes;
        let bound = 1;
        let cause = "input-bytes-exceeded";
        let single = BTreeMap::from([(setting, bound)]);
        let mut interpreter = RunRequest::new(&path, crate::negotiation::fr290());
        interpreter.overrides.limits = Some(&single);
        let failure = command::run(&mut interpreter).unwrap_err();
        assert_eq!(failure.category().exit_code(), 20);
        assert!(matches!(
            failure.cause,
            command::RunCause::OverrideUnapplied { member, .. } if member == setting.name()
        ));

        let mut bounds = BTreeMap::from([(bytes, 1 << 26)]);
        bounds.insert(setting, bound);
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.overrides.limits = Some(&bounds);
        arithmetic();
        let failure = linked(request, Choice::Jit).unwrap_err();
        let doc = refusal(&failure, 22, "stage_limit_exceeded", cause);
        assert_eq!(doc["category"], "incomplete");
        let diagnostic = &doc["diagnostics"][0];
        let details = &diagnostic["details"];
        assert_eq!(details["setting"], setting.name());
        assert_eq!(details["kind"], cause);
        assert_eq!(details["bound"], bound.to_string());
        assert!(details["actual"].as_str().unwrap().parse::<u64>().unwrap() > bound);
        assert!(arithmetic().is_empty());
        bounds.insert(setting, 1 << 26);
        let mut retry = RunRequest::new(&path, crate::negotiation::fr290());
        retry.overrides.limits = Some(&bounds);
        check_add(&linked(retry, Choice::Jit).unwrap());
    }
}

#[trace("FR-296-AC-9", "FR-286-AC-45")]
#[test]
fn execution_deadline_wins() {
    let directory = tempfile::tempdir().unwrap();
    for requirements in [false, true] {
        let path = add(directory.path(), requirements);
        for choice in [Choice::Interpreter, Choice::Jit] {
            for (first, cause) in [
                (CancelCause::Deadline, "deadline"),
                (CancelCause::Requested, "requested"),
            ] {
                let cancel = Cancel::new();
                cancel.cancel(first);
                cancel.cancel(CancelCause::Requested);
                let mut request = RunRequest::new(&path, crate::negotiation::fr290());
                request.cancel = Some(&cancel);
                arithmetic();
                let error = linked(request, choice).unwrap_err();
                let doc = refusal(&error, 22, "cancelled", cause);
                assert_eq!(doc["category"], "incomplete");
                assert_eq!(doc.get("last_stage"), Some(&Value::Null));
                assert_eq!(
                    doc["diagnostics"][0]["locus"],
                    json!({"kind":"input", "operand":path.to_string_lossy(),
                        "member":null, "pointer":null})
                );
                assert!(arithmetic().is_empty());
            }
        }
    }
}

// Registration must fail before a single provider request can be sent.
fn with_duplicate_provider(path: &Path) -> RunRequest<'_> {
    let engine = Engine::model_check().unwrap();
    RunRequest {
        providers: vec![engine.clone(), engine],
        ..RunRequest::new(path, crate::negotiation::fr290())
    }
}

fn unsupported(error: &RunError, backend: Choice) -> &UnsupportedCause {
    let command::RunCause::SpineRun(refusal) = &error.cause else {
        panic!("{error:?}")
    };
    let RunRefusal::Unsupported(entry) = refusal.as_ref() else {
        panic!("{error:?}")
    };
    assert_eq!(entry.backend, backend);
    &entry.cause
}

fn unavailable(error: &RunError, backend: Choice, name: &str) {
    assert!(matches!(
        unsupported(error, backend),
        UnsupportedCause::NotSupplied
    ));
    let doc = refusal(
        error,
        21,
        "unimplemented_capability",
        "backend-not-supplied",
    );
    assert_eq!(doc.get("last_stage"), Some(&Value::Null));
    assert_eq!(doc["diagnostics"][0]["details"], json!({"backend":name}));
}

#[trace("FR-296-AC-2", "FR-296-AC-6", "FR-296-AC-8", "FR-286-AC-45")]
#[test]
fn engine_preflight_order() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("missing.json");
    let failure = command::preflight_execution(
        Choice::Aot,
        &path,
        command::RunLimits::default(),
        &filament_exact::Cancel::new(),
    )
    .err()
    .expect("AOT is not linked");
    unavailable(&failure, Choice::Aot, "aot");
    for supplies in [
        SuppliedBackends::default(),
        SuppliedBackends {
            jit: Some(&Interpreter),
            aot: Some(&Interpreter),
        },
    ] {
        for (choice, name) in [(Choice::Aot, "aot"), (Choice::Jit, "jit")] {
            for export in [None, Some(ExportSelection::Ordinary)] {
                let mut request = with_duplicate_provider(&path);
                request.execution = Some(RunExecution::supplied(choice, &supplies));
                request.export = export;
                unavailable(&command::run(&mut request).unwrap_err(), choice, name);
            }
        }
    }
}

fn non_calls() -> Vec<Value> {
    let example = |format, selection| {
        serde_json::from_str::<Value>(&command::request_example(format, selection).unwrap())
            .unwrap()
    };
    let mut monitor = example("native-monitor/1", None);
    monitor["request"]["records"] = json!("records.jsonl");
    let mut jobs = vec![
        monitor,
        example("native-replay/1", None),
        example("native-run/1", Some(ExportSelection::Ordinary)),
        example("native-run/1", Some(ExportSelection::Evidence)),
        json!({"argv":["check","unit.native"]}),
    ];
    for selector in [
        "verification_plan",
        "synthesis",
        "items",
        "clause",
        "tl_lowering",
        "model_based_test",
        "refinement_transfer",
    ] {
        let mut job = example("native-run/1", None);
        let body = job["request"].as_object_mut().unwrap();
        body.insert(selector.to_owned(), json!({}));
        // A competing special selector cannot hide behind a valid call.
        jobs.push(job.clone());
        job["request"].as_object_mut().unwrap().remove("call");
        if selector == "clause" {
            let mut extracted = job.clone();
            extracted["request"]["program"]["extraction"] = json!({});
            jobs.push(extracted);
        }
        jobs.push(job);
    }
    for selector in ["call", "clause", "items"] {
        jobs.push(json!({"format":"native-run/1","request":{
            "models":[], "package":{"file":"package.json"},(selector):{"function":"seven","arguments":[]}
        }}));
    }
    jobs
}

#[trace("FR-296-AC-5", "FR-296-AC-8", "FR-286-AC-45")]
#[test]
fn linked_jit_rejects_non_calls() {
    let directory = tempfile::tempdir().unwrap();
    let supplies = SuppliedBackends {
        jit: Some(&fsl_jit::Jit),
        aot: None,
    };
    let path = add(directory.path(), false);
    let duplicate = command::run(&mut with_duplicate_provider(&path)).unwrap_err();
    assert_eq!(duplicate.category().exit_code(), 20);
    assert!(
        matches!(&duplicate.cause,command::RunCause::AnalyzeRequest{member,..} if member == "providers"),
        "{duplicate:?}"
    );
    arithmetic();
    for job in non_calls() {
        let path = write(directory.path(), &job);
        let mut request = with_duplicate_provider(&path);
        let error = command::preflight_execution(
            Choice::Jit,
            &path,
            request.limits,
            &filament_exact::Cancel::new(),
        )
        .err()
        .unwrap_or_else(|| panic!("linked JIT accepted {job}"));
        unavailable(&error, Choice::Jit, "jit");
        request.execution = Some(RunExecution::supplied(Choice::Jit, &supplies));
        unavailable(&command::run(&mut request).unwrap_err(), Choice::Jit, "jit");
        assert!(arithmetic().is_empty());
    }
    let path = directory.path().join("unreadable.json");
    let mut request = with_duplicate_provider(&path);
    request.export = Some(ExportSelection::Ordinary);
    request.execution = Some(RunExecution::supplied(Choice::Jit, &supplies));
    unavailable(&command::run(&mut request).unwrap_err(), Choice::Jit, "jit");
}

#[trace("FR-296-AC-8")]
#[test]
fn linked_jit_preserves_malformed_envelope_errors() {
    let directory = tempfile::tempdir().unwrap();
    for text in [
        "{",
        r#"{"format":"native-run/1"}"#,
        r#"{"format":"native-run/1","request":{}}"#,
    ] {
        let path = directory.path().join("bad.json");
        std::fs::write(&path, text).unwrap();
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        let baseline = command::run(&mut request).unwrap_err();
        assert_eq!(baseline.category().exit_code(), 20);
        let failure = linked(request, Choice::Jit).unwrap_err();
        assert_eq!(failure.value().unwrap(), baseline.value().unwrap());
    }
}

#[trace("FR-296-AC-8")]
#[test]
fn linked_jit_uses_only_the_preflighted_call_and_respects_the_run_limit() {
    let directory = tempfile::tempdir().unwrap();
    let path = add(directory.path(), false);
    let mut request = RunRequest::new(&path, crate::negotiation::fr290());
    let cancel = filament_exact::Cancel::new();
    let selection =
        command::preflight_execution(Choice::Jit, &path, request.limits, &cancel).unwrap();
    request.cancel = Some(&cancel);
    request.execution = Some(selection.execution());
    // Provider startup may change the request file after preflight.
    write(directory.path(), &json!({"argv":["check","unit.native"]}));
    arithmetic();
    check_add(&command::run(&mut request).unwrap());
    request.limits.request_bytes = 1;
    assert_eq!(
        command::run(&mut request)
            .unwrap_err()
            .category()
            .exit_code(),
        22
    );
    assert!(arithmetic().is_empty());
}

fn snapshot_call(directory: &Path, call: Value) -> PathBuf {
    write(
        directory,
        &json!({"format":"native-run/1","request":{
        "models":[{"format":"semantic-ir/2.0.0","source":source("spine-model.semantic-ir.json")}],
        "program":{"source":source("spine-unit.native")},"call":call}}),
    )
}

fn snapshot_program(directory: &Path) {
    spine::write(directory, Case::Healthy).unwrap();
    let path = directory.join("spine-unit.native");
    let mut unit = std::fs::read_to_string(&path).unwrap();
    unit.push_str("\nfunction nonempty using v(p: Population<Config::ConfigVersion>[4]): Boolean pure { size(allInstances<Config::ConfigVersion>(p)) > 0 }\n");
    std::fs::write(path, unit).unwrap();
}

#[trace("FR-650-AC-4", "TC-1703", "FR-295-AC-4")]
#[test]
fn jit_snapshot_selection() {
    let directory = tempfile::tempdir().unwrap();
    snapshot_program(directory.path());
    let mut call = json!({"function":"sameIdentity","arguments":[
        {"parameter":"a","value":config_version("root")},
        {"parameter":"b","value":config_version("child")}]});
    let missing = snapshot_call(directory.path(), call.clone());
    let failure = linked(
        RunRequest::new(&missing, crate::negotiation::fr290()),
        Choice::Jit,
    )
    .unwrap_err();
    assert_eq!(failure.category().exit_code(), 20);
    let error = failure.value().unwrap();
    assert_eq!(error["cause"], "missing-member", "{error}");
    assert_eq!(error["code"], "invalid_runtime_input");
    assert_eq!(error["stage"], "call");
    assert_eq!(error["details"]["position"], 0);
    assert_eq!(error["details"]["path"], "/call/snapshot");
    call["snapshot"] = json!("spine-snapshot.json");
    let mut dangling = call.clone();
    dangling["arguments"][1]["value"] = config_version("ghost");
    let path = snapshot_call(directory.path(), dangling);
    let failure = linked(
        RunRequest::new(&path, crate::negotiation::fr290()),
        Choice::Jit,
    )
    .unwrap_err();
    assert_eq!(failure.category().exit_code(), 20);
    let error = failure.value().unwrap();
    assert_eq!(error["code"], "dangling_reference", "{error}");
    assert_eq!(error["cause"], "absent-target-in-complete-population");
    assert_eq!(error["details"]["position"], 1);
    let path = snapshot_call(directory.path(), call);
    let run = |choice| linked(RunRequest::new(&path, crate::negotiation::fr290()), choice).unwrap();
    let expected = json!({"type":"boolean","value":false});
    assert_eq!(
        completion(&run(Choice::Jit), "jit", expected.clone()),
        completion(&run(Choice::Interpreter), "interpreter", expected)
    );
}

#[trace("FR-296-AC-3", "FR-286-AC-45", "FR-650-AC-4")]
#[test]
fn jit_population_requires_a_binding_before_reporting_unsupported_type() {
    let directory = tempfile::tempdir().unwrap();
    snapshot_program(directory.path());
    let run = |name: &str, choice| {
        let population = format!("ix://{}/{name}", spine::PACKAGE_IDENTITY);
        let path = snapshot_call(
            directory.path(),
            json!({"function":"nonempty",
            "snapshot":"spine-snapshot.json",
            "arguments":[{"parameter":"p","value":{"population":population}}]}),
        );
        linked(RunRequest::new(&path, crate::negotiation::fr290()), choice)
    };
    let absent = run("no_such_history", Choice::Jit).unwrap_err();
    assert_eq!(absent.category().exit_code(), 20);
    assert_eq!(absent.value().unwrap()["cause"], "wrong-role-mapping");
    let interpreter = run("config_history", Choice::Interpreter).unwrap();
    completion(
        &interpreter,
        "interpreter",
        json!({"type":"boolean","value":true}),
    );
    let failure = run("config_history", Choice::Jit).unwrap_err();
    let cause = unsupported(&failure, Choice::Jit);
    let UnsupportedCause::Untranslatable {
        construct: UntranslatableConstruct::ValueType(ty),
        ..
    } = cause
    else {
        panic!("{cause:?}")
    };
    assert!(matches!(ty.as_ref(), ValueType::Population(_)));
    let doc = refusal(
        &failure,
        21,
        "unimplemented_capability",
        "untranslatable-entry",
    );
    let details = &doc["diagnostics"][0]["details"];
    assert_eq!(details["backend"], "jit");
    assert_eq!(details["construct"], "value-type");
    assert!(
        details["construct_name"]
            .as_str()
            .unwrap()
            .contains("Population"),
        "{details}"
    );
    assert!(details["location"].is_object(), "{details}");
}

/// Keep production JIT preparation, changing only the memory provider.
struct Memory(bool);

impl fsl_eval::execution::ExecutionBackend for Memory {
    type Prepared<'p> = fsl_jit::PreparedJit<'p>;

    fn backend_kind(&self) -> Choice {
        Choice::Jit
    }

    fn prepare<'p>(
        &self,
        package: &'p fsl_package::CheckedPackage,
        entries: &[fsl_eval::execution::EntrySelection],
        limits: &fsl_eval::execution::PrepareLimits,
        cancel: &Cancel,
    ) -> Result<Self::Prepared<'p>, fsl_eval::execution::PrepareFailure> {
        fsl_jit::Jit.prepare_with_executable_memory_provider_for_test(
            package,
            entries,
            limits,
            cancel,
            || self.0,
        )
    }
}

#[trace("FR-560-AC-6", "FR-286-AC-45", "FR-296-AC-3")]
#[test]
fn executable_memory_denial_and_grant_run_the_kernel() {
    let directory = tempfile::tempdir().unwrap();
    let path = add(directory.path(), false);
    let run = |allow| {
        let backend = Memory(allow);
        let supplied = SuppliedBackends {
            jit: Some(&backend),
            aot: None,
        };
        let mut request = RunRequest::new(&path, crate::negotiation::fr290());
        request.execution = Some(RunExecution::supplied(Choice::Jit, &supplied));
        command::run(&mut request)
    };
    arithmetic();
    let failure = run(false).unwrap_err();
    assert!(matches!(
        unsupported(&failure, Choice::Jit),
        UnsupportedCause::EnvironmentRefused(
            filament_eval::EnvironmentRefusal::ExecutableMemoryRefused
        )
    ));
    let doc = refusal(&failure, 21, "environment_refused", "environment-refused");
    assert_eq!(
        doc["diagnostics"][0]["details"],
        json!({"backend":"jit","resource":"executable-memory"})
    );
    assert!(arithmetic().is_empty());
    check_add(&run(true).unwrap());
}

#[trace("FR-295-AC-4", "FR-100-AC-27")]
#[test]
fn public_jit_evaluation_bytes_match_completed_rounded_and_bounded_calls() {
    let directory = tempfile::tempdir().unwrap();
    // The typed counterpart checks causes, locations, losses and charge order.
    let declarations = include_str!("../../../fsl-jit/tests/it/evaluation.native");
    std::fs::write(directory.path().join("unit.native"),
        format!("language \"ix:native\" edition \"1-draft\";\nprofile v = \"filament.value.complete/v1\";\n{declarations}")).unwrap();
    let integer =
        |name, value| json!([{"parameter":name,"value":{"type":"integer","value":value}}]);
    for (function, arguments, kind) in [
        ("twice", integer("a", "0"), "completed"),
        ("third", json!([]), "completed"),
        ("twice", integer("a", "0"), "incomplete"),
    ] {
        let mut call = json!({"function":function,"arguments":arguments});
        if kind == "incomplete" {
            call["evaluation"] = json!({"live_occurrences":0});
        }
        let path = write(
            directory.path(),
            &json!({"format":"native-run/1","request":{
            "models":[],"program":{"source":source("unit.native")},"call":call}}),
        );
        let run = |choice, backend: &str| {
            let result =
                linked(RunRequest::new(&path, crate::negotiation::fr290()), choice).unwrap();
            let outer = result.value.as_value();
            assert_eq!(outer["backend"], backend, "{outer}");
            assert_eq!(outer["outcome"]["kind"], kind, "{outer}");
            outcome_document_bytes(result.outcome.as_ref().unwrap()).unwrap()
        };
        assert_eq!(
            run(Choice::Jit, "jit"),
            run(Choice::Interpreter, "interpreter"),
            "{function}"
        );
    }
}

#[trace("FR-650-AC-1", "FR-295-AC-4", "FR-100-AC-27")]
#[test]
fn public_jit_admits_canonical_values_and_returns_identical_bytes() {
    let directory = tempfile::tempdir().unwrap();
    let path = directory.path().join("request.json");
    let run = |choice| linked(RunRequest::new(&path, crate::negotiation::fr290()), choice).unwrap();
    let composite = |function| {
        crate::run_values::write_request(directory.path(), function, json!([]));
        run(Choice::Interpreter).value.as_value()["outcome"]["value"].clone()
    };
    let one = json!({"type":"integer","value":"1"});
    for (function, argument) in [
        ("id_bool", json!({"type":"boolean","value":true})),
        (
            "id_big",
            json!({"type":"integer","value":"1267650600228229401496703205376"}),
        ),
        (
            "id_rat",
            json!({"type":"rational","numerator":"2","denominator":"3"}),
        ),
        (
            "id_dec",
            json!({"type":"decimal","coefficient":"150","scale":"2"}),
        ),
        ("id_txt", json!({"type":"text","value":"test"})),
        ("id_rec", composite("make_record")),
        ("id_tup", composite("make_tuple")),
        ("id_seq", json!({"type":"sequence","elements":[one,one]})),
        ("id_set", json!({"type":"set","elements":[one]})),
    ] {
        crate::run_values::write_request(
            directory.path(),
            function,
            json!([{"parameter":"a","value":argument}]),
        );
        let expected = completion(&run(Choice::Interpreter), "interpreter", argument.clone());
        assert_eq!(
            completion(&run(Choice::Jit), "jit", argument),
            expected,
            "{function}"
        );
    }
}

// Linked checking rejects these unproved presence and range obligations.
// Kernel checking leaves them to the evaluator so both engines reach each stop.
fn kernel_unit() -> fsl_replay::spine::CheckedUnit {
    use fsl_replay::spine::{
        check, parse, select, DependencyInput, ParseRequest, SpineLimits, UnitCheckOptions,
    };
    let cancel = Cancel::new();
    let context = fsl_replay_base::test_support::FixtureContext::new().with_cancel(cancel.clone());
    let parsed = parse(&ParseRequest{
        source:&fsl_foundation::SourceIdentity::new("agent-ix","kernel"),
        path:"kernel.native",
        bytes:br#"language "ix:native" edition "1-draft";
profile v = "filament.value.complete/v1";
function emptyIndex using v(): Integer pure { let s: Sequence<Int[0, 9]>[0, 1] = sequence[] in s[0] }
function narrow using v(n: Integer): Int[0, 3] pure { n }
"#,
    },Default::default(),&cancel).unwrap().into_value();
    let models = select(
        &parsed,
        &fsl_semantics::model::intake::ModelPackageInput::new(),
        Default::default(),
        context.bounds(),
        context.storage(),
    )
    .unwrap()
    .into_value();
    let dependencies = DependencyInput::default();
    let mut options = UnitCheckOptions::new(
        "kernel".into(),
        &models,
        &dependencies,
        SpineLimits::default(),
        context.bounds(),
        context.storage(),
    );
    options.check_mode = Some(filament_semantic_value::checking::CheckMode::Kernel);
    check(&parsed, options).unwrap().into_value()
}

#[trace("FR-295-AC-4")]
#[test]
fn kernel_jit_preserves_undefined_and_refused_evaluations_and_bytes() {
    use filament_eval::FamilyOutcome;
    use filament_exact::{Outcome, Refusal, SemanticStop, Stop, Undefined};
    use filament_semantic_value::supplied_stop::{SuppliedLimits, SuppliedRun};
    use fsl_eval::execution::{execute, ExecuteLimits, ExecuteRequest, ExecuteSelection};
    let unit = kernel_unit();
    let package = unit.package();
    let backends = SuppliedBackends {
        jit: Some(&fsl_jit::Jit),
        aot: None,
    };
    for (function, argument) in [("emptyIndex", None), ("narrow", Some(7))] {
        let run = |backend| {
            let cancel = Cancel::new();
            let execution = fsl_eval::simulation::test_route::with_ctx(|ctx| {
                execute(
                    package,
                    &ExecuteRequest {
                        backend,
                        selection: ExecuteSelection::Function {
                            name: fsl_foundation::QualifiedName::unqualified(
                                function,
                                ctx.bounds(),
                                ctx.builder(),
                            )
                            .expect("the kernel test function has a valid name"),
                            arguments: argument
                                .into_iter()
                                .map(fsl_replay_base::test_support::fixture_integer_value)
                                .map(filament_exact::Value::Integer)
                                .collect(),
                            environment: Default::default(),
                        },
                    },
                    &backends,
                    &ExecuteLimits {
                        prepare: Default::default(),
                        session: Default::default(),
                    },
                    ctx,
                    &mut SuppliedRun::new(
                        SuppliedLimits::default(),
                        ctx.bounds().clone(),
                        ctx.builder().clone(),
                    )
                    .unwrap(),
                    &cancel,
                )
            })
            .unwrap();
            assert_eq!(execution.backend, backend);
            execution.evaluation
        };
        let actual = run(Choice::Jit);
        let expected = run(Choice::Interpreter);
        assert_eq!(actual.location, expected.location);
        assert_eq!(actual.losses, expected.losses);
        match (&actual.outcome, &expected.outcome) {
            (
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(Undefined::NoElement),
                ))),
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(
                    SemanticStop::Undefined(Undefined::NoElement),
                ))),
            ) => assert_eq!(function, "emptyIndex"),
            (
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                    a @ Refusal::IntegerOutOfDomain { .. },
                )))),
                FamilyOutcome::Evaluated(Outcome::Stopped(Stop::Semantic(SemanticStop::Refused(
                    b,
                )))),
            ) => {
                assert_eq!(function, "narrow");
                assert_eq!(a, b);
            }
            _ => panic!("{function}: {actual:?} vs {expected:?}"),
        }
        let bytes = |evaluation| {
            let context = fsl_replay_base::test_support::FixtureContext::new();
            let mut call = fsl_replay::convert_outcome_for_test(
                evaluation,
                package.checker_record(),
                std::slice::from_ref(unit.source()),
                &context.exec(),
            )
            .unwrap();
            outcome_document_bytes(
                &fsl_replay::OutcomeDocument::from_call(&mut call, None).unwrap(),
            )
            .unwrap()
        };
        assert_eq!(bytes(actual), bytes(expected));
    }
}

fn assert_jit_request_error(path: &Path) -> Value {
    let baseline =
        command::run(&mut RunRequest::new(path, crate::negotiation::fr290())).unwrap_err();
    assert_eq!(baseline.category().exit_code(), 20, "{baseline:?}");
    let expected = baseline.value().unwrap();
    let supplies = SuppliedBackends {
        jit: Some(&fsl_jit::Jit),
        aot: None,
    };
    let mut request = with_duplicate_provider(path);
    let preflight = command::preflight_execution(
        Choice::Jit,
        path,
        request.limits,
        &filament_exact::Cancel::new(),
    )
    .err()
    .expect("a malformed call must refuse before provider startup");
    request.execution = Some(RunExecution::supplied(Choice::Jit, &supplies));
    let supplied = command::run(&mut request).unwrap_err();
    for error in [preflight, supplied] {
        assert_eq!(error.category().exit_code(), 20, "{error:?}");
        assert_eq!(error.value().unwrap(), expected);
    }
    expected
}

#[trace("FR-1047-AC-10", "FR-1047-AC-13", "FR-1047-AC-14", "FR-296-AC-8")]
#[test]
fn jit_missing_selector_preserves_source_and_package_error_order() {
    let directory = tempfile::tempdir().unwrap();
    let mut program = json!({"format":"native-run/1", "request":{
        "models":[], "program":{"source":source("p.fsl")}
    }});
    let mut package = json!({"format":"native-run/1", "request":{
        "models":[], "package":{"file":"p.json"}
    }});
    for job in [&program, &package] {
        let error = assert_jit_request_error(&write(directory.path(), job));
        assert_eq!(error["stage"], "request");
        assert_eq!(
            error["message"],
            "a 1-draft program runs through the spine; the request selects no call"
        );
        assert_eq!(
            error["details"],
            json!({"missing":[["/request/call","/request/clause","/request/items"]]})
        );
    }
    program["request"]["program"]["source"]["formal_revision"] = json!(0);
    package["request"]["libraries"] =
        json!([{"identity":"example/lib0","source":source("lib.fsl")}]);
    for (job, first) in [(program, "formal_revision"), (package, "libraries")] {
        let error = assert_jit_request_error(&write(directory.path(), &job));
        assert!(error.to_string().contains(first), "{error}");
        assert!(error["details"].get("missing").is_none());
    }
}

#[trace("FR-296-AC-8")]
#[test]
fn jit_rejects_wrong_kind_call_and_program_before_provider_registration() {
    let directory = tempfile::tempdir().unwrap();
    let path = add(directory.path(), false);
    let valid: Value = serde_json::from_slice(&std::fs::read(&path).unwrap()).unwrap();
    for member in ["call", "program"] {
        for wrong in [Value::Null, json!(false), json!([]), json!("wrong")] {
            let mut job = valid.clone();
            job["request"][member] = wrong;
            assert_jit_request_error(&write(directory.path(), &job));
        }
    }
}
