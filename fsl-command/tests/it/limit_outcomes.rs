// SPDX-License-Identifier: AGPL-3.0-or-later
//! Public command guards for caller limits and cancellation (FR-255, FR-285).
//! Exercise every accepted name on its own, preserving a fresh request per run.

mod analysis;
mod synthesis;

use crate::negotiation::Fr290;
use crate::package_run::{compile_graph, graph_clause, source};
use filament_exact::{Cancel, CancelCause};
use fsl_command::command::{self, CommandLimits, ExportSelection, RequestOverrides, RunRoute};
use fsl_foundation::{Setting, SettingLimits, SettingName};
use ix_trace_rs::trace;
use serde_json::{json, Value};
use std::collections::BTreeMap;
use std::path::{Path, PathBuf};
use std::sync::{Arc, Weak};

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Phase {
    Control,
    Limit(SettingName, u64),
    Before,
    During,
}

impl Phase {
    fn cancel(self) -> Arc<Cancel> {
        if self == Self::During {
            // A weak reference keeps the observed token from owning itself.
            return Arc::new_cyclic(|weak: &Weak<Cancel>| {
                let handle = weak.clone();
                Cancel::observing(move || {
                    handle
                        .upgrade()
                        .expect("live command handle")
                        .cancel(CancelCause::Requested);
                })
            });
        }
        let handle = Arc::new(Cancel::new());
        if self == Self::Before {
            handle.cancel(CancelCause::Requested);
        }
        handle
    }

    fn apply(self, caller: &mut CommandLimits) {
        if let Self::Limit(name, bound) = self {
            caller.set(name, bound).unwrap();
        }
    }

    fn with_overrides<T>(self, run: impl FnOnce(RequestOverrides<'_>) -> T) -> T {
        let stages;
        let accounting;
        let mut overrides = RequestOverrides::default();
        match self {
            Self::Limit(SettingName::Stage(key), bound) => {
                stages = BTreeMap::from([(key, bound)]);
                overrides.limits = Some(&stages);
            }
            Self::Limit(SettingName::Accounting(key), bound) => {
                accounting = BTreeMap::from([(key, bound)]);
                overrides.accounting = Some(&accounting);
            }
            _ => {}
        }
        run(overrides)
    }
}

struct Outcome {
    exit: u8,
    value: Value,
}

impl Outcome {
    fn new(exit: u8, value: Value) -> Self {
        Self { exit, value }
    }

    fn error(error: &command::RunError) -> Self {
        Self::new(error.category().exit_code(), error.value().unwrap())
    }

    fn document(doc: &fsl_replay::OutcomeDocument) -> Self {
        let bytes = fsl_command::outcome_format::outcome_document_bytes(doc).unwrap();
        Self::new(
            doc.category().exit_code(),
            serde_json::from_slice(&bytes).unwrap(),
        )
    }

    fn run(result: Result<command::RunResult, Box<command::RunError>>) -> Self {
        match result {
            Ok(result) => {
                if let Some(doc) = result.outcome {
                    let projection = Self::document(&doc);
                    if invariant(&projection.value) || projection.exit == 30 {
                        return projection;
                    }
                }
                Self::new(result.exit_code, result.value.as_value().clone())
            }
            Err(error) => Self::error(&error),
        }
    }
}

fn invariant(value: &Value) -> bool {
    match value {
        Value::Object(map) => map.values().any(invariant),
        Value::Array(items) => items.iter().any(invariant),
        Value::String(name) => name == "runtime_invariant",
        _ => false,
    }
}

fn guard(route: RunRoute, expected_exit: u8, mut execute: impl FnMut(Phase) -> Outcome) {
    let names = command::accepted_settings(route);
    let mut phases = vec![Phase::Control];
    for name in names {
        // The same parser a caller goes through decides which counts must be positive.
        let bound =
            u64::from(matches!(name, SettingName::Stage(stage) if stage.is_positive_count()));
        let operand = format!("{}={bound}", name.name());
        assert_eq!(
            fsl_foundation::setting::parse_operands([operand.as_str()]).unwrap(),
            [(name, bound)]
        );
        phases.push(Phase::Limit(name, bound));
    }
    // Check and compile have no cancellation argument. The argv wrapper,
    // replay and export paths consume neither RunRequest cancellation token.
    if !matches!(
        route,
        RunRoute::Check
            | RunRoute::CheckArgv
            | RunRoute::Compile
            | RunRoute::ModelUnitCompile
            | RunRoute::Replay
            | RunRoute::Export
            | RunRoute::PackageExport
            | RunRoute::ExportEvidence
    ) {
        phases.push(Phase::Before);
        // Only these requests reach a public cancellation boundary during
        // work. The plain package call has no requirement items, the
        // state-clause readers and call batch run with their own handles,
        // and the finite synthesis and lowering requests use their own
        // search budgets. Passing a token to those routes cannot trip it.
        if matches!(
            route,
            RunRoute::Call
                | RunRoute::ValueInvariants
                | RunRoute::RefinementTransfer
                | RunRoute::VerificationPlan
                | RunRoute::Analyze
                | RunRoute::Monitor
        ) {
            phases.push(Phase::During);
        }
    }
    // These fixtures stop before any higher-priority result settles.
    let observes_cancel = phases.contains(&Phase::During);
    let mut failures = Vec::new();
    for phase in phases {
        let label = match phase {
            Phase::Limit(name, bound) => format!("{}={bound}", name.name()),
            other => format!("{other:?}"),
        };
        let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| execute(phase)));
        let Ok(outcome) = result else {
            failures.push(format!("{route:?} {label} panicked"));
            continue;
        };
        let broken = invariant(&outcome.value);
        // FR-285-AC-3 applies to a whole-command stage failure. Individual
        // item stops may be outranked by a different item in the aggregate.
        let stage_limit = outcome.value["code"] == "stage_limit_exceeded"
            || outcome.value["diagnostics"][0]["code"] == "stage_limit_exceeded";
        // FSpec FR-805-AC-13 classifies the plan request's I2 package read
        // as a refusal. Other stage limits still have to be incomplete.
        let reader_refusal = matches!(
            route,
            RunRoute::Synthesis | RunRoute::PlanSynthesis | RunRoute::ValueSynthesis
        ) && outcome.value["stage"] == "package_read";
        let expected_limit_exit = if reader_refusal { 20 } else { 22 };
        if !matches!(phase, Phase::Limit(..)) {
            eprintln!(
                "{route:?} {label} exit={} runtime_invariant={broken}",
                outcome.exit
            );
        }
        if broken
            || outcome.exit == 30
            || (stage_limit && outcome.exit != expected_limit_exit)
            || (observes_cancel
                && matches!(phase, Phase::Before | Phase::During)
                && outcome.exit != 22)
            || (phase == Phase::Control && outcome.exit != expected_exit)
        {
            failures.push(format!(
                "{route:?} {label} exit={} runtime_invariant={broken} {}",
                outcome.exit, outcome.value
            ));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

// The plan checks cancellation during analysis, but need not charge a
// meter before its first check. Request it at negotiation in that case.
struct CancelAtNegotiation<'a>(&'a Cancel);

impl fsl_analyze::analyze::document::Negotiate for CancelAtNegotiation<'_> {
    fn negotiate(
        &self,
        item: &fsl_analyze::analyze::ClaimItem,
        candidates: &fsl_route::CandidateOutcome,
    ) -> (
        fsl_route::routing::RouteDisposition,
        Option<fsl_analyze::analyze::DispositionDiagnostic>,
    ) {
        self.0.cancel(CancelCause::Requested);
        Fr290.negotiate(item, candidates)
    }
}

fn guard_run(route: RunRoute, path: &Path, expected_exit: u8) {
    let export = match route {
        RunRoute::Export | RunRoute::PackageExport => Some(ExportSelection::Ordinary),
        RunRoute::ExportEvidence => Some(ExportSelection::Evidence),
        _ => None,
    };
    guard(route, expected_exit, |phase| {
        let cancel = phase.cancel();
        phase.with_overrides(|overrides| {
            let trigger = CancelAtNegotiation(&cancel);
            let negotiation: &dyn fsl_analyze::analyze::document::Negotiate =
                if phase == Phase::During {
                    &trigger
                } else {
                    &Fr290
                };
            let request = command::RunRequest {
                overrides,
                export,
                cancel: Some(&cancel),
                ..command::RunRequest::new(path, negotiation)
            };
            // Only a JIT source call consumes prepare limits.
            let result = if matches!(
                phase,
                Phase::Limit(
                    SettingName::Stage(
                        Setting::PrepareCodeBytes | Setting::PrepareCompileWorkUnits
                    ),
                    _
                )
            ) {
                let selected = command::preflight_execution(
                    filament_eval::ExecutionBackendChoice::Jit,
                    path,
                    request.limits,
                    &cancel,
                )
                .unwrap();
                command::run(&command::RunRequest {
                    execution: Some(selected.execution()),
                    ..request
                })
            } else {
                command::run(&request)
            };
            if phase == Phase::During {
                assert_eq!(
                    cancel.cause(),
                    Some(CancelCause::Requested),
                    "{route:?} reached no in-run cancellation boundary"
                );
            }
            Outcome::run(result)
        })
    });
}

fn write(dir: &Path, file: &str, body: Value) -> PathBuf {
    let path = dir.join(file);
    std::fs::write(&path, serde_json::to_vec(&body).unwrap()).unwrap();
    path
}

fn compile_package(dir: &Path, program: Value) -> Value {
    compile_package_with_models(dir, program, json!([]))
}

fn compile_package_with_models(dir: &Path, program: Value, models: Value) -> Value {
    let path = write(
        dir,
        "compile.json",
        json!({"format":"native-compile/1","request":{
        "models":models,"program":program, "output":{"package":"package.json"},
        "handoff":{"directory":"handoff","package_name":"limit-guard",
            "native_join":{"work_units":1_u64 << 40,"storage":1_u64 << 24}}}}),
    );
    command::compile(&command::CompileRequest::new(&path)).expect("control package");
    json!({"directory":"handoff"})
}

fn unit(dir: &Path) -> Value {
    std::fs::write(
        dir.join("unit.native"),
        "language \"ix:native\" edition \"1-draft\";\n\
        profile v = \"filament.value.complete/v1\";\n\
        function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
    )
    .unwrap();
    json!({"source":source("unit.native")})
}

fn add() -> Value {
    json!({"function":"add","arguments":[
        {"parameter":"a","value":{"type":"integer","value":"1"}},
        {"parameter":"b","value":{"type":"integer","value":"2"}}]})
}

fn run_path(dir: &Path, request: Value) -> PathBuf {
    write(
        dir,
        "run.json",
        json!({"format":"native-run/1","request":request}),
    )
}

/// Inject a deadline cancellation at the first charged checkpoint of a real route.
/// The request and every dependency are valid, so cancellation must be
/// observed through the original handle while the route is doing work.
fn assert_injected_deadline_route_stop(path: &Path) {
    fn has_field(value: &Value, field: &str, expected: &str) -> bool {
        match value {
            Value::Object(fields) => {
                fields.get(field).and_then(Value::as_str) == Some(expected)
                    || fields
                        .values()
                        .any(|value| has_field(value, field, expected))
            }
            Value::Array(items) => items.iter().any(|item| has_field(item, field, expected)),
            _ => false,
        }
    }
    let control = command::run(&command::RunRequest::new(path, &Fr290)).unwrap();
    assert_eq!(control.exit_code, 0, "{}", control.value);
    let cancel: Arc<Cancel> = Arc::new_cyclic(|handle: &Weak<Cancel>| {
        let handle = handle.clone();
        Cancel::observing(move || {
            handle.upgrade().unwrap().cancel(CancelCause::Deadline);
        })
    });
    let result = command::run(&command::RunRequest {
        cancel: Some(&cancel),
        ..command::RunRequest::new(path, &Fr290)
    });
    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    let document = match result {
        Err(error) => {
            let envelope = error.value().unwrap();
            assert_eq!(envelope["code"], "cancelled", "{envelope}");
            assert_eq!(envelope["cause"], "deadline", "{envelope}");
            assert!(envelope["stage"].is_string(), "{envelope}");
            assert_eq!(error.category().exit_code(), 22);
            error.outcome_document()
        }
        Ok(result) => {
            assert_eq!(result.exit_code, 22, "{}", result.value);
            match result.outcome {
                Some(document) => document,
                None => {
                    let value = &result.value.as_value()["synthesis"];
                    assert_eq!(value["status"], "incomplete", "{value}");
                    assert_eq!(
                        value["cause"],
                        json!({"kind":"cancelled","cause":"deadline"}),
                        "{value}"
                    );
                    assert_eq!(value["declaration"], "Pick", "{value}");
                    assert!(value["candidate"].is_null(), "{value}");
                    return;
                }
            }
        }
    };
    let value: Value = serde_json::from_slice(
        &fsl_command::outcome_format::outcome_document_bytes(&document).unwrap(),
    )
    .unwrap();
    assert!(
        matches!(value["operation"].as_str(), Some("execute" | "monitor")),
        "{value}"
    );
    assert_eq!(value["category"], "incomplete", "{value}");
    assert!(
        has_field(&value, "cause", "deadline") || has_field(&value, "source", "deadline"),
        "{value}"
    );
    assert!(
        value["result"].is_null() || value["result"]["kind"] == "incomplete",
        "{value}"
    );
    for (index, item) in value["items"].as_array().unwrap().iter().enumerate() {
        assert_eq!(item["request_index"], index, "{item}");
        assert_eq!(item["category"], "incomplete", "{item}");
    }
}

#[test]
#[trace("FR-287-AC-15", "FR-276-AC-7")]
fn injected_deadline_stops_actual_source_and_package_calls() {
    let dir = tempfile::tempdir().unwrap();
    let program = unit(dir.path());
    let package = compile_package(dir.path(), program.clone());
    for request in [
        json!({"models":[],"program":program,"call":add()}),
        json!({"models":[],"package":package,"call":add()}),
    ] {
        assert_injected_deadline_route_stop(&run_path(dir.path(), request));
    }
}

#[test]
#[trace("FR-287-AC-15", "FR-276-AC-7")]
fn injected_deadline_stops_actual_source_and_package_clauses() {
    let dir = tempfile::tempdir().unwrap();
    let models = compile_graph(dir.path());
    for owner in [
        json!({"program":{"source":source("program.fsl")}}),
        json!({"package":{"directory":"handoff"}}),
    ] {
        let mut request = json!({"models":models,"clause":graph_clause("Low","a")});
        request
            .as_object_mut()
            .unwrap()
            .extend(owner.as_object().unwrap().clone());
        assert_injected_deadline_route_stop(&run_path(dir.path(), request));
    }
}

#[test]
#[trace("FR-285-AC-3")]
fn check() {
    let dir = tempfile::tempdir().unwrap();
    unit(dir.path());
    guard(RunRoute::Check, 0, |phase| {
        let mut inputs = command::CheckInputs::default();
        if let Phase::Limit(name, bound) = phase {
            let SettingName::Stage(setting) = name else {
                panic!("unexpected accounting setting")
            };
            if setting == Setting::EvaluationDeadlineMs {
                inputs.deadline_ms = bound;
            } else {
                assert!(inputs.limits.set_bound(setting, bound));
            }
        }
        let check = command::check_outcome(&dir.path().join("unit.native"), &inputs);
        Outcome::document(check.document())
    })
}

#[test]
#[trace("FR-285-AC-1")]
fn check_argv() {
    let dir = tempfile::tempdir().unwrap();
    unit(dir.path());
    let path = write(
        dir.path(),
        "check.json",
        json!({"argv":["check","unit.native"]}),
    );
    guard_run(RunRoute::CheckArgv, &path, 0);
}

fn guard_compile(dir: &Path, route: RunRoute, request: Value) {
    let path = write(
        dir,
        "compile.json",
        json!({"format":"native-compile/1","request":request}),
    );
    guard(route, 0, |phase| {
        phase.with_overrides(|overrides| {
            match command::compile(&command::CompileRequest {
                overrides,
                ..command::CompileRequest::new(&path)
            }) {
                Ok(result) => {
                    assert!(!result.package_bytes().is_empty());
                    let result = Outcome::document(result.document());
                    if phase == Phase::Control {
                        assert_eq!(
                            result.value["last_stage"],
                            if route == RunRoute::ModelUnitCompile {
                                "I1"
                            } else {
                                "S4"
                            }
                        );
                    }
                    result
                }
                Err(error) => Outcome::error(&error),
            }
        })
    });
}

#[test]
#[trace("FR-285-AC-3")]
fn compile() {
    let dir = tempfile::tempdir().unwrap();
    guard_compile(
        dir.path(),
        RunRoute::Compile,
        json!({"models":[],"program":unit(dir.path())}),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn model_unit_compile() {
    let dir = tempfile::tempdir().unwrap();
    std::fs::write(
        dir.path().join("shop.fsl"),
        r#"language "ix:native" edition "1-draft";
domain "example/shop";
object Order identity (id) {
  id: Int[0, 999];
  total: Int[0, 100];
  operation pay(): Boolean modifies self.total;
}
population orders: Order;
"#,
    )
    .unwrap();
    guard_compile(
        dir.path(),
        RunRoute::ModelUnitCompile,
        json!({"program":{"source":source("shop.fsl")}}),
    );
}

#[test]
#[trace("FR-285-AC-3")]
fn call() {
    let dir = tempfile::tempdir().unwrap();
    let path = run_path(
        dir.path(),
        json!({"models":[],"program":unit(dir.path()),"call":add()}),
    );
    guard_run(RunRoute::Call, &path, 0);
}

#[test]
#[trace("FR-285-AC-3")]
fn package_call() {
    let dir = tempfile::tempdir().unwrap();
    let package = compile_package(dir.path(), unit(dir.path()));
    let path = run_path(
        dir.path(),
        json!({"models":[],"package":package,"call":add()}),
    );
    guard_run(RunRoute::PackageCall, &path, 0);
}

fn guard_clause(route: RunRoute) {
    let dir = tempfile::tempdir().unwrap();
    let models = compile_graph(dir.path());
    let mut request = json!({"models":models,"clause":graph_clause("Low","a")});
    if route == RunRoute::PackageClause {
        request["package"] = json!({"directory":"handoff"});
    } else {
        request["program"] = json!({"source":source("program.fsl")});
    }
    guard_run(route, &run_path(dir.path(), request), 0);
}

#[test]
#[trace("FR-285-AC-3")]
fn clause() {
    guard_clause(RunRoute::Clause);
}

#[test]
#[trace("FR-285-AC-3")]
fn package_clause() {
    guard_clause(RunRoute::PackageClause);
}

#[test]
#[trace("FR-285-AC-3")]
fn items() {
    let dir = tempfile::tempdir().unwrap();
    let path = run_path(
        dir.path(),
        json!({"models":[],"program":unit(dir.path()),
        "items":{"selections":[{"call":add()}]}}),
    );
    guard_run(RunRoute::Items, &path, 0);
}

fn counter(dir: &Path) -> Value {
    std::fs::write(
        dir.join("unit.native"),
        include_str!("../fixtures/cli-contract/counter.native"),
    )
    .unwrap();
    std::fs::write(
        dir.join("counter.json"),
        include_bytes!("../fixtures/cli-contract/counter.semantic-ir.json"),
    )
    .unwrap();
    let body: Value = serde_json::from_str(
        &command::request_example("native-run/1", Some(ExportSelection::Evidence)).unwrap(),
    )
    .unwrap();
    body["request"].clone()
}

fn guard_export(route: RunRoute) {
    let dir = tempfile::tempdir().unwrap();
    let mut request = if route == RunRoute::PackageExport {
        compile_package(dir.path(), unit(dir.path()));
        json!({"models":[],"package":{"file":"package.json",
            "source_package":{"identity":"recorded:package-run-unit","version":"7"}}})
    } else {
        let mut request = counter(dir.path());
        request.as_object_mut().unwrap().remove("export_evidence");
        request
    };
    request["export"] = json!({"profile":"filament.output.tla2/v1","obligations":["Bounded"],"minimum_fidelity":"any"});
    guard_run(route, &run_path(dir.path(), request), 0);
}

#[test]
#[trace("FR-285-AC-3")]
fn export() {
    guard_export(RunRoute::Export);
}

#[test]
#[trace("FR-285-AC-3")]
fn package_export() {
    guard_export(RunRoute::PackageExport);
}

#[test]
#[trace("FR-285-AC-3")]
fn export_evidence() {
    // Bind a real counter package. With no configured TLC the control
    // reaches the host boundary, then reports unsupported (exit 21).
    assert!(["FSL_TOOL_JAVA", "FSL_TOOL_TLA2TOOLS"]
        .iter()
        .all(|key| std::env::var_os(key).is_none()));
    let dir = tempfile::tempdir().unwrap();
    let path = run_path(dir.path(), counter(dir.path()));
    guard_run(RunRoute::ExportEvidence, &path, 21);
}

/// A native caller can supply a u64 even when the emitted accounting count
/// is restricted to integers representable exactly in canonical JSON.
#[test]
#[trace("FR-255-AC-49")]
fn analyze_count_outside_exact_json_range() {
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/corpus/refinement");
    let path = corpus.join("hyper-single-impossible.analyze.json");
    let control_negotiated = Cancel::new();
    let run = |caller: &CommandLimits| {
        Outcome::run(command::analyze_with_limits(
            &path,
            command::RunLimits::default(),
            caller,
            &CancelAtNegotiation(&control_negotiated),
            &Cancel::new(),
        ))
    };
    let control = run(&CommandLimits::analyze());
    assert_eq!(control_negotiated.cause(), Some(CancelCause::Requested));
    assert_eq!(control.exit, 10, "{}", control.value);
    assert_eq!(control.value["items"][0]["record"]["result"], "refuted");
    let mut failures = Vec::new();
    for (setting, bound) in [
        Setting::ModelCheckMaxStates,
        Setting::ModelCheckMaxTransitions,
        Setting::ModelCheckMaxAutomatonStates,
        Setting::ModelCheckMaxRelationTuples,
        Setting::ModelCheckMaxWalkSteps,
        Setting::HybridMaxSolverSteps,
    ]
    .into_iter()
    .map(|setting| (setting, 9_007_199_254_740_992))
    .chain([(Setting::ModelCheckMaxStates, 0)])
    {
        let mut caller = CommandLimits::analyze();
        if bound == 0 {
            // Native callers can install zero without parsing a CLI operand.
            assert!(caller.set_bound(setting, bound));
        } else {
            caller.set(SettingName::Stage(setting), bound).unwrap();
        }
        let negotiated = Cancel::new();
        let error = command::analyze_with_limits(
            &path,
            command::RunLimits::default(),
            &caller,
            &CancelAtNegotiation(&negotiated),
            &Cancel::new(),
        )
        .expect_err("an out-of-domain count must refuse before execution");
        let outcome = Outcome::error(&error);
        let label = format!(
            "{}={bound} exit={} code={}",
            setting.name(),
            outcome.exit,
            outcome.value["code"]
        );
        eprintln!("{label}");
        if outcome.exit != 20
            || invariant(&outcome.value)
            || negotiated.cause().is_some()
            || outcome.value["stage"] != "request"
            || outcome.value["code"] != "invalid-request"
            || !matches!(&error.cause, command::RunCause::AnalyzeRequest {member, ..} if member == setting.name())
            || !outcome.value["message"]
                .as_str()
                .is_some_and(|message| message.contains(setting.name()))
        {
            failures.push(format!("{label} {}", outcome.value));
        }
    }
    assert!(failures.is_empty(), "{}", failures.join("\n"));
}

#[test]
#[trace("FR-001-AC-3")]
fn malformed_analyze_bytes_refuse_before_encoding() {
    let dir = tempfile::tempdir().unwrap();
    let body = json!({"format":"native-analyze/1","request":{"models":[],"program":unit(dir.path()),"documents":[],"items":[]}});
    let path = write(dir.path(), "analysis.json", body);
    let control = command::analyze(&path, &Fr290, &Cancel::new()).unwrap();
    assert_eq!(control.exit_code, 0);
    let limits = command::AnalyzeReadLimits {
        bytes: 1 << 20,
        items: 10,
        replay_cases: 100,
    };
    command::with_analyze_execution(
        &path,
        command::RunLimits::default(),
        &CommandLimits::analyze(),
        &Fr290,
        Vec::new(),
        &fsl_analyze::provider::ProviderOptions::default(),
        &Cancel::new(),
        |execution| {
            let (reader, _) = execution.into_parts();
            for input in [&b"{"[..], &[0xff_u8]] {
                assert!(matches!(
                    reader.read(input, limits),
                    Err(command::AnalyzeReadError::Json(_))
                ));
            }
        },
    )
    .unwrap();
    for (file, stage, code) in [
        ("unit.native", "source", "invalid_utf8"),
        ("analysis.json", "request", "invalid-request"),
    ] {
        let target = dir.path().join(file);
        let original = std::fs::read(&target).unwrap();
        std::fs::write(&target, [0xff]).unwrap();
        let error = command::analyze(&path, &Fr290, &Cancel::new()).unwrap_err();
        std::fs::write(target, original).unwrap();
        let outcome = Outcome::error(&error);
        eprintln!(
            "invalid UTF-8 {file} exit={} {}",
            outcome.exit, outcome.value
        );
        assert_eq!(outcome.exit, 20);
        assert!(!invariant(&outcome.value));
        assert_eq!(outcome.value["stage"], stage);
        assert_eq!(outcome.value["code"], code);
        if stage == "source" {
            assert_eq!(outcome.value["details"]["path"], file);
            assert_eq!(outcome.value["details"]["code"], code);
        }
    }
}

#[test]
#[trace("FR-620-AC-3")]
fn analyze_out_of_range_seed_and_deadline() {
    let dir = tempfile::tempdir().unwrap();
    let corpus = Path::new(env!("CARGO_MANIFEST_DIR")).join("../tests/corpus/refinement");
    let mut body: Value = serde_json::from_slice(
        &std::fs::read(corpus.join("hyper-single-impossible.analyze.json")).unwrap(),
    )
    .unwrap();
    for pointer in [
        "/request/program/source/file",
        "/request/models/0/source/file",
        "/request/documents/0/file",
    ] {
        let file = body.pointer_mut(pointer).unwrap();
        let original = Path::new(file.as_str().unwrap());
        let name = original.file_name().unwrap().to_owned();
        std::fs::copy(corpus.join(original), dir.path().join(&name)).unwrap();
        *file = json!(name.to_str().unwrap());
    }
    // Exercise the state graph's sampling seed reader. A hyperproperty
    // does not use the caller's witness sampling seed.
    let source = dir.path().join(
        body["request"]["program"]["source"]["file"]
            .as_str()
            .unwrap(),
    );
    let mut program = std::fs::read_to_string(&source).unwrap();
    program.push_str("\npossible ReachThree using v over (c: M::Counter) { c.value = 3 }\n");
    std::fs::write(source, program).unwrap();
    body["request"]["items"] =
        json!([{"claim":"ReachThree","temporal":{"witness_samples":3,"seed":7}}]);
    let run = |body, negotiated: &Cancel| {
        let path = write(dir.path(), "analyze.json", body);
        Outcome::run(command::analyze(
            &path,
            &CancelAtNegotiation(negotiated),
            &Cancel::new(),
        ))
    };
    let control_negotiated = Cancel::new();
    let control = run(body.clone(), &control_negotiated);
    assert_eq!(control_negotiated.cause(), Some(CancelCause::Requested));
    assert_eq!(control.exit, 0, "{}", control.value);
    assert_eq!(control.value["items"][0]["record"]["result"], "proved");
    let mut count = body.clone();
    count["request"]["deadline_ms"] = json!(9_007_199_254_740_992_u64);
    body["request"]["items"][0]["temporal"]["seed"] = json!("18446744073709551616");
    for (name, request) in [("deadline_ms", count), ("temporal.seed", body)] {
        let negotiated = Cancel::new();
        let outcome = run(request, &negotiated);
        eprintln!("{name} exit={} {}", outcome.exit, outcome.value);
        assert_eq!(outcome.exit, 20, "{name}: {}", outcome.value);
        assert!(!invariant(&outcome.value));
        if name == "temporal.seed" {
            let diagnostic = &outcome.value["items"][0]["record"]["diagnostic"];
            assert_eq!(diagnostic["code"], "invalid_runtime_input");
            assert_eq!(diagnostic["detail"]["member"], name);
        } else {
            assert_eq!(negotiated.cause(), None);
            assert_eq!(outcome.value["stage"], "request");
            assert_eq!(outcome.value["code"], "invalid-request");
            assert!(outcome.value["message"]
                .as_str()
                .unwrap()
                .contains("deadline_ms"));
            assert!(outcome.value.get("items").is_none());
        }
    }
}
