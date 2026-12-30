// SPDX-License-Identifier: AGPL-3.0-or-later
#![allow(
    dead_code,
    reason = "shared fixture support spans split integration test binaries"
)]
//! Shared harness for the `native-analyze/1` stubs (FR-620 to FR-636): writes
//! a request document and its files into a fresh directory, hands it to the
//! in-process command adapter (`fsl_command::command::analyze`) with an FSpec
//! FR-290 negotiation double standing for the driver's `negotiate_*`, and
//! returns the exit code and the FR-286 outcome document. The driver binary is not used:
//! the language repository cannot depend on the driver, and the adapter is
//! the library half every frontend calls.

use std::path::{Path, PathBuf};
use std::sync::atomic::{AtomicU64, Ordering};

use serde_json::{json, Value};

use crate::counter::{clause_text, document, unit_text, CONTRACT};

/// Test entry for callers that begin with limits and a cancellation handle.
/// Production settlement paths pass their already-created execution context.
pub(crate) fn settle_run_for_test(
    run: fsl_analyze::analyze::document::AnalyzeRun<'_>,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
) -> Result<
    fsl_analyze::analyze::document::SettledRun,
    fsl_analyze::analyze::document::AnalyzeDocumentError,
> {
    let root = run.limits.route_root(cancel);
    let mut owner = root.exec();
    fsl_analyze::analyze::document::settle_run(run, negotiate, &mut owner)
}

pub(crate) fn settle_run_with_checkpoint_for_test(
    run: fsl_analyze::analyze::document::AnalyzeRun<'_>,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
    operation: fsl_replay::Operation,
    checkpoint: fsl_analyze::analyze::ItemCheckpoint<'_>,
) -> Result<
    fsl_analyze::analyze::document::SettledRun,
    fsl_analyze::analyze::document::AnalyzeDocumentError,
> {
    let root = run.limits.route_root(cancel);
    let mut owner = root.exec();
    fsl_analyze::analyze::document::settle_run_with_checkpoint(
        run, negotiate, &mut owner, operation, checkpoint,
    )
}

pub(crate) fn settle_run_with_temporal_smt_outcomes_for_test(
    run: fsl_analyze::analyze::document::AnalyzeRun<'_>,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
    evidence: Vec<fsl_analyze::analyze::document::TemporalSmtOutcomeEvidence>,
) -> Result<
    fsl_analyze::analyze::document::SettledRun,
    fsl_analyze::analyze::document::AnalyzeDocumentError,
> {
    let root = run.limits.route_root(cancel);
    let mut owner = root.exec();
    fsl_analyze::analyze::document::settle_run_with_temporal_smt_outcomes(
        run, negotiate, &mut owner, evidence,
    )
}

pub(crate) fn analyze_document_for_test(
    run: fsl_analyze::analyze::document::AnalyzeRun<'_>,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    cancel: &filament_exact::Cancel,
) -> Result<(serde_json::Value, u8), fsl_analyze::analyze::document::AnalyzeDocumentError> {
    let root = run.limits.route_root(cancel);
    let mut owner = root.exec();
    fsl_analyze::analyze::document::analyze_document(run, negotiate, &mut owner)
}

pub(crate) fn with_admitted_analyze_for_test<'a, R>(
    run: fsl_analyze::analyze::document::AnalyzeRun<'a>,
    registry: &'a fsl_route::Registry,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    cancel: &'a filament_exact::Cancel,
    visit: impl FnOnce(
        fsl_analyze::analyze::document::AdmittedAnalyze<
            '_,
            fsl_analyze::analyze::document::AnalyzeDocumentError,
        >,
    ) -> R,
) -> Result<R, fsl_analyze::analyze::document::AnalyzeDocumentError> {
    let root = run.limits.route_root(cancel);
    let mut owner = root.exec();
    fsl_analyze::analyze::document::with_admitted_analyze(
        run, registry, negotiate, &mut owner, visit,
    )
}

/// The output owner of the explicitly supplied analysis request limits.
pub(crate) fn output_admission_for_limits(
    limits: &fsl_analyze::analyze::AnalyzeLimits,
) -> fsl_foundation::budget::OutputAdmission {
    fsl_foundation::budget::OutputAdmission::new(fsl_foundation::budget::OutputAdmissionLimits {
        projected_nodes: limits.subject.emit.projected_nodes,
    })
}

/// One command-adapter outcome: its exit code and its document bytes.
pub(crate) struct Run {
    pub(crate) exit: i32,
    pub(crate) stdout: Vec<u8>,
}

/// A counterexample step names its state by `key` alone, in FSpec's closed
/// `State` object; the key is the unpadded base64url spelling of the state's
/// canonical bytes, so the state is read back from it.
pub(crate) fn decoded_state(post_state: &Value) -> Value {
    use base64::Engine;
    assert_eq!(
        post_state,
        &json!({"key": post_state["key"]}),
        "a step's state is `key` alone"
    );
    let bytes = base64::engine::general_purpose::URL_SAFE_NO_PAD
        .decode(post_state["key"].as_str().expect("a state key"))
        .expect("unpadded base64url");
    serde_json::from_slice(&bytes).expect("canonical state bytes")
}

impl Run {
    /// Render the original typed command result after a caller inspects it.
    pub(crate) fn from_analyze_result(
        result: Result<fsl_command::command::RunResult, Box<fsl_command::command::RunError>>,
    ) -> Self {
        match result {
            Ok(result) => Self {
                exit: i32::from(result.exit_code),
                stdout: result.value.to_string().into_bytes(),
            },
            Err(error) => Self {
                exit: i32::from(error.category().exit_code()),
                stdout: fsl_command::outcome_format::outcome_document_bytes(
                    &error.outcome_document(),
                )
                .expect("the edge writer serializes the outcome document"),
            },
        }
    }

    /// The machine-mode outcome document.
    pub(crate) fn document(&self) -> Value {
        let document: Value = serde_json::from_slice(&self.stdout).unwrap_or_else(|error| {
            panic!(
                "the outcome is one JSON document ({error}); exit {}",
                self.exit
            )
        });
        document
    }

    /// The outcome item at `index`.
    pub(crate) fn item(&self, index: usize) -> Value {
        self.document()["items"][index].clone()
    }
}

/// The admitted four-label caller invocation shared by native request fixtures.
pub(crate) fn function_invocation() -> Value {
    json!({
        "authority": "agent-ix",
        "identity": "ix://test/analyze-invocation",
        "revision_namespace": "git",
        "revision": "0123456789abcdef0123456789abcdef01234567"
    })
}

/// A fresh directory holding one request's files.
pub(crate) struct Workspace {
    dir: PathBuf,
}

impl Workspace {
    pub(crate) fn new(name: &str) -> Self {
        static NEXT_WORKSPACE: AtomicU64 = AtomicU64::new(0);
        loop {
            let call = NEXT_WORKSPACE.fetch_add(1, Ordering::Relaxed);
            let dir = std::env::temp_dir()
                .join(format!("fsl-analyze-{name}-{}-{call}", std::process::id()));
            match std::fs::create_dir(&dir) {
                Ok(()) => return Self { dir },
                Err(error) if error.kind() == std::io::ErrorKind::AlreadyExists => continue,
                Err(error) => panic!("a scratch directory is created: {error}"),
            }
        }
    }

    pub(crate) fn write(&self, name: &str, bytes: &[u8]) -> PathBuf {
        let path = self.dir.join(name);
        if let Some(parent) = path.parent() {
            std::fs::create_dir_all(parent).expect("the file's directory");
        }
        std::fs::write(&path, bytes).expect("the file is written");
        path
    }

    /// The path of `name` in the workspace.
    pub(crate) fn path(&self, name: &str) -> PathBuf {
        self.dir.join(name)
    }
}

/// The handoff directory FR-850's `package` selection names.
pub(crate) const HANDOFF: &str = "handoff";

/// Compile the `models` and `program` of `request` (a `native-analyze/1`
/// request object over files already in `ws`, with the `libraries` its
/// program imports) into the FR-517 handoff directory [`HANDOFF`]; returns
/// `request` with `package` selecting that directory in place of `program`
/// and `libraries`, and the handoff's package bytes.
pub(crate) fn package_selection(ws: &Workspace, request: &Value) -> (Value, Vec<u8>) {
    package_selection_named(ws, request, "analyze-unit")
}

/// Compile a single-unit handoff under the caller's explicit package namespace.
pub(crate) fn package_selection_named(
    ws: &Workspace,
    request: &Value,
    package_name: &str,
) -> (Value, Vec<u8>) {
    package_selection_named_with_mode(
        ws,
        request,
        package_name,
        filament_semantic_value::checking::CheckMode::Linked,
    )
}

/// The same public handoff boundary under an explicit checking mode.
pub(crate) fn package_selection_named_with_mode(
    ws: &Workspace,
    request: &Value,
    package_name: &str,
    mode: filament_semantic_value::checking::CheckMode,
) -> (Value, Vec<u8>) {
    let mut compiled = json!({
        "models": request["models"], "program": request["program"],
        "handoff": {"directory": HANDOFF, "package_name": package_name,
            "native_join": {"storage": 1_u64 << 24}}});
    if matches!(mode, filament_semantic_value::checking::CheckMode::Kernel) {
        compiled["check_mode"] = json!("kernel");
    }
    if let Some(libraries) = request.get("libraries") {
        compiled["libraries"] = libraries.clone();
    }
    if let Some(clocks) = request.get("clocks") {
        compiled["clocks"] = clocks.clone();
    }
    let compile = json!({"format": "native-compile/1", "request": compiled});
    let compile_path = ws.write("compile.json", compile.to_string().as_bytes());
    let package =
        fsl_command::command::compile(&fsl_command::command::CompileRequest::new(&compile_path))
            .map(|outcome| outcome.package_bytes().to_vec())
            .expect("the program compiles");
    let written = std::fs::read(ws.path(&format!("{HANDOFF}/checked-package.json")))
        .expect("the handoff holds its package");
    assert_eq!(written, package, "the handoff holds the compiled package");
    let mut selected = request.clone();
    let members = selected.as_object_mut().expect("a request object");
    members.remove("program");
    members.remove("libraries");
    members.remove("clocks");
    selected["package"] = json!({"directory": HANDOFF});
    (selected, package)
}

/// The FSpec FR-290 settlement the driver's `negotiate_*` gives an item
/// from its candidates, as a test double: one candidate is `supported`, none
/// `unsupported`, several `invalid-request` `ambiguous-backend`, and an
/// unregistered named backend `invalid-request` `unknown-backend`.
pub(crate) struct Fr290;

impl fsl_analyze::analyze::document::Negotiate for Fr290 {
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
        use fsl_analyze::analyze::{DispositionDiagnostic, Payload};
        use fsl_route::routing::RouteDisposition;
        use fsl_semantics::check::NegotiationOutcome;
        Ok(match candidates {
            fsl_route::CandidateOutcome::UnknownBackend(backend) => (
                RouteDisposition::InvalidRequest,
                Some(DispositionDiagnostic {
                    code: NegotiationOutcome::UnknownBackend.code(),
                    payload: Payload::Backend(backend.clone()),
                }),
            ),
            fsl_route::CandidateOutcome::Candidates(set) => match set.candidates() {
                [candidate] => (RouteDisposition::Supported(candidate.clone()), None),
                [] => (
                    RouteDisposition::Unsupported,
                    Some(DispositionDiagnostic {
                        code: NegotiationOutcome::UnsupportedRequestedCapability.code(),
                        payload: Payload::Kind(item.kind),
                    }),
                ),
                _ => (
                    RouteDisposition::InvalidRequest,
                    Some(DispositionDiagnostic::new(
                        NegotiationOutcome::AmbiguousBackend.code(),
                    )),
                ),
            },
        })
    }
}

/// Hand `request` to the command adapter and return its exit code and its
/// outcome document: the result document of an accepted request, or the
/// FR-286 `analyze` document of a refused one.
pub(crate) fn analyze(request: &Path) -> Run {
    analyze_with_providers(request, Vec::new())
}

/// `unit` plus a temporal declaration no item uses, whose clock selection the
/// request supplies or leaves out.
fn with_unused_temporal(unit: &str) -> String {
    let at = unit.find("profile ").expect("a unit with a profile header");
    let end = at + unit[at..].find('\n').expect("a header line end") + 1;
    format!(
        "{}profile unused_ep = \"filament.temporal.event-position.false-extension/v1\";\n{}\n\
         record Sample {{ ok: Boolean; }}\n\
         temporal Unused using unused_ep over (s: Sample) clock \"events\" on origin \
         {{ always[0, 1] holds(s.ok) }}\n",
        &unit[..end],
        &unit[end..],
    )
}

/// `request` over the unit of `ws` with the unused temporal declaration,
/// whose clock selection the request supplies only when `with_clock`; returns
/// the run and the number of strict package reads it started.
pub(crate) fn analyze_with_unused_temporal(
    ws: &Workspace,
    request: &Path,
    with_clock: bool,
) -> (Run, usize) {
    let unit = std::fs::read_to_string(ws.path("program.fsl")).expect("the program is written");
    ws.write("program.fsl", with_unused_temporal(&unit).as_bytes());
    let mut document: Value =
        serde_json::from_slice(&std::fs::read(request).expect("the request is written"))
            .expect("request JSON");
    if with_clock {
        document["request"]["clocks"] =
            json!({"events": {"kind": "event_position", "sequence_authority": "events"}});
    }
    ws.write("analyze.json", document.to_string().as_bytes());
    let before = fsl_package::test_support::strict_read_count();
    let run = analyze(request);
    (run, fsl_package::test_support::strict_read_count() - before)
}

/// [`analyze`] with `providers` registered as the caller's process providers
/// (FR-635), through `fsl_command::command::analyze_with_providers`.
pub(crate) fn analyze_with_providers(
    request: &Path,
    providers: Vec<fsl_analyze::analyze::Engine>,
) -> Run {
    analyze_with_providers_under(
        request,
        providers,
        &fsl_analyze::provider::ProviderOptions::default(),
    )
}

/// [`analyze_with_providers`] under the run's provider `options` (FR-964).
pub(crate) fn analyze_with_providers_under(
    request: &Path,
    providers: Vec<fsl_analyze::analyze::Engine>,
    options: &fsl_analyze::provider::ProviderOptions,
) -> Run {
    Run::from_analyze_result(fsl_command::command::analyze_with_providers(
        request,
        &mut Fr290,
        providers,
        options,
        &filament_exact::Cancel::new(),
    ))
}

/// An initialization snapshot `start` of the Counter fixture's counters.
pub(crate) fn counter_snapshot(objects: &[(&str, i64)]) -> Vec<u8> {
    let objects: Vec<Value> = objects
        .iter()
        .map(|(key, value)| {
            json!({"key": key, "type": "ix://test/counter/Counter",
                "fields": {"value": {"integer": value.to_string()}}})
        })
        .collect();
    json!({
        "format": "filament.state.snapshot/v1",
        "identity": {"authority": "test", "identity": "start"},
        "observation": "current", "model": {"identity": "test/counter"},
        "anchor": {"kind": "initialization", "name": "start"},
        "populations": [{"population": "ix://test/counter/counters", "complete": true,
            "objects": objects}],
    })
    .to_string()
    .into_bytes()
}

/// The `request` object of a `native-analyze/1` document over `program`,
/// the Counter domain package and the snapshot `start`, with `items`.
pub(crate) fn request_members(items: Option<Value>) -> Value {
    let mut request = json!({
        "program": {"source": {"file": "program.fsl", "authority": "test",
            "identity": "analyze-unit", "document": "AnalyzeUnit", "formal_revision": 1}},
        "models": [{"format": "semantic-ir/2.0.0", "source": {"file": "model.json",
            "authority": "test", "identity": "counter-model", "document": "Counter",
            "formal_revision": 1}}],
        "documents": [{"file": "start.json"}],
    });
    if let Some(items) = items {
        request["items"] = items;
    }
    request
}

/// Write the Counter unit with `body` (after the contract), its domain
/// package, the snapshot of counter `a` at 0, and the request whose
/// `request` object is `request`; returns the request path.
pub(crate) fn counter_request_with(ws: &Workspace, body: &str, request: Value) -> PathBuf {
    ws.write(
        "program.fsl",
        unit_text(&format!("{CONTRACT}{body}")).as_bytes(),
    );
    ws.write("model.json", &document(false));
    ws.write("start.json", &counter_snapshot(&[("a", 0)]));
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// [`counter_request_with`] over the default members and `items`.
pub(crate) fn counter_request(ws: &Workspace, body: &str, items: Value) -> PathBuf {
    counter_request_with(ws, body, request_members(Some(items)))
}

/// FR-627's staying Counter: `setTo(n: Int[0, 3])` is enabled only at
/// `value = 0` with `n = 0`, a self-loop. A behaviour may take it forever
/// while `inc` stays enabled, so only fairness on `inc` forces `value = 3`.
pub(crate) const STAY: &str =
    "pre Stay using v on M::Counter::setTo { self.value = 0 and n = 0 }\n\
     post Keeps using v on M::Counter::setTo { self.value = n }\n";

/// [`request_over`] for the staying Counter (the contract, [`STAY`] and
/// `body`) from counter `a` at 0, with checked evidence for `items`.
pub(crate) fn staying_counter_request(ws: &Workspace, body: &str, items: Value) -> PathBuf {
    request_over(
        ws,
        &unit_text(&format!("{CONTRACT}{STAY}{body}")),
        &crate::counter::document_with_ranged_parameter(),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": items, "evidence": "checked"}),
    )
}

/// The Counter with a reset to zero enabled at every value, so its four
/// states form a closed cyclic component.
pub(crate) fn resetting_counter_request(ws: &Workspace, body: &str, items: Value) -> PathBuf {
    let reset = STAY.replace("self.value = 0 and n = 0", "n = 0");
    request_over(
        ws,
        &unit_text(&format!("{CONTRACT}{reset}{body}")),
        &crate::counter::document_with_ranged_parameter(),
        &[counter_snapshot(&[("a", 0)])],
        json!({"items": items, "deadline_ms": 2000}),
    )
}

/// The clause `name` over the Counter subject with `fairness` and `formula`.
pub(crate) fn clause(name: &str, fairness: &str, formula: &str) -> String {
    clause_text(name, fairness, formula)
}

/// FR-620's `Bounded` clause.
pub(crate) fn bounded() -> String {
    clause("Bounded", "", "always holds(c.value <= 3)")
}

/// A clause the Counter subject violates at `value = 3`.
pub(crate) fn below_three() -> String {
    clause("BelowThree", "", "always holds(c.value <= 2)")
}

/// The FSpec FR-331 `result` of an outcome item's terminal record.
pub(crate) fn label(item: &Value) -> &str {
    item["record"]["result"]
        .as_str()
        .unwrap_or_else(|| panic!("an item with a terminal record: {item}"))
}

/// Write `unit`, the domain package `model`, each snapshot of `snapshots`
/// and a `native-analyze/1` request whose `request` object is the default
/// members plus `extra`; returns the request path.
pub(crate) fn request_over(
    ws: &Workspace,
    unit: &str,
    model: &[u8],
    snapshots: &[Vec<u8>],
    extra: Value,
) -> PathBuf {
    ws.write("program.fsl", unit.as_bytes());
    ws.write("model.json", model);
    let mut request = request_members(None);
    request["invocation"] = function_invocation();
    let documents: Vec<Value> = snapshots
        .iter()
        .enumerate()
        .map(|(n, bytes)| {
            let name = format!("snapshot-{n}.json");
            ws.write(&name, bytes);
            json!({"file": name})
        })
        .collect();
    request["documents"] = Value::Array(documents);
    for (name, value) in extra.as_object().expect("extra request members") {
        request[name] = value.clone();
    }
    let can_emit_function_replay = request["items"]
        .as_array()
        .into_iter()
        .flatten()
        .any(|item| {
            item["kind"] == "finite-replay"
                || (matches!(
                    item["kind"].as_str(),
                    Some("global-conformance" | "temporal-satisfaction")
                ) && matches!(
                    item["temporal"]["item_kind"].as_str(),
                    Some(
                        "deadlock-freedom"
                            | "time-lock-freedom"
                            | "race-freedom"
                            | "loop-invariant"
                            | "loop-termination"
                    )
                ))
        });
    if can_emit_function_replay {
        let observation = if request.get("source_observation").is_some() {
            request["source_observation"]
                .as_object()
                .and_then(|identity| {
                    Some(fsl_replay::ObservationIdentity {
                        authority: identity.get("authority")?.as_str()?.to_owned(),
                        identity: identity.get("identity")?.as_str()?.to_owned(),
                    })
                })
        } else {
            let observation = fsl_replay::ObservationIdentity {
                authority: "test".to_owned(),
                identity: "ix://test/analyze-source-pre".to_owned(),
            };
            request["source_observation"] = json!({
                "authority": observation.authority,
                "identity": observation.identity,
            });
            Some(observation)
        };
        let invocation = request["invocation"].as_object().and_then(|identity| {
            Some(fsl_replay::InvocationDocumentRef {
                authority: identity.get("authority")?.as_str()?.to_owned(),
                identity: identity.get("identity")?.as_str()?.to_owned(),
                revision_namespace: identity
                    .get("revision_namespace")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned(),
                revision: identity
                    .get("revision")
                    .and_then(Value::as_str)
                    .unwrap_or_default()
                    .to_owned(),
            })
        });
        if let (Some(observation), Some(invocation)) = (observation, invocation) {
            let mut documents = request["documents"].as_array().cloned().unwrap_or_default();
            for (name, bytes) in
                fsl_replay::test_support::function_source_documents(&invocation, &observation)
                    .into_iter()
                    .enumerate()
            {
                let filename = match name {
                    0 => "source-invocation.json",
                    1 => "source-pre.json",
                    _ => unreachable!("the shared builder returns invocation and pre-snapshot"),
                };
                ws.write(filename, &bytes);
                documents.push(json!({"file": filename}));
            }
            request["documents"] = Value::Array(documents);
        }
    }
    let document = json!({"format": "native-analyze/1", "request": request});
    ws.write("analyze.json", document.to_string().as_bytes())
}

/// Explicit zero policy authored by verdict-only release/acquire controls.
/// Each caller chooses it for its request; no request is implicitly granted.
pub(crate) fn zero_diagnostic_grant() -> fsl_foundation::budget::DiagnosticGrant {
    fsl_foundation::budget::DiagnosticGrant {
        retained_bytes: 0,
        scalar_limits: crate::counter::ZERO,
        max_candidates: 0,
    }
}

/// [`request_over`] for the litmus domain (cells `x`, `y` and `core`) and
/// the unit with `body`.
pub(crate) fn litmus_request(ws: &Workspace, body: &str, mut extra: Value) -> PathBuf {
    if extra.get("invocation").is_none() {
        extra["invocation"] = json!({"authority": "test", "identity": "analyze", "revision_namespace": "test", "revision": "1"});
    }
    let snapshots: Vec<Vec<u8>> = crate::litmus::Documents::new()
        .snapshots
        .into_values()
        .collect();
    request_over(
        ws,
        &crate::litmus::unit_text(body),
        &crate::litmus::resulting_document(),
        &snapshots,
        extra,
    )
}

/// The two-role order protocol over the litmus domain: `Buyer` sends
/// `Placed` on `Order`, `Seller` receives it as `Got` (unless `receive` is
/// false) and chooses `Ship` or `Cancel`.
pub(crate) fn order_protocol(receive: bool) -> String {
    let got = if receive {
        "receive Got via Order of Placed as (got: Ack) { true };\n"
    } else {
        ""
    };
    let choice = if receive {
        "choice Decide by Seller visible (got.ok) {\n\
           case no when { not got.ok } sequence Cancel { }\n\
           case yes when { got.ok } sequence Ship { }\n\
         }"
    } else {
        ""
    };
    format!(
        "record Ack {{ ok: Boolean; }}\n\
         protocol Flow using pp over (k: M::Core) on origin {{\n\
         role Buyer on M::Cell;\nrole Seller on M::Cell;\n\
         channel Order from Buyer to Seller carries Ack ordering unordered delivery exactly-once-premise capacity 4 overflow reject;\n\
         run sequence Main {{\n\
         send Placed via Order as (placed: Ack) {{ true }};\n{got}{choice} }}\n\
         finish Done as (zz: Boolean) {{ true }};\n}}\n"
    )
}

/// [`analyze`] under the run's `replay.input_bytes` (FR-255), the
/// `RunLimits` value FR-940-AC-22 names.
pub(crate) fn analyze_under_replay_bytes(request: &Path, replay_input_bytes: u64) -> Run {
    analyze_under(
        request,
        &[(
            fsl_foundation::Setting::ReplayInputBytes,
            replay_input_bytes,
        )],
    )
}

/// [`analyze`] with each of `settings` set through the caller limits (FR-255
/// "Lifecycle caller-limit coverage").
pub(crate) fn analyze_under(request: &Path, settings: &[(fsl_foundation::Setting, u64)]) -> Run {
    let mut caller = fsl_command::command::CommandLimits::analyze();
    for (setting, bound) in settings {
        assert!(
            fsl_foundation::SettingLimits::set_bound(&mut caller, *setting, *bound),
            "{setting}"
        );
    }
    match fsl_command::command::analyze_with_limits(
        request,
        fsl_command::command::RunLimits::default(),
        &caller,
        &mut Fr290,
        &filament_exact::Cancel::new(),
    ) {
        Ok(result) => Run {
            exit: i32::from(result.exit_code),
            stdout: result.value.to_string().into_bytes(),
        },
        Err(error) => Run {
            exit: i32::from(error.category().exit_code()),
            stdout: fsl_command::outcome_format::outcome_document_bytes(&error.outcome_document())
                .expect("the edge writer serializes the outcome document"),
        },
    }
}

/// FSpec FR-412 `CertificateNodeId`: every operand of `node_id` is a string or
/// a nested node id, never an index segment.
pub(crate) fn assert_structural_node_id(node_id: &Value) {
    let mut pending = vec![node_id];
    while let Some(current) = pending.pop() {
        let object = current
            .as_object()
            .unwrap_or_else(|| panic!("{current} is no node id in {node_id}"));
        let mut members: Vec<&str> = object.keys().map(String::as_str).collect();
        members.sort_unstable();
        assert_eq!(members, ["ordinal", "package", "path"], "{node_id}");
        let path = object["path"].as_array().expect("a node path");
        pending.extend(path.iter().filter(|segment| !segment.is_string()));
    }
}

/// FSL FR-621: `item`'s certificate identity names the node its request claim
/// locus holds. The locus node, resolved through the graph of the package the
/// request in `ws` compiles to, is the identity's structural `node_id`.
pub(crate) fn assert_identity_names_claim(ws: &Workspace, item: &Value) {
    let written = std::fs::read(ws.path("analyze.json")).expect("the request document");
    let document: Value = serde_json::from_slice(&written).expect("the request is JSON");
    let (_, package) = package_selection(ws, &document["request"]);
    let root = crate::route::TestRoot::new();
    let exec = root.exec();
    let graph = fsl_package::wire_id::WireGraph::read_package_bytes_bounded(
        &package,
        exec.bounds(),
        exec.builder(),
    )
    .expect("the package has a graph");
    let claim = graph
        .structural_value_bounded(
            &item["request"]["claim"]["node"],
            exec.bounds(),
            exec.builder(),
        )
        .expect("the claim node resolves");
    assert_eq!(item["certificate"]["identity"]["node_id"], claim, "{item}");
}

/// FSpec FR-322 "A path never holds a node_id object": no result object in
/// `document` is a node id whose path holds another node id. The echoed
/// `request` is caller input and is skipped; a certificate identity's
/// `node_id` is the one exception (FSpec FR-412) and must be structural.
pub(crate) fn assert_no_nested_node_ids(document: &Value) {
    let mut pending = vec![document];
    while let Some(current) = pending.pop() {
        if let Some(identity) = current
            .as_object()
            .filter(|object| fsl_package::wire_id::certificate_identity(object))
        {
            assert_structural_node_id(&identity["node_id"]);
            continue;
        }
        let nested = current
            .get("path")
            .and_then(Value::as_array)
            .is_some_and(|path| path.iter().any(|segment| segment.get("package").is_some()));
        assert!(
            !nested,
            "a result holds a nested node id {current} in {document}"
        );
        match current {
            Value::Object(object) => {
                let is_outcome_item = object.contains_key("request_index")
                    && object.contains_key("record")
                    && object.contains_key("request");
                pending.extend(
                    object
                        .iter()
                        .filter(|(member, _)| !(is_outcome_item && member.as_str() == "request"))
                        .map(|(_, value)| value),
                );
            }
            Value::Array(items) => pending.extend(items.iter()),
            _ => {}
        }
    }
}

/// Run actual native intake and settlement with programmatically selected search controls.
pub(crate) fn native_with_search_controls(
    ws: &Workspace,
    path: &Path,
    fingerprint: Option<fsl_analyze::model_check::FingerprintOptions>,
    spill: Option<u64>,
) -> Value {
    let cancel = filament_exact::Cancel::new();
    native_with_search_controls_cancel(ws, path, fingerprint, spill, &cancel, &mut Fr290)
}

/// Run actual native intake with the supplied verdict cancellation token.
pub(crate) fn native_with_search_controls_cancel(
    ws: &Workspace,
    path: &Path,
    fingerprint: Option<fsl_analyze::model_check::FingerprintOptions>,
    spill: Option<u64>,
    cancel: &filament_exact::Cancel,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
) -> Value {
    native_with_search_checkpoint(ws, path, fingerprint, spill, cancel, negotiate, &|_| None)
}

/// Run native intake and settlement at a deterministic frontend checkpoint.
pub(crate) fn native_with_search_checkpoint(
    ws: &Workspace,
    path: &Path,
    fingerprint: Option<fsl_analyze::model_check::FingerprintOptions>,
    spill: Option<u64>,
    cancel: &filament_exact::Cancel,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    checkpoint: fsl_analyze::analyze::ItemCheckpoint<'_>,
) -> Value {
    native_with_search_checkpoint_evidence(
        ws,
        path,
        fingerprint,
        spill,
        cancel,
        negotiate,
        checkpoint,
        fsl_foundation::evidence::EvidenceMode::Checked,
    )
}

/// Run native intake with explicit search controls and evidence mode.
pub(crate) fn native_with_search_checkpoint_evidence(
    ws: &Workspace,
    path: &Path,
    fingerprint: Option<fsl_analyze::model_check::FingerprintOptions>,
    spill: Option<u64>,
    cancel: &filament_exact::Cancel,
    negotiate: &mut dyn fsl_analyze::analyze::document::Negotiate,
    checkpoint: fsl_analyze::analyze::ItemCheckpoint<'_>,
    evidence_mode: fsl_foundation::evidence::EvidenceMode,
) -> Value {
    use fsl_analyze::analyze::document::{resolve_items, AnalyzeRun};
    use fsl_analyze::analyze::Engines;
    let input = fsl_command::command::prepare_analyze(path, Default::default())
        .expect("native intake")
        .into_input();
    let request: Value =
        serde_json::from_slice(&std::fs::read(path).expect("request bytes")).expect("request JSON");
    package_selection(ws, &request["request"]);
    let compiled =
        fsl_command::checked_handoff::compile(&ws.path(HANDOFF)).expect("actual checked handoff");
    let package = compiled.checked();
    let binding = input.subject.binding(compiled.packages(), &input.documents);
    let engines = Engines::fsl().expect("native registrations");
    let mut registry = fsl_route::Registry::new();
    for descriptor in engines.registrations() {
        registry
            .register(descriptor.clone())
            .expect("distinct engine registration");
    }
    let selections = input.items.expect("explicit selected claims");
    let mut limits = input.limits;
    limits.model_check_search.fingerprint = fingerprint;
    limits.model_check_search.spill_memory_ceiling_bytes = spill;
    let items = resolve_items(
        package,
        &input.subject,
        Some(&selections),
        &registry,
        &[package.checker_record().source().clone()],
        &binding,
        &limits,
        &mut crate::route::TestRoot::with_limits(limits.value, cancel).exec(),
    );
    settle_run_with_checkpoint_for_test(
        AnalyzeRun {
            source_observation: input.source_observation,
            package,
            binding,
            provision: compiled.sources().clone(),
            items,
            engines: &engines,
            limits,
            certification: Default::default(),
            evidence_mode,
            invocation: input.invocation,
            selections: &selections,
        },
        negotiate,
        cancel,
        fsl_replay::Operation::Analyze,
        checkpoint,
    )
    .expect("native results")
    .document
}
