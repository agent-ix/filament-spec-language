// SPDX-License-Identifier: AGPL-3.0-or-later
//! Complete public-request observations for early qualification.

use super::{
    capture_product, executable_sha256, has_terminal_analysis_result, host_cpu, median,
    parse_product_outcome, product_version, project_outcome, route_receipt, ProductCapture,
};
use fsl_command::command::monitor::{EVENT_FORMAT, RUN_FORMAT, SUMMARY_FORMAT};
use fsl_foundation::wire_format::WireFormat;
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};
use serde_json::Value;
use std::collections::BTreeSet;
use std::ffi::OsStr;
use std::fs;
use std::io;
use std::path::{Path, PathBuf};
use std::time::Duration;

/// An input and the digest of its frozen bytes.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct FrozenFile {
    /// Local path handed to Driver or resolved by its request.
    pub path: PathBuf,
    /// SHA-256 of the file bytes.
    pub sha256: String,
}

impl FrozenFile {
    fn matches(&self) -> io::Result<bool> {
        Ok(executable_sha256(&self.path)? == self.sha256)
    }
}

/// Public Driver invocation and its frozen input documents.
#[derive(Deserialize, Serialize)]
#[serde(tag = "operation", rename_all = "snake_case", deny_unknown_fields)]
pub enum PublicRequest {
    /// A complete public Analyze request.
    Analyze {
        /// The native Analyze request file.
        request: FrozenFile,
    },
    /// A complete public Run request.
    Run {
        /// The native Run request file.
        request: FrozenFile,
    },
    /// A Monitor request fed through EOF.
    Monitor {
        /// The native Monitor request file.
        request: FrozenFile,
        /// The entire record input, including any explicit progress records.
        input: FrozenFile,
    },
}

impl PublicRequest {
    fn verb(&self) -> &'static str {
        match self {
            Self::Analyze { .. } => "analyze",
            Self::Run { .. } => "run",
            Self::Monitor { .. } => "monitor",
        }
    }

    fn arguments(&self) -> Vec<&OsStr> {
        let request = match self {
            Self::Analyze { request } | Self::Run { request } | Self::Monitor { request, .. } => {
                request
            }
        };
        let mut args = vec![
            OsStr::new(self.verb()),
            request.path.as_os_str(),
            OsStr::new("--format"),
            OsStr::new("json"),
        ];
        if let Self::Monitor { input, .. } = self {
            args.extend([OsStr::new("--input"), input.path.as_os_str()]);
        }
        args
    }

    fn files(&self) -> impl Iterator<Item = &FrozenFile> {
        match self {
            Self::Analyze { request } | Self::Run { request } => [Some(request), None],
            Self::Monitor { request, input } => [Some(request), Some(input)],
        }
        .into_iter()
        .flatten()
    }

    fn require_dependencies(&self, dependencies: &[FrozenFile]) -> io::Result<()> {
        let request = self
            .files()
            .next()
            .expect("every command has a request file");
        let base = request.path.parent().unwrap_or(Path::new("."));
        let document: Value = serde_json::from_slice(&fs::read(&request.path)?)?;
        let body = &document["request"];
        let mut files = BTreeSet::new();
        let mut add = |name: &Value| -> io::Result<()> {
            let name = name
                .as_str()
                .filter(|name| !name.is_empty())
                .ok_or_else(|| {
                    io::Error::new(
                        io::ErrorKind::InvalidInput,
                        "expected a referenced input file",
                    )
                })?;
            files.insert(base.join(name).canonicalize()?);
            Ok(())
        };
        add(&body["program"]["source"]["file"])?;
        for model in body["models"].as_array().into_iter().flatten() {
            add(&model["source"]["file"])?;
        }
        for document in body["documents"].as_array().into_iter().flatten() {
            add(&document["file"])?;
        }
        if let Some(value) = body.pointer("/model_based_test/initial") {
            add(value)?;
        }
        if let Some(value) = body.get("records") {
            add(value)?;
        }
        for file in self.files() {
            files.remove(&file.path.canonicalize()?);
        }
        let frozen = dependencies
            .iter()
            .map(|file| file.path.canonicalize())
            .collect::<io::Result<BTreeSet<_>>>()?;
        if files != frozen {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "frozen dependencies must identify the request's referenced files",
            ));
        }
        Ok(())
    }

    fn result(&self, stdout: &[u8]) -> Option<Value> {
        match self {
            Self::Analyze { .. } => {
                parse_product_outcome(stdout).filter(has_terminal_analysis_result)
            }
            Self::Run { .. } => {
                let document: Value = serde_json::from_slice(stdout).ok()?;
                if document["format"] == RUN_FORMAT {
                    let events = document["events"].as_array()?;
                    return (events.iter().all(|event| event["format"] == EVENT_FORMAT)
                        && completed_summary(&document["summary"]))
                    .then_some(document);
                }
                let record = document.get("model_based_test")?;
                (document["format"] == WireFormat::ModelBasedTestResult.as_str()
                    && record["guided"]["status"] == "bounded"
                    && matches!(record["result"].as_str(), Some("tested" | "refuted")))
                .then_some(document)
            }
            Self::Monitor { .. } => {
                let mut lines = std::str::from_utf8(stdout).ok()?.lines().peekable();
                while let Some(line) = lines.next() {
                    let document: Value = serde_json::from_str(line).ok()?;
                    if lines.peek().is_none() {
                        return completed_summary(&document).then_some(document);
                    }
                    if document["format"] != EVENT_FORMAT {
                        return None;
                    }
                }
                None
            }
        }
    }

    fn route_receipt(&self, stderr: &str) -> Option<Value> {
        if matches!(self, Self::Analyze { .. }) {
            return route_receipt::read_sidecar(stderr);
        }
        route_receipt::read_unique_sidecar(stderr, "filament-command-route-observation/1")
            .filter(|value| value["operation"] == self.verb())
    }
}

fn completed_summary(document: &Value) -> bool {
    document["format"] == SUMMARY_FORMAT
        && document.get("cancelled").is_none()
        && document["refused"] == 0
        && document["clauses"].as_array().is_some_and(|clauses| {
            !clauses.is_empty()
                && clauses.iter().all(|clause| {
                    clause["settled"] == true
                        && matches!(clause["category"].as_str(), Some("success" | "violation"))
                })
        })
}

/// One exact assertion against a published JSON document.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct ExpectedField {
    /// JSON Pointer into the document.
    pub pointer: String,
    /// Required JSON value at that pointer.
    pub value: Value,
}

impl ExpectedField {
    fn matches(&self, document: &Value) -> bool {
        document.pointer(&self.pointer) == Some(&self.value)
    }

    fn count(&self) -> Option<u64> {
        self.value
            .as_u64()
            .or_else(|| self.value.as_str()?.parse().ok())
    }
}

/// A reviewed build identity, input manifest and expected public result.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EarlyRequest {
    /// Workload and size identifier.
    pub row_id: String,
    /// Immutable request and any complete stream.
    pub command: PublicRequest,
    /// Other frozen inputs referenced by this request, such as source and packages.
    pub dependencies: Vec<FrozenFile>,
    /// Required terminal process exit, either success or a planted violation.
    pub expected_exit: TerminalExit,
    /// Exact per-item terminal verdict assertions.
    pub verdicts: Vec<ExpectedField>,
    /// Exact completed-work assertions on the terminal result.
    pub completed_work: Vec<ExpectedField>,
    /// Exact first witness assertion for a planted violation.
    pub first_witness: Option<ExpectedField>,
    /// Expected executed method from the route observation.
    pub method: ExpectedField,
    /// Expected executed storage from that observation.
    pub storage: ExpectedField,
    /// Driver benchmark build being qualified.
    pub candidate: EarlyBuild,
    /// Optional comparison build. A comparison runs exactly three interleaved pairs.
    pub baseline: Option<EarlyBuild>,
    /// Maximum duration of one complete process or its separate diagnostic.
    pub timeout_ms: u64,
}

/// The public exits that can qualify as a terminal observation.
#[derive(Clone, Copy, Deserialize, Serialize)]
#[serde(rename_all = "snake_case")]
pub enum TerminalExit {
    /// The requested positive case succeeded.
    Success,
    /// The known planted violation was reported.
    Violation,
}

impl TerminalExit {
    fn code(self) -> i32 {
        match self {
            Self::Success => 0,
            Self::Violation => 10,
        }
    }
}

/// Driver and its build dependency identity.
#[derive(Deserialize, Serialize)]
#[serde(deny_unknown_fields)]
pub struct EarlyBuild {
    /// Exact executable and its SHA-256.
    pub executable: FrozenFile,
    /// Driver source revision recorded for the build.
    pub driver_revision: String,
    /// The exact lockfile from the Driver benchmark build.
    pub lockfile: FrozenFile,
}

/// Measured plain processes and separate route diagnostic executions.
#[derive(Serialize)]
pub struct EarlyReport {
    /// The frozen request, expectations, and build provenance.
    pub request: EarlyRequest,
    /// The platform identity of this same-host comparison.
    pub host_os: &'static str,
    /// The host processor model when exposed.
    pub host_cpu: Option<String>,
    /// Timed requests in arrival order.
    pub runs: Vec<EarlyRun>,
    /// One untimed-for-qualification diagnostic per completed build arm.
    pub diagnostics: Vec<EarlyDiagnostic>,
    /// Candidate median when the row establishes complete results and execution.
    pub candidate_median_ns: Option<u128>,
    /// Baseline median for a qualifying two-build comparison.
    pub baseline_median_ns: Option<u128>,
    /// The request and all executed arms established the expected evidence.
    pub qualified: bool,
}

/// Output and metadata for one plain timed process.
#[derive(Serialize)]
pub struct EarlyRun {
    /// Candidate or baseline arm.
    pub side: &'static str,
    /// Counterbalanced round, starting at one.
    pub round: usize,
    /// Complete process measurement.
    pub process: EarlyProcess,
    /// The terminal document established the exact expected result.
    pub result_matches: bool,
}

/// One independently collected execution diagnostic.
#[derive(Serialize)]
pub struct EarlyDiagnostic {
    /// Candidate or baseline arm.
    pub side: &'static str,
    /// Version reported by the exact product binary.
    pub product_version: Option<String>,
    /// The route process, when the command supports a public diagnostic.
    pub process: Option<EarlyProcess>,
    /// The parsed route receipt.
    pub receipt: Option<Value>,
    /// The method and storage were explicitly observed on the same result.
    pub route_matches: bool,
    /// Why this execution could not establish a route.
    pub refusal: Option<EarlyRouteRefusal>,
}

/// Reasons a plain result cannot be bound to its route diagnostic.
#[derive(Serialize)]
#[serde(rename_all = "snake_case")]
pub enum EarlyRouteRefusal {
    /// A timed run in this arm did not establish the expected result.
    IncompletePlainResult,
    /// The diagnostic differed from the completed plain result.
    DifferentResult,
    /// The diagnostic did not publish one route receipt.
    MissingReceipt,
    /// The receipt does not establish the expected method and storage.
    WrongRoute,
}

/// Captured output, exit and resource usage for one process.
#[derive(Serialize)]
pub struct EarlyProcess {
    /// Wall time from process launch through final output and exit.
    pub wall_ns: u128,
    /// Linux kernel peak RSS when reported by GNU time.
    pub peak_rss_bytes: Option<u64>,
    /// Highest sampled child RSS, a lower bound.
    pub sampled_peak_rss_lower_bound_bytes: Option<u64>,
    /// Exit status, absent on signal termination.
    pub exit_code: Option<i32>,
    /// The runner terminated this process at the deadline.
    pub timed_out: bool,
    /// Exact stdout size before decoding.
    pub stdout_bytes: usize,
    /// Exact stderr size before decoding.
    pub stderr_bytes: usize,
    /// Complete public JSON output.
    pub stdout: String,
    /// Complete diagnostic stream.
    pub stderr: String,
}

impl From<ProductCapture> for EarlyProcess {
    fn from(capture: ProductCapture) -> Self {
        Self {
            wall_ns: capture.wall_ns,
            peak_rss_bytes: capture.linux_os_reported_peak_rss_bytes,
            sampled_peak_rss_lower_bound_bytes: capture.sampled_peak_rss_lower_bound_bytes,
            exit_code: capture.exit_code,
            timed_out: capture.timed_out,
            stdout_bytes: capture.stdout_bytes.len(),
            stderr_bytes: capture.stderr_bytes.len(),
            stdout: String::from_utf8_lossy(&capture.stdout_bytes).into_owned(),
            stderr: String::from_utf8_lossy(&capture.stderr_bytes).into_owned(),
        }
    }
}

impl EarlyRequest {
    fn validate(&self) -> io::Result<()> {
        if self.timeout_ms == 0
            || self.verdicts.is_empty()
            || self.completed_work.is_empty()
            || (matches!(self.expected_exit, TerminalExit::Violation)
                && self.first_witness.is_none())
            || self.method.pointer != "/method"
            || self.storage.pointer != "/storage"
            || [&self.method, &self.storage]
                .iter()
                .any(|field| field.value.as_str().is_none_or(str::is_empty))
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "early measurement requires result, work, route and planted-fault evidence",
            ));
        }
        for file in self.command.files().chain(&self.dependencies) {
            require_digest(file)?;
        }
        self.command.require_dependencies(&self.dependencies)?;
        if matches!(self.command, PublicRequest::Analyze { .. })
            && (self.completed_work.len() != 2
                || !["/work/states", "/work/transitions"].iter().all(|pointer| {
                    self.completed_work
                        .iter()
                        .any(|field| field.pointer == *pointer && field.value.as_u64().is_some())
                })
                || !self.completed_work.iter().any(|field| {
                    field.pointer == "/work/states" && field.count().is_some_and(|count| count > 0)
                }))
        {
            return Err(io::Error::new(
                io::ErrorKind::InvalidInput,
                "exact Analyze requires expected product state and transition counts",
            ));
        }
        for (_, build) in self.arms() {
            if build.driver_revision.len() != 40
                || !build
                    .driver_revision
                    .bytes()
                    .all(|byte| byte.is_ascii_hexdigit())
            {
                return Err(io::Error::new(
                    io::ErrorKind::InvalidInput,
                    "a full Driver revision is required",
                ));
            }
            require_digest(&build.executable)?;
            require_digest(&build.lockfile)?;
        }
        Ok(())
    }

    fn arms(&self) -> impl DoubleEndedIterator<Item = (&'static str, &EarlyBuild)> {
        self.baseline
            .iter()
            .map(|build| ("baseline", build))
            .chain([("candidate", &self.candidate)])
    }

    fn expected_result(&self, capture: &ProductCapture) -> Option<Value> {
        if capture.timed_out || capture.exit_code != Some(self.expected_exit.code()) {
            return None;
        }
        let document = self.command.result(&capture.stdout_bytes)?;
        if !self.asserts_evidence(&document)
            || !self
                .verdicts
                .iter()
                .chain(self.first_witness.iter())
                .all(|field| field.matches(&document))
        {
            return None;
        }
        Some(match self.command {
            PublicRequest::Analyze { .. } => project_outcome(&document),
            _ => document,
        })
    }

    fn asserts_evidence(&self, document: &Value) -> bool {
        let (verdicts, work, witness) = evidence_locations(document);
        verdicts
            .iter()
            .all(|pointer| self.verdicts.iter().any(|field| &field.pointer == pointer))
            && !verdicts.is_empty()
            && (matches!(self.command, PublicRequest::Analyze { .. })
                || (self.completed_work.iter().all(|field| {
                    work.contains(&field.pointer)
                        && field.count().is_some()
                        && field.matches(document)
                }) && work.first().is_some_and(|primary| {
                    self.completed_work.iter().any(|field| {
                        &field.pointer == primary && field.count().is_some_and(|count| count > 0)
                    })
                })))
            && self.first_witness.as_ref().is_none_or(|field| {
                witness.as_ref() == Some(&field.pointer)
                    && (field.count().is_some()
                        || field
                            .value
                            .as_object()
                            .is_some_and(|object| !object.is_empty()))
            })
    }
}

fn evidence_locations(document: &Value) -> (Vec<String>, Vec<String>, Option<String>) {
    if document["format"] == "filament-outcome/1" {
        let mut verdicts = Vec::new();
        let mut witness = None;
        for (index, item) in document["items"]
            .as_array()
            .into_iter()
            .flatten()
            .enumerate()
        {
            let root = format!("/items/{index}");
            verdicts.push(format!("{root}/record/result"));
            if item["record"]["result"] == "refuted" && witness.is_none() {
                witness = Some(format!("{root}/counterexample"));
            }
        }
        return (verdicts, Vec::new(), witness);
    }
    if document["format"] == WireFormat::ModelBasedTestResult.as_str() {
        return (
            vec!["/model_based_test/result".into()],
            [
                "/model_based_test/cases/generated",
                "/model_based_test/cases/passed",
                "/model_based_test/cases/failed",
                "/model_based_test/cases/discarded",
                "/model_based_test/guided/coverage/feasible_edges",
                "/model_based_test/guided/coverage/observed_edges",
                "/model_based_test/guided/coverage/observed_pairs",
            ]
            .map(String::from)
            .into(),
            Some("/model_based_test/counterexample".into()),
        );
    }
    let root = if document["format"] == RUN_FORMAT {
        "/summary"
    } else {
        ""
    };
    let summary = document.pointer(root).unwrap_or(&Value::Null);
    let mut verdicts = Vec::new();
    let mut witness = None;
    for (index, clause) in summary["clauses"]
        .as_array()
        .into_iter()
        .flatten()
        .enumerate()
    {
        verdicts.push(format!("{root}/clauses/{index}/category"));
        if clause["category"] == "violation" && witness.is_none() {
            witness = Some(format!("{root}/clauses/{index}/settlement/position"));
        }
    }
    (
        verdicts,
        vec![format!("{root}/records"), format!("{root}/checked")],
        witness,
    )
}

fn require_digest(file: &FrozenFile) -> io::Result<()> {
    if file.matches()? {
        return Ok(());
    }
    Err(io::Error::new(
        io::ErrorKind::InvalidData,
        format!("frozen file digest changed: {}", file.path.display()),
    ))
}

/// Measure all plain arms before running any route diagnostics.
///
/// # Errors
/// Returns an error on changed inputs or failure to start or capture Driver.
#[implements("NFR-141-AC-35")]
pub fn run_early_request(request: EarlyRequest) -> io::Result<EarlyReport> {
    request.validate()?;
    let plain_args = request.command.arguments();
    let timeout = Duration::from_millis(request.timeout_ms);
    let rounds = if request.baseline.is_some() { 3 } else { 1 };
    let mut runs = Vec::new();
    let mut result = None;
    let mut matching_results = true;
    let builds: Vec<_> = request.arms().collect();
    for round in 1..=rounds {
        for index in 0..builds.len() {
            let index = if round % 2 == 0 {
                builds.len() - 1 - index
            } else {
                index
            };
            let (side, build) = builds[index];
            let capture = capture_product(&build.executable.path, &plain_args, timeout)?;
            let measured = request.expected_result(&capture);
            let result_matches = measured
                .as_ref()
                .is_some_and(|value| result.as_ref().is_none_or(|expected| expected == value));
            matching_results &= result_matches;
            if result.is_none() {
                result = measured;
            }
            runs.push(EarlyRun {
                side,
                round,
                process: capture.into(),
                result_matches,
            });
        }
    }

    let diagnostics: Vec<_> = request
        .arms()
        .map(|(side, build)| {
            let mut plain = runs.iter().filter(|run| run.side == side);
            let first = plain.next().filter(|run| run.result_matches);
            let eligible = first.filter(|first| {
                plain.all(|run| {
                    run.result_matches
                        && run.process.exit_code == first.process.exit_code
                        && run.process.stdout == first.process.stdout
                })
            });
            diagnose(
                &request,
                &plain_args,
                side,
                &build.executable.path,
                timeout,
                eligible.map(|run| &run.process),
            )
        })
        .collect::<io::Result<_>>()?;
    request.validate()?;
    let qualified = matching_results
        && runs.iter().all(|run| run.process.peak_rss_bytes.is_some())
        && diagnostics
            .iter()
            .all(|diagnostic| diagnostic.product_version.is_some() && diagnostic.route_matches);
    let median_for = |side| {
        qualified
            .then(|| {
                let values: Vec<_> = runs
                    .iter()
                    .filter(|run| run.side == side)
                    .map(|run| run.process.wall_ns)
                    .collect();
                median(&values)
            })
            .flatten()
    };
    Ok(EarlyReport {
        candidate_median_ns: median_for("candidate"),
        baseline_median_ns: median_for("baseline"),
        request,
        host_os: std::env::consts::OS,
        host_cpu: host_cpu(),
        runs,
        diagnostics,
        qualified,
    })
}

fn diagnose(
    request: &EarlyRequest,
    plain_args: &[&OsStr],
    side: &'static str,
    executable: &Path,
    timeout: Duration,
    plain: Option<&EarlyProcess>,
) -> io::Result<EarlyDiagnostic> {
    let mut diagnostic = EarlyDiagnostic {
        side,
        product_version: product_version(executable),
        process: None,
        receipt: None,
        route_matches: false,
        refusal: None,
    };
    let Some(plain) = plain else {
        diagnostic.refusal = Some(EarlyRouteRefusal::IncompletePlainResult);
        return Ok(diagnostic);
    };
    let mut arguments = plain_args.to_vec();
    arguments.push(OsStr::new("--observe-routes"));
    let capture = capture_product(executable, &arguments, timeout)?;
    let receipt = std::str::from_utf8(&capture.stderr_bytes)
        .ok()
        .and_then(|stderr| request.command.route_receipt(stderr));
    diagnostic.refusal = if capture.timed_out
        || capture.exit_code != plain.exit_code
        || capture.stdout_bytes != plain.stdout.as_bytes()
    {
        Some(EarlyRouteRefusal::DifferentResult)
    } else {
        match &receipt {
            None => Some(EarlyRouteRefusal::MissingReceipt),
            Some(value) => (!request.method.matches(value)
                || !request.storage.matches(value)
                || (matches!(request.command, PublicRequest::Analyze { .. })
                    && !request
                        .completed_work
                        .iter()
                        .all(|field| field.matches(value))))
            .then_some(EarlyRouteRefusal::WrongRoute),
        }
    };
    diagnostic.route_matches = diagnostic.refusal.is_none();
    diagnostic.receipt = receipt;
    diagnostic.process = Some(capture.into());
    Ok(diagnostic)
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use serde_json::json;

    fn unused_file() -> FrozenFile {
        FrozenFile {
            path: "unused-by-result-reader".into(),
            sha256: String::new(),
        }
    }

    #[test]
    #[trace("NFR-141-AC-35")]
    fn early_analyze_requires_the_referenced_source_model_and_snapshot() {
        let root = tempfile::tempdir().unwrap();
        let file = |name: &str| FrozenFile {
            path: root.path().join(name),
            sha256: String::new(),
        };
        let command = PublicRequest::Analyze {
            request: file("analyze.json"),
        };
        let source = file("model.native");
        let model = file("model.json");
        let snapshot = file("start.json");
        for input in [&source, &model, &snapshot] {
            fs::write(&input.path, b"fixture").unwrap();
        }
        fs::write(
            root.path().join("analyze.json"),
            br#"{
            "request": {
                "program": {"source": {"file": "model.native"}},
                "models": [{"source": {"file": "model.json"}}],
                "documents": [{"file": "start.json"}]
            }
        }"#,
        )
        .unwrap();
        assert!(command.require_dependencies(&[]).is_err());
        assert!(command
            .require_dependencies(&[file("model.native"), file("model.json")])
            .is_err());
        assert!(command
            .require_dependencies(&[source, model, snapshot])
            .is_ok());
    }

    #[test]
    #[trace("NFR-141-AC-35")]
    fn end_only_monitor_requires_a_settled_summary_at_eof() {
        let command = PublicRequest::Monitor {
            request: unused_file(),
            input: unused_file(),
        };
        let event = json!({"format": EVENT_FORMAT, "record": 128});
        let mut outcome = json!({
            "format": SUMMARY_FORMAT,
            "records": 256,
            "refused": 0,
            "clauses": [{"clause": "Limit", "settled": true, "category": "violation"}],
        });

        let stream = format!("{event}\n{outcome}\n");
        assert_eq!(command.result(stream.as_bytes()), Some(outcome.clone()));
        assert_eq!(command.result(event.to_string().as_bytes()), None);
        assert_eq!(
            command.result(format!("{outcome}\n{event}\n").as_bytes()),
            None
        );

        outcome["cancelled"] = json!("deadline");
        assert_eq!(command.result(outcome.to_string().as_bytes()), None);
        let batch = PublicRequest::Run {
            request: unused_file(),
        };
        let batch_result = json!({"format": RUN_FORMAT, "events": [event], "summary": outcome});
        assert_eq!(batch.result(batch_result.to_string().as_bytes()), None);
        outcome.as_object_mut().unwrap().remove("cancelled");
        outcome["clauses"][0]["settled"] = json!(false);
        assert_eq!(
            command.result(format!("{event}\n{outcome}\n").as_bytes()),
            None
        );
    }

    #[test]
    #[trace("NFR-141-AC-35")]
    fn guided_run_requires_completed_guidance_even_when_the_case_succeeded() {
        let command = PublicRequest::Run {
            request: unused_file(),
        };
        let mut outcome = json!({
            "format": WireFormat::ModelBasedTestResult.as_str(),
            "model_based_test": {
                "result": "tested",
                "guided": {"status": "bounded", "coverage": {"observed_edges": "20"}},
            },
        });

        assert_eq!(
            command.result(outcome.to_string().as_bytes()),
            Some(outcome.clone())
        );
        outcome["model_based_test"]["guided"]["status"] = json!("incomplete");
        assert_eq!(command.result(outcome.to_string().as_bytes()), None);
        outcome["model_based_test"]["result"] = json!("refuted");
        outcome["model_based_test"]["guided"]["status"] = json!("bounded");
        assert_eq!(
            command.result(outcome.to_string().as_bytes()),
            Some(outcome)
        );
    }
}
