// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host-selected, bounded child processes for export observers.

use ix_trace_rs::implements;
use std::{
    ffi::OsString,
    fs,
    io::Read,
    path::{Path, PathBuf},
    process::{Command, Stdio},
    sync::mpsc::{self, SyncSender, TryRecvError},
    thread,
    time::{Duration, Instant},
};

mod lean;
mod observer;
mod proof;
pub(crate) use lean::{bundled_lean, first_party_inspector};
pub(crate) use observer::{observe_tlc, probe_tlc, tlc_distinct_states};

/// One optional observer executable family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Tool {
    /// TLC from the configured TLA+ tools JAR and Java runtime.
    Tlc,
    /// Lean compiler selected by the host.
    Lean,
    /// Bubblewrap-compatible namespace launcher selected by the host.
    Bubblewrap,
}

impl Tool {
    fn name(self) -> &'static str {
        match self {
            Self::Tlc => "tlc",
            Self::Lean => "lean",
            Self::Bubblewrap => "sandbox",
        }
    }
}

/// Tool paths supplied by the host, never by a request.
#[derive(Clone, Debug, Default)]
pub struct HostTools {
    java: Option<PathBuf>,
    tla2tools: Option<PathBuf>,
    lean: Option<PathBuf>,
    leanchecker: Option<PathBuf>,
    lean_inspector: Option<PathBuf>,
    bubblewrap: Option<PathBuf>,
    lean_path: Vec<PathBuf>,
    lean_sysroot: Option<PathBuf>,
}

impl HostTools {
    /// Read the host's tool selections from the documented environment names.
    #[implements("FR-1022-AC-20")]
    pub fn from_env() -> Self {
        Self {
            java: env_path("FSL_TOOL_JAVA"),
            tla2tools: env_path("FSL_TOOL_TLA2TOOLS"),
            lean: env_path("FSL_TOOL_LEAN"),
            leanchecker: env_path("FSL_TOOL_LEANCHECKER"),
            lean_inspector: env_path("FSL_TOOL_LEAN_INSPECTOR").or_else(lean::driver_executable),
            bubblewrap: env_path("FSL_TOOL_BWRAP"),
            lean_path: env_paths("FSL_TOOL_LEAN_PATH"),
            lean_sysroot: env_path("FSL_TOOL_LEAN_SYSROOT"),
        }
    }

    #[cfg(any(test, feature = "test-support"))]
    /// Construct host paths for focused observer tests.
    pub fn for_test(lean: &Path, leanchecker: &Path, bubblewrap: &Path) -> Self {
        Self {
            lean: Some(lean.to_path_buf()),
            leanchecker: Some(leanchecker.to_path_buf()),
            bubblewrap: Some(bubblewrap.to_path_buf()),
            ..Self::default()
        }
    }

    /// Return the configured Lean module search directories.
    pub fn lean_search_path(&self) -> Vec<PathBuf> {
        self.lean_path.clone()
    }

    /// Build the sanitized environment entries for a Lean child process.
    pub fn lean_environment(&self, search: &[PathBuf]) -> Vec<(OsString, OsString)> {
        let mut environment = Vec::new();
        if !search.is_empty() {
            environment.push((
                OsString::from("LEAN_PATH"),
                std::env::join_paths(search).unwrap_or_default(),
            ));
        }
        if let Some(sysroot) = &self.lean_sysroot {
            environment.push((
                OsString::from("LEAN_SYSROOT"),
                sysroot.as_os_str().to_owned(),
            ));
        }
        environment
    }
}

fn env_path(name: &str) -> Option<PathBuf> {
    std::env::var_os(name).map(PathBuf::from)
}

fn env_paths(name: &str) -> Vec<PathBuf> {
    std::env::var_os(name)
        .map(|value| std::env::split_paths(&value).collect())
        .unwrap_or_default()
}

/// A selected tool whose executable identity has been admitted.
#[derive(Clone, Debug)]
pub struct Probed {
    executable: PathBuf,
    prefix: Vec<OsString>,
    /// The exact version output returned by the selected tool.
    version: String,
}

impl Probed {
    /// Exact version output returned by the selected tool.
    pub fn version(&self) -> &str {
        &self.version
    }

    pub(crate) fn take_version(&mut self) -> String {
        std::mem::take(&mut self.version)
    }

    pub(crate) fn still_present(&self) -> bool {
        self.executable.is_file()
    }
}

/// A host tool that is missing or could not be identified safely.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ToolUnavailable {
    /// User-facing tool name.
    pub(crate) tool: &'static str,
    /// Why the configured tool could not be used.
    pub(crate) reason: String,
    /// True only when the host did not configure the required tool path.
    pub(crate) missing: bool,
    /// Evidence budget setting reached during a version probe.
    pub(crate) limit: Option<&'static str>,
    pub(crate) cancelled: Option<filament_exact::CancelCause>,
}

impl ToolUnavailable {
    fn missing(tool: Tool) -> Self {
        Self {
            tool: tool.name(),
            reason: format!("{} not found", tool.name()),
            missing: true,
            limit: None,
            cancelled: None,
        }
    }

    fn failed(tool: Tool, reason: impl Into<String>) -> Self {
        Self {
            tool: tool.name(),
            reason: reason.into(),
            missing: false,
            limit: None,
            cancelled: None,
        }
    }

    fn limit(tool: Tool, setting: &'static str) -> Self {
        Self {
            tool: tool.name(),
            reason: format!("{} version probe reached {setting}", tool.name()),
            missing: false,
            limit: Some(setting),
            cancelled: None,
        }
    }

    fn cancelled(tool: Tool, cause: filament_exact::CancelCause) -> Self {
        Self {
            cancelled: Some(cause),
            ..Self::failed(tool, "route cancelled")
        }
    }

    fn probe_stop(tool: Tool, end: RunEnd) -> Self {
        match end {
            RunEnd::WallExceeded => Self::limit(tool, "export_evidence.max_wall_time"),
            RunEnd::MemoryExceeded => Self::limit(tool, "export_evidence.max_memory"),
            RunEnd::OutputExceeded => Self::limit(tool, "export_evidence.max_output"),
            RunEnd::Cancelled(cause) => Self::cancelled(tool, cause),
            RunEnd::Exited { stderr, .. } => Self::failed(tool, String::from_utf8_lossy(&stderr)),
        }
    }
}

/// Probe only the configured absolute host path; never search ambient `PATH`.
#[implements("FR-1018-AC-2")]
pub(crate) fn probe(
    tool: Tool,
    host: &HostTools,
    cancel: &filament_exact::Cancel,
) -> Result<Probed, ToolUnavailable> {
    let sandbox =
        Sandbox::new().map_err(|error| ToolUnavailable::failed(tool, error.to_string()))?;
    let mut budget = EvidenceBudget::new(5, 512 * 1024 * 1024, 64 * 1024).with_cancel(cancel);
    probe_with_budget(tool, host, &sandbox, &mut budget)
}

/// Probe a host tool using the evidence route's shared deadline and output
/// allowance.
pub fn probe_with_budget(
    tool: Tool,
    host: &HostTools,
    sandbox: &Sandbox,
    budget: &mut EvidenceBudget,
) -> Result<Probed, ToolUnavailable> {
    let (executable, prefix, extra_path): (PathBuf, Vec<OsString>, Option<PathBuf>) = match tool {
        Tool::Tlc => {
            let java = host
                .java
                .clone()
                .ok_or_else(|| ToolUnavailable::missing(tool))?;
            let jar = host
                .tla2tools
                .clone()
                .ok_or_else(|| ToolUnavailable::missing(tool))?;
            (
                java,
                vec![
                    OsString::from("-cp"),
                    jar.clone().into_os_string(),
                    OsString::from("tlc2.TLC"),
                ],
                Some(jar),
            )
        }
        Tool::Lean => (
            host.lean
                .clone()
                .ok_or_else(|| ToolUnavailable::missing(tool))?,
            Vec::new(),
            None,
        ),
        Tool::Bubblewrap => (
            host.bubblewrap
                .clone()
                .ok_or_else(|| ToolUnavailable::missing(tool))?,
            Vec::new(),
            None,
        ),
    };
    if !executable.is_absolute() {
        return Err(ToolUnavailable::failed(
            tool,
            "configured executable path must be absolute",
        ));
    }
    let executable = fs::canonicalize(&executable).map_err(|error| {
        ToolUnavailable::failed(
            tool,
            format!("configured executable is unavailable: {error}"),
        )
    })?;
    if !executable.is_file() {
        return Err(ToolUnavailable::failed(
            tool,
            "configured executable is not a regular file",
        ));
    }
    let mut prefix = prefix;
    if let Some(jar) = extra_path {
        if !jar.is_absolute() {
            return Err(ToolUnavailable::failed(
                tool,
                "configured TLA+ tools JAR path must be absolute",
            ));
        }
        let jar = fs::canonicalize(&jar).map_err(|error| {
            ToolUnavailable::failed(
                tool,
                format!("configured TLA+ tools JAR is unavailable: {error}"),
            )
        })?;
        if !jar.is_file() {
            return Err(ToolUnavailable::failed(
                tool,
                "configured TLA+ tools JAR is not a regular file",
            ));
        }
        // Use the canonical path in Java's classpath as well as in the hash.
        prefix[1] = jar.clone().into_os_string();
    }
    let mut candidate = Probed {
        executable,
        prefix,
        version: String::new(),
    };
    let mut version_args = candidate.prefix.clone();
    version_args.push(OsString::from(match tool {
        Tool::Tlc => "-version",
        Tool::Lean | Tool::Bubblewrap => "--version",
    }));
    let end = match budget.run_with_cwd(
        &candidate,
        &version_args[candidate.prefix.len()..],
        sandbox.path(),
    ) {
        SandboxRun::Run(end) => end,
        SandboxRun::Unavailable(reason) => {
            return Err(ToolUnavailable::failed(Tool::Bubblewrap, reason))
        }
    };
    match end {
        RunEnd::Exited {
            code: Some(0),
            stdout,
            stderr,
        } => {
            candidate.version = if let EvidenceProcessBudget::Proof(proof) = &mut budget.process {
                retain_lean_version(proof, tool, &stdout, &stderr)?
            } else {
                format!(
                    "{}{}",
                    String::from_utf8_lossy(&stdout),
                    String::from_utf8_lossy(&stderr)
                )
                .trim()
                .to_owned()
            };
            if candidate.version.is_empty() {
                Err(ToolUnavailable::failed(
                    tool,
                    "version probe returned no version",
                ))
            } else {
                Ok(candidate)
            }
        }
        RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => {
            let reason = if budget.proof().is_some() {
                format!("version probe exited {code:?}")
            } else {
                format!(
                    "version probe exited {code:?}: {}{}",
                    String::from_utf8_lossy(&stdout),
                    String::from_utf8_lossy(&stderr)
                )
            };
            Err(ToolUnavailable::failed(tool, reason))
        }
        stop => Err(ToolUnavailable::probe_stop(tool, stop)),
    }
}

fn probe_text<'a>(stdout: &'a [u8], stderr: &'a [u8]) -> impl Iterator<Item = &'a str> {
    stdout
        .utf8_chunks()
        .chain(stderr.utf8_chunks())
        .flat_map(|chunk| {
            let replacement = if chunk.invalid().is_empty() {
                ""
            } else {
                "\u{fffd}"
            };
            [chunk.valid(), replacement]
        })
}

fn retain_lean_version(
    proof: &mut proof::ProofEvidenceBudget,
    tool: Tool,
    stdout: &[u8],
    stderr: &[u8],
) -> Result<String, ToolUnavailable> {
    let size =
        probe_text(stdout, stderr).fold(0usize, |size, text| size.saturating_add(text.len()));
    proof
        .retain_version(size)
        .map_err(|stop| ToolUnavailable::probe_stop(tool, stop))?;
    let mut version = String::new();
    version.try_reserve_exact(size).map_err(|error| {
        ToolUnavailable::failed(tool, format!("cannot retain tool version: {error}"))
    })?;
    for text in probe_text(stdout, stderr) {
        version.push_str(text);
    }
    let leading = version.len() - version.trim_start().len();
    version.truncate(leading + version.trim().len());
    drop(version.drain(..leading));
    Ok(version)
}

/// Compare trimmed, lossily decoded probe streams without allocating a merge.
pub(crate) fn probe_output_matches(stdout: &[u8], stderr: &[u8], expected: &str) -> bool {
    let mut actual = probe_text(stdout, stderr)
        .flat_map(str::chars)
        .skip_while(|character| character.is_whitespace());
    expected
        .chars()
        .all(|character| actual.next() == Some(character))
        && actual.all(char::is_whitespace)
}

/// Confirm that the configured TLC runtime can emit the JSON trace format
/// required by the evidence route, before any caller artifact is admitted.
#[implements("FR-1022-AC-20")]
pub fn probe_tlc_json_trace(
    tool: &Probed,
    sandbox: &Sandbox,
    budget: &mut EvidenceBudget,
) -> Result<(), ToolUnavailable> {
    let args = [OsString::from("-help")];
    match budget.run(tool, &args, sandbox) {
        RunEnd::Exited {
            code: Some(0 | 1),
            stdout,
            stderr,
        } if supports_json_trace(&stdout, &stderr) => Ok(()),
        RunEnd::WallExceeded => Err(ToolUnavailable::limit(
            Tool::Tlc,
            "export_evidence.max_wall_time",
        )),
        RunEnd::MemoryExceeded => Err(ToolUnavailable::limit(
            Tool::Tlc,
            "export_evidence.max_memory",
        )),
        RunEnd::OutputExceeded => Err(ToolUnavailable::limit(
            Tool::Tlc,
            "export_evidence.max_output",
        )),
        RunEnd::Cancelled(cause) => Err(ToolUnavailable::cancelled(Tool::Tlc, cause)),
        RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => Err(ToolUnavailable::failed(
            Tool::Tlc,
            format!(
                "TLC JSON trace interface probe exited {code:?}: {}{}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            ),
        )),
    }
}

fn supports_json_trace(stdout: &[u8], stderr: &[u8]) -> bool {
    let text = format!(
        "{}\n{}",
        String::from_utf8_lossy(stdout),
        String::from_utf8_lossy(stderr)
    );
    text.contains("-dumpTrace") && text.contains("json")
}

/// A private temporary directory used as the child working directory.
pub struct Sandbox {
    directory: tempfile::TempDir,
}

impl Sandbox {
    /// Create a fresh directory with the platform's private-temp permissions.
    pub fn new() -> std::io::Result<Self> {
        tempfile::Builder::new()
            .prefix("fsl-export-tool-")
            .tempdir()
            .map(|directory| Self { directory })
    }

    /// The isolated working directory.
    pub fn path(&self) -> &Path {
        self.directory.path()
    }
}

/// Resource limits for one external command.
#[derive(Clone, Copy, Debug)]
pub(crate) struct RunBounds {
    /// Wall-clock budget.
    pub(crate) wall: Duration,
    /// Aggregate resident memory of the child's process group.
    pub(crate) rss_bytes: u64,
    /// Combined stdout and stderr byte cap.
    pub(crate) output_bytes: usize,
}

/// One absolute deadline and aggregate output ceiling shared by every phase
/// of a single evidence route. Lean uses a hard proof memory scope for each
/// child tree and charges its captured output to the same proof budget. TLC
/// observes RSS for the active process group.
pub struct EvidenceBudget {
    process: EvidenceProcessBudget,
    output_remaining: usize,
}

enum EvidenceProcessBudget {
    Observer {
        deadline: Instant,
        rss_bytes: u64,
        cancel: filament_exact::Cancel,
    },
    Proof(proof::ProofEvidenceBudget),
}

impl EvidenceBudget {
    /// Start the observer's wall-clock, memory and output budget.
    pub fn new(wall_seconds: u64, rss_bytes: u64, output_bytes: u64) -> Self {
        Self {
            process: EvidenceProcessBudget::Observer {
                deadline: Instant::now() + Duration::from_secs(wall_seconds),
                rss_bytes,
                cancel: filament_exact::Cancel::new(),
            },
            output_remaining: usize::try_from(output_bytes).unwrap_or(usize::MAX),
        }
    }

    /// Start Lean's proof budget before its first tool probe.
    pub(crate) fn for_lean(
        wall_seconds: u64,
        memory_bytes: u64,
        output_bytes: u64,
        cancel: &filament_exact::Cancel,
    ) -> Self {
        Self {
            process: EvidenceProcessBudget::Proof(proof::ProofEvidenceBudget::new(
                wall_seconds,
                memory_bytes,
                cancel,
            )),
            output_remaining: usize::try_from(output_bytes).unwrap_or(usize::MAX),
        }
    }

    /// Bind the observer to the command's cancellation handle and route deadline.
    pub fn with_cancel(mut self, cancel: &filament_exact::Cancel) -> Self {
        if let EvidenceProcessBudget::Observer { cancel: parent, .. } = &mut self.process {
            *parent = cancel.clone();
        }
        self
    }

    pub(crate) fn proof(&self) -> Option<&filament_process_runner::proof::ProofBudget> {
        match &self.process {
            EvidenceProcessBudget::Observer { .. } => None,
            EvidenceProcessBudget::Proof(proof) => Some(proof.owner()),
        }
    }

    pub(crate) fn retain_reported_version(&mut self, version: &str) -> Result<String, RunEnd> {
        if let EvidenceProcessBudget::Proof(proof) = &mut self.process {
            proof.retain_version(version.len())?;
        }
        Ok(version.to_owned())
    }

    /// Run one probed tool against the remaining shared evidence budget.
    pub(crate) fn run(&mut self, tool: &Probed, args: &[OsString], sandbox: &Sandbox) -> RunEnd {
        match self.run_with_cwd(tool, args, sandbox.path()) {
            SandboxRun::Run(end) => end,
            SandboxRun::Unavailable(reason) => RunEnd::Exited {
                code: None,
                stdout: Vec::new(),
                stderr: reason.into_bytes(),
            },
        }
    }

    #[implements("FR-1022-AC-19")]
    fn run_with_cwd(&mut self, tool: &Probed, args: &[OsString], cwd: &Path) -> SandboxRun {
        let result = match &mut self.process {
            EvidenceProcessBudget::Proof(proof) => {
                proof.run(tool, args, cwd, self.output_remaining)
            }
            EvidenceProcessBudget::Observer {
                deadline,
                rss_bytes,
                cancel,
            } => {
                if let Some(cause) = cancel.cause() {
                    return SandboxRun::Run(RunEnd::Cancelled(cause));
                }
                let wall = deadline.saturating_duration_since(Instant::now());
                if wall.is_zero() {
                    return SandboxRun::Run(RunEnd::WallExceeded);
                }
                SandboxRun::Run(run_at(
                    tool,
                    args,
                    cwd,
                    RunBounds {
                        wall,
                        rss_bytes: *rss_bytes,
                        output_bytes: self.output_remaining,
                    },
                    cancel,
                ))
            }
        };
        let SandboxRun::Run(end) = &result else {
            return result;
        };
        match end {
            RunEnd::Exited { stdout, stderr, .. } => {
                self.output_remaining = self
                    .output_remaining
                    .saturating_sub(stdout.len().saturating_add(stderr.len()));
            }
            RunEnd::OutputExceeded => self.output_remaining = 0,
            RunEnd::WallExceeded | RunEnd::MemoryExceeded | RunEnd::Cancelled(_) => {}
        }
        result
    }
}

/// A path the sandbox cannot map into its namespace.
#[cfg(target_os = "linux")]
#[derive(Debug, thiserror::Error)]
enum SandboxPathError {
    /// The path is relative.
    #[error("sandbox path {} is not absolute", .0.display())]
    NotAbsolute(PathBuf),
    /// The path could not be canonicalised.
    #[error("cannot resolve sandbox path {}: {source}", .path.display())]
    Resolve {
        /// The path that failed to resolve.
        path: PathBuf,
        /// The filesystem error.
        source: std::io::Error,
    },
    /// The path claimed to be under the workspace but is not.
    #[error("{0}")]
    OutsideWorkspace(#[from] std::path::StripPrefixError),
}

/// Result of running a host tool in the configured Linux namespace sandbox.
pub enum SandboxRun {
    /// The host did not provide a usable namespace sandbox.
    Unavailable(String),
    /// The sandbox ran and the child reached a bounded terminal state.
    Run(RunEnd),
}

/// Inputs for one bounded sandbox invocation.
pub struct SandboxInvocation<'a> {
    /// The namespace launcher selected by the host.
    _bubblewrap: &'a Probed,
    /// The executable selected for this phase.
    _tool: &'a Probed,
    /// Arguments passed to the executable.
    _args: &'a [OsString],
    /// Private workspace mounted read-only in the sandbox.
    _workspace: &'a Path,
    /// One child directory mounted writable.
    _writable: &'a Path,
    /// Host paths and environment roots admitted for this run.
    _host: &'a HostTools,
    /// Environment entries passed to the child.
    _environment: &'a [(OsString, OsString)],
}

impl<'a> SandboxInvocation<'a> {
    /// Define a bounded child invocation admitted by the host and request edge.
    pub fn new(
        bubblewrap: &'a Probed,
        tool: &'a Probed,
        args: &'a [OsString],
        workspace: &'a Path,
        writable: &'a Path,
        host: &'a HostTools,
        environment: &'a [(OsString, OsString)],
    ) -> Self {
        Self {
            _bubblewrap: bubblewrap,
            _tool: tool,
            _args: args,
            _workspace: workspace,
            _writable: writable,
            _host: host,
            _environment: environment,
        }
    }
}

/// Run a probed tool in a fail-closed Linux user, PID, network, IPC and UTS
/// namespace. The host runtime and configured Lean roots are read-only; only
/// the caller-selected phase directory is writable inside `/work`.
#[implements("FR-1022-AC-19", "FR-1022-AC-20")]
pub fn run_sandboxed(invocation: SandboxInvocation<'_>, budget: &mut EvidenceBudget) -> SandboxRun {
    if let Some(proof) = budget.proof() {
        if let Err(stop) = proof.poll() {
            return SandboxRun::Run(proof::stopped(proof, stop));
        }
    }
    let result = run_in_sandbox(invocation, budget);
    if let Some(proof) = budget.proof() {
        if let Err(stop) = proof.poll() {
            return SandboxRun::Run(proof::stopped(proof, stop));
        }
    }
    result
}

#[cfg(target_os = "linux")]
fn sandbox_runtime_arguments(
    roots: &[PathBuf],
    aliases: &[(PathBuf, PathBuf)],
) -> Result<Vec<OsString>, String> {
    let mut arguments = ["--proc", "/proc", "--dev", "/dev", "--tmpfs", "/tmp"]
        .map(OsString::from)
        .to_vec();
    for root in roots {
        if root == Path::new("/")
            || root == Path::new("/tmp")
            || ["/proc", "/dev", "/work"]
                .iter()
                .any(|path| root.starts_with(path))
        {
            return Err(format!(
                "read-only root {} overlaps the sandbox layout",
                root.display()
            ));
        }
        arguments.extend([
            OsString::from("--ro-bind"),
            root.as_os_str().to_owned(),
            root.as_os_str().to_owned(),
        ]);
    }
    for (source, destination) in aliases {
        arguments.extend([
            OsString::from("--symlink"),
            source.as_os_str().to_owned(),
            destination.as_os_str().to_owned(),
        ]);
    }
    Ok(arguments)
}

fn run_in_sandbox(invocation: SandboxInvocation<'_>, budget: &mut EvidenceBudget) -> SandboxRun {
    #[cfg(not(target_os = "linux"))]
    {
        let _ = (invocation, budget);
        SandboxRun::Unavailable(
            "the evidence sandbox requires Linux namespace isolation".to_owned(),
        )
    }

    #[cfg(target_os = "linux")]
    {
        let SandboxInvocation {
            _bubblewrap: bubblewrap,
            _tool: tool,
            _args: args,
            _workspace: workspace,
            _writable: writable,
            _host: host,
            _environment: environment,
        } = invocation;
        let canonical = |path: &Path| -> Result<PathBuf, SandboxPathError> {
            if !path.is_absolute() {
                return Err(SandboxPathError::NotAbsolute(path.to_path_buf()));
            }
            fs::canonicalize(path).map_err(|source| SandboxPathError::Resolve {
                path: path.to_path_buf(),
                source,
            })
        };
        let workspace = match canonical(workspace) {
            Ok(path) => path,
            Err(error) => return SandboxRun::Unavailable(error.to_string()),
        };
        let writable = match canonical(writable) {
            Ok(path) if path.starts_with(&workspace) => path,
            Ok(_) => {
                return SandboxRun::Unavailable(
                    "writable phase escaped its private workspace".to_owned(),
                )
            }
            Err(error) => return SandboxRun::Unavailable(error.to_string()),
        };
        let writable_relative = match writable.strip_prefix(&workspace) {
            Ok(relative) if !relative.as_os_str().is_empty() => relative,
            _ => {
                return SandboxRun::Unavailable(
                    "writable phase must be a child of its private workspace".to_owned(),
                )
            }
        };

        let mut roots = Vec::<PathBuf>::new();
        let mut runtime_aliases = Vec::new();
        for path in ["/usr", "/bin", "/lib", "/lib64", "/etc"] {
            let path = Path::new(path);
            if path.exists() {
                match canonical(path) {
                    Ok(resolved) => {
                        if resolved.as_path() != path {
                            runtime_aliases.push((resolved.clone(), path.to_path_buf()));
                        }
                        if !roots.iter().any(|root| resolved.starts_with(root)) {
                            roots.push(resolved);
                        }
                    }
                    Err(error) => return SandboxRun::Unavailable(error.to_string()),
                }
            }
        }
        for path in std::iter::once(tool.executable.as_path())
            .chain(std::iter::once(bubblewrap.executable.as_path()))
            .chain(host.lean_sysroot.as_deref())
            .chain(host.lean_path.iter().map(PathBuf::as_path))
            .chain(tool.prefix.iter().filter_map(|part| {
                let path = Path::new(part);
                path.is_absolute().then_some(path)
            }))
        {
            let path = match canonical(path) {
                Ok(path) => path,
                Err(error) => return SandboxRun::Unavailable(error.to_string()),
            };
            let root = if path.is_dir() {
                path
            } else {
                match path.parent() {
                    Some(parent) => parent.to_path_buf(),
                    None => {
                        return SandboxRun::Unavailable(
                            "configured executable has no parent directory".to_owned(),
                        )
                    }
                }
            };
            let root = if tool
                .executable
                .file_name()
                .is_some_and(|name| name == "java")
            {
                root.parent().unwrap_or(&root).to_path_buf()
            } else {
                root
            };
            if !roots.iter().any(|existing| root.starts_with(existing)) {
                roots.push(root);
            }
        }
        roots.sort();
        roots.dedup();

        let mut command_args = vec![
            OsString::from("--die-with-parent"),
            OsString::from("--new-session"),
            OsString::from("--unshare-user"),
            OsString::from("--unshare-pid"),
            OsString::from("--unshare-net"),
            OsString::from("--unshare-ipc"),
            OsString::from("--unshare-uts"),
        ];
        match sandbox_runtime_arguments(&roots, &runtime_aliases) {
            Ok(arguments) => command_args.extend(arguments),
            Err(reason) => return SandboxRun::Unavailable(reason),
        }
        command_args.extend([
            OsString::from("--ro-bind"),
            workspace.as_os_str().to_owned(),
            OsString::from("/work"),
            OsString::from("--bind"),
            writable.as_os_str().to_owned(),
            Path::new("/work").join(writable_relative).into_os_string(),
            OsString::from("--chdir"),
            OsString::from("/work"),
            OsString::from("--clearenv"),
        ]);
        let sandbox_path = |path: &Path| -> Result<PathBuf, SandboxPathError> {
            if path.starts_with(&workspace) {
                let relative = path.strip_prefix(&workspace)?;
                return Ok(Path::new("/work").join(relative));
            }
            canonical(path)
        };
        for (name, value) in environment {
            let mapped = if name == "LEAN_PATH" {
                let paths = std::env::split_paths(value)
                    .map(|path| sandbox_path(&path))
                    .collect::<Result<Vec<_>, _>>();
                let paths = match paths {
                    Ok(paths) => paths,
                    Err(error) => return SandboxRun::Unavailable(error.to_string()),
                };
                match std::env::join_paths(paths) {
                    Ok(paths) => paths,
                    Err(error) => {
                        return SandboxRun::Unavailable(format!(
                            "cannot construct sandbox Lean search path: {error}"
                        ));
                    }
                }
            } else if name == "LEAN_SYSROOT" {
                match sandbox_path(Path::new(value)) {
                    Ok(path) => path.into_os_string(),
                    Err(error) => return SandboxRun::Unavailable(error.to_string()),
                }
            } else {
                value.clone()
            };
            command_args.extend([OsString::from("--setenv"), name.clone(), mapped]);
        }
        command_args.push(OsString::from("--"));
        command_args.push(tool.executable.as_os_str().to_owned());
        command_args.extend(tool.prefix.iter().cloned());
        command_args.extend(args.iter().map(|argument| {
            let path = Path::new(argument);
            if path.is_absolute() {
                if let Ok(relative) = path.strip_prefix(&workspace) {
                    return Path::new("/work").join(relative).into_os_string();
                }
            }
            argument.clone()
        }));

        budget.run_with_cwd(bubblewrap, &command_args, &workspace)
    }
}

/// Terminal state of a bounded tool run.
#[derive(Debug, Eq, PartialEq)]
pub enum RunEnd {
    /// The process completed, or an observer could not obtain its exit status.
    Exited {
        /// Process exit code; absent after a signal or a missing observer status.
        code: Option<i32>,
        /// Captured stdout, truncated to the combined output limit.
        stdout: Vec<u8>,
        /// Captured stderr, truncated to the combined output limit.
        stderr: Vec<u8>,
    },
    /// The wall-clock deadline stopped the process group.
    WallExceeded,
    /// The RSS limit stopped the process group.
    MemoryExceeded,
    /// The combined output cap stopped the process group.
    OutputExceeded,
    /// The route's inherited cancellation stopped the process group.
    Cancelled(filament_exact::CancelCause),
}

#[derive(Clone, Copy)]
enum Pipe {
    Stdout,
    Stderr,
}

/// Run a probed host tool with a cleared environment and enforce all bounds.
#[implements("FR-1018-AC-2", "FSpec-FR-818-AC-2")]
pub(crate) fn run_with_cancel(
    tool: &Probed,
    args: &[OsString],
    sandbox: &Sandbox,
    bounds: RunBounds,
    cancel: &filament_exact::Cancel,
) -> RunEnd {
    run_at(tool, args, sandbox.path(), bounds, cancel)
}

#[cfg(test)]
fn run(tool: &Probed, args: &[OsString], sandbox: &Sandbox, bounds: RunBounds) -> RunEnd {
    run_with_cancel(tool, args, sandbox, bounds, &filament_exact::Cancel::new())
}

#[implements("FR-1022-AC-19")]
fn run_at(
    tool: &Probed,
    args: &[OsString],
    cwd: &Path,
    bounds: RunBounds,
    cancel: &filament_exact::Cancel,
) -> RunEnd {
    if let Some(cause) = cancel.cause() {
        return RunEnd::Cancelled(cause);
    }
    let mut command = Command::new(&tool.executable);
    command
        .args(&tool.prefix)
        .args(args)
        .env_clear()
        .current_dir(cwd)
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped());
    #[cfg(unix)]
    {
        use std::os::unix::process::CommandExt;
        command.process_group(0);
    }
    let mut child = match command.spawn() {
        Ok(child) => child,
        Err(error) => {
            return RunEnd::Exited {
                code: None,
                stdout: Vec::new(),
                stderr: error.to_string().into_bytes(),
            }
        }
    };
    let pid = child.id();
    let (sender, receiver) = mpsc::sync_channel::<(Pipe, Vec<u8>)>(2);
    let stdout_thread = spawn_reader(child.stdout.take(), Pipe::Stdout, sender.clone());
    let stderr_thread = spawn_reader(child.stderr.take(), Pipe::Stderr, sender.clone());
    drop(sender);

    let start = Instant::now();
    let mut stdout = Vec::new();
    let mut stderr = Vec::new();
    let mut captured = 0usize;
    let mut stop = None;
    let mut exit = None;
    loop {
        drain_available(
            &receiver,
            &mut stdout,
            &mut stderr,
            &mut captured,
            bounds.output_bytes,
            &mut stop,
        );
        match child.try_wait() {
            Ok(Some(status)) => {
                exit = Some(status.code());
                // A tool may leave descendants holding inherited pipes.
                kill_process_group(pid);
                break;
            }
            Ok(None) => {}
            Err(error) => {
                stop = Some(RunEnd::Exited {
                    code: None,
                    stdout: Vec::new(),
                    stderr: error.to_string().into_bytes(),
                });
                kill_process_group(pid);
                let _ = child.wait();
                break;
            }
        }
        if stop.is_none() {
            stop = cancel.cause().map(RunEnd::Cancelled);
        }
        if stop.is_none() {
            match process_group_rss(pid) {
                Some(rss) if rss > bounds.rss_bytes => stop = Some(RunEnd::MemoryExceeded),
                None => {
                    // The process may have exited between `try_wait` and the
                    // `/proc` walk; confirm before reporting an enforcement
                    // failure.
                    match child.try_wait() {
                        Ok(Some(status)) => {
                            exit = Some(status.code());
                            kill_process_group(pid);
                            break;
                        }
                        Ok(None) => {
                            stop = Some(RunEnd::Exited {
                                code: None,
                                stdout: Vec::new(),
                                stderr: b"RSS monitoring is unavailable".to_vec(),
                            })
                        }
                        Err(error) => {
                            stop = Some(RunEnd::Exited {
                                code: None,
                                stdout: Vec::new(),
                                stderr: error.to_string().into_bytes(),
                            })
                        }
                    }
                }
                _ => {}
            }
        }
        if stop.is_none() && start.elapsed() >= bounds.wall {
            stop = Some(RunEnd::WallExceeded);
        }
        if stop.is_some() {
            kill_process_group(pid);
            let _ = child.wait();
            break;
        }
        thread::sleep(Duration::from_millis(10));
    }
    while let Ok((pipe, bytes)) = receiver.recv() {
        capture(
            pipe,
            bytes,
            &mut stdout,
            &mut stderr,
            &mut captured,
            bounds.output_bytes,
        );
    }
    let _ = stdout_thread.join();
    let _ = stderr_thread.join();
    if stop.is_none() && captured > bounds.output_bytes {
        stop = Some(RunEnd::OutputExceeded);
    }
    stop.unwrap_or_else(|| RunEnd::Exited {
        code: exit.flatten(),
        stdout,
        stderr,
    })
}

fn spawn_reader(
    pipe: Option<impl Read + Send + 'static>,
    kind: Pipe,
    sender: SyncSender<(Pipe, Vec<u8>)>,
) -> thread::JoinHandle<()> {
    thread::spawn(move || {
        let Some(mut pipe) = pipe else {
            return;
        };
        let mut buffer = [0; 8192];
        loop {
            match pipe.read(&mut buffer) {
                Ok(0) | Err(_) => return,
                Ok(size) => {
                    if sender.send((kind, buffer[..size].to_vec())).is_err() {
                        return;
                    }
                }
            }
        }
    })
}

fn drain_available(
    receiver: &mpsc::Receiver<(Pipe, Vec<u8>)>,
    stdout: &mut Vec<u8>,
    stderr: &mut Vec<u8>,
    captured: &mut usize,
    cap: usize,
    stop: &mut Option<RunEnd>,
) {
    loop {
        match receiver.try_recv() {
            Ok((pipe, bytes)) => {
                let size = bytes.len();
                let exceeded = captured.saturating_add(size) > cap;
                capture(pipe, bytes, stdout, stderr, captured, cap);
                if exceeded {
                    *stop = Some(RunEnd::OutputExceeded);
                }
            }
            Err(TryRecvError::Empty | TryRecvError::Disconnected) => return,
        }
    }
}

fn capture(
    pipe: Pipe,
    bytes: Vec<u8>,
    stdout: &mut Vec<u8>,
    stderr: &mut Vec<u8>,
    captured: &mut usize,
    cap: usize,
) {
    let keep = bytes.len().min(cap.saturating_sub(*captured));
    match pipe {
        Pipe::Stdout => stdout.extend_from_slice(&bytes[..keep]),
        Pipe::Stderr => stderr.extend_from_slice(&bytes[..keep]),
    }
    *captured = captured.saturating_add(bytes.len());
}

#[cfg(target_os = "linux")]
fn process_group_rss(group: u32) -> Option<u64> {
    let mut found = false;
    let mut total = 0u64;
    for entry in fs::read_dir("/proc").ok()?.flatten() {
        if entry.file_name().to_string_lossy().parse::<u32>().is_err() {
            continue;
        }
        let Ok(stat) = fs::read_to_string(entry.path().join("stat")) else {
            continue;
        };
        let Some((_, fields)) = stat.rsplit_once(')') else {
            continue;
        };
        let fields: Vec<&str> = fields.split_whitespace().collect();
        if fields.get(2).and_then(|field| field.parse::<u32>().ok()) != Some(group) {
            continue;
        }
        let Ok(status) = fs::read_to_string(entry.path().join("status")) else {
            continue;
        };
        if let Some(bytes) = status.lines().find_map(|line| {
            line.strip_prefix("VmRSS:")
                .and_then(|value| value.split_whitespace().next())
                .and_then(|value| value.parse::<u64>().ok())
                .map(|kib| kib.saturating_mul(1024))
        }) {
            found = true;
            total = total.saturating_add(bytes);
        }
    }
    found.then_some(total)
}

#[cfg(target_os = "macos")]
#[implements("FR-1018-AC-2", "FSpec-FR-818-AC-2")]
fn process_group_rss(group: u32) -> Option<u64> {
    use libproc::{
        pid_rusage::{pidrusage, RUsageInfoV2},
        processes::{pids_by_type, ProcFilter},
    };

    let pids = pids_by_type(ProcFilter::ByProgramGroup { pgrpid: group }).ok()?;
    let mut found = false;
    let mut total = 0u64;
    for pid in pids {
        let pid = i32::try_from(pid).ok()?;
        let resident_bytes = pidrusage::<RUsageInfoV2>(pid).ok()?.ri_resident_size;
        found = true;
        total = total.saturating_add(resident_bytes);
    }
    found.then_some(total)
}

#[cfg(not(any(target_os = "linux", target_os = "macos")))]
fn process_group_rss(_group: u32) -> Option<u64> {
    None
}

fn kill_process_group(group: u32) {
    #[cfg(unix)]
    if let Ok(group) = i32::try_from(group) {
        let _ = nix::sys::signal::killpg(
            nix::unistd::Pid::from_raw(group),
            nix::sys::signal::Signal::SIGKILL,
        );
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[cfg(target_os = "linux")]
    #[test]
    fn sandbox_path_errors_display_the_text_the_string_errors_carried() {
        assert_eq!(
            SandboxPathError::NotAbsolute(PathBuf::from("rel/x")).to_string(),
            "sandbox path rel/x is not absolute"
        );
        let source = std::io::Error::new(std::io::ErrorKind::NotFound, "gone");
        assert_eq!(
            SandboxPathError::Resolve {
                path: PathBuf::from("/a/b"),
                source,
            }
            .to_string(),
            "cannot resolve sandbox path /a/b: gone"
        );
        let strip = Path::new("/x")
            .strip_prefix("/y")
            .expect_err("not a prefix");
        assert_eq!(
            SandboxPathError::from(strip).to_string(),
            "prefix not found"
        );
    }

    fn shell() -> Probed {
        Probed {
            executable: PathBuf::from("/bin/sh"),
            prefix: Vec::new(),
            version: String::new(),
        }
    }

    fn bounds(wall: Duration, output_bytes: usize) -> RunBounds {
        RunBounds {
            wall,
            rss_bytes: 512 * 1024 * 1024,
            output_bytes,
        }
    }

    #[test]
    #[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
    fn run_stops_at_the_wall_bound_and_caps_output() {
        let sandbox = Sandbox::new().unwrap();
        let sleeping = vec![OsString::from("-c"), OsString::from("/bin/sleep 10 & wait")];
        assert_eq!(
            run(
                &shell(),
                &sleeping,
                &sandbox,
                bounds(Duration::from_millis(100), 1024)
            ),
            RunEnd::WallExceeded
        );

        let flood = vec![OsString::from("-c"), OsString::from("printf '%010000d' 0")];
        assert_eq!(
            run(
                &shell(),
                &flood,
                &sandbox,
                bounds(Duration::from_secs(2), 128)
            ),
            RunEnd::OutputExceeded
        );
    }

    #[test]
    #[trace("FR-1022-AC-19", "FSpec-FR-833-AC-28")]
    fn lean_keeps_the_original_stop_across_evidence_phases() {
        use filament_exact::{Cancel, CancelCause};

        let sandbox = Sandbox::new().unwrap();
        let caller = Cancel::new();
        let mut evidence = EvidenceBudget::for_lean(0, 1024, 128, &caller);
        assert_eq!(evidence.run(&shell(), &[], &sandbox), RunEnd::WallExceeded);

        caller.cancel(CancelCause::Requested);
        assert_eq!(evidence.run(&shell(), &[], &sandbox), RunEnd::WallExceeded);

        let expired_caller = Cancel::new().with_deadline(|| true);
        let mut evidence = EvidenceBudget::for_lean(30, 1024, 128, &expired_caller);
        assert_eq!(
            evidence.run(&shell(), &[], &sandbox),
            RunEnd::Cancelled(CancelCause::Deadline)
        );
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[trace("FR-1022-AC-19", "FSpec-FR-833-AC-27")]
    fn lean_reserves_capture_before_allocating_child_memory() {
        let sandbox = Sandbox::new().unwrap();
        let caller = filament_exact::Cancel::new();
        let mut evidence = EvidenceBudget::for_lean(30, 128, 128, &caller);
        assert_eq!(
            evidence.run(&shell(), &[], &sandbox),
            RunEnd::MemoryExceeded
        );
    }

    #[test]
    #[trace("FR-1022-AC-19", "FR-1022-AC-20", "FSpec-FR-833-AC-27")]
    fn lean_probe_version_reserves_lossy_expansion_before_the_next_child() {
        let mut proof = proof::ProofEvidenceBudget::new(30, 16, &filament_exact::Cancel::new());
        let stdout = b" \xffx";
        let stderr = b" \n";
        let version = retain_lean_version(&mut proof, Tool::Lean, stdout, stderr).unwrap();
        assert_eq!(version, "\u{fffd}x");
        assert_eq!(proof.owner().child(None).unwrap().memory_bytes().get(), 9);
        assert!(probe_output_matches(stdout, stderr, &version));
        assert!(!probe_output_matches(stdout, stderr, "\u{fffd}"));
    }

    /// The row is the earlier bound: the run ends on `export_evidence.max_wall_time`
    /// and the route's deadline, set long after, never trips.
    #[test]
    #[trace("FR-255-AC-1")]
    fn a_wall_row_shorter_than_the_route_deadline_ends_the_run_on_the_row() {
        let sandbox = Sandbox::new().unwrap();
        let route = filament_exact::Cancel::new();
        let sleeping = vec![OsString::from("-c"), OsString::from("/bin/sleep 10 & wait")];
        let ended = run_with_cancel(
            &shell(),
            &sleeping,
            &sandbox,
            bounds(Duration::from_millis(100), 1024),
            &route,
        );
        assert_eq!(ended, RunEnd::WallExceeded);
        assert_eq!(route.cause(), None);
    }

    /// The route deadline is the earlier bound: the run ends on the deadline
    /// stop, never on the row's wall limit.
    #[test]
    #[trace("FR-255-AC-1")]
    fn a_route_deadline_shorter_than_the_wall_row_ends_the_run_on_the_deadline() {
        let sandbox = Sandbox::new().unwrap();
        let route = filament_exact::Cancel::new();
        let sleeping = vec![OsString::from("-c"), OsString::from("/bin/sleep 10 & wait")];
        let expire = route.clone();
        let timer = thread::spawn(move || {
            thread::sleep(Duration::from_millis(100));
            expire.cancel(filament_exact::CancelCause::Deadline);
        });
        let ended = run_with_cancel(
            &shell(),
            &sleeping,
            &sandbox,
            bounds(Duration::from_secs(30), 1024),
            &route,
        );
        timer.join().unwrap();
        assert_eq!(
            ended,
            RunEnd::Cancelled(filament_exact::CancelCause::Deadline)
        );
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn a_cancelled_route_does_not_dispatch_an_external_tool() {
        let sandbox = Sandbox::new().unwrap();
        let cancel = filament_exact::Cancel::new();
        cancel.cancel(filament_exact::CancelCause::Requested);
        let result = run_with_cancel(
            &shell(),
            &[OsString::from("-c"), OsString::from("touch started")],
            &sandbox,
            bounds(Duration::from_secs(30), 128),
            &cancel,
        );
        assert_eq!(
            result,
            RunEnd::Cancelled(filament_exact::CancelCause::Requested)
        );
        assert!(!sandbox.path().join("started").exists());
    }

    #[test]
    #[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
    fn run_clears_the_child_environment() {
        let sandbox = Sandbox::new().unwrap();
        std::env::set_var("FSL_EXPORT_RUNNER_TEST", "inherited");
        let args = vec![
            OsString::from("-c"),
            OsString::from("test -z \"${FSL_EXPORT_RUNNER_TEST+x}\""),
        ];
        let result = run(
            &shell(),
            &args,
            &sandbox,
            bounds(Duration::from_secs(2), 128),
        );
        std::env::remove_var("FSL_EXPORT_RUNNER_TEST");
        assert!(matches!(result, RunEnd::Exited { code: Some(0), .. }));
    }

    #[test]
    #[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
    fn run_accepts_a_fast_exit_before_the_rss_sample() {
        let sandbox = Sandbox::new().unwrap();
        assert!(matches!(
            run(
                &shell(),
                &[OsString::from("-c"), OsString::from(":")],
                &sandbox,
                bounds(Duration::from_secs(2), 128),
            ),
            RunEnd::Exited { code: Some(0), .. }
        ));
    }

    #[cfg(any(target_os = "linux", target_os = "macos"))]
    #[test]
    #[trace("FSpec-TC-1977")]
    fn run_stops_a_process_group_at_the_rss_bound() {
        let sandbox = Sandbox::new().unwrap();
        let args = vec![OsString::from("-c"), OsString::from("/bin/sleep 10 & wait")];
        let bounded = RunBounds {
            wall: Duration::from_secs(3),
            rss_bytes: 64 * 1024,
            output_bytes: 128,
        };

        assert_eq!(
            run(&shell(), &args, &sandbox, bounded),
            RunEnd::MemoryExceeded
        );
    }

    #[test]
    #[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
    fn probe_reports_the_configured_tool_version_without_a_compiled_pin() {
        let host = HostTools {
            java: Some(PathBuf::from("/bin/echo")),
            tla2tools: Some(PathBuf::from("/bin/echo")),
            ..HostTools::default()
        };
        let probed = probe(Tool::Tlc, &host, &filament_exact::Cancel::new())
            .expect("configured host version is reported");
        assert!(!probed.version.is_empty());
    }

    #[test]
    #[trace("FR-1022-AC-20")]
    fn tlc_interface_probe_requires_json_trace_support() {
        assert!(supports_json_trace(
            b"-dumpTrace format file\nSupported formats: tla, json\n",
            b""
        ));
        assert!(!supports_json_trace(b"-dumpTrace tla file.tla\n", b""));
        assert!(!supports_json_trace(
            b"TLC help without a trace option\n",
            b""
        ));
    }

    #[cfg(target_os = "linux")]
    #[test]
    #[trace("FR-1022-AC-19", "FR-1022-AC-20")]
    fn sandbox_mounts_authorized_tmp_tools_and_loader_alias_after_scaffolding() {
        let roots = [PathBuf::from("/usr"), PathBuf::from("/tmp/qualification")];
        let aliases = [(PathBuf::from("/usr/lib64"), PathBuf::from("/lib64"))];
        let arguments = sandbox_runtime_arguments(&roots, &aliases).unwrap();
        assert_eq!(
            arguments,
            [
                "--proc",
                "/proc",
                "--dev",
                "/dev",
                "--tmpfs",
                "/tmp",
                "--ro-bind",
                "/usr",
                "/usr",
                "--ro-bind",
                "/tmp/qualification",
                "/tmp/qualification",
                "--symlink",
                "/usr/lib64",
                "/lib64",
            ]
            .map(OsString::from),
        );
        for reserved in ["/", "/tmp", "/work", "/work/checker", "/proc", "/dev"] {
            assert!(sandbox_runtime_arguments(&[PathBuf::from(reserved)], &[]).is_err());
        }
    }
}
