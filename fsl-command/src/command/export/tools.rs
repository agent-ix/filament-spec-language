// SPDX-License-Identifier: AGPL-3.0-or-later
//! Host-selected, bounded child processes for export observers.

use ix_trace_rs::implements;
use sha2::{Digest, Sha256};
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

/// One optional observer executable family.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Tool {
    /// Lean's command line compiler.
    Lean,
    /// TLC from the configured TLA+ tools JAR and Java runtime.
    Tlc,
}

impl Tool {
    fn name(self) -> &'static str {
        match self {
            Self::Lean => "lean",
            Self::Tlc => "tlc",
        }
    }
}

/// Tool paths supplied by the host, never by a request.
#[derive(Clone, Debug, Default)]
pub(super) struct HostTools {
    lean: Option<PathBuf>,
    java: Option<PathBuf>,
    tla2tools: Option<PathBuf>,
}

impl HostTools {
    /// Read the host's tool selections from the documented environment names.
    pub(super) fn from_env() -> Self {
        Self {
            lean: env_path("FSL_TOOL_LEAN"),
            java: env_path("FSL_TOOL_JAVA"),
            tla2tools: env_path("FSL_TOOL_TLA2TOOLS"),
        }
    }
}

fn env_path(name: &str) -> Option<PathBuf> {
    std::env::var_os(name).map(PathBuf::from)
}

/// A selected tool whose executable identity has been probed.
#[derive(Clone, Debug)]
pub(super) struct Probed {
    executable: PathBuf,
    prefix: Vec<OsString>,
    /// The exact version output returned by the selected tool.
    pub(super) version: String,
    /// SHA-256 of the executable.
    pub(super) sha256: String,
    /// SHA-256 of the TLC JAR, when the tool is TLC.
    pub(super) jar_sha256: Option<String>,
}

#[derive(Clone, Copy)]
struct ToolPin {
    version: &'static str,
    sha256: &'static str,
    jar_sha256: Option<&'static str>,
}

// Qualification-host pins are added by QSL-2745 commit 3. Until then,
// configured executables are probed but cannot produce a verdict.
const LEAN_PIN: Option<ToolPin> = None;
const TLC_PIN: Option<ToolPin> = None;

fn pin(tool: Tool) -> Option<ToolPin> {
    match tool {
        Tool::Lean => LEAN_PIN,
        Tool::Tlc => TLC_PIN,
    }
}

/// A host tool that is missing or could not be identified safely.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct ToolUnavailable {
    /// User-facing tool name.
    pub(super) tool: &'static str,
    /// Why the configured tool could not be used.
    pub(super) reason: String,
    /// True only when the host did not configure the required tool path.
    pub(super) missing: bool,
}

impl ToolUnavailable {
    fn missing(tool: Tool) -> Self {
        Self {
            tool: tool.name(),
            reason: format!("{} not found", tool.name()),
            missing: true,
        }
    }

    fn failed(tool: Tool, reason: impl Into<String>) -> Self {
        Self {
            tool: tool.name(),
            reason: reason.into(),
            missing: false,
        }
    }
}

/// Probe only the configured absolute host path; never search ambient `PATH`.
#[implements("FR-290-AC-8", "FR-1018-AC-2")]
pub(super) fn probe(tool: Tool, host: &HostTools) -> Result<Probed, ToolUnavailable> {
    let (executable, prefix, extra_digest): (PathBuf, Vec<OsString>, Option<PathBuf>) = match tool {
        Tool::Lean => (
            host.lean
                .clone()
                .ok_or_else(|| ToolUnavailable::missing(tool))?,
            Vec::new(),
            None,
        ),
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
    let executable_sha256 = file_sha256(&executable).map_err(|error| {
        ToolUnavailable::failed(tool, format!("cannot hash executable: {error}"))
    })?;
    let mut prefix = prefix;
    let mut jar_sha256 = None;
    if let Some(jar) = extra_digest {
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
        jar_sha256 = Some(file_sha256(&jar).map_err(|error| {
            ToolUnavailable::failed(tool, format!("cannot hash TLA+ tools JAR: {error}"))
        })?);
    }
    let mut candidate = Probed {
        executable,
        prefix,
        version: String::new(),
        sha256: executable_sha256,
        jar_sha256,
    };
    let mut version_args = candidate.prefix.clone();
    version_args.push(OsString::from(match tool {
        Tool::Lean => "--version",
        Tool::Tlc => "-version",
    }));
    let sandbox = Sandbox::new().map_err(|error| {
        ToolUnavailable::failed(tool, format!("cannot create probe sandbox: {error}"))
    })?;
    match run(
        &candidate,
        &version_args[candidate.prefix.len()..],
        &sandbox,
        RunBounds {
            wall: Duration::from_secs(5),
            rss_bytes: 512 * 1024 * 1024,
            output_bytes: 64 * 1024,
        },
    ) {
        RunEnd::Exited {
            code: Some(0),
            stdout,
            stderr,
        } => {
            candidate.version = format!(
                "{}{}",
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            )
            .trim()
            .to_owned();
            if candidate.version.is_empty() {
                Err(ToolUnavailable::failed(
                    tool,
                    "version probe returned no version",
                ))
            } else {
                match pin(tool) {
                    Some(pin)
                        if candidate.version == pin.version
                            && candidate.sha256 == pin.sha256
                            && candidate.jar_sha256.as_deref() == pin.jar_sha256 =>
                    {
                        Ok(candidate)
                    }
                    Some(pin) => Err(ToolUnavailable::failed(
                        tool,
                        format!(
                            "found version {:?} sha256:{}{}; accepted version {:?} sha256:{}{}",
                            candidate.version,
                            candidate.sha256,
                            candidate.jar_sha256.as_ref().map_or(String::new(), |sha| format!(" jar-sha256:{sha}")),
                            pin.version,
                            pin.sha256,
                            pin.jar_sha256.map_or(String::new(), |sha| format!(" jar-sha256:{sha}")),
                        ),
                    )),
                    None => Err(ToolUnavailable::failed(
                        tool,
                        format!(
                            "found version {:?} sha256:{}{}; accepted versions: none (no qualification pin is compiled)",
                            candidate.version,
                            candidate.sha256,
                            candidate.jar_sha256.as_ref().map_or(String::new(), |sha| format!(" jar-sha256:{sha}")),
                        ),
                    )),
                }
            }
        }
        RunEnd::Exited {
            code,
            stdout,
            stderr,
        } => Err(ToolUnavailable::failed(
            tool,
            format!(
                "version probe exited {:?}: {}{}",
                code,
                String::from_utf8_lossy(&stdout),
                String::from_utf8_lossy(&stderr)
            ),
        )),
        RunEnd::WallExceeded => Err(ToolUnavailable::failed(
            tool,
            "version probe exceeded its wall limit",
        )),
        RunEnd::MemoryExceeded => Err(ToolUnavailable::failed(
            tool,
            "version probe exceeded its memory limit",
        )),
        RunEnd::OutputExceeded => Err(ToolUnavailable::failed(
            tool,
            "version probe exceeded its output limit",
        )),
    }
}

fn file_sha256(path: &Path) -> std::io::Result<String> {
    let mut hash = Sha256::new();
    let mut file = fs::File::open(path)?;
    let mut bytes = [0; 64 * 1024];
    loop {
        let read = file.read(&mut bytes)?;
        if read == 0 {
            return Ok(hex(&hash.finalize()));
        }
        hash.update(&bytes[..read]);
    }
}

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut output = String::with_capacity(bytes.len() * 2);
    for byte in bytes {
        output.push(HEX[(byte >> 4) as usize] as char);
        output.push(HEX[(byte & 0x0f) as usize] as char);
    }
    output
}

/// A private temporary directory used as the child working directory.
pub(super) struct Sandbox {
    directory: tempfile::TempDir,
}

impl Sandbox {
    /// Create a fresh directory with the platform's private-temp permissions.
    pub(super) fn new() -> std::io::Result<Self> {
        tempfile::Builder::new()
            .prefix("fsl-export-tool-")
            .tempdir()
            .map(|directory| Self { directory })
    }

    /// The isolated working directory.
    pub(super) fn path(&self) -> &Path {
        self.directory.path()
    }
}

/// Resource limits for one external command.
#[derive(Clone, Copy, Debug)]
pub(super) struct RunBounds {
    /// Wall-clock budget.
    pub(super) wall: Duration,
    /// Aggregate resident memory of the child's process group.
    pub(super) rss_bytes: u64,
    /// Combined stdout and stderr byte cap.
    pub(super) output_bytes: usize,
}

/// Terminal state of a bounded tool run.
#[derive(Debug, Eq, PartialEq)]
pub(super) enum RunEnd {
    /// The process exited, or `code: None` records a spawn/wait failure.
    Exited {
        /// Process exit code; absent when the process could not be started or queried.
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
}

#[derive(Clone, Copy)]
enum Pipe {
    Stdout,
    Stderr,
}

/// Run a probed host tool with a cleared environment and enforce all bounds.
#[implements("FR-1018-AC-2", "FSpec-FR-818-AC-2")]
pub(super) fn run(
    tool: &Probed,
    args: &[OsString],
    sandbox: &Sandbox,
    bounds: RunBounds,
) -> RunEnd {
    let mut command = Command::new(&tool.executable);
    command
        .args(&tool.prefix)
        .args(args)
        .env_clear()
        .current_dir(sandbox.path())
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

    fn shell() -> Probed {
        Probed {
            executable: PathBuf::from("/bin/sh"),
            prefix: Vec::new(),
            version: String::new(),
            sha256: String::new(),
            jar_sha256: None,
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
    #[trace("FSpec-TC-1977", "FSpec-FR-818-AC-2")]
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
    fn probe_refuses_a_configured_tool_without_a_qualified_pin() {
        let host = HostTools {
            lean: Some(PathBuf::from("/bin/echo")),
            ..HostTools::default()
        };
        let unavailable = probe(Tool::Lean, &host).expect_err("no compiled qualification pin");
        assert!(!unavailable.missing);
        assert!(
            unavailable.reason.contains("found version"),
            "{unavailable:?}"
        );
        assert!(
            unavailable.reason.contains("accepted versions: none"),
            "{unavailable:?}"
        );
    }
}
