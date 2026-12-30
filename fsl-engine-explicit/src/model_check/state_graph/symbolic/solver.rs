// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write as _;
use std::io::{self, BufRead, BufReader, Write};
use std::net::Shutdown;
use std::os::fd::OwnedFd;
use std::os::unix::net::UnixStream;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::time::{Duration, Instant};

use fsl_eval::context::EvalContext;
use ix_trace_rs::implements;
use nix::sys::signal::{killpg, Signal};
use nix::unistd::Pid;

const MEMORY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_RUNTIME: Duration = Duration::from_secs(10);
const POLL: Duration = Duration::from_millis(5);

pub(super) struct Solver {
    child: Option<Child>,
    stream: BufReader<UnixStream>,
    deadline: Instant,
    pending: String,
    next_query: u64,
}

impl Solver {
    pub(super) fn start(executable: &Path) -> Option<Self> {
        if !executable.is_absolute() {
            return None;
        }
        // A failed hard limit prevents prlimit from executing the selected solver.
        let mut command = watchdog(MAX_RUNTIME);
        command
            .arg("/usr/bin/prlimit")
            .arg(format!("--as={MEMORY_BYTES}:{MEMORY_BYTES}"))
            .arg("--")
            .arg(executable)
            .args(["--lang=smt2", "--incremental"]);
        Self::launch(command)
    }

    fn launch(mut command: Command) -> Option<Self> {
        let (parent, child) = UnixStream::pair().ok()?;
        parent.set_read_timeout(Some(POLL)).ok()?;
        parent.set_write_timeout(Some(POLL)).ok()?;
        let child_input: OwnedFd = child.try_clone().ok()?.into();
        let child_output: OwnedFd = child.into();
        let child = command
            .stdin(Stdio::from(child_input))
            .stdout(Stdio::from(child_output))
            .stderr(Stdio::null())
            .process_group(0)
            .spawn()
            .ok()?;
        Some(Self {
            child: Some(child),
            stream: BufReader::new(parent),
            deadline: Instant::now() + MAX_RUNTIME,
            pending: "(set-logic QF_BV)\n".to_owned(),
            next_query: 0,
        })
    }

    pub(super) fn write(&mut self, args: std::fmt::Arguments<'_>) {
        let _ = self.pending.write_fmt(args);
    }

    #[implements("FR-628-AC-6")]
    pub(super) fn query(&mut self, predicate: &str, ctx: &EvalContext<'_>) -> Option<bool> {
        let marker = format!("\"fsl-query-{}\"", self.next_query);
        self.next_query = self.next_query.checked_add(1)?;
        self.write(format_args!(
            "(push 1)\n(assert {predicate})\n(check-sat)\n(pop 1)\n(echo {marker})\n"
        ));
        let query = std::mem::take(&mut self.pending);
        let mut remaining = query.as_bytes();
        while !remaining.is_empty() {
            self.poll(ctx)?;
            match self.stream.get_mut().write(remaining) {
                Ok(0) => return None,
                Ok(written) => remaining = &remaining[written..],
                Err(error) if retry_io(&error) => {}
                Err(_) => return None,
            }
        }
        let status = self.read_line(b"unknown\n".len(), ctx)?;
        let completion = self.read_line(marker.len() + 1, ctx)?;
        completed_decision(&status, &completion, marker.as_bytes())
    }

    fn read_line(&mut self, limit: usize, ctx: &EvalContext<'_>) -> Option<Vec<u8>> {
        let mut line = Vec::with_capacity(limit);
        loop {
            self.poll(ctx)?;
            match self.stream.fill_buf() {
                Ok([]) => return None,
                Ok(bytes) => {
                    let newline = bytes.iter().position(|byte| *byte == b'\n');
                    let count = newline.map_or(bytes.len(), |index| index + 1);
                    if line.len() + count > limit {
                        return None;
                    }
                    line.extend_from_slice(&bytes[..count]);
                    self.stream.consume(count);
                    if newline.is_some() {
                        return Some(line);
                    }
                }
                Err(error) if retry_io(&error) => {}
                Err(_) => return None,
            }
        }
    }

    fn poll(&self, ctx: &EvalContext<'_>) -> Option<()> {
        ctx.poll().ok()?;
        (Instant::now() < self.deadline).then_some(())
    }
}

fn completed_decision(status: &[u8], completion: &[u8], marker: &[u8]) -> Option<bool> {
    // The selected solver must complete this exact push/check/pop exchange.
    // A verdict preceding an error or belonging to another query is unusable.
    if completion.strip_suffix(b"\n")? != marker {
        return None;
    }
    match status {
        b"sat\n" => Some(true),
        b"unsat\n" => Some(false),
        _ => None,
    }
}

fn watchdog(runtime: Duration) -> Command {
    // The utility monitors the configured primary even if the analyzer dies.
    let mut command = Command::new("/usr/bin/timeout");
    command
        .arg("--signal=KILL")
        .arg(format!("{}s", runtime.as_secs()));
    command
}

fn retry_io(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::Interrupted | io::ErrorKind::TimedOut | io::ErrorKind::WouldBlock
    )
}

impl Drop for Solver {
    fn drop(&mut self) {
        let _ = self.stream.get_ref().shutdown(Shutdown::Both);
        let Some(mut child) = self.child.take() else {
            return;
        };
        if let Ok(group) = i32::try_from(child.id()) {
            let _ = killpg(Pid::from_raw(group), Signal::SIGKILL);
        }
        let _ = child.kill();
        if !matches!(child.try_wait(), Ok(Some(_))) {
            // Reap without blocking cancellation on process exit or inherited descriptors.
            let _ = std::thread::Builder::new()
                .name("fsl-possible-reap".into())
                .spawn(move || child.wait());
        }
    }
}

#[cfg(all(test, target_os = "linux"))]
mod tests;
