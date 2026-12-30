// SPDX-License-Identifier: AGPL-3.0-or-later

use std::fmt::Write as _;
use std::io::{BufRead, BufReader, Read, Write};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{self, Receiver, RecvTimeoutError, Sender};
use std::thread::{self, JoinHandle};
use std::time::{Duration, Instant};

use fsl_eval::context::EvalContext;

const MEMORY_BYTES: u64 = 512 * 1024 * 1024;
const MAX_RUNTIME: Duration = Duration::from_secs(10);
const POLL: Duration = Duration::from_millis(5);

// Only the operator-selected local primary solver participates. prlimit sets
// an inherited hard limit before exec; failure to set it prevents any query.
pub(super) struct Solver {
    child: Child,
    request: Option<Sender<String>>,
    answer: Receiver<bool>,
    worker: Option<JoinHandle<()>>,
    deadline: Instant,
    pending: String,
}

impl Solver {
    pub(super) fn start(executable: &Path) -> Option<Self> {
        if !executable.is_absolute() {
            return None;
        }
        let mut child = Command::new("/usr/bin/prlimit")
            .arg(format!("--as={MEMORY_BYTES}:{MEMORY_BYTES}"))
            .arg("--")
            .arg(executable)
            .args(["--lang=smt2", "--incremental"])
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::null())
            .spawn()
            .ok()?;
        let stdin = child.stdin.take();
        let stdout = child.stdout.take();
        let (send, receive) = mpsc::channel::<String>();
        let (report, answer) = mpsc::channel();
        let worker = thread::Builder::new()
            .name("fsl-possible-cvc5".to_owned())
            .spawn(move || {
                let (Some(mut input), Some(output)) = (stdin, stdout) else {
                    return;
                };
                let mut output = BufReader::new(output);
                let mut line = String::new();
                while let Ok(query) = receive.recv() {
                    if input.write_all(query.as_bytes()).is_err() || input.flush().is_err() {
                        return;
                    }
                    line.clear();
                    if (&mut output).take(64).read_line(&mut line).is_err() {
                        return;
                    }
                    let sat = match line.as_str() {
                        "sat\n" => true,
                        "unsat\n" => false,
                        _ => return,
                    };
                    if report.send(sat).is_err() {
                        return;
                    }
                }
            });
        let mut solver = Self {
            child,
            request: Some(send),
            answer,
            worker: None,
            deadline: Instant::now() + MAX_RUNTIME,
            pending: "(set-logic QF_BV)\n".to_owned(),
        };
        solver.worker = Some(worker.ok()?);
        Some(solver)
    }

    pub(super) fn write(&mut self, args: std::fmt::Arguments<'_>) {
        let _ = self.pending.write_fmt(args);
    }

    pub(super) fn query(&mut self, predicate: &str, ctx: &EvalContext<'_>) -> Option<bool> {
        ctx.poll().ok()?;
        self.write(format_args!(
            "(push 1)\n(assert {predicate})\n(check-sat)\n(pop 1)\n"
        ));
        self.request
            .as_ref()?
            .send(std::mem::take(&mut self.pending))
            .ok()?;
        loop {
            ctx.poll().ok()?;
            let remaining = self.deadline.checked_duration_since(Instant::now())?;
            match self.answer.recv_timeout(remaining.min(POLL)) {
                Ok(answer) => return Some(answer),
                Err(RecvTimeoutError::Timeout) => {}
                Err(RecvTimeoutError::Disconnected) => return None,
            }
        }
    }
}

impl Drop for Solver {
    fn drop(&mut self) {
        self.request.take();
        let _ = self.child.kill();
        let _ = self.child.wait();
        if let Some(worker) = self.worker.take() {
            let _ = worker.join();
        }
    }
}
