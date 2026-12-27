// SPDX-License-Identifier: AGPL-3.0-or-later
//! Unix supervision for one already-admitted local PL-3 child.

#![cfg(target_os = "linux")]

use std::io::{self, Cursor, Read, Write};
use std::os::fd::AsFd;
use std::os::unix::process::CommandExt;
use std::path::Path;
use std::process::{Child, ChildStdin, ChildStdout, Command, ExitStatus, Stdio};
use std::time::{Duration, Instant};

use filament_exact::{length_amount, Cancel, CancelCause, Stop, StorageBudget, StorageLease};
use rustix::event::{poll, PollFd, PollFlags, Timespec};
use rustix::fs::{fcntl_getfl, fcntl_setfl, OFlags};
use rustix::process::{kill_process_group, waitid, Pid, Signal, WaitId, WaitIdOptions};
use rustix::time::{clock_gettime, ClockId};

use super::framing::{write_cancel, FrameBudget};

const NANOS_PER_SECOND: i128 = 1_000_000_000;
const TICK: Duration = Duration::from_millis(10);
const CANCEL_WRITE_GRACE: Duration = Duration::from_millis(25);

/// Raw frame bytes and the reservation that keeps their allocation funded.
#[derive(Debug)]
pub struct FundedFrame {
    bytes: Vec<u8>,
    _lease: StorageLease,
}

impl FundedFrame {
    /// Transfer bytes allocated under `lease` to the transport. The caller
    /// acquires the lease before allocating the preencoded frame.
    pub fn from_reserved(bytes: Vec<u8>, lease: StorageLease) -> Result<Self, ParentError> {
        if length_amount(bytes.capacity()) > lease.bytes() {
            return Err(ParentError::UnfundedFrame);
        }
        Ok(Self {
            bytes,
            _lease: lease,
        })
    }

    /// Borrow the complete bytes while their reservation stays live.
    #[must_use]
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes
    }

    fn empty(storage: &StorageBudget, bound: usize) -> Result<Self, ParentError> {
        let lease = storage
            .reserve(length_amount(bound))
            .map_err(ParentError::Storage)?;
        let mut bytes = Vec::new();
        bytes
            .try_reserve_exact(bound)
            .map_err(|_| ParentError::FrameAllocation(bound))?;
        Self::from_reserved(bytes, lease)
    }
}

/// Frame capacities and the run allowance supplied by the parent route.
pub struct ParentLimits {
    /// Request capacity, including its length prefix.
    pub request_bytes: usize,
    /// Reply capacity, including its length prefix.
    pub reply_bytes: usize,
    /// Length-prefixed cancellation allowance from the caller's frame budget.
    pub cancel_bytes: usize,
    /// Headroom returned to the shared owner during native request encoding.
    pub encode_workspace_bytes: u64,
    /// Requested child reservation before clipping to the remaining owner cap.
    pub child_bytes: u64,
    /// Duration remaining on the caller's existing deadline at entry.
    pub remaining: Duration,
}

/// Actual child allowance passed to the canonical request emitter.
pub struct ChildLimits {
    /// Exactly the number of bytes in the held child reservation.
    pub bytes: u64,
    /// The original deadline in the shared local monotonic clock domain.
    pub deadline: MonotonicDeadline,
}

/// Absolute `CLOCK_MONOTONIC` deadline for processes sharing this clock domain.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct MonotonicDeadline {
    /// Whole seconds from the local monotonic epoch.
    pub seconds: i64,
    /// Fractional nanoseconds, strictly below one second.
    pub nanoseconds: u32,
}

impl MonotonicDeadline {
    fn after(remaining: Duration) -> Result<Self, ParentError> {
        let absolute = monotonic_nanos()
            + i128::try_from(remaining.as_nanos()).map_err(|_| ParentError::DeadlineRange)?;
        Ok(Self {
            seconds: i64::try_from(absolute.div_euclid(NANOS_PER_SECOND))
                .map_err(|_| ParentError::DeadlineRange)?,
            nanoseconds: u32::try_from(absolute.rem_euclid(NANOS_PER_SECOND))
                .map_err(|_| ParentError::DeadlineRange)?,
        })
    }

    fn remaining(self) -> Duration {
        let absolute = i128::from(self.seconds) * NANOS_PER_SECOND + i128::from(self.nanoseconds);
        let left = (absolute - monotonic_nanos()).max(0);
        let seconds = u64::try_from(left / NANOS_PER_SECOND).unwrap_or(u64::MAX);
        let nanoseconds = u32::try_from(left % NANOS_PER_SECOND).unwrap_or(0);
        Duration::new(seconds, nanoseconds)
    }
}

fn monotonic_nanos() -> i128 {
    let now = clock_gettime(ClockId::Monotonic);
    i128::from(now.tv_sec) * NANOS_PER_SECOND + i128::from(now.tv_nsec)
}

/// Pre-funded destination for the caller's native request writer.
pub struct RequestBuffer {
    frame: FundedFrame,
    maximum: usize,
    exceeded: bool,
}

impl Write for RequestBuffer {
    fn write(&mut self, bytes: &[u8]) -> io::Result<usize> {
        if self.exceeded || bytes.len() > self.maximum - self.frame.bytes.len() {
            self.exceeded = true;
            return Err(io::Error::other("PL-3 request capacity exhausted"));
        }
        self.frame.bytes.extend_from_slice(bytes);
        Ok(bytes.len())
    }

    fn flush(&mut self) -> io::Result<()> {
        Ok(())
    }
}

/// Transport and supervision refusals of a local invocation.
#[derive(Debug, thiserror::Error)]
pub enum ParentError {
    /// The checked executable was not supplied as an absolute path.
    #[error("PL-3 executable requires an explicit absolute path")]
    Executable,
    /// The supplied allowance cannot be expressed as a local monotonic deadline.
    #[error("PL-3 monotonic deadline is out of range")]
    DeadlineRange,
    /// Frame storage was not funded by the supplied parent owner.
    #[error("PL-3 frame storage is not funded by its parent owner")]
    UnfundedFrame,
    /// A parent storage reservation was refused.
    #[error("PL-3 parent storage refused: {0:?}")]
    Storage(Stop),
    /// The output exceeded its admitted raw frame capacity.
    #[error("PL-3 reply exceeds {0} bytes")]
    ReplyLimit(u64),
    /// The request emitter exceeded the funded destination.
    #[error("PL-3 request exceeds {0} bytes")]
    RequestLimit(usize),
    /// The allocator refused a funded raw frame allocation.
    #[error("PL-3 cannot allocate {0} frame bytes")]
    FrameAllocation(usize),
    /// The existing cancellation owner or its deadline stopped the run.
    #[error("PL-3 child stopped: {0:?}")]
    Cancelled(CancelCause),
    /// The direct child returned a non-success status.
    #[error("PL-3 child exited with {0}")]
    Exited(ExitStatus),
    /// A process launch or pipe operation failed.
    #[error("PL-3 child transport failed: {0}")]
    Transport(#[from] io::Error),
    /// The direct child could not be confirmed reaped during cleanup.
    #[error("PL-3 child reap failed after cancellation {cancellation:?}: {source}")]
    Reap {
        /// The cancellation that triggered cleanup, if any.
        cancellation: Option<CancelCause>,
        /// The original wait failure.
        #[source]
        source: io::Error,
    },
}

/// Encode and send one funded request and capture a bounded raw reply.
/// The emitter places the supplied child limits in its request. Time spent
/// encoding counts against the caller's original remaining duration.
/// The child lease is parent accounting for the invocation, without OS RSS
/// enforcement. The caller performs the typed decode on the returned bytes.
pub fn run_parent<E>(
    executable: &Path,
    request_id: u64,
    storage: &StorageBudget,
    cancel: &Cancel,
    limits: ParentLimits,
    encode: impl FnOnce(ChildLimits, &mut RequestBuffer) -> Result<(), E>,
) -> Result<Result<FundedFrame, E>, ParentError> {
    let deadline = MonotonicDeadline::after(limits.remaining)?;
    stopped(cancel, deadline)?;
    if !executable.is_absolute() {
        return Err(ParentError::Executable);
    }

    let mut request = RequestBuffer {
        frame: FundedFrame::empty(storage, limits.request_bytes)?,
        maximum: limits.request_bytes,
        exceeded: false,
    };
    let mut reply = FundedFrame::empty(storage, limits.reply_bytes)?;
    let encode_headroom = storage
        .reserve(limits.encode_workspace_bytes)
        .map_err(ParentError::Storage)?;
    let available = storage.bound().saturating_sub(storage.live());
    let child_lease = storage
        .reserve(limits.child_bytes.min(available))
        .map_err(ParentError::Storage)?;
    // The encoder's Writer takes temporary leases directly from this owner.
    drop(encode_headroom);
    stopped(cancel, deadline)?;
    let assigned = ChildLimits {
        bytes: child_lease.bytes(),
        deadline,
    };
    let encoded = encode(assigned, &mut request);
    stopped(cancel, deadline)?;
    if request.exceeded {
        return Err(ParentError::RequestLimit(limits.request_bytes));
    }
    if let Err(error) = encoded {
        return Ok(Err(error));
    }
    let launched = Command::new(executable)
        .env_clear()
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::null())
        .process_group(0)
        .spawn();
    let child = match launched {
        Ok(child) => child,
        Err(error) => {
            stopped(cancel, deadline)?;
            return Err(error.into());
        }
    };
    let mut run = ChildRun {
        group: Some(Pid::from_child(&child)),
        child,
        lease: Some(child_lease),
        complete: false,
    };

    let result = exchange(
        &mut run,
        request_id,
        request.frame.as_bytes(),
        &mut reply.bytes,
        &limits,
        cancel,
        deadline,
    );
    if let Err(error) = result {
        let observed = match &error {
            ParentError::Cancelled(cause) => Some(*cause),
            _ => None,
        };
        if !run.complete {
            if let Err(source) = run.terminate() {
                return Err(ParentError::Reap {
                    cancellation: observed.or_else(|| stop_cause(cancel, deadline)),
                    source,
                });
            }
        }
        if observed.is_none() {
            stopped(cancel, deadline)?;
        }
        return Err(error);
    }
    stopped(cancel, deadline)?;
    drop(run);
    Ok(Ok(reply))
}

struct ChildRun {
    group: Option<Pid>,
    child: Child,
    lease: Option<StorageLease>,
    complete: bool,
}

impl ChildRun {
    fn waitable(&mut self) -> io::Result<bool> {
        let group = self
            .group
            .ok_or_else(|| io::Error::other("child wait ownership lost"))?;
        match waitid(
            WaitId::Pid(group),
            WaitIdOptions::EXITED | WaitIdOptions::NOHANG | WaitIdOptions::NOWAIT,
        ) {
            Ok(status) => Ok(status.is_some()),
            Err(rustix::io::Errno::INTR) => Ok(false),
            Err(error) => {
                if error == rustix::io::Errno::CHILD {
                    self.group = None;
                }
                Err(error.into())
            }
        }
    }

    fn terminate(&mut self) -> io::Result<()> {
        if let Some(group) = self.group {
            // NOWAIT leaves the group leader's PID allocated until after signaling.
            if let Err(error) = kill_process_group(group, Signal::KILL) {
                if error != rustix::io::Errno::SRCH {
                    return Err(error.into());
                }
            }
        }
        self.reap().map(|_| ())
    }

    fn reap(&mut self) -> io::Result<ExitStatus> {
        loop {
            match self.child.wait() {
                Ok(status) => {
                    self.group = None;
                    self.complete = true;
                    return Ok(status);
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => continue,
                Err(error)
                    if error.raw_os_error() == Some(rustix::io::Errno::CHILD.raw_os_error()) =>
                {
                    self.group = None;
                    return Err(error);
                }
                Err(error) => return Err(error),
            }
        }
    }
}

impl Drop for ChildRun {
    fn drop(&mut self) {
        if !self.complete && self.terminate().is_err() {
            // An unreaped child cannot give its reservation back. This is a
            // fail-closed fallback if the OS refuses both waits.
            if let Some(lease) = self.lease.take() {
                std::mem::forget(lease);
            }
        }
    }
}

fn exchange(
    run: &mut ChildRun,
    request_id: u64,
    request: &[u8],
    reply: &mut Vec<u8>,
    limits: &ParentLimits,
    cancel: &Cancel,
    deadline: MonotonicDeadline,
) -> Result<(), ParentError> {
    let reply_capacity = limits.reply_bytes;
    let mut stdin = run
        .child
        .stdin
        .take()
        .ok_or_else(|| io::Error::other("missing child stdin"))?;
    let stdout = run
        .child
        .stdout
        .take()
        .ok_or_else(|| io::Error::other("missing child stdout"))?;
    nonblocking(&stdin)?;
    nonblocking(&stdout)?;
    let mut stdout = Some(stdout);
    let mut sent = 0;
    let mut chunk = [0; 8192];
    let mut exit_seen = false;
    let result = (|| loop {
        stopped(cancel, deadline)?;
        if sent < request.len() {
            let end = request.len().min(sent.saturating_add(chunk.len()));
            match stdin.write(&request[sent..end]) {
                Ok(0) => return Err(io::Error::from(io::ErrorKind::WriteZero).into()),
                Ok(count) => sent += count,
                Err(error) if pending(&error) => {}
                Err(error) => return Err(error.into()),
            }
        }
        if let Some(reader) = stdout.as_mut() {
            let free = reply_capacity - reply.len();
            let read_cap = chunk.len().min(free.saturating_add(1));
            match reader.read(&mut chunk[..read_cap]) {
                Ok(0) => stdout = None,
                Ok(count) if count > free => {
                    return Err(ParentError::ReplyLimit(length_amount(reply_capacity)))
                }
                Ok(count) => reply.extend_from_slice(&chunk[..count]),
                Err(error) if pending(&error) => {}
                Err(error) => return Err(error.into()),
            }
        }
        if !exit_seen {
            exit_seen = run.waitable()?;
        }
        if exit_seen && stdout.is_none() {
            let status = run.reap()?;
            stopped(cancel, deadline)?;
            if !status.success() {
                return Err(ParentError::Exited(status));
            }
            if sent != request.len() {
                return Err(io::Error::new(
                    io::ErrorKind::UnexpectedEof,
                    "child exited before request was sent",
                )
                .into());
            }
            return Ok(());
        }
        wait_for_pipes(
            (sent < request.len()).then_some(&stdin),
            stdout.as_ref(),
            deadline.remaining().min(TICK),
        )?;
    })();
    let observed = match &result {
        Err(ParentError::Cancelled(cause)) => Some(*cause),
        _ => None,
    };
    if let Some(cause) = observed.or_else(|| stop_cause(cancel, deadline)) {
        if sent == request.len() && !exit_seen && run.group.is_some() {
            best_effort_cancel(&mut stdin, request_id, cause, limits.cancel_bytes);
        }
        return Err(ParentError::Cancelled(cause));
    }
    result
}

fn stopped(cancel: &Cancel, deadline: MonotonicDeadline) -> Result<(), ParentError> {
    stop_cause(cancel, deadline).map_or(Ok(()), |cause| Err(ParentError::Cancelled(cause)))
}

fn stop_cause(cancel: &Cancel, deadline: MonotonicDeadline) -> Option<CancelCause> {
    cancel.cause().or_else(|| {
        deadline
            .remaining()
            .is_zero()
            .then_some(CancelCause::Deadline)
    })
}

fn nonblocking(fd: &impl AsFd) -> io::Result<()> {
    let flags = fcntl_getfl(fd)?;
    fcntl_setfl(fd, flags | OFlags::NONBLOCK)?;
    Ok(())
}

fn pending(error: &io::Error) -> bool {
    matches!(
        error.kind(),
        io::ErrorKind::WouldBlock | io::ErrorKind::Interrupted
    )
}

fn wait_for_pipes(
    stdin: Option<&ChildStdin>,
    stdout: Option<&ChildStdout>,
    wait: Duration,
) -> io::Result<()> {
    let timeout = Timespec {
        tv_sec: 0,
        tv_nsec: i64::from(wait.subsec_nanos()),
    };
    let stdin = stdin.map(|fd| PollFd::new(fd, PollFlags::OUT));
    let stdout = stdout.map(|fd| PollFd::new(fd, PollFlags::IN));
    let result = match (stdin, stdout) {
        (Some(a), Some(b)) => poll(&mut [a, b], Some(&timeout)),
        (Some(fd), None) | (None, Some(fd)) => poll(&mut [fd], Some(&timeout)),
        (None, None) => poll(&mut [], Some(&timeout)),
    };
    match result {
        Ok(_) | Err(rustix::io::Errno::INTR) => Ok(()),
        Err(error) => Err(error.into()),
    }
}

fn best_effort_cancel(
    stdin: &mut ChildStdin,
    request_id: u64,
    cause: CancelCause,
    allowance: usize,
) {
    let mut bytes = [0; 256];
    let limit = length_amount(allowance);
    let mut budget = FrameBudget::new(limit, limit);
    let mut encoded = Cursor::new(bytes.as_mut_slice());
    if write_cancel(&mut encoded, &mut budget, request_id, cause).is_err() {
        return;
    }
    let Ok(length) = usize::try_from(encoded.position()) else {
        return;
    };
    let started = Instant::now();
    let mut sent = 0;
    while sent < length {
        let left = CANCEL_WRITE_GRACE.saturating_sub(started.elapsed());
        if left.is_zero() {
            return;
        }
        match stdin.write(&bytes[sent..length]) {
            Ok(0) => return,
            Ok(count) => sent += count,
            Err(error) if pending(&error) => {
                if wait_for_pipes(Some(stdin), None, left.min(TICK)).is_err() {
                    return;
                }
            }
            Err(_) => return,
        }
    }
}
