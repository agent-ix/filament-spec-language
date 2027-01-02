// SPDX-License-Identifier: AGPL-3.0-or-later
//! The command's one deadline timer. Every run that bounds work by a request
//! deadline arms it here.

use std::cell::Cell;
use std::collections::BTreeMap;
use std::sync::mpsc::RecvTimeoutError;
use std::sync::{
    atomic::{AtomicU8, Ordering},
    Arc, Condvar, Mutex,
};
use std::time::{Duration, Instant};

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;
use serde_json::value::RawValue;

/// Peek only the finite deadline while the route still owns its original
/// request bytes. The route's ordinary reader validates the other members.
/// Invalid deadline values are refused before any dependent files are read.
pub(in crate::command) fn request_milliseconds(bytes: &[u8]) -> super::super::Result<Option<u64>> {
    type Members<'a> = BTreeMap<String, &'a RawValue>;

    // Skip other subtrees as raw JSON so the route's reader can report their
    // original defects, including the member of a deeply nested request.
    let document: &RawValue = serde_json::from_slice(bytes)?;
    let Some(request) = serde_json::from_str::<Members<'_>>(document.get())
        .ok()
        .and_then(|mut document| document.remove("request"))
        .and_then(|request| serde_json::from_str::<Members<'_>>(request.get()).ok())
    else {
        return Ok(None);
    };
    request_milliseconds_from_members(bytes, &request)
}

/// Read the same deadline from a request-member view already held by Analyze.
pub(super) fn request_milliseconds_from_members(
    bytes: &[u8],
    request: &BTreeMap<String, &RawValue>,
) -> super::super::Result<Option<u64>> {
    type Members<'a> = BTreeMap<String, &'a RawValue>;
    #[derive(serde::Deserialize)]
    struct Envelope {
        request: Option<Body>,
    }
    #[derive(serde::Deserialize)]
    struct Body {
        #[serde(default, deserialize_with = "super::super::wire::deadline")]
        deadline_ms: Option<u64>,
    }
    let outer = if request.contains_key("deadline_ms") {
        let envelope: Envelope = serde_json::from_slice(bytes)?;
        envelope.request.and_then(|body| body.deadline_ms)
    } else {
        None
    };
    // Synthesis has an authored deadline member in its own selection. Its
    // reader still owns invalid member values; a valid shorter deadline is
    // inherited from intake just like the outer route's deadline.
    let synthesis = request
        .get("synthesis")
        .and_then(|synthesis| serde_json::from_str::<Members<'_>>(synthesis.get()).ok())
        .and_then(|mut synthesis| synthesis.remove("deadline_ms"))
        .and_then(|deadline| serde_json::from_str::<u64>(deadline.get()).ok());
    // A replay request states the lifecycle deadline as a stage limit, in the
    // decimal text of every such entry. Its reader refuses any other value.
    let replay = request
        .get("stage_limits")
        .and_then(|limits| serde_json::from_str::<Members<'_>>(limits.get()).ok())
        .and_then(|mut limits| limits.remove(fsl_foundation::Setting::EvaluationDeadlineMs.name()))
        .and_then(|bound| serde_json::from_str::<String>(bound.get()).ok())
        .and_then(|bound| bound.parse::<u64>().ok());
    Ok(outer.into_iter().chain(synthesis).chain(replay).min())
}

/// Run `work`, cancelling `cancel` with [`CancelCause::Deadline`] once
/// `remaining` elapses; `None` arms no timer. A zero `remaining` has passed
/// before `work` starts (FR-287).
#[cfg(test)]
pub(in crate::command) fn with_deadline<T>(
    cancel: &Cancel,
    remaining: Option<Duration>,
    work: impl FnOnce() -> T,
) -> T {
    match remaining {
        None => work(),
        Some(wait) => with_route_deadline(cancel, wait, |_| work()),
    }
}

/// Provisional finite command deadline until the measured default is published.
/// It uses the existing ten-minute provider default as a finite ceiling.
pub(in crate::command) const DEFAULT_DEADLINE_MS: u64 =
    match fsl_foundation::Setting::EvaluationDeadlineMs.default_bound() {
        Some(milliseconds) => milliseconds,
        None => panic!("the lifecycle deadline has a finite default"),
    };

#[derive(Clone)]
struct TimerWindow {
    clock: MonotonicClock,
    limit: Duration,
    state: Arc<AtomicU8>,
}

#[derive(Default)]
struct TimerMailbox {
    current: Option<TimerWindow>,
    reusable: bool,
    closed: bool,
}

impl TimerMailbox {
    fn is_current(&self, state: &Arc<AtomicU8>) -> bool {
        self.current
            .as_ref()
            .is_some_and(|window| Arc::ptr_eq(&window.state, state))
    }
}

#[derive(Default)]
struct DeadlineTimer {
    mailbox: Mutex<TimerMailbox>,
    changed: Condvar,
}

impl DeadlineTimer {
    fn arm(&self, window: TimerWindow) {
        let mut mailbox = self.mailbox.lock().unwrap();
        debug_assert!(!mailbox.closed);
        debug_assert!(mailbox.current.is_none());
        mailbox.current = Some(window);
        self.changed.notify_one();
    }

    fn shorten(&self, state: &Arc<AtomicU8>, limit: Duration) {
        let mut mailbox = self.mailbox.lock().unwrap();
        if let Some(window) = &mut mailbox.current {
            if Arc::ptr_eq(&window.state, state) {
                window.limit = limit;
                self.changed.notify_one();
            }
        }
    }

    fn make_reusable(&self) {
        self.mailbox.lock().unwrap().reusable = true;
    }

    fn finish(&self, state: &Arc<AtomicU8>) {
        let mut mailbox = self.mailbox.lock().unwrap();
        if mailbox.current.is_some() && !mailbox.is_current(state) {
            return;
        }
        mailbox.current = None;
        mailbox.closed |= !mailbox.reusable;
        self.changed.notify_one();
    }

    fn shutdown(&self) {
        let mut mailbox = self.mailbox.lock().unwrap();
        mailbox.closed = true;
        self.changed.notify_one();
    }
}

fn run_timer(timer: &DeadlineTimer, cancel: &Cancel) {
    loop {
        let window = {
            let mailbox = timer.mailbox.lock().unwrap();
            let mailbox = timer
                .changed
                .wait_while(mailbox, |mailbox| !mailbox.closed && mailbox.current.is_none())
                .unwrap();
            if mailbox.closed {
                break;
            }
            mailbox.current.as_ref().unwrap().clone()
        };

        // Sampling the test clock or expiring the cancellation handle may
        // call out. Neither operation owns the mailbox lock.
        let wait = window.limit.saturating_sub(window.clock.elapsed());
        if wait.is_zero() {
            expire(&window.state, cancel);
            let mut mailbox = timer.mailbox.lock().unwrap();
            if mailbox.is_current(&window.state) {
                mailbox.current = None;
            }
            continue;
        }

        // An overwrite, a shortening, or shutdown may have arrived while
        // the clock was sampled. Only sleep if this snapshot is still current.
        let mailbox = timer.mailbox.lock().unwrap();
        if !mailbox.closed
            && mailbox.is_current(&window.state)
            && mailbox.current.as_ref().unwrap().limit == window.limit
        {
            drop(timer.changed.wait_timeout(mailbox, wait).unwrap());
        }
    }
}

const ACTIVE: u8 = 0;
const EXPIRED: u8 = 1;
const FINISHED: u8 = 2;

#[cfg(test)]
thread_local! {
    static FAKE_ELAPSED: Cell<Option<Duration>> = const { Cell::new(None) };
    static FAKE_NOW: std::cell::RefCell<Option<FakeNow>> = const { std::cell::RefCell::new(None) };
}

/// A synchronous boundary at which the frontend samples the operation clock.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
#[cfg_attr(not(feature = "test-support"), allow(unreachable_pub))]
pub enum DeadlineCheckpoint {
    /// The start of a new operation window.
    Intake,
    /// An ordinary timer or intake sample.
    Elapsed,
    /// A stopped required call about to admit its dependent inputs and items.
    RunRequiredCallAdmission,
    /// A completed, rendered run result awaiting publication.
    RunPublication,
    /// An output file's temporary bytes are still being staged or synced.
    FileStaging,
    /// An analyze/prove item about to publish its terminal record.
    AnalyzeItem(usize),
    /// A replay byte provision about to be read, in request order.
    ReplayInput(usize),
    /// A monitor record at its atomic session commit.
    MonitorRecord(usize),
    /// A protocol record at its atomic prefix commit.
    ProtocolRecord(usize),
    /// The terminal protocol assessment about to be published.
    ProtocolSettlement,
}

#[cfg(any(test, feature = "test-support"))]
type FakeNow = Arc<dyn Fn(DeadlineCheckpoint) -> Duration + Send + Sync>;

#[derive(Clone)]
struct MonotonicClock {
    started: Instant,
    #[cfg(test)]
    fake_elapsed: Option<Duration>,
    #[cfg(any(test, feature = "test-support"))]
    fake_now: Option<(FakeNow, Duration)>,
}

impl MonotonicClock {
    fn start() -> Self {
        Self {
            started: Instant::now(),
            #[cfg(test)]
            fake_elapsed: FAKE_ELAPSED.get(),
            #[cfg(test)]
            fake_now: FAKE_NOW.with(|slot| {
                slot.borrow()
                    .as_ref()
                    .map(|now| (now.clone(), now(DeadlineCheckpoint::Intake)))
            }),
            #[cfg(all(not(test), feature = "test-support"))]
            fake_now: None,
        }
    }

    #[cfg(feature = "test-support")]
    fn with_fake_now(now: FakeNow) -> Self {
        let started = now(DeadlineCheckpoint::Intake);
        Self {
            started: Instant::now(),
            #[cfg(test)]
            fake_elapsed: None,
            fake_now: Some((now, started)),
        }
    }

    fn restart(&self) -> Self {
        Self {
            started: Instant::now(),
            #[cfg(test)]
            fake_elapsed: self.fake_elapsed,
            #[cfg(any(test, feature = "test-support"))]
            fake_now: self
                .fake_now
                .as_ref()
                .map(|(now, _)| (now.clone(), now(DeadlineCheckpoint::Intake))),
        }
    }

    fn elapsed(&self) -> Duration {
        self.elapsed_at(DeadlineCheckpoint::Elapsed)
    }

    fn elapsed_at(&self, _checkpoint: DeadlineCheckpoint) -> Duration {
        #[cfg(any(test, feature = "test-support"))]
        if let Some((now, started)) = &self.fake_now {
            return now(_checkpoint).saturating_sub(*started);
        }
        #[cfg(test)]
        if let Some(elapsed) = self.fake_elapsed {
            return elapsed;
        }
        self.started.elapsed()
    }
}

#[cfg(test)]
pub(in crate::command) fn with_fake_now<T>(now: FakeNow, work: impl FnOnce() -> T) -> T {
    struct Restore(Option<FakeNow>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FAKE_NOW.with(|slot| slot.replace(self.0.take()));
        }
    }
    let _restore = Restore(FAKE_NOW.with(|slot| slot.replace(Some(now))));
    work()
}

#[cfg(test)]
pub(in crate::command) fn with_fake_elapsed<T>(elapsed: Duration, work: impl FnOnce() -> T) -> T {
    struct Restore(Option<Duration>);
    impl Drop for Restore {
        fn drop(&mut self) {
            FAKE_ELAPSED.set(self.0);
        }
    }
    let _restore = Restore(FAKE_ELAPSED.replace(Some(elapsed)));
    work()
}

fn expire(state: &AtomicU8, cancel: &Cancel) {
    let old = state.compare_exchange(ACTIVE, EXPIRED, Ordering::AcqRel, Ordering::Acquire);
    if old.is_ok() || old == Err(EXPIRED) {
        cancel.cancel(CancelCause::Deadline);
    }
}

/// The time allowance of one operation, measured from its intake. Learning
/// a shorter request deadline changes the expiry of the existing timer.
pub(in crate::command) struct RouteDeadline<'a> {
    clock: MonotonicClock,
    limit: Cell<Duration>,
    cancel: &'a Cancel,
    timer: Option<Arc<DeadlineTimer>>,
    state: Arc<AtomicU8>,
    worker: Option<std::thread::JoinHandle<()>>,
}

/// The original clock and cancellation handle across a split command.
#[derive(Clone)]
pub(in crate::command) struct PreparedDeadline {
    cancel: Cancel,
    clock: MonotonicClock,
    limit: Duration,
}

impl PreparedDeadline {
    pub(in crate::command) fn cancel(&self) -> &Cancel {
        &self.cancel
    }

    /// A supervised proof borrows a cancellation handle whose authoritative
    /// deadline is maintained by the worker. Sample FSL checkpoints on the
    /// same intake epoch without starting a second deadline thread.
    pub(in crate::command) fn supervised(cancel: &Cancel, limit: Duration) -> Self {
        Self {
            cancel: cancel.clone(),
            clock: MonotonicClock::start(),
            limit,
        }
    }

    pub(in crate::command) fn run_supervised<T>(
        self,
        work: impl FnOnce(&RouteDeadline<'_>) -> T,
    ) -> T {
        RouteDeadline {
            clock: self.clock,
            limit: Cell::new(self.limit),
            cancel: &self.cancel,
            timer: None,
            state: Arc::new(AtomicU8::new(ACTIVE)),
            worker: None,
        }
        .run(work)
    }

    pub(in crate::command) fn run<T>(self, work: impl FnOnce(&RouteDeadline<'_>) -> T) -> T {
        RouteDeadline::start_at(&self.cancel, self.clock, self.limit).run(work)
    }

    pub(in crate::command) fn isolated(mut self) -> Self {
        let cancel = Cancel::new();
        if let Some(cause) = self.cancel.cause() {
            cancel.cancel(cause);
        }
        self.cancel = cancel;
        self
    }

    pub(in crate::command) fn cause_at(
        &self,
        checkpoint: DeadlineCheckpoint,
    ) -> Option<CancelCause> {
        if self.clock.elapsed_at(checkpoint) >= self.limit {
            self.cancel.cancel(CancelCause::Deadline);
        }
        self.cancel.cause()
    }
}

/// Relay the first observed campaign cause without polling the parent handle.
pub(in crate::command) fn with_parent_cancel<T>(
    parent: &Cancel,
    row: &Cancel,
    work: impl FnOnce() -> T,
) -> T {
    if let Some(cause) = parent.cause() {
        row.cancel(cause);
        return work();
    }
    std::thread::scope(|scope| {
        let (done, pending) = std::sync::mpsc::channel::<()>();
        scope.spawn(move || loop {
            if let Some(cause) = parent.cause() {
                row.cancel(cause);
                break;
            }
            match pending.recv_timeout(Duration::from_millis(1)) {
                Err(RecvTimeoutError::Timeout) => {}
                _ => break,
            }
        });
        let result = work();
        drop(done);
        if let Some(cause) = parent.cause() {
            row.cancel(cause);
        }
        result
    })
}

impl<'a> RouteDeadline<'a> {
    pub(in crate::command) fn prepared(&self) -> PreparedDeadline {
        PreparedDeadline {
            cancel: self.cancel.clone(),
            clock: self.clock.clone(),
            limit: self.limit.get(),
        }
    }

    /// Arm at intake and retain the timer across a split command entry.
    pub(in crate::command) fn start(cancel: &'a Cancel, limit: Duration) -> Self {
        Self::start_at(cancel, MonotonicClock::start(), limit)
    }

    #[cfg(feature = "test-support")]
    pub(in crate::command) fn start_with_fake_now(
        cancel: &'a Cancel,
        limit: Duration,
        now: FakeNow,
    ) -> Self {
        Self::start_at(cancel, MonotonicClock::with_fake_now(now), limit)
    }

    /// Each monitor record or final settlement has its own finite clock epoch.
    pub(in crate::command) fn next_window(&self) -> Self {
        Self::start_at(self.cancel, self.clock.restart(), self.limit.get())
    }

    /// Run one scalar monitor call on the intake worker after intake commits.
    /// The worker waits unarmed while the caller reads the next record.
    #[implements("FR-644-AC-37")]
    pub(in crate::command) fn run_stream_window<T>(
        &self,
        work: impl FnOnce(&RouteDeadline<'_>) -> T,
    ) -> T {
        debug_assert!(self.worker.is_some());
        debug_assert_ne!(self.state.load(Ordering::Acquire), ACTIVE);
        Self::arm(
            self.cancel,
            self.clock.restart(),
            self.limit.get(),
            self.timer.as_ref().unwrap().clone(),
            None,
        )
        .run(work)
    }

    fn start_at(cancel: &'a Cancel, clock: MonotonicClock, limit: Duration) -> Self {
        let timer = Arc::new(DeadlineTimer::default());
        let worker_timer = timer.clone();
        let handle = cancel.clone();
        let worker = std::thread::spawn(move || run_timer(&worker_timer, &handle));
        Self::arm(cancel, clock, limit, timer, Some(worker))
    }

    fn arm(
        cancel: &'a Cancel,
        clock: MonotonicClock,
        limit: Duration,
        timer: Arc<DeadlineTimer>,
        worker: Option<std::thread::JoinHandle<()>>,
    ) -> Self {
        // A delayed expiry races only with the commit of its original window.
        // A new window never makes an older terminal state active again.
        let state = Arc::new(AtomicU8::new(ACTIVE));
        timer.arm(TimerWindow {
            clock: clock.clone(),
            limit,
            state: state.clone(),
        });
        let deadline = Self {
            clock,
            limit: Cell::new(limit),
            cancel,
            timer: Some(timer),
            state,
            worker,
        };
        deadline.poll();
        deadline
    }

    pub(in crate::command) fn cancel(&self) -> &Cancel {
        self.cancel
    }

    /// A separate handle may admit a stopped call's items within the original
    /// intake window, including any shortening already applied to it.
    pub(in crate::command) fn for_required_call_admission<'b>(
        &self,
        cancel: &'b Cancel,
    ) -> RouteDeadline<'b> {
        RouteDeadline::start_at(cancel, self.clock.clone(), self.limit.get())
    }

    /// Execute using the retained timer. If a retained selection is used for
    /// another invocation, the new timer still has the original intake epoch.
    pub(in crate::command) fn run<T>(&self, work: impl FnOnce(&RouteDeadline<'_>) -> T) -> T {
        if self.state.load(Ordering::Acquire) == FINISHED {
            let deadline = Self::start_at(self.cancel, self.clock.clone(), self.limit.get());
            let value = work(&deadline);
            deadline.finish();
            return value;
        }
        self.poll();
        let value = work(self);
        self.finish();
        value
    }
    /// A request can only shorten its inherited deadline. A deadline already
    /// reached at this boundary is observed synchronously.
    pub(in crate::command) fn shorten(&self, milliseconds: Option<u64>) {
        if let Some(milliseconds) = milliseconds {
            let earlier = self.limit.get().min(Duration::from_millis(milliseconds));
            if earlier < self.limit.get() {
                self.limit.set(earlier);
                if let Some(timer) = &self.timer {
                    timer.shorten(&self.state, earlier);
                }
            }
        }
        self.poll();
    }

    pub(in crate::command) fn poll(&self) {
        self.poll_at(DeadlineCheckpoint::Elapsed);
    }

    pub(in crate::command) fn poll_at(&self, checkpoint: DeadlineCheckpoint) {
        let state = self.state.load(Ordering::Acquire);
        if state == EXPIRED
            || (state == ACTIVE && self.clock.elapsed_at(checkpoint) >= self.limit.get())
        {
            expire(&self.state, self.cancel);
        }
    }

    /// Resolve the final decision synchronously, including when the timer
    /// worker has not been scheduled. A committed operation cannot expire
    /// later while its already-decided result is being returned.
    pub(in crate::command) fn commit_at(
        &self,
        checkpoint: DeadlineCheckpoint,
    ) -> Option<CancelCause> {
        self.poll_at(checkpoint);
        self.finish_after_poll();
        self.cancel.cause()
    }

    /// Sample the shared operation deadline without closing its window. Only
    /// an expired frontend deadline overrides the current item's decision;
    /// the original Cancel-only semantics for later caller signals remain.
    pub(in crate::command) fn item_checkpoint(
        &self,
        index: fsl_foundation::RequestIndex,
    ) -> Option<CancelCause> {
        self.poll_at(DeadlineCheckpoint::AnalyzeItem(index.get()));
        if self.state.load(Ordering::Acquire) == EXPIRED {
            self.cancel.cause()
        } else {
            None
        }
    }

    pub(in crate::command) fn remaining(&self) -> Duration {
        self.limit.get().saturating_sub(self.clock.elapsed())
    }

    pub(in crate::command) fn started(&self) -> Instant {
        self.clock.started
    }

    pub(in crate::command) fn milliseconds(&self) -> u64 {
        u64::try_from(self.limit.get().as_millis()).unwrap_or(u64::MAX)
    }

    /// Close a streaming monitor's open window before reading records.
    /// Subsequent records use the same configured duration, each measured
    /// from the arrival of the record rather than the opening of the stream.
    pub(in crate::command) fn finish_window(&self) {
        self.commit_at(DeadlineCheckpoint::Elapsed);
    }

    /// Finish scalar monitor intake but keep its worker for subsequent calls.
    pub(in crate::command) fn finish_window_for_stream(&self) {
        self.timer.as_ref().unwrap().make_reusable();
        self.finish_window();
    }

    fn finish(&self) {
        self.commit_at(DeadlineCheckpoint::Elapsed);
    }

    fn finish_after_poll(&self) {
        let previous = self
            .state
            .compare_exchange(ACTIVE, FINISHED, Ordering::AcqRel, Ordering::Acquire);
        if previous == Err(EXPIRED) {
            self.cancel.cancel(CancelCause::Deadline);
        }
        if previous != Err(FINISHED) {
            if let Some(timer) = &self.timer {
                timer.finish(&self.state);
            }
        }
    }
}

impl Drop for RouteDeadline<'_> {
    fn drop(&mut self) {
        self.finish();
        if let Some(worker) = self.worker.take() {
            self.timer.as_ref().unwrap().shutdown();
            let _ = worker.join();
        }
    }
}

/// Arm the command's sole timer before intake. The clock measures the same
/// start throughout decoding, including the time spent before a request can
/// supply a shorter deadline.
#[implements("FR-620-AC-6")]
pub(in crate::command) fn with_route_deadline<T>(
    cancel: &Cancel,
    limit: Duration,
    work: impl FnOnce(&RouteDeadline<'_>) -> T,
) -> T {
    RouteDeadline::start(cancel, limit).run(work)
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;
    use syn::visit::{self, Visit};

    use super::with_deadline;

    #[test]
    #[trace("FR-620-AC-6")]
    fn only_a_reached_deadline_cancels_the_handle() {
        for unreached in [None, Some(Duration::from_secs(3600))] {
            let cancel = Cancel::new();
            assert_eq!(with_deadline(&cancel, unreached, || cancel.cause()), None);
            assert_eq!(cancel.cause(), None);
        }
        let cancel = Cancel::new();
        assert_eq!(
            with_deadline(&cancel, Some(Duration::ZERO), || cancel.cause()),
            Some(CancelCause::Deadline)
        );
        let cancel = Cancel::new();
        let seen = with_deadline(&cancel, Some(Duration::from_millis(1)), || {
            let give_up = Instant::now() + Duration::from_secs(30);
            while cancel.cause().is_none() && Instant::now() < give_up {
                std::thread::yield_now();
            }
            cancel.cause()
        });
        assert_eq!(seen, Some(CancelCause::Deadline));
    }

    #[test]
    #[trace("FR-620-AC-6")]
    fn shortening_measures_from_the_intake_even_when_discovered_late() {
        let cancel = Cancel::new();
        // Model an intake that already consumed five seconds of its allowance.
        let deadline = super::RouteDeadline {
            clock: super::MonotonicClock {
                started: Instant::now(),
                fake_elapsed: Some(Duration::from_secs(5)),
                fake_now: None,
            },
            limit: std::cell::Cell::new(Duration::from_secs(10)),
            cancel: &cancel,
            timer: None,
            state: std::sync::Arc::new(std::sync::atomic::AtomicU8::new(super::ACTIVE)),
            worker: None,
        };
        deadline.shorten(Some(20_000));
        assert_eq!(deadline.limit.get(), Duration::from_secs(10));
        assert_eq!(cancel.cause(), None);
        deadline.shorten(Some(1_000));
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    }

    #[test]
    #[trace("FR-644-AC-37")]
    fn monitor_stream_windows_rearm_after_idle_and_commit() {
        use std::sync::atomic::{AtomicU64, Ordering};
        use std::sync::Arc;

        let clock = Arc::new(AtomicU64::new(0));
        let clock_read = Arc::clone(&clock);
        super::with_fake_now(
            Arc::new(move |_| Duration::from_millis(clock_read.load(Ordering::Acquire))),
            || {
                let cancel = Cancel::new();
                let root = super::RouteDeadline::start(&cancel, Duration::from_millis(100));
                root.finish_window_for_stream();
                clock.store(1_000, Ordering::Release);
                root.run_stream_window(|window| {
                    assert_eq!(window.remaining(), Duration::from_millis(100));
                    clock.store(1_099, Ordering::Release);
                    assert_eq!(
                        window.commit_at(super::DeadlineCheckpoint::MonitorRecord(0)),
                        None
                    );
                    clock.store(1_200, Ordering::Release);
                    window.poll();
                    assert_eq!(cancel.cause(), None);
                });
                root.run_stream_window(|window| {
                    assert_eq!(window.remaining(), Duration::from_millis(100));
                    clock.store(1_300, Ordering::Release);
                    let give_up = Instant::now() + Duration::from_secs(30);
                    while cancel.cause().is_none() && Instant::now() < give_up {
                        std::thread::yield_now();
                    }
                    assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
                });
            },
        );
    }

    #[test]
    #[trace("FR-644-AC-37")]
    fn monitor_stream_windows_do_not_queue_behind_a_delayed_timer() {
        use std::sync::atomic::{AtomicU8, Ordering};
        use std::sync::Arc;

        let cancel = Cancel::new();
        let timer = super::DeadlineTimer::default();
        timer.make_reusable();
        let window = |state| super::TimerWindow {
            clock: super::MonotonicClock::start(),
            limit: Duration::from_secs(3_600),
            state,
        };
        let first = Arc::new(AtomicU8::new(super::ACTIVE));
        timer.arm(window(Arc::clone(&first)));
        // Keep the copy a delayed timer could be sampling while the stream
        // commits many records. Their mailbox entries are released at commit.
        let delayed = timer.mailbox.lock().unwrap().current.clone().unwrap();
        first.store(super::FINISHED, Ordering::Release);
        timer.finish(&first);
        for _ in 0..128 {
            let state = Arc::new(AtomicU8::new(super::ACTIVE));
            timer.arm(window(Arc::clone(&state)));
            state.store(super::FINISHED, Ordering::Release);
            timer.finish(&state);
            assert_eq!(Arc::strong_count(&state), 1);
        }
        let next = Arc::new(AtomicU8::new(super::ACTIVE));
        timer.arm(window(Arc::clone(&next)));
        super::expire(&delayed.state, &cancel);
        timer.finish(&delayed.state);
        assert_eq!(cancel.cause(), None);
        assert_eq!(next.load(Ordering::Acquire), super::ACTIVE);
        assert!(timer.mailbox.lock().unwrap().is_current(&next));
    }

    struct NoNegotiation;

    impl fsl_analyze::analyze::document::Negotiate for NoNegotiation {
        fn negotiate(
            &mut self,
            _: &fsl_analyze::analyze::ClaimItem,
            _: &fsl_route::CandidateOutcome,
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
            panic!("a stopped route must not reach negotiation")
        }
    }

    #[test]
    #[trace("FR-287-AC-15", "FR-255-AC-81")]
    fn a_prepared_package_run_keeps_the_original_deadline_and_cancel() {
        use crate::command::{self, CompileRequest, PreparedRun, RunRequest};
        use std::sync::{atomic::{AtomicU64, Ordering}, Arc};

        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function seven using v(): Integer pure { 7 }\n"
        ).unwrap();
        let compile = directory.path().join("compile.json");
        std::fs::write(&compile, serde_json::json!({"format":"native-compile/1","request":{
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "output":{"package":"package.json"}
        }}).to_string()).unwrap();
        command::compile(&CompileRequest::new(&compile)).unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "package":{"file":"package.json"},
            "call":{"function":"seven","arguments":[]},"deadline_ms":100
        }}).to_string()).unwrap();

        for expected in [None, Some(CancelCause::Requested), Some(CancelCause::Deadline)] {
            let cancel = Cancel::new();
            let clock = Arc::new(AtomicU64::new(700));
            let initial_clock = Arc::clone(&clock);
            let prepared = super::with_fake_now(
                Arc::new(move |_| Duration::from_millis(initial_clock.load(Ordering::Relaxed))),
                || command::prepare_run(&RunRequest {
                    cancel: Some(&cancel),
                    ..RunRequest::new(&path, &mut NoNegotiation)
                }),
            ).expect("the package and call were prepared with time left");
            let PreparedRun::Package(prepared) = prepared else { panic!("a prepared package") };
            assert_eq!(cancel.cause(), None);
            match expected {
                Some(CancelCause::Requested) => cancel.cancel(CancelCause::Requested),
                Some(CancelCause::Deadline) => clock.store(800, Ordering::Relaxed),
                None => clock.store(799, Ordering::Relaxed),
            }
            let result = command::execute_package_run(*prepared);
            assert_eq!(cancel.cause(), expected);
            match expected {
                None => assert_eq!(result.unwrap().value.as_value()["outcome"]["value"]["value"], "7"),
                Some(cause) => {
                    let error = result.expect_err("a stopped operation publishes no value");
                    assert_eq!(error.category().exit_code(), 22);
                    let outcome = crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
                    assert_eq!(outcome["diagnostics"][0]["cause"], match cause {
                        CancelCause::Requested => "requested",
                        CancelCause::Deadline => "deadline",
                    }, "{outcome}");
                    assert!(outcome["result"].is_null(), "{outcome}");
                }
            }
        }
    }

    fn assert_intake_stop(error: Box<crate::command::RunError>, path: &Path, operation: &str) {
        let value = error.value().unwrap();
        assert_eq!(error.category().exit_code(), 22, "{value}");
        assert_eq!(value["code"], "cancelled", "{value}");
        assert_eq!(value["cause"], "deadline", "{value}");
        let outcome =
            crate::outcome_format::outcome_document_value(&error.outcome_document()).unwrap();
        assert_eq!(outcome["operation"], operation, "{outcome}");
        assert_eq!(outcome["category"], "incomplete", "{outcome}");
        assert!(outcome["last_stage"].is_null(), "{outcome}");
        assert_eq!(outcome["diagnostics"][0]["cause"], "deadline", "{outcome}");
        assert_eq!(
            outcome["diagnostics"][0]["locus"],
            serde_json::json!({
                "kind":"input", "operand":path.to_string_lossy(),
                "member":null, "pointer":null
            }),
            "{outcome}"
        );
        assert!(outcome["result"].is_null(), "{outcome}");
        assert_eq!(outcome["items"], serde_json::json!([]), "{outcome}");
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_native_call_plan_and_export_at_intake() {
        use crate::command::{self, RunRequest};
        let directory = tempfile::tempdir().unwrap();
        for (member, operation) in [
            (
                serde_json::json!({"call":{"function":"add","arguments":[]}}),
                "execute",
            ),
            (
                serde_json::json!({"verification_plan":{"plan":"P","emit":true}}),
                "execute",
            ),
            (
                serde_json::json!({"export":{"profile":"filament.output.tla2/v1","obligations":["Bounded"],"output":{"file":"stopped.tla"}}}),
                "export",
            ),
        ] {
            let mut request = serde_json::json!({"format":"native-run/1","request":{
                "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
                "deadline_ms":1
            }});
            request["request"]
                .as_object_mut()
                .unwrap()
                .extend(member.as_object().unwrap().clone());
            let path = directory.path().join("request.json");
            std::fs::write(&path, serde_json::to_vec(&request).unwrap()).unwrap();
            let error = super::with_fake_elapsed(Duration::from_millis(2), || {
                command::run(&mut RunRequest::new(&path, &mut NoNegotiation))
            })
            .expect_err("the authored deadline is measured from intake");
            assert_intake_stop(error, &path, operation);
            assert!(!directory.path().join("stopped.tla").exists());
        }
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn a_rendered_native_call_must_commit_before_its_deadline() {
        use crate::command::{self, RunRequest};
        use std::sync::{
            atomic::{AtomicBool, AtomicU64, Ordering},
            Arc,
        };
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
        )
        .unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[
                {"parameter":"a","value":{"type":"integer","value":"1"}},
                {"parameter":"b","value":{"type":"integer","value":"2"}}]},
            "deadline_ms":100
        }}).to_string()).unwrap();
        for stop_at_publication in [false, true] {
            let cancel = Cancel::new();
            let reached = Arc::new(AtomicBool::new(false));
            let time = Arc::new(AtomicU64::new(0));
            let now = time.clone();
            let observed = reached.clone();
            let result = super::with_fake_now(
                Arc::new(move |checkpoint| {
                    if checkpoint == super::DeadlineCheckpoint::RunPublication {
                        observed.store(true, Ordering::Relaxed);
                        if stop_at_publication {
                            now.store(100, Ordering::Relaxed);
                        }
                    }
                    Duration::from_millis(now.load(Ordering::Relaxed))
                }),
                || {
                    command::run(&mut RunRequest {
                        cancel: Some(&cancel),
                        ..RunRequest::new(&path, &mut NoNegotiation)
                    })
                },
            );
            assert!(
                reached.load(Ordering::Relaxed),
                "a real call reached its result publication"
            );
            if stop_at_publication {
                let error = result.expect_err("expiry at publication cannot return a value");
                assert_eq!(error.category().exit_code(), 22);
                assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
                let document =
                    crate::outcome_format::outcome_document_value(&error.outcome_document())
                        .unwrap();
                assert_eq!(
                    document["diagnostics"][0]["cause"], "deadline",
                    "{document}"
                );
                assert!(document["result"].is_null(), "{document}");
            } else {
                let result = result.expect("publication happened in its finite window");
                assert_eq!(cancel.cause(), None);
                time.store(100, Ordering::Relaxed);
                cancel.cancel(CancelCause::Requested);
                assert_eq!(result.exit_code, 0);
                assert_eq!(result.value.as_value()["outcome"]["kind"], "completed");
                assert_eq!(result.value.as_value()["outcome"]["value"]["value"], "3");
            }
        }
    }

    #[test]
    #[trace("FR-276-AC-4", "FR-276-AC-7", "FR-620-AC-6")]
    fn analyze_and_prove_sample_each_terminal_item_and_preserve_the_settled_prefix() {
        use crate::command::{self, CommandLimits, RunLimits};
        use filament_checked::model::capability::Capability;
        use fsl_analyze::analyze::{BackendTool, Engine};
        use fsl_analyze::provider::{
            ExternalProvider, ProviderAnswer, ProviderOptions, ProviderRequest, ProviderVerdict,
        };
        use fsl_foundation::budget::{OutputAdmission, OutputAdmissionFailure};
        use fsl_route::{
            BackendDescriptor, Candidate, CandidateOutcome, Mode, ProviderOrigin, ProviderParty,
        };
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };

        #[derive(Debug)]
        struct Answers;
        impl ExternalProvider for Answers {
            fn settle(
                &self,
                request: &ProviderRequest<'_>,
                _: &Cancel,
                _: &mut OutputAdmission,
            ) -> Result<Vec<ProviderAnswer>, OutputAdmissionFailure> {
                Ok(request
                    .items()
                    .iter()
                    .map(|item| {
                        ProviderAnswer::new(item.index(), item.kind(), ProviderVerdict::Proved)
                            .unwrap()
                    })
                    .collect())
            }
        }
        struct Select;
        impl fsl_analyze::analyze::document::Negotiate for Select {
            fn negotiate(
                &mut self,
                _: &fsl_analyze::analyze::ClaimItem,
                candidates: &CandidateOutcome,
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
                let CandidateOutcome::Candidates(set) = candidates else {
                    panic!("the supplied backend is registered")
                };
                let [candidate] = set.candidates() else {
                    panic!("the selected backend admits the value-validity item")
                };
                Ok((
                    fsl_route::routing::RouteDisposition::Supported(candidate.clone()),
                    None,
                ))
            }
        }
        let provider = || {
            Engine::external(
                BackendDescriptor::new(
                    Candidate::new(fsl_foundation::BackendId::new("deadline-test")),
                    ProviderOrigin::Process,
                    ProviderParty::ThirdParty,
                    [
                        (Capability::ValueValidity, Mode::Bounded),
                        (Capability::ValueValidity, Mode::Unbounded),
                    ],
                    Some(std::collections::BTreeSet::from([
                        fsl_foundation::bound::DomainKind::Integer,
                    ])),
                    None,
                )
                .unwrap(),
                BackendTool::new("deadline-test", "1").unwrap(),
                Box::new(Answers),
            )
            .unwrap()
        };
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(
            directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function First using v(n: Integer): Boolean pure { n = n }\n\
             function Second using v(n: Integer): Boolean pure { n = n }\n\
             function Third using v(n: Integer): Boolean pure { n = n }\n",
        )
        .unwrap();
        let path = directory.path().join("analyze.json");
        for prove in [false, true] {
            std::fs::write(&path, serde_json::json!({"format": if prove { "native-prove/1" } else { "native-analyze/1" }, "request": {
                "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
                "items":[{"claim":"First","kind":"value-validity","backend":"deadline-test"}, {"claim":"Second","kind":"value-validity","backend":"deadline-test"}, {"claim":"Third","kind":"value-validity","backend":"deadline-test"}],
                "deadline_ms":100
            }}).to_string()).unwrap();
            let run = |expire: bool| {
                let reached = Arc::new(AtomicBool::new(false));
                let observed = reached.clone();
                let cancel = Cancel::new();
                let (items, exit) = super::with_fake_now(
                    Arc::new(move |checkpoint| {
                        if checkpoint == super::DeadlineCheckpoint::AnalyzeItem(1) {
                            observed.store(true, Ordering::Relaxed);
                        }
                        Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                            100
                        } else {
                            0
                        })
                    }),
                    || {
                        if prove {
                            let (mut result, _) = super::super::run_prove(
                                &path,
                                RunLimits::default(),
                                &CommandLimits::prove(),
                                &mut Select,
                                vec![provider()],
                                &ProviderOptions::default(),
                                &cancel,
                                None,
                                None,
                            )
                            .unwrap();
                            (result.take_items(), result.exit_code)
                        } else {
                            let result = command::analyze_with_providers(
                                &path,
                                &mut Select,
                                vec![provider()],
                                &ProviderOptions::default(),
                                &cancel,
                            )
                            .unwrap();
                            (
                                result.value.as_value()["items"].as_array().unwrap().clone(),
                                result.exit_code,
                            )
                        }
                    },
                );
                assert!(
                    reached.load(Ordering::Relaxed),
                    "the second item completed engine work"
                );
                assert_eq!(cancel.cause(), expire.then_some(CancelCause::Deadline));
                (items, exit)
            };
            let (control, exit) = run(false);
            assert_eq!(exit, 0, "{control:?}");
            assert_eq!(control.len(), 3);
            let (stopped, exit) = run(true);
            assert_eq!(exit, 22, "{stopped:?}");
            assert_eq!(stopped.len(), 3);
            assert_eq!(control[0], stopped[0]);
            for (index, item) in stopped.iter().enumerate().skip(1) {
                assert_eq!(item["request_index"], index);
                assert_eq!(item["category"], "incomplete", "{item}");
                assert_eq!(item["record"]["result"], "incomplete", "{item}");
                assert_eq!(
                    item["record"]["cause"],
                    serde_json::json!({"kind":"cancelled","source":"deadline"}),
                    "{item}"
                );
            }
        }
    }

    #[test]
    #[trace("FR-287-AC-15", "FR-276-AC-7")]
    fn fake_clock_preflight_inherits_configured_default_and_original_intake() {
        use crate::command::{self, CommandLimits, RequestOverrides, RunRequest};
        use fsl_foundation::Setting;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[]}
        }}).to_string()).unwrap();
        let configured = super::DEFAULT_DEADLINE_MS + 100;
        let mut caller = CommandLimits::analyze();
        caller
            .set(Setting::EvaluationDeadlineMs, configured)
            .unwrap();
        assert_eq!(caller.deadline_ms(), configured);
        let limits =
            std::collections::BTreeMap::from([(Setting::EvaluationDeadlineMs, configured)]);
        let overrides = RequestOverrides {
            limits: Some(&limits),
            ..RequestOverrides::default()
        };
        let cancel = Cancel::new();
        let mut negotiator = NoNegotiation;
        let mut run = RunRequest::new(&path, &mut negotiator);
        run.overrides = overrides;
        let selection = super::with_fake_elapsed(
            Duration::from_millis(super::DEFAULT_DEADLINE_MS + 1),
            || {
                command::preflight_execution_with_overrides(
                    filament_eval::ExecutionBackendChoice::Jit,
                    &path,
                    run.limits,
                    &overrides,
                    &cancel,
                )
            },
        )
        .expect("the configured finite default remains in force");
        assert_eq!(cancel.cause(), None);
        run.execution = Some(selection.execution());
        run.cancel = Some(&cancel);
        run.limits.deadline_ms = Some(1);
        let error = command::run(&mut run).unwrap_err();
        assert_intake_stop(error, &path, "execute");
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-296-AC-9")]
    fn an_authored_deadline_stops_both_engines_before_provider_startup() {
        use crate::command::{self, RunLimits};
        use filament_eval::ExecutionBackendChoice;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(&path, serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"missing.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[]}, "deadline_ms":1
        }}).to_string()).unwrap();
        for backend in [
            ExecutionBackendChoice::Interpreter,
            ExecutionBackendChoice::Jit,
        ] {
            let cancel = Cancel::new();
            let result = super::with_fake_elapsed(Duration::from_millis(2), || {
                command::preflight_execution(backend, &path, RunLimits::default(), &cancel)
            });
            let error = result
                .err()
                .expect("preflight consumed the authored deadline");
            assert_intake_stop(error, &path, "execute");
            assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
        }
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-665-AC-1", "FR-810-AC-2")]
    fn a_compile_deadline_at_joint_publication_leaves_neither_output() {
        use crate::command::{self, CompileRequest};
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };

        let directory = tempfile::tempdir().unwrap();
        let source = directory.path().join("unit.native");
        std::fs::write(
            &source,
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
        )
        .unwrap();
        let request_path = directory.path().join("compile.json");
        let package = directory.path().join("package.json");
        let handoff = directory.path().join("handoff");
        let mut request = serde_json::json!({"format":"native-compile/1", "request":{
            "models":[],
            "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "handoff":{"directory":"handoff","package_name":"test:unit","native_join":{"storage":1_u64 << 24}},
            "output":{"package":"package.json"}
        }});
        std::fs::write(&request_path, request.to_string()).unwrap();
        command::compile(&CompileRequest::new(&request_path)).unwrap();
        assert!(package.is_file() && handoff.is_dir());
        std::fs::remove_file(&package).unwrap();
        std::fs::remove_dir_all(&handoff).unwrap();

        request["request"]["deadline_ms"] = serde_json::json!(100);
        std::fs::write(&request_path, request.to_string()).unwrap();
        let expires = Arc::new(AtomicBool::new(false));
        let at_publication = expires.clone();
        let parent = directory.path().to_owned();
        let cancel = Cancel::new();
        let result = super::with_fake_now(
            Arc::new(move |_| {
                let mut staged_tree = false;
                let mut staged_package = false;
                for entry in std::fs::read_dir(&parent).unwrap().flatten() {
                    let name = entry.file_name();
                    let name = name.to_string_lossy();
                    staged_tree |= name.starts_with(".handoff-writing-");
                    staged_package |= name.starts_with(".tmp");
                }
                if staged_tree && staged_package {
                    at_publication.store(true, Ordering::Relaxed);
                }
                Duration::from_millis(if at_publication.load(Ordering::Relaxed) {
                    100
                } else {
                    0
                })
            }),
            || command::compile_with_cancel(&CompileRequest::new(&request_path), &cancel),
        );
        let error = result
            .err()
            .expect("the deadline expires with both outputs staged");
        assert!(
            expires.load(Ordering::Relaxed),
            "both outputs reached staging"
        );
        assert_eq!(cancel.cause(), Some(CancelCause::Deadline));
        assert_eq!(error.category().exit_code(), 22, "{error:?}");
        assert!(!package.exists() && !handoff.exists());
        assert_eq!(std::fs::read_dir(directory.path()).unwrap().count(), 2);
    }

    #[test]
    #[trace("FR-620-AC-6")]
    fn trusted_local_opt_out_applies_only_to_local_source_evaluation() {
        use crate::command::{self, RunRequest};
        use fsl_analyze::analyze::DeadlineSupply;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("run.json");
        std::fs::write(
            directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             function add using v(a: Integer, b: Integer): Integer pure { a + b }\n",
        )
        .unwrap();
        let mut request = serde_json::json!({"format":"native-run/1","request":{
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "call":{"function":"add","arguments":[
                {"parameter":"a","value":{"type":"integer","value":"1"}},
                {"parameter":"b","value":{"type":"integer","value":"2"}}]}
        }});
        std::fs::write(&path, request.to_string()).unwrap();
        let control = command::run_trusted_local(
            &mut RunRequest::new(&path, &mut NoNegotiation),
            DeadlineSupply::Unbounded,
        )
        .unwrap();
        assert_eq!(control.exit_code, 0);
        request["request"]["deadline_ms"] = serde_json::json!(0);
        std::fs::write(&path, request.to_string()).unwrap();
        let error = command::run_trusted_local(
            &mut RunRequest::new(&path, &mut NoNegotiation),
            DeadlineSupply::Unbounded,
        )
        .unwrap_err();
        assert_intake_stop(error, &path, "execute");
        for external in [
            serde_json::json!({"format":"native-run/1","request":{"models":[],"package":{"directory":"missing"},"call":{"function":"add","arguments":[]}}}).to_string(),
            command::request_example("native-replay/1", None).unwrap(),
        ] {
            std::fs::write(&path, external).unwrap();
            let error = command::run_trusted_local(
                &mut RunRequest::new(&path, &mut NoNegotiation),
                DeadlineSupply::Unbounded,
            )
            .unwrap_err();
            assert_eq!(error.category().exit_code(), 20, "{error:?}");
            let value = error.value().unwrap();
            assert!(value.to_string().contains("deadline_ms"), "{value}");
        }
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_analyze_prove_replay_and_monitor_before_admission() {
        use crate::command::{
            self, CommandLimits, MonitorPreparationLimits, MonitorProviders, RunLimits,
        };
        use fsl_foundation::Setting;
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("unread.json");
        let expire = |mut caller: CommandLimits| {
            caller.set(Setting::EvaluationDeadlineMs, 1).unwrap();
            caller
        };
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::analyze_with_limits(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::analyze()),
                &mut NoNegotiation,
                &cancel,
            )
        })
        .expect_err("analyze must stop before file intake");
        assert_intake_stop(error, &path, "analyze");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::prove_with_limits(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::prove()),
                &mut NoNegotiation,
                &cancel,
            )
        })
        .expect_err("prove must stop before file intake");
        assert_intake_stop(error, &path, "prove");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::replay_with_limits_and_cancel(
                &path,
                RunLimits::default(),
                &expire(CommandLimits::replay()),
                &cancel,
            )
        })
        .expect_err("replay must stop before file intake");
        assert_intake_stop(error, &path, "replay");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::monitor(
                &path,
                std::iter::empty(),
                &mut |_| panic!("an expired open must not publish an event"),
                MonitorProviders {
                    negotiate: &mut NoNegotiation,
                    providers: Vec::new(),
                    options: &fsl_analyze::provider::ProviderOptions::default(),
                },
                RunLimits::default(),
                &expire(CommandLimits::monitor(MonitorPreparationLimits {
                    work: 1,
                    storage: 1,
                })),
                &cancel,
            )
        })
        .expect_err("monitor must stop before opening a session");
        assert_intake_stop(error, &path, "monitor");
    }

    #[test]
    #[trace("FR-276-AC-7", "FR-620-AC-6")]
    fn fake_clock_stops_compile_and_check_before_admission() {
        use crate::command::{self, CheckInputs, CompileRequest, RunLimits};
        let directory = tempfile::tempdir().unwrap();
        let path = directory.path().join("unread.json");
        let cancel = Cancel::new();
        let error = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::compile_with_cancel(
                &CompileRequest {
                    limits: Some(RunLimits {
                        deadline_ms: Some(1),
                        ..RunLimits::default()
                    }),
                    ..CompileRequest::new(&path)
                },
                &cancel,
            )
        })
        .err()
        .expect("compile must stop before file intake");
        assert_intake_stop(error, &path, "package");
        let cancel = Cancel::new();
        let outcome = super::with_fake_elapsed(Duration::from_millis(2), || {
            command::check_outcome_with_source(
                &path,
                &CheckInputs {
                    deadline_ms: 1,
                    ..CheckInputs::default()
                },
                None,
                &std::collections::BTreeMap::new(),
                &cancel,
            )
        });
        let document = outcome.document();
        assert_eq!(document.category().exit_code(), 22);
        assert_eq!(document.diagnostics()[0].code(), "cancelled");
        assert_eq!(document.diagnostics()[0].cause(), Some("deadline"));
        assert_eq!(
            document.diagnostics()[0].locus(),
            Some(&fsl_replay::OutcomeLocus::Input {
                operand: path.to_string_lossy().into_owned(),
                member: None,
                pointer: None,
            })
        );
        let outcome = crate::outcome_format::outcome_document_value(document).unwrap();
        assert_eq!(outcome["operation"], "check");
        assert!(outcome["result"].is_null(), "{outcome}");
        assert_eq!(outcome["items"], serde_json::json!([]), "{outcome}");
    }

    #[test]
    #[trace("FR-644-AC-37", "FR-853-AC-1")]
    fn fake_clock_stops_the_next_monitor_record_and_retains_the_prefix() {
        use crate::command::{self, RunRequest};
        use std::sync::{
            atomic::{AtomicBool, Ordering},
            Arc,
        };
        let directory = tempfile::tempdir().unwrap();
        std::fs::write(directory.path().join("unit.native"),
            "language \"ix:native\" edition \"1-draft\";\n\
             profile v = \"filament.value.complete/v1\";\n\
             profile i = \"filament.temporal.infinite-trace/v1\";\n\
             record Reading { level: Int[0, 9]; }\n\
             temporal Reaches using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 2) }\n\
             temporal SeenZero using i over (r: Reading) clock \"steps\" on origin { eventually holds(r.level = 0) }\n"
        ).unwrap();
        let records = [0, 2].map(|level| serde_json::json!({"observation":{"sample":{"level":{"integer":level.to_string()}}}}).to_string()).join("\n");
        std::fs::write(directory.path().join("records.jsonl"), records).unwrap();
        let path = directory.path().join("monitor.json");
        std::fs::write(&path, serde_json::json!({"format":"native-monitor/1","request": {
            "models":[], "program":{"source":{"file":"unit.native","authority":"test","identity":"test:unit","document":"Unit","formal_revision":1}},
            "clauses":[{"name":"Reaches"},{"name":"SeenZero"}], "trace":{"kind":"finite"}, "deadline_ms": 100, "records":"records.jsonl"
        }}).to_string()).unwrap();
        let run = |expire| {
            let cancel = Cancel::new();
            let reached = Arc::new(AtomicBool::new(false));
            let observed = reached.clone();
            let result = super::with_fake_now(
                Arc::new(move |checkpoint| {
                    if checkpoint == super::DeadlineCheckpoint::MonitorRecord(1) {
                        observed.store(true, Ordering::Relaxed);
                    }
                    Duration::from_millis(if expire && observed.load(Ordering::Relaxed) {
                        100
                    } else {
                        0
                    })
                }),
                || {
                    command::run(&mut RunRequest {
                        cancel: Some(&cancel),
                        ..RunRequest::new(&path, &mut NoNegotiation)
                    })
                },
            )
            .unwrap();
            assert!(
                reached.load(Ordering::Relaxed),
                "second record reached its commit checkpoint"
            );
            assert_eq!(cancel.cause(), expire.then_some(CancelCause::Deadline));
            result
        };
        let control = run(false);
        let completed = control.value.as_value();
        assert_eq!(completed["summary"]["records"], 2);
        assert!(
            completed["events"]
                .as_array()
                .unwrap()
                .iter()
                .any(|event| event["record"] == 1
                    && event["position"] == 1
                    && event["settled"] == true),
            "{completed}"
        );
        let stopped = run(true);
        let value = stopped.value.as_value();
        let summary = &value["summary"];
        assert_eq!(stopped.exit_code, 22, "{value}");
        assert_eq!(summary["records"], 1, "{value}");
        assert_eq!(summary["refused"], 0);
        assert_eq!(summary["cancelled"], "deadline", "{value}");
        let find_clause = |document: &serde_json::Value, name| {
            document["clauses"]
                .as_array()
                .unwrap()
                .iter()
                .find(|clause| clause["clause"] == name)
                .unwrap()
                .clone()
        };
        assert_eq!(
            find_clause(summary, "SeenZero"),
            find_clause(&completed["summary"], "SeenZero")
        );
        let open = find_clause(summary, "Reaches");
        assert_eq!(open["settled"], false, "{value}");
        assert_eq!(open["category"], "incomplete", "{value}");
        assert_eq!(open["basis"], "unsettled", "{value}");
        assert_eq!(
            open["settlement"],
            serde_json::json!({"step":"1","trigger":"cancelled","cause":"deadline"})
        );
        assert_eq!(open["disposition"]["temporal"]["kind"], "incomplete");
        let events = value["events"].as_array().unwrap();
        assert!(!events.is_empty());
        let prefix: Vec<_> = completed["events"]
            .as_array()
            .unwrap()
            .iter()
            .filter(|event| event["record"] == 0)
            .cloned()
            .collect();
        assert_eq!(events, &prefix);
        assert!(events.iter().all(|event| event["position"] == 0));
    }

    /// What one function body does that makes it a deadline timer.
    #[derive(Default)]
    struct Body {
        names_deadline: bool,
        cancels: bool,
        waits: bool,
    }

    /// The functions of one source file that are deadline timers: each names
    /// `CancelCause::Deadline`, calls `.cancel(..)` and waits on a clock, in
    /// its own body or its closures. `#[cfg(test)]` and `#[test]` items are
    /// not read.
    ///
    /// Not seen: a cause that reaches the body from outside it (a parameter, a
    /// field, a constant or an imported bare `Deadline`), a timer split over
    /// two functions, and code written inside a macro's arguments. A file
    /// reached by a `#[cfg(test)] mod name;` declaration is read as any other.
    #[derive(Default)]
    struct Timers {
        body: Body,
        found: Vec<String>,
    }

    impl Timers {
        fn in_source(source: &str) -> Vec<String> {
            let mut timers = Self::default();
            timers.visit_file(&syn::parse_file(source).unwrap());
            timers.found
        }

        fn function(&mut self, name: &syn::Ident, walk: impl FnOnce(&mut Self)) {
            let outer = std::mem::take(&mut self.body);
            walk(self);
            let body = std::mem::replace(&mut self.body, outer);
            if body.names_deadline && body.cancels && body.waits {
                self.found.push(name.to_string());
            }
        }
    }

    fn is_test_only(attributes: &[syn::Attribute]) -> bool {
        attributes.iter().any(|attribute| {
            attribute.path().is_ident("test")
                || (attribute.path().is_ident("cfg")
                    && attribute
                        .parse_args::<syn::Ident>()
                        .is_ok_and(|predicate| predicate == "test"))
        })
    }

    impl<'ast> Visit<'ast> for Timers {
        fn visit_item_mod(&mut self, item: &'ast syn::ItemMod) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_mod(self, item);
            }
        }

        fn visit_item_impl(&mut self, item: &'ast syn::ItemImpl) {
            if !is_test_only(&item.attrs) {
                visit::visit_item_impl(self, item);
            }
        }

        fn visit_item_fn(&mut self, item: &'ast syn::ItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_item_fn(timers, item);
                });
            }
        }

        fn visit_impl_item_fn(&mut self, item: &'ast syn::ImplItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_impl_item_fn(timers, item);
                });
            }
        }

        fn visit_trait_item_fn(&mut self, item: &'ast syn::TraitItemFn) {
            if !is_test_only(&item.attrs) {
                self.function(&item.sig.ident, |timers| {
                    visit::visit_trait_item_fn(timers, item);
                });
            }
        }

        fn visit_expr_path(&mut self, expression: &'ast syn::ExprPath) {
            let mut segments = expression.path.segments.iter().rev();
            if segments.next().is_some_and(|last| last.ident == "Deadline")
                && segments.next().is_some_and(|of| of.ident == "CancelCause")
            {
                self.body.names_deadline = true;
            }
            visit::visit_expr_path(self, expression);
        }

        fn visit_expr_method_call(&mut self, call: &'ast syn::ExprMethodCall) {
            self.body.cancels |= call.method == "cancel";
            self.body.waits |= ["recv_timeout", "recv_deadline", "wait_timeout"]
                .iter()
                .any(|wait| call.method == wait);
            visit::visit_expr_method_call(self, call);
        }

        fn visit_expr_call(&mut self, call: &'ast syn::ExprCall) {
            if let syn::Expr::Path(function) = &*call.func {
                if function
                    .path
                    .segments
                    .last()
                    .is_some_and(|last| last.ident == "expire")
                {
                    self.body.names_deadline = true;
                    self.body.cancels = true;
                }
                self.body.waits |= function.path.segments.last().is_some_and(|last| {
                    ["sleep", "sleep_until", "park_timeout"]
                        .iter()
                        .any(|wait| last.ident == wait)
                });
            }
            visit::visit_expr_call(self, call);
        }
    }

    fn crate_timers(directory: &Path, found: &mut Vec<(PathBuf, String)>) {
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                crate_timers(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let source = std::fs::read_to_string(&path).unwrap();
                for function in Timers::in_source(&source) {
                    found.push((path.clone(), function));
                }
            }
        }
    }

    #[test]
    fn the_command_has_one_deadline_timer() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = Vec::new();
        crate_timers(&source, &mut found);
        let timer = source.join("command/analyze/deadline.rs");
        assert_eq!(found, [(timer, "run_timer".to_owned())]);
    }

    #[test]
    fn the_guard_finds_a_cause_split_over_lines_or_bound_in_the_body() {
        let split = "fn split(c: &Cancel, r: Receiver<()>) {
            let _ = r.recv_timeout(WAIT);
            c.cancel(
                filament_exact::CancelCause::
                    Deadline,
            );
        }";
        assert_eq!(Timers::in_source(split), ["split"]);
        let bound = "impl T { fn bound(c: Cancel) {
            let cause = CancelCause::Deadline;
            spawn(move || { std::thread::sleep(WAIT); c.cancel(cause) });
        } }";
        assert_eq!(Timers::in_source(bound), ["bound"]);
    }

    #[test]
    fn the_guard_reads_each_production_function_by_itself() {
        let none = "
            fn stops(c: &Cancel) { c.cancel(CancelCause::Deadline) }
            fn pauses() { std::thread::sleep(WAIT) }
            fn forwards(c: &Cancel, r: Receiver<()>, cause: CancelCause) {
                let _ = r.recv_timeout(WAIT);
                c.cancel(cause)
            }
            #[test]
            fn a_test(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            #[cfg(test)]
            mod tests {
                fn helper(c: &Cancel) { sleep(WAIT); c.cancel(CancelCause::Deadline) }
            }
        ";
        assert_eq!(Timers::in_source(none), Vec::<String>::new());
    }
}
