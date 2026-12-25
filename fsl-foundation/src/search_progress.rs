// SPDX-License-Identifier: AGPL-3.0-or-later
//! The note a long state-space search gives while it runs: how many states it
//! has explored, so a caller can show why a search is taking long
//! (FR-865-AC-27). A caller arms a sink for the span of one command; the
//! search reports into it at most once per [`INTERVAL`], and not at all when
//! no sink is armed.

use std::sync::atomic::{AtomicBool, AtomicU64, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

/// The least time between two reports.
pub const INTERVAL: Duration = Duration::from_secs(1);

/// The count of explored states the search checks the clock at.
const CHECK_EVERY: u64 = 1024;

/// What receives a report: the number of states explored so far.
pub type Sink = dyn Fn(u64) + Send + Sync;

/// The rate limit of one armed sink, over times counted from the arming.
#[derive(Debug)]
struct Gate {
    last: Duration,
}

impl Gate {
    /// Whether a report is due at `now`; a due report restarts the interval.
    fn admit(&mut self, now: Duration) -> bool {
        if now.saturating_sub(self.last) < INTERVAL {
            return false;
        }
        self.last = now;
        true
    }
}

/// A sink with its rate limit.
struct Reporter {
    sink: Arc<Sink>,
    gate: Gate,
}

impl Reporter {
    fn new(sink: Arc<Sink>) -> Self {
        Self {
            sink,
            gate: Gate {
                last: Duration::ZERO,
            },
        }
    }

    /// Report `explored` states if the interval has passed at `now` and the
    /// count is one the clock is read at.
    fn note(&mut self, explored: u64, now: impl FnOnce() -> Duration) {
        if explored % CHECK_EVERY == 0 && self.gate.admit(now()) {
            (self.sink)(explored);
        }
    }
}

struct Armed {
    reporter: Reporter,
    since: Instant,
}

static ARMED: AtomicBool = AtomicBool::new(false);
static EXPLORED: AtomicU64 = AtomicU64::new(0);
static SLOT: Mutex<Option<Armed>> = Mutex::new(None);

/// Arm `sink` to receive reports, or disarm with `None`.
pub fn set_sink(sink: Option<Arc<Sink>>) {
    let mut slot = SLOT.lock().unwrap_or_else(PoisonError::into_inner);
    EXPLORED.store(0, Ordering::Relaxed);
    ARMED.store(sink.is_some(), Ordering::Release);
    *slot = sink.map(|sink| Armed {
        reporter: Reporter::new(sink),
        since: Instant::now(),
    });
}

/// Note that a search has stored one more state. The count the sink gets is
/// the states stored since it was armed, over every search the command runs.
/// Reports to the sink when the interval since its last report has passed.
pub fn note_state() {
    if !ARMED.load(Ordering::Acquire) {
        return;
    }
    let explored = EXPLORED.fetch_add(1, Ordering::Relaxed) + 1;
    if explored % CHECK_EVERY != 0 {
        return;
    }
    let mut slot = SLOT.lock().unwrap_or_else(PoisonError::into_inner);
    if let Some(armed) = slot.as_mut() {
        let since = armed.since;
        armed.reporter.note(explored, || since.elapsed());
    }
}

/// The text line for a report of `explored` states.
pub fn progress_line(explored: u64) -> String {
    format!("progress: explored {explored} states")
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;
    use std::sync::atomic::AtomicU64;

    #[test]
    #[trace("FR-865-AC-27")]
    fn the_progress_line_names_the_explored_state_count() {
        assert_eq!(progress_line(12_345), "progress: explored 12345 states");
    }

    #[test]
    #[trace("FR-865-AC-27")]
    fn a_report_is_due_at_most_once_per_interval() {
        let count = Arc::new(AtomicU64::new(0));
        let seen = Arc::clone(&count);
        let mut reporter = Reporter::new(Arc::new(move |_| {
            seen.fetch_add(1, Ordering::Relaxed);
        }));
        let at = |millis: u64| move || Duration::from_millis(millis);
        reporter.note(1024, at(500));
        assert_eq!(count.load(Ordering::Relaxed), 0);
        reporter.note(2048, at(1000));
        assert_eq!(count.load(Ordering::Relaxed), 1);
        reporter.note(3072, at(1500));
        assert_eq!(count.load(Ordering::Relaxed), 1);
        reporter.note(4096, at(2000));
        assert_eq!(count.load(Ordering::Relaxed), 2);
    }

    #[test]
    #[trace("FR-865-AC-27")]
    fn the_clock_is_read_only_at_checked_counts() {
        let mut reporter = Reporter::new(Arc::new(|_| {}));
        reporter.note(1023, || panic!("the clock is read between checks"));
    }
}
