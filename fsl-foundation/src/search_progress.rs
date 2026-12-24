// SPDX-License-Identifier: AGPL-3.0-or-later
//! The note a long state-space search gives while it runs: how many states it
//! has explored, so a caller can show why a search is taking long
//! (FR-865-AC-27). A caller arms a sink for the span of one command; the
//! search reports into it at most once per [`INTERVAL`], and not at all when
//! no sink is armed.

use std::sync::atomic::{AtomicBool, Ordering};
use std::sync::{Arc, Mutex, PoisonError};
use std::time::{Duration, Instant};

/// The least time between two reports.
pub const INTERVAL: Duration = Duration::from_secs(1);

/// The count of explored states the search checks the clock at.
const CHECK_EVERY: u64 = 1024;

/// What receives a report: the number of states explored so far.
pub type Sink = dyn Fn(u64) + Send + Sync;

struct Armed {
    sink: Arc<Sink>,
    last: Instant,
}

static ARMED: AtomicBool = AtomicBool::new(false);
static SLOT: Mutex<Option<Armed>> = Mutex::new(None);

/// Arm `sink` to receive reports, or disarm with `None`.
pub fn set_sink(sink: Option<Arc<Sink>>) {
    let mut slot = SLOT.lock().unwrap_or_else(PoisonError::into_inner);
    ARMED.store(sink.is_some(), Ordering::Release);
    *slot = sink.map(|sink| Armed {
        sink,
        last: Instant::now(),
    });
}

/// Note that a search has explored `explored` states. Reports to the armed
/// sink when the interval since its last report has passed.
pub fn note_explored(explored: u64) {
    if !ARMED.load(Ordering::Acquire) || explored % CHECK_EVERY != 0 {
        return;
    }
    let sink = {
        let mut slot = SLOT.lock().unwrap_or_else(PoisonError::into_inner);
        let Some(armed) = slot.as_mut() else { return };
        if armed.last.elapsed() < INTERVAL {
            return;
        }
        armed.last = Instant::now();
        Arc::clone(&armed.sink)
    };
    sink(explored);
}

/// The text line for a report of `explored` states.
pub fn progress_line(explored: u64) -> String {
    format!("progress: explored {explored} states")
}

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-865-AC-27")]
    fn the_progress_line_names_the_explored_state_count() {
        assert_eq!(progress_line(12_345), "progress: explored 12345 states");
    }
}
