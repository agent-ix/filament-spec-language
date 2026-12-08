// SPDX-License-Identifier: AGPL-3.0-or-later
//! The command's one deadline timer. Every run that bounds work by a request
//! deadline arms it here.

use std::sync::mpsc::{channel, RecvTimeoutError};
use std::time::Duration;

use filament_exact::{Cancel, CancelCause};
use ix_trace_rs::implements;

/// Run `work`, cancelling `cancel` with [`CancelCause::Deadline`] once
/// `remaining` elapses; `None` arms no timer. A zero `remaining` has passed
/// before `work` starts (FR-287).
#[implements("FR-620-AC-6")]
pub(in crate::command) fn with_deadline<T>(
    cancel: &Cancel,
    remaining: Option<Duration>,
    work: impl FnOnce() -> T,
) -> T {
    match remaining {
        None => work(),
        Some(wait) if wait.is_zero() => {
            cancel.cancel(CancelCause::Deadline);
            work()
        }
        Some(wait) => std::thread::scope(|scope| {
            let (done, finished) = channel::<()>();
            let timer = cancel.clone();
            scope.spawn(move || {
                if let Err(RecvTimeoutError::Timeout) = finished.recv_timeout(wait) {
                    timer.cancel(CancelCause::Deadline);
                }
            });
            let value = work();
            // The timer thread ends on this message or on its timeout; a
            // closed channel also ends it.
            let _ = done.send(());
            value
        }),
    }
}

#[cfg(test)]
mod tests {
    use std::path::{Path, PathBuf};
    use std::time::{Duration, Instant};

    use filament_exact::{Cancel, CancelCause};
    use ix_trace_rs::trace;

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

    /// The files under `directory` that both cancel a handle for its deadline
    /// and wait on a clock, each with its number of timed channel waits.
    fn timers(directory: &Path, found: &mut Vec<(PathBuf, usize)>) {
        // Built by `format!` so that this file's needles are only the
        // timer's own code.
        let cause = format!("CancelCause::{})", "Deadline");
        let timed_wait = format!(".recv_{}(", "timeout");
        let other_waits = ["sleep", "park_timeout", "wait_timeout"].map(|name| format!("{name}("));
        for entry in std::fs::read_dir(directory).unwrap() {
            let path = entry.unwrap().path();
            if path.is_dir() {
                timers(&path, found);
            } else if path.extension().is_some_and(|extension| extension == "rs") {
                let text = std::fs::read_to_string(&path).unwrap();
                let cancels = text
                    .lines()
                    .any(|line| line.contains(".cancel(") && line.contains(&cause));
                let waits = text.matches(&timed_wait).count();
                if cancels && (waits > 0 || other_waits.iter().any(|wait| text.contains(wait))) {
                    found.push((path, waits));
                }
            }
        }
    }

    #[test]
    fn the_command_has_one_deadline_timer() {
        let source = Path::new(env!("CARGO_MANIFEST_DIR")).join("src");
        let mut found = Vec::new();
        timers(&source, &mut found);
        assert_eq!(found, [(source.join("command/analyze/deadline.rs"), 1)]);
    }
}
