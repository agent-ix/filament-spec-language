// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only serialization of the multi-gigabyte deep-input tests.
//!
//! Several tests build 100,000-deep inputs and each peaks above 2 GB. Under
//! the default test threads they overlap, so the library test binary peaks at
//! the sum of those tests. Each takes this guard first, so at most one of them
//! holds its memory at a time. No test is weakened, ignored or given a larger
//! limit.
//!
//! The test runner counts the wait for the guard as the test's own time, so
//! the guard reports the two apart when the test ends.

use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

static HEAVY: Mutex<()> = Mutex::new(());

/// The heavy-test lock, and the time since it was taken.
pub(crate) struct HeavyTest {
    waited: Duration,
    started: Instant,
    _lock: MutexGuard<'static, ()>,
}

impl Drop for HeavyTest {
    fn drop(&mut self) {
        eprintln!(
            "heavy test {}: ran {:.1?} after waiting {:.1?} for the lock",
            std::thread::current().name().unwrap_or("unnamed"),
            self.started.elapsed(),
            self.waited
        );
    }
}

/// Holds the heavy-test lock until dropped. A test that panicked while holding
/// it does not block the others.
pub(crate) fn heavy_test() -> HeavyTest {
    let asked = Instant::now();
    let lock = HEAVY.lock().unwrap_or_else(PoisonError::into_inner);
    HeavyTest {
        waited: asked.elapsed(),
        started: Instant::now(),
        _lock: lock,
    }
}
