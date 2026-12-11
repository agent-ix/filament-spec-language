// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only serialization of the multi-gigabyte deep-input tests.
//!
//! Several tests build 100,000-deep inputs and each peaks above 2 GB. Under
//! the default test threads they overlap, so the library test binary peaks at
//! the sum of those tests. Each takes this guard first, so at most one of them
//! holds its memory at a time. No test is weakened, ignored or given a larger
//! limit.

use std::sync::{Mutex, MutexGuard, PoisonError};

static HEAVY: Mutex<()> = Mutex::new(());

/// Holds the heavy-test lock until dropped. A test that panicked while holding
/// it does not block the others.
pub(crate) fn heavy_test() -> MutexGuard<'static, ()> {
    HEAVY.lock().unwrap_or_else(PoisonError::into_inner)
}
