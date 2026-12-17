// SPDX-License-Identifier: AGPL-3.0-or-later
//! Test-only observation of the producer's original work scope.
use super::ModelSystem;
use std::cell::RefCell;

/// Work consumed at an evaluation boundary, except where noted.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum ReplayWorkEvent {
    /// Construction of one initial root.
    Initial(u64),
    /// One choice guard.
    Guard(u64),
    /// One applicable invariant.
    Invariant(u64),
    /// The first denied scalar charge.
    Denied(u64),
    /// Result units consumed after binding, before rebuilding positions.
    SettledResultUnits(u64),
}

thread_local! {
    static ACTIVE: RefCell<Option<Vec<ReplayWorkEvent>>> = const { RefCell::new(None) };
}

/// Record boundaries on the current thread for the duration of one run.
pub fn observe<T>(run: impl FnOnce() -> T) -> (T, Vec<ReplayWorkEvent>) {
    struct Reset;
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.set(None);
        }
    }
    ACTIVE.set(Some(Vec::new()));
    let _reset = Reset;
    let result = run();
    (result, ACTIVE.take().expect("active replay probe"))
}

pub(crate) fn visit(model: &ModelSystem<'_>, event: fn(u64) -> ReplayWorkEvent) {
    if let (Some(_), Some(work)) = (&model.replay_denial, &model.probability_work) {
        record(event(work.consumed_work()));
    }
}

pub(super) fn record(event: ReplayWorkEvent) {
    ACTIVE.with_borrow_mut(|events| {
        if let Some(events) = events {
            events.push(event);
        }
    });
}
