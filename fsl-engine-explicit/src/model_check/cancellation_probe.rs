// SPDX-License-Identifier: AGPL-3.0-or-later
//! Deterministic cancellation at the HP-5 producer's real poll boundaries.

use filament_exact::{Cancel, CancelCause};
use std::cell::RefCell;

/// A poll reached by the current HP-5 run.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum CancellationPoll {
    /// The retained graph is about to expand its frontier.
    Frontier,
    /// The fairness decomposition is about to start.
    Fairness,
}

struct Probe {
    target: CancellationPoll,
    trigger: Option<(Cancel, CancelCause)>,
    events: Vec<CancellationPoll>,
}

thread_local! {
    static ACTIVE: RefCell<Option<Probe>> = const { RefCell::new(None) };
}

/// Trip the supplied caller once at the first matching poll and record the
/// boundaries reached by this invocation on this thread.
pub fn observe<T>(
    target: CancellationPoll,
    caller: &Cancel,
    cause: CancelCause,
    run: impl FnOnce() -> T,
) -> (T, Vec<CancellationPoll>) {
    struct Reset(Option<Probe>);
    impl Drop for Reset {
        fn drop(&mut self) {
            ACTIVE.set(self.0.take());
        }
    }
    let _reset = Reset(ACTIVE.replace(Some(Probe {
        target,
        trigger: Some((caller.clone(), cause)),
        events: Vec::new(),
    })));
    let result = run();
    (
        result,
        ACTIVE.take().expect("active cancellation probe").events,
    )
}

pub(super) fn visit(event: CancellationPoll) {
    let trigger = ACTIVE.with_borrow_mut(|active| {
        let probe = active.as_mut()?;
        probe.events.push(event);
        if event == probe.target {
            probe.trigger.take()
        } else {
            None
        }
    });
    if let Some((caller, cause)) = trigger {
        caller.cancel(cause);
    }
}
