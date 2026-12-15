// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe the real driver without providing alternatives or overriding decisions.

use std::cell::RefCell;

#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub(in super::super) enum Event {
    Visit {
        visit: usize,
    },
    Ordinary {
        visit: usize,
    },
    Queue {
        visit: usize,
        duplicate: bool,
    },
    Pending {
        source: usize,
    },
    Probe {
        source: usize,
        target: Option<usize>,
        cycle: bool,
        terminal: bool,
    },
    Projected {
        visit: usize,
        debt: Option<usize>,
    },
    Blocked {
        visit: usize,
    },
}

thread_local! {
    static EVENTS: RefCell<Option<Vec<Event>>> = const { RefCell::new(None) };
}

pub(super) fn record(event: Event) {
    EVENTS.with_borrow_mut(|events| {
        if let Some(active) = events {
            active.push(event);
        }
    });
}

pub(in super::super) fn observe<T>(run: impl FnOnce() -> T) -> (T, Vec<Event>) {
    assert!(EVENTS.replace(Some(Vec::new())).is_none());
    let result = run();
    (result, EVENTS.take().unwrap())
}
