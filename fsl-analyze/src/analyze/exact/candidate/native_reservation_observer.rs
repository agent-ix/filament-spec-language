// SPDX-License-Identifier: AGPL-3.0-or-later
//! Observe a real first reservation without changing its view or accounting.

use std::cell::Cell;

std::thread_local! {
    static FIRST: Cell<Option<Option<u64>>> = const { Cell::new(None) };
}

pub(super) fn begin() {
    FIRST.set(Some(None));
}

pub(super) fn record(bytes: u64) {
    FIRST.with(|first| {
        if first.get() == Some(None) {
            first.set(Some(Some(bytes)));
        }
    });
}

pub(super) fn take() -> Option<u64> {
    FIRST.replace(None).flatten()
}
