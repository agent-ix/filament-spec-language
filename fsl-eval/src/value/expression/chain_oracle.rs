// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356 Behavior 11 (TC-902), E13, E14, E15, E16: the switch that puts the
//! recursive bodies of the chain walks that were made iterative in
//! QSL-3864 / #4539 back in place of them, as the oracle the iterative walks
//! are compared with. The bodies are kept verbatim (adapted only to compile)
//! beside the walks they replaced: `Machine::navigated`, `Machine::located`
//! and `Machine::reads_witnessed` (`evaluate.rs`) and `always_defined`
//! (`post_targets.rs`).
//!
//! Only a test build has it (`test-support`); with it off no walk reads the
//! switch. [`recursive`] runs a closure with the recursive bodies in force on
//! the calling thread.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;

thread_local! {
    static RECURSIVE: Cell<bool> = const { Cell::new(false) };
    static LOGGING: Cell<bool> = const { Cell::new(false) };
    static REACHED: RefCell<BTreeMap<&'static str, usize>> = const { RefCell::new(BTreeMap::new()) };
}

/// `run` with the recursive chain bodies in place of the iterative walks.
pub fn recursive<T>(run: impl FnOnce() -> T) -> T {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            RECURSIVE.with(|flag| flag.set(self.0));
        }
    }
    let before = RECURSIVE.with(|flag| flag.replace(true));
    let _restore = Restore(before);
    run()
}

pub(super) fn is_recursive() -> bool {
    RECURSIVE.with(Cell::get)
}

/// [`recursive`], and how many times each recursive body (`navigated`,
/// `located`, `reads_witnessed`, `always_defined`) was entered from outside
/// itself: the evidence that the compared route reaches the walk.
pub fn reached<T>(run: impl FnOnce() -> T) -> (T, BTreeMap<&'static str, usize>) {
    observed(|| recursive(run))
}

/// Run the iterative route and count the chain nodes it actually visits.
pub fn observed<T>(run: impl FnOnce() -> T) -> (T, BTreeMap<&'static str, usize>) {
    struct Restore(bool);
    impl Drop for Restore {
        fn drop(&mut self) {
            LOGGING.with(|flag| flag.set(self.0));
        }
    }
    let _restore = Restore(LOGGING.with(|flag| flag.replace(true)));
    REACHED.with(|reached| reached.borrow_mut().clear());
    let result = run();
    (
        result,
        REACHED.with(|reached| std::mem::take(&mut *reached.borrow_mut())),
    )
}

/// Record a visited iterative node or an entry into a recursive oracle.
pub(super) fn note(site: &'static str) {
    if LOGGING.with(Cell::get) {
        REACHED.with(|reached| *reached.borrow_mut().entry(site).or_default() += 1);
    }
}
