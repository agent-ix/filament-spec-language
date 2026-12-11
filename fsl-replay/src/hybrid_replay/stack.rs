// SPDX-License-Identifier: AGPL-3.0-or-later
//! The small thread stacks the deep-input tests of hybrid replay run on
//! (FR-356-AC-5, TC-902).

/// A nesting depth at which a recursive walk overflows the stack below.
pub(crate) const DEPTH: usize = 100_000;

/// The stack TC-902 runs the walks on.
pub(crate) const SMALL_STACK: usize = 512 * 1024;

/// A stack far below [`SMALL_STACK`], for walks whose depth the test cannot
/// raise to 100,000 because its cost grows faster than its depth: a
/// recursive version overflows it at the depth the test does reach.
pub(crate) const TIGHT_STACK: usize = 48 * 1024;

/// Run `test` on a thread with `stack` bytes of stack.
pub(crate) fn on_stack(stack: usize, test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(stack)
        .spawn(test)
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}

/// Run `test` on a thread with a [`SMALL_STACK`]; a stack overflow aborts the
/// test process, and a panic fails the test.
pub(crate) fn on_small_stack(test: impl FnOnce() + Send + 'static) {
    std::thread::Builder::new()
        .stack_size(SMALL_STACK)
        .spawn(test)
        .expect("the thread starts")
        .join()
        .expect("the walk does not overflow the stack");
}
