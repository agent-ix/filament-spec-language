// SPDX-License-Identifier: AGPL-3.0-or-later
//! Passive, test-only observation of decisive false imported conditions.

use std::cell::RefCell;

use filament_checked::key::DeclarationKey;
use filament_semantic_value::location::OperationClauseKind;

/// The declaration, kind and authored list index of an evaluated condition.
pub type Failure = (DeclarationKey, OperationClauseKind, usize);

thread_local! {
    static ACTIVE: RefCell<Option<Vec<Failure>>> = const { RefCell::new(None) };
}

/// Collect the false members selected by this invocation on the current thread.
pub fn observe<T>(run: impl FnOnce() -> T) -> (T, Vec<Failure>) {
    struct Restore(Option<Vec<Failure>>);
    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.set(self.0.take());
        }
    }
    let _restore = Restore(ACTIVE.replace(Some(Vec::new())));
    let result = run();
    (result, ACTIVE.take().expect("active clause observer"))
}

pub(super) fn record(operation: &DeclarationKey, kind: OperationClauseKind, position: usize) {
    ACTIVE.with_borrow_mut(|active| {
        if let Some(failures) = active {
            failures.push((operation.clone(), kind, position));
        }
    });
}
