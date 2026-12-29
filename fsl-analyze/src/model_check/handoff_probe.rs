// SPDX-License-Identifier: AGPL-3.0-or-later
//! Scoped, opt-in access to the existing model-check allocation probe.

use std::cell::RefCell;
use std::sync::Arc;

use super::ModelCheckProbe;

thread_local! {
    static ACTIVE: RefCell<Option<Arc<ModelCheckProbe>>> = const { RefCell::new(None) };
}

/// Run an existing analyzer execution with one shared handoff probe.
///
/// The scope is feature-gated and leaves ordinary analysis entrypoints
/// untouched. Model and refinement items continue through their existing
/// checker and settlement routes; this only makes the probe available to
/// those existing checker calls.
#[doc(hidden)]
pub fn with_handoff_probe<T>(probe: Arc<ModelCheckProbe>, execute: impl FnOnce() -> T) -> T {
    struct Restore(Option<Arc<ModelCheckProbe>>);

    impl Drop for Restore {
        fn drop(&mut self) {
            ACTIVE.with(|active| {
                *active.borrow_mut() = self.0.take();
            });
        }
    }

    let previous = ACTIVE.with(|active| active.borrow_mut().replace(probe));
    let _restore = Restore(previous);
    execute()
}

pub(crate) fn current() -> Option<Arc<ModelCheckProbe>> {
    ACTIVE.with(|active| active.borrow().clone())
}
