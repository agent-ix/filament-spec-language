// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional observation of native statistical progress before Analyze settlement.

use std::cell::RefCell;
use std::rc::Rc;

use fsl_foundation::RequestIndex;
use fsl_replay::statistical::StatisticalOutcome;

type Observer = Rc<dyn Fn(RequestIndex, &StatisticalOutcome)>;

std::thread_local! {
    static OBSERVER: RefCell<Option<Observer>> = const { RefCell::new(None) };
}

struct RestoreObserver(Option<Observer>);

impl Drop for RestoreObserver {
    fn drop(&mut self) {
        OBSERVER.replace(self.0.take());
    }
}

/// Observe each native EN-4 outcome returned to Analyze on this thread during
/// `run`. The callback borrows the original result, including its partial
/// basis and stop on an interrupted run. It must leave execution controls
/// unchanged. Admission, reference conversion and wire refusals may occur
/// before this boundary and therefore produce no event.
///
/// Nested scopes restore the outer observer, including on unwinding.
pub fn with_statistical_outcome_observer<R>(
    observer: impl Fn(RequestIndex, &StatisticalOutcome) + 'static,
    run: impl FnOnce() -> R,
) -> R {
    let _restore = RestoreObserver(OBSERVER.replace(Some(Rc::new(observer))));
    run()
}

pub(super) fn observe(index: RequestIndex, outcome: &StatisticalOutcome) {
    let observer = OBSERVER.with(|slot| slot.borrow().clone());
    if let Some(observer) = observer {
        observer(index, outcome);
    }
}
