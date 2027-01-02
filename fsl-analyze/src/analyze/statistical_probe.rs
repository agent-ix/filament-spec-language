// SPDX-License-Identifier: AGPL-3.0-or-later
//! Optional observation of native statistical progress before Analyze settlement.

use std::cell::RefCell;
use std::rc::Rc;

use fsl_foundation::RequestIndex;
use fsl_replay::statistical::StatisticalOutcome;

pub use fsl_engine_statistical::statistical::probe::Progress;

type Observer = Rc<dyn Fn(RequestIndex, Progress<'_>)>;

std::thread_local! {
    static OBSERVER: RefCell<Option<Observer>> = const { RefCell::new(None) };
}

struct RestoreObserver(Option<Observer>);

impl Drop for RestoreObserver {
    fn drop(&mut self) {
        OBSERVER.replace(self.0.take());
    }
}

/// Observe each native EN-4 outcome on this thread, including one discarded
/// by reference conversion. The callback must leave execution controls unchanged.
pub fn with_statistical_outcome_observer<R>(
    observer: impl Fn(RequestIndex, &StatisticalOutcome) + 'static,
    run: impl FnOnce() -> R,
) -> R {
    with_statistical_progress_observer(
        move |index, progress| {
            if let Progress::Native { outcome, .. } | Progress::WitnessStop { outcome, .. } =
                progress
            {
                observer(index, outcome);
            }
        },
        run,
    )
}

/// Observe the terminal ordered prefix, including a sampler refusal that
/// prevented a native outcome. Admission failures have no ordered prefix.
///
/// Nested scopes restore the outer observer, including on unwinding.
pub fn with_statistical_progress_observer<R>(
    observer: impl Fn(RequestIndex, Progress<'_>) + 'static,
    run: impl FnOnce() -> R,
) -> R {
    let _restore = RestoreObserver(OBSERVER.replace(Some(Rc::new(observer))));
    run()
}

pub(super) fn with_item<R>(index: RequestIndex, run: impl FnOnce() -> R) -> R {
    let observer = OBSERVER.with(|slot| slot.borrow().clone());
    if let Some(observer) = observer {
        fsl_engine_statistical::statistical::probe::with_observer(
            move |progress| observer(index, progress),
            run,
        )
    } else {
        run()
    }
}
