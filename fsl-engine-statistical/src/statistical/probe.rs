// SPDX-License-Identifier: AGPL-3.0-or-later
//! Borrow the ordered EN-4 prefix before an output refusal can discard it.

use std::cell::RefCell;
use std::rc::Rc;

use super::{
    Rational, StatisticalConfidence, StatisticalOutcome, StatisticalOutputRefusal,
    StatisticalRefusal,
};

/// A single native result or the ordered prefix a refusal interrupted.
pub enum Progress<'a> {
    /// Sampling returned an outcome, including any stop and partial basis.
    Native {
        /// The native value before its ownership passes to the output adapter.
        outcome: &'a StatisticalOutcome,
        /// A subsequent conversion failure that would discard this outcome.
        output_refusal: Option<&'a StatisticalOutputRefusal>,
    },
    /// Sampling completed before spelling a witness stopped.
    WitnessStop {
        /// Completed counts, decisions and trace ranges before wire admission.
        outcome: &'a StatisticalOutcome,
        /// The original refusal returned by the witness writer.
        stop: &'a super::Stop,
    },
    /// The active test refused before the engine could build an outcome.
    Refused {
        /// Counted samples or closed cycles across the ordered prefix.
        samples: u64,
        /// Admitted draws or steps across the ordered prefix.
        draws: u64,
        /// Number of admitted tests.
        tests: u32,
        /// Requested confidence.
        confidence: &'a StatisticalConfidence,
        /// The per-test false rejection bound.
        alpha_per_test: &'a Rational,
        /// The per-test false acceptance bound.
        beta_per_test: &'a Rational,
        /// The first refusal returned by the ordered test.
        refusal: &'a StatisticalRefusal,
    },
}

type Observer = Rc<dyn Fn(Progress<'_>)>;

std::thread_local! {
    static OBSERVER: RefCell<Option<Observer>> = const { RefCell::new(None) };
}

struct RestoreObserver(Option<Observer>);

impl Drop for RestoreObserver {
    fn drop(&mut self) {
        OBSERVER.replace(self.0.take());
    }
}

/// Observe the caller-thread merger during one request, restoring the
/// enclosing probe on return or unwind. Workers never update the observer.
pub fn with_observer<R>(observer: impl Fn(Progress<'_>) + 'static, run: impl FnOnce() -> R) -> R {
    let _restore = RestoreObserver(OBSERVER.replace(Some(Rc::new(observer))));
    run()
}

pub(super) fn observe(progress: Progress<'_>) {
    let observer = OBSERVER.with(|slot| slot.borrow().clone());
    if let Some(observer) = observer {
        observer(progress);
    }
}
