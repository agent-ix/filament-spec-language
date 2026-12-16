// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;
use std::collections::BTreeSet;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, OnceLock};

use filament_exact::{Cancel, CancelCause, Integer, Rational};

use super::{
    dense_zeno, ClockOp, Halt, IncompleteCause, LivenessWork, ModelCheckLimit, PlaceConstraint,
    Step, ZoneCertificateVerdict,
};

#[test]
fn dense_zeno_charges_late_clock_assignments_to_the_original_work_bound() {
    let members = BTreeSet::from([0, 1]);
    let edges = [0, 1];
    let prefix = 10;
    let read_before_assignment = 6;
    let bound = prefix + read_before_assignment;
    let run = |work: &LivenessWork, cancel: &Cancel| -> Step<bool, ()> {
        dense_zeno(
            &members,
            &edges,
            |_| {
                Ok((
                    true,
                    vec![PlaceConstraint::new(
                        0,
                        ClockOp::LessOrEqual,
                        Rational::from_integer(Integer::one()),
                    )],
                ))
            },
            |edge| Ok((edge == 0).then_some(Some(0))),
            || work.charge(1, cancel),
        )
    };
    let meter = |limit, cancel: &Cancel| {
        let work = LivenessWork {
            used: Cell::new(0),
            limit,
        };
        assert!(work.charge::<()>(prefix, cancel).is_ok());
        work
    };

    let cancel = Cancel::new();
    let short = meter(bound, &cancel);
    assert!(matches!(
        run(&short, &cancel),
        Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ZoneMaxCheckWork,
                value,
                required: None,
            }
        ))) if value == bound
    ));
    assert_eq!(short.used.get(), bound);

    // Both states bound the clock, but the cycle assigns it.
    let enough = meter(prefix + 9, &cancel);
    assert!(matches!(run(&enough, &cancel), Ok(false)));
    assert_eq!(enough.used.get(), prefix + 9);

    let slot = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&slot);
    let remaining = Arc::new(AtomicUsize::new(0));
    let polls = Arc::clone(&remaining);
    let deadline = Cancel::observing(move || {
        if polls.fetch_update(Ordering::Relaxed, Ordering::Relaxed, |left| {
            left.checked_sub(1)
        }) == Ok(1)
        {
            weak.upgrade()
                .expect("the test owns the slot")
                .get()
                .expect("the deadline handle was installed")
                .cancel(CancelCause::Deadline);
        }
    });
    slot.set(deadline.clone())
        .expect("install the deadline handle");
    let short = meter(bound, &deadline);
    // Two members, two bounds, the intersection, and then the edge have
    // been funded. Cancellation arrives at the next poll, for its assignment.
    remaining.store(7, Ordering::Relaxed);
    assert!(matches!(
        run(&short, &deadline),
        Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::Cancelled {
                source: CancelCause::Deadline
            }
        )))
    ));
    assert_eq!(short.used.get(), bound);
    assert_eq!(deadline.tripped(), Some(CancelCause::Deadline));
}
