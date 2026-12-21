// SPDX-License-Identifier: AGPL-3.0-or-later

use std::cell::Cell;
use std::collections::BTreeSet;

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

use super::{
    dense_zeno, ClockOp, Halt, IncompleteCause, LivenessWork, ModelCheckLimit, PlaceConstraint,
    Step, ZoneCertificateVerdict,
};
use crate::exec_fixture::Root;
use fsl_replay_base::test_support::prelude::*;

fn work_of(limit: u64) -> LivenessWork {
    LivenessWork {
        used: Cell::new(0),
        limit,
    }
}

fn run(work: &LivenessWork, exec: &fsl_eval::context::EvalContext<'_>) -> Step<bool, ()> {
    let members = BTreeSet::from([0, 1]);
    let edges = [0, 1];
    dense_zeno(
        &members,
        &edges,
        |_| {
            Ok((
                true,
                vec![PlaceConstraint::new(
                    0,
                    ClockOp::LessOrEqual,
                    fixture_rational(1, 1),
                )],
            ))
        },
        |edge| Ok((edge == 0).then_some(Some(0))),
        || work.count(1, exec),
    )
}

#[test]
fn dense_zeno_counts_late_clock_assignments_against_the_original_work_bound() {
    let prefix = 10;
    let bound = prefix + 6;
    let root = Root::new();
    let exec = root.ctx();
    let funded = |limit| {
        let work = work_of(limit);
        assert!(work.count::<()>(prefix, &exec).is_ok());
        work
    };

    let short = funded(bound);
    assert!(matches!(
        run(&short, &exec),
        Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(
            IncompleteCause::LimitReached {
                limit: ModelCheckLimit::ZoneMaxCheckWork,
                value,
                required: None,
            }
        ))) if value == bound
    ));

    // Both states bound the clock, but the cycle assigns it.
    let enough = funded(prefix + 9);
    assert!(matches!(run(&enough, &exec), Ok(false)));
}

#[trace("FR-245-AC-1")]
#[test]
fn a_deadline_stops_the_liveness_work_as_stopped_and_never_as_a_verdict() {
    let cancel = Cancel::new();
    let root = Root::with_cancel(&cancel);
    let exec = root.ctx();
    let work = work_of(u64::MAX);
    assert!(work.count::<()>(3, &exec).is_ok());
    cancel.cancel(CancelCause::Deadline);
    let Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
        stop: record,
    }))) = run(&work, &exec)
    else {
        panic!("a deadline is a stop, not a rejection or a finished check");
    };
    assert_eq!(record.cause, StopCause::Deadline);
    assert_eq!(work.used.get(), 3);
}
