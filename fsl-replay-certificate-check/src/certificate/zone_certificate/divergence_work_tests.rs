// SPDX-License-Identifier: AGPL-3.0-or-later

use std::collections::BTreeSet;

use filament_exact::{Cancel, CancelCause};
use fsl_foundation::stop_record::StopCause;
use ix_trace_rs::trace;

use super::{
    dense_zeno, ClockOp, Halt, IncompleteCause, LivenessWork, PlaceConstraint, Step,
    ZoneCertificateVerdict,
};
use crate::exec_fixture::Root;
use fsl_replay_base::test_support::prelude::*;

fn work_of() -> LivenessWork {
    LivenessWork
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
        || work.poll(exec),
    )
}

#[trace("FR-245-AC-1")]
#[test]
fn a_deadline_stops_the_liveness_work_as_stopped_and_never_as_a_verdict() {
    let cancel = Cancel::new();
    let root = Root::with_cancel(&cancel);
    let exec = root.ctx();
    let work = work_of();
    assert!(work.poll::<()>(&exec).is_ok());
    cancel.cancel(CancelCause::Deadline);
    let Err(Halt::Verdict(ZoneCertificateVerdict::Stopped(IncompleteCause::Stopped {
        stop: record,
    }))) = run(&work, &exec)
    else {
        panic!("a deadline is a stop, not a rejection or a finished check");
    };
    assert_eq!(record.cause, StopCause::Deadline);
}
