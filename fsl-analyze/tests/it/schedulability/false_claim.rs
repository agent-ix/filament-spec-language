// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-45 (closed form): evidence forged for a set that is
//! not schedulable is not reproduced by the recomputation.

use filament_checked::model::task::SchedulingPolicy;
use fsl_engine_zone::task_admission::schedule::task_set as admit_task_set;
use fsl_replay::{
    ClosedFormCheck, ClosedFormDisagreement, ClosedFormEvidence, ClosedFormOutcome, JobIterates,
    TaskSet,
};
use fsl_replay_base::test_support::prelude::FixtureContext;
use ix_trace_rs::trace;

use super::{check, id, n, run, schedulable, set_name, task};

fn pair(second_wcet: i64) -> TaskSet {
    admit_task_set(
        set_name("Pair"),
        vec![task("a", 2, 5, 1), task("b", second_wcet, 7, 2)],
        &FixtureContext::new().exec(),
    )
    .expect("an admitted task set")
}

/// R-45: fixed priority, `a = (C 2, T = D 5)` over `b = (C 4, T = D 7)`.
///
/// Hand derivation: the response time of `b` is the least fixpoint of
/// `R = 4 + ceil(R / 5) * 2`: `R = 4, 6, 8, 8`, so `R = 8 > 7` and `b` misses;
/// the set is not schedulable although its utilization 2/5 + 4/7 is below 1.
/// The forged evidence is `Schedulable` with the true chain for `b`, `4, 6, 8,
/// 8` (each iterate the recurrence applied to the one before, starting at
/// `b`'s cost), and `a`'s own chain `2`, taken from the neighbour with `b`
/// at cost 3 which is schedulable. Every iterate is genuine, so the chain
/// rule accepts it; the response time 8 exceeds `b`'s bound 7, and the
/// recomputation disagrees with `OverBound` for job 0 of `b`. Analysis of the
/// false set is a miss, never a schedule.
#[trace("FR-1051-AC-16")]
#[test]
fn r45_a_schedule_forged_for_a_missed_deadline_disagrees_over_bound() {
    let neighbour = schedulable(pair(3), SchedulingPolicy::FixedPriority);
    let outcome = run(&neighbour);
    assert_eq!(check(&neighbour, &outcome), ClosedFormCheck::Agrees);
    let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(mut listed)) = outcome
    else {
        panic!("the neighbour is schedulable");
    };
    let b = listed
        .iter_mut()
        .find(|fixpoint| fixpoint.task == id("b"))
        .expect("b is covered");
    b.jobs = vec![JobIterates(vec![n(4), n(6), n(8), n(8)])];
    let forged = ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(listed));

    let false_set = schedulable(pair(4), SchedulingPolicy::FixedPriority);
    assert!(
        matches!(run(&false_set), ClosedFormOutcome::Miss(_)),
        "analysis finds the miss"
    );
    assert_eq!(
        check(&false_set, &forged),
        ClosedFormCheck::Disagrees(ClosedFormDisagreement::OverBound {
            task: id("b"),
            job: 0
        })
    );
}

/// FR-248-AC-2: a response time one too small for the response claim is
/// rejected: `task` (C 2, T = D 4) has response time 2, evidence naming 2
/// against the bound 1 exceeds it.
#[trace("FR-248-AC-2")]
#[test]
fn a_response_time_over_its_bound_is_rejected() {
    let set = admit_task_set(
        set_name("Single"),
        vec![task("task", 2, 4, 1)],
        &FixtureContext::new().exec(),
    )
    .expect("an admitted task set");
    let response = super::subject(
        set,
        fsl_replay::ClosedFormScheduleClaim::Response {
            task: id("task"),
            bound: n(1),
        },
    );
    let outcome = ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(vec![
        fsl_replay::TaskFixpoint {
            task: id("task"),
            jobs: vec![JobIterates(vec![n(2), n(2)])],
        },
    ]));
    assert_eq!(
        check(&response, &outcome),
        ClosedFormCheck::Disagrees(ClosedFormDisagreement::OverBound {
            task: id("task"),
            job: 0
        })
    );
}
