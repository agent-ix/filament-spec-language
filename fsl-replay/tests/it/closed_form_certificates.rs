// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-248: the closed-form checker rejects claimed response evidence above its bound.

use filament_checked::model::task::{Arrival, Criticality, Wcet};
use filament_exact::{Integer, Rational};
use fsl_replay::{
    admit_schedule_subject, admit_task_set, recompute, Cancel, ClosedFormCheck,
    ClosedFormDisagreement, ClosedFormEvidence, ClosedFormOutcome, ClosedFormScheduleClaim,
    ClosedFormTask, JobIterates, ScheduleSubject, TaskFixpoint,
};
use ix_trace_rs::trace;

fn integer(value: i64) -> Rational {
    Rational::from_integer(Integer::from(value))
}

#[trace("FR-248-AC-2")]
#[test]
fn a_response_time_one_too_small_is_rejected() {
    let task_id = filament_exact::Identifier::new("task").expect("valid test identifier");
    let task = ClosedFormTask {
        name: task_id.clone(),
        arrival: Arrival::Periodic { period: integer(4) },
        deadline: integer(4),
        wcet: Wcet::Single(integer(2)),
        priority: Some(1),
        criticality: Criticality::Lo,
        jitter: integer(0),
        blocking: integer(0),
    };
    let set_name = fsl_replay::QualifiedName::new(vec![
        filament_exact::Identifier::new("set").expect("valid test identifier")
    ])
    .expect("non-empty qualified name");
    let task_set = admit_task_set(set_name, vec![task]).expect("valid task set");
    let subject = admit_schedule_subject(
        task_set,
        ClosedFormScheduleClaim::Response {
            task: task_id.clone(),
            bound: integer(1),
        },
    )
    .expect("valid response claim");
    let outcome =
        ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(vec![TaskFixpoint {
            task: task_id,
            jobs: vec![JobIterates(vec![integer(2), integer(2)])],
        }]));

    assert_eq!(
        recompute(&subject, &outcome, &Cancel::new()),
        ClosedFormCheck::Disagrees(ClosedFormDisagreement::OverBound {
            task: filament_exact::Identifier::new("task").expect("valid test identifier"),
            job: 0,
        })
    );
}
