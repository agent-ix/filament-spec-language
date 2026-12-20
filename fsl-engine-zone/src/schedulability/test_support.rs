// SPDX-License-Identifier: AGPL-3.0-or-later
//! Literal published fixtures and assertions shared by the analysis unit tests.

use crate::task_admission::schedule as admission;

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::Identifier;
use filament_exact::{Cancel, Integer, Rational};
use fsl_foundation::exec::Exec;
use fsl_foundation::QualifiedName;
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::{
    ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject,
};
use fsl_replay_base::proof_result::closed_form_outcome::{ClosedFormOutcome, TaskFixpoint};

use super::{analyze, ScheduleLimits};

pub(super) fn rational(numerator: i64, denominator: i64) -> Rational {
    let num = crate::zone_check::test_exec::numbers();
    num.ratio(&Integer::from(numerator), &Integer::from(denominator))
        .expect("nonzero denominator")
}

pub(super) fn n(value: i64) -> Rational {
    rational(value, 1)
}

pub(super) fn id(name: &str) -> Identifier {
    let num = crate::zone_check::test_exec::numbers();
    Identifier::construct(name.to_owned(), num.bounds(), num.storage())
        .expect("literal task identifier")
}

pub(super) fn task(name: &str, c: i64, t: i64, d: i64, priority: u64) -> ClosedFormTask {
    ClosedFormTask {
        name: id(name),
        arrival: Arrival::Periodic { period: n(t) },
        deadline: n(d),
        wcet: Wcet::Single(n(c)),
        priority: Some(priority),
        criticality: Criticality::Lo,
        jitter: n(0),
        blocking: n(0),
    }
}

pub(super) fn subject(
    name: &str,
    tasks: Vec<ClosedFormTask>,
    policy: SchedulingPolicy,
) -> ScheduleSubject {
    let name = QualifiedName::new(vec![id(name)]).expect("one name segment");
    let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
    let exec = Exec::route_root(&bounds, crate::zone_check::test_exec::owner());
    let set = admission::task_set(name, tasks, &exec).expect("valid published task set");
    admission::subject(set, ClosedFormScheduleClaim::Schedulable(policy), &exec)
        .expect("valid scheduling claim")
}

pub(super) fn run(subject: &ScheduleSubject) -> ClosedFormOutcome {
    let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
    let exec = Exec::route_root(&bounds, crate::zone_check::test_exec::owner());
    analyze(subject, &ScheduleLimits::default(), &exec)
}

pub(super) fn assert_responses(points: &[TaskFixpoint], expected: &[(&str, i64)]) {
    assert_eq!(
        points.len(),
        expected.len(),
        "one response per published task"
    );
    for (point, &(name, response)) in points.iter().zip(expected) {
        assert_eq!(point.task, id(name));
        assert_eq!(point.jobs.len(), 1, "{name}: first job closes the window");
        assert_eq!(point.jobs[0].last(), Some(&n(response)), "{name}");
    }
}

/// Burns, Wellings and Zhang (2009), Table 1: columns T, C, D.
/// https://www.cs.york.ac.uk/rts/static/papers/R%3ABurns%3A2009.pdf
/// The synchronous busy period is 988 (Section 4); Section 3.2 accepts EDF.
pub(super) fn burns_table_one() -> Vec<ClosedFormTask> {
    vec![
        task("tau1", 1, 10, 4, 1),
        task("tau2", 2, 50, 50, 2),
        task("tau3", 1, 65, 30, 3),
        task("tau4", 2, 10, 8, 4),
        task("tau5", 1, 20, 20, 5),
        task("tau6", 5, 30, 20, 6),
        task("tau7", 4, 50, 50, 7),
        task("tau8", 13, 100, 100, 8),
        task("tau9", 26, 200, 150, 9),
        task("tau10", 80, 1500, 900, 10),
    ]
}

/// Buttazzo (2005), Section 5.1, Figure 8: C=(4,6,5), T=D=(8,12,20).
/// https://retis.santannapisa.it/~giorgio/paps/2005/rtsj05-rmedf.pdf
/// The paper states utilization 1.25, exactly 5/4.
pub(super) fn buttazzo_overload() -> Vec<ClosedFormTask> {
    vec![
        task("tau1", 4, 8, 8, 1),
        task("tau2", 6, 12, 12, 2),
        task("tau3", 5, 20, 20, 3),
    ]
}
