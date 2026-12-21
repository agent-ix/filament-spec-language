// SPDX-License-Identifier: AGPL-3.0-or-later
//! Fixed-priority response-time analysis (ADR-026 RT-4) and `response`
//! claims.

use ix_trace_rs::implements;

use crate::task_admission::schedule as admission;

use fsl_replay_base::certificate::closed_form::task_set::vocabulary::{
    ClosedFormTask, ScheduleSubject,
};
use fsl_replay_base::proof_result::closed_form_outcome::{
    ClosedFormEvidence, ClosedFormOutcome, MissEvidence, TaskFixpoint,
};

use super::busy_period::{jobs, Jobs, Level, Term};
use super::{Analysed, Pace};
use crate::numbers::Numbers;

/// The level-`i` recurrence of `task` with every budget at its highest.
#[implements("FR-247-AC-1")]
fn level<'a>(
    num: &Numbers<'_>,
    subject: &'a ScheduleSubject,
    task: &'a ClosedFormTask,
) -> Analysed<Level<'a>> {
    Ok(Level {
        own: admission::high_budget(&task.wcet),
        blocking: &task.blocking,
        constant: num.zero()?,
        terms: admission::higher_priority(subject, task)
            .map(|other| Term {
                period: admission::interval(&other.arrival),
                jitter: &other.jitter,
                budget: admission::high_budget(&other.wcet),
            })
            .collect(),
    })
}

/// Analyse each claimed task, highest priority first: the first to pass its
/// bound is the miss.
#[implements("FR-247-AC-1", "FR-247-AC-2")]
pub(super) fn analyse(
    subject: &ScheduleSubject,
    pace: &mut Pace<'_>,
) -> Analysed<ClosedFormOutcome> {
    let num = pace.num;
    let mut fixpoints = Vec::new();
    for task in admission::analysed(subject) {
        match jobs(
            task,
            &level(&num, subject, task)?,
            admission::bound(subject, task),
            pace,
        )? {
            Jobs::Met(jobs) => fixpoints.push(TaskFixpoint {
                task: task.name.clone(),
                jobs,
            }),
            Jobs::Missed { job, iterates } => {
                return Ok(ClosedFormOutcome::Miss(MissEvidence::FixedPriority {
                    task: task.name.clone(),
                    job,
                    iterates,
                }))
            }
        }
    }
    Ok(ClosedFormOutcome::Schedulable(
        ClosedFormEvidence::FixedPoints(fixpoints),
    ))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedulability::test_support::{
        assert_responses, buttazzo_overload, id, n, run, subject, task,
    };
    use filament_checked::model::task::SchedulingPolicy;
    use ix_trace_rs::trace;

    // Buttazzo, Rate Monotonic vs. EDF: Judgment Day (2005), Section 4,
    // Figure 5, p. 12: C=(2,2,2), T=D=(4,8,12), RM priorities.
    // https://retis.santannapisa.it/~giorgio/paps/2005/rtsj05-rmedf.pdf
    // The timeline's worst response times are (2,4,8), not deadlines (4,8,12).
    #[trace("TC-702", "FR-247-AC-6")]
    #[test]
    fn buttazzo_figure_five_has_the_published_response_times() {
        let claim = subject(
            "ButtazzoFigureFive",
            vec![
                task("tau1", 2, 4, 4, 1),
                task("tau2", 2, 8, 8, 2),
                task("tau3", 2, 12, 12, 3),
            ],
            SchedulingPolicy::FixedPriority,
        );
        let outcome = run(&claim);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = outcome
        else {
            panic!("expected published FP acceptance: {outcome:?}");
        };
        assert_responses(&points, &[("tau1", 2), ("tau2", 4), ("tau3", 8)]);
    }

    // Burns, Wellings and Zhang, Combining EDF and FP Scheduling (2009),
    // Table 3, p. 8: (T,C,D,P,R)=(10,1,4,1,1),(50,2,50,3,4),(65,1,30,2,2).
    // https://www.cs.york.ac.uk/rts/static/papers/R%3ABurns%3A2009.pdf
    #[trace("TC-702", "FR-247-AC-7")]
    #[test]
    fn burns_table_three_preserves_each_task_and_priority_response() {
        let claim = subject(
            "BurnsTableThree",
            vec![
                task("tau1", 1, 10, 4, 1),
                task("tau2", 2, 50, 50, 3),
                task("tau3", 1, 65, 30, 2),
            ],
            SchedulingPolicy::FixedPriority,
        );
        let outcome = run(&claim);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(points)) = outcome
        else {
            panic!("expected published FP acceptance: {outcome:?}");
        };
        assert_responses(&points, &[("tau1", 1), ("tau3", 2), ("tau2", 4)]);
    }

    // Buttazzo (2005), Section 5.1/Figure 8, p. 15, U=5/4; fixture citation
    // and literal tasks are in buttazzo_overload(). Task 2's hand working:
    // w0=6; w1=6+ceil(6/8)*4=10; w2=6+ceil(10/8)*4=14 > D2=12.
    #[trace("TC-702", "FR-247-AC-8")]
    #[test]
    fn buttazzo_overload_misses_under_fixed_priority() {
        let claim = subject(
            "ButtazzoOverload",
            buttazzo_overload(),
            SchedulingPolicy::FixedPriority,
        );
        let ClosedFormOutcome::Miss(MissEvidence::FixedPriority {
            task,
            job,
            iterates,
        }) = run(&claim)
        else {
            panic!("the overload must retain its native fixed-priority miss evidence");
        };
        assert_eq!(task, id("tau2"));
        assert_eq!(job, 0);
        assert_eq!(iterates, vec![n(6), n(10), n(14)]);
    }
}
