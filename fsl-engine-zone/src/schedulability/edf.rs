// SPDX-License-Identifier: AGPL-3.0-or-later
//! The EDF processor-demand test with Quick Processor-demand Analysis
//! (ADR-026 RT-5; Baruah, Rosier and Howell; Zhang and Burns).

use ix_trace_rs::implements;

use crate::task_admission::schedule as admission;

use filament_exact::Rational;
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::ScheduleSubject;
use fsl_replay_base::proof_result::closed_form_outcome::{
    ClosedFormEvidence, ClosedFormOutcome, DemandWitness, MissEvidence,
};

use super::arith::{ceil, floor, int, quotient};
use super::{Analysed, Pace};

#[implements("FR-247-AC-1", "FR-247-AC-11")]
fn utilization(subject: &ScheduleSubject) -> Rational {
    subject.task_set().tasks().iter().fold(int(0), |sum, task| {
        sum.add(&quotient(
            admission::high_budget(&task.wcet),
            admission::interval(&task.arrival),
        ))
    })
}

/// `dbf(t) = sum of max(0, floor((t - D) / T) + 1) * C`.
#[implements("FR-247-AC-1")]
fn demand_bound(subject: &ScheduleSubject, t: &Rational) -> Rational {
    subject.task_set().tasks().iter().fold(int(0), |sum, task| {
        let jobs = floor(&quotient(
            &t.sub(&task.deadline),
            admission::interval(&task.arrival),
        ))
        .add(&int(1));
        if jobs > int(0) {
            sum.add(&jobs.mul(admission::high_budget(&task.wcet)))
        } else {
            sum
        }
    })
}

/// The synchronous busy period: the least `w` with
/// `w = sum of ceil(w / T) * C`, which exists when utilization is at most 1.
#[implements("FR-247-AC-10")]
fn busy_period(subject: &ScheduleSubject, pace: &mut Pace<'_>) -> Analysed<Rational> {
    let tasks = subject.task_set().tasks();
    let mut window = tasks.iter().fold(int(0), |sum, task| {
        sum.add(admission::high_budget(&task.wcet))
    });
    loop {
        pace.step()?;
        let next = tasks.iter().fold(int(0), |sum, task| {
            let count = ceil(&quotient(&window, admission::interval(&task.arrival)));
            sum.add(&count.mul(admission::high_budget(&task.wcet)))
        });
        if next == window {
            return Ok(window);
        }
        window = next;
    }
}

/// The greatest absolute deadline strictly below `t`.
#[implements("FR-247-AC-1")]
fn deadline_below(subject: &ScheduleSubject, t: &Rational) -> Option<Rational> {
    subject
        .task_set()
        .tasks()
        .iter()
        .filter(|task| *t > task.deadline)
        .map(|task| {
            let before = ceil(&quotient(
                &t.sub(&task.deadline),
                admission::interval(&task.arrival),
            ))
            .sub(&int(1));
            task.deadline
                .add(&before.mul(admission::interval(&task.arrival)))
        })
        .max()
}

pub(super) fn analyse(
    subject: &ScheduleSubject,
    pace: &mut Pace<'_>,
) -> Analysed<ClosedFormOutcome> {
    let load = utilization(subject);
    if load > int(1) {
        return Ok(ClosedFormOutcome::Miss(MissEvidence::Utilization(load)));
    }
    let length = busy_period(subject, pace)?;
    let shortest = subject
        .task_set()
        .tasks()
        .iter()
        .map(|task| task.deadline.clone())
        .min();
    let mut sequence: Vec<Rational> = Vec::new();
    let mut next = deadline_below(subject, &length);
    while let (Some(t), Some(shortest)) = (next.take(), shortest.as_ref()) {
        pace.step()?;
        let demand = demand_bound(subject, &t);
        if demand > t {
            return Ok(ClosedFormOutcome::Miss(MissEvidence::Edf(DemandWitness {
                t,
                demand,
            })));
        }
        sequence.push(t.clone());
        if demand > *shortest {
            next = if demand < t {
                Some(demand)
            } else {
                deadline_below(subject, &t)
            };
        }
    }
    Ok(ClosedFormOutcome::Schedulable(ClosedFormEvidence::Demand {
        busy_period: length,
        qpa_sequence: sequence,
    }))
}

#[cfg(test)]
mod tests {
    use crate::schedulability::test_support::{
        burns_table_one, buttazzo_overload, n, rational, run, subject,
    };
    use filament_checked::model::task::SchedulingPolicy;
    use fsl_replay_base::proof_result::closed_form_outcome::{
        ClosedFormEvidence, ClosedFormOutcome, MissEvidence,
    };
    use ix_trace_rs::trace;

    // Burns, Wellings and Zhang (2009), Table 1, Section 3.2 (all-EDF
    // acceptance) and Section 4 (LB=988); literal rows are in burns_table_one().
    // https://www.cs.york.ac.uk/rts/static/papers/R%3ABurns%3A2009.pdf
    // Table 4's sequence is hybrid EDF/FP, so it is not a pure-EDF oracle.
    #[trace("TC-702", "FR-247-AC-10")]
    #[test]
    fn burns_table_one_is_edf_schedulable_with_published_horizon() {
        let claim = subject("BurnsTableOne", burns_table_one(), SchedulingPolicy::Edf);
        let outcome = run(&claim);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::Demand {
            busy_period,
            qpa_sequence,
        }) = outcome
        else {
            panic!("expected published EDF acceptance: {outcome:?}");
        };
        assert_eq!(busy_period, n(988));
        assert!(!qpa_sequence.is_empty(), "exercise the demand test");
        assert!(qpa_sequence.iter().all(|point| point <= &n(988)));
    }

    // Buttazzo (2005), Section 5.1/Figure 8, p. 15: published U=1.25=5/4.
    // https://retis.santannapisa.it/~giorgio/paps/2005/rtsj05-rmedf.pdf
    // (C,T=D)=(4,8),(6,12),(5,20), literal rows in buttazzo_overload().
    #[trace("TC-702", "FR-247-AC-11")]
    #[test]
    fn buttazzo_overload_is_rejected_by_edf_with_exact_utilization() {
        let claim = subject(
            "ButtazzoOverload",
            buttazzo_overload(),
            SchedulingPolicy::Edf,
        );
        let ClosedFormOutcome::Miss(MissEvidence::Utilization(utilization)) = run(&claim) else {
            panic!("the overload must retain its native utilization miss evidence");
        };
        assert_eq!(utilization, rational(5, 4));
    }
}
