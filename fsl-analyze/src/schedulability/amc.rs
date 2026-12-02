// SPDX-License-Identifier: AGPL-3.0-or-later
//! AMC-rtb (ADR-026 RT-6; Baruah, Burns and Davis).

use filament_exact::{Identifier, Rational};
use fsl_replay::{
    AmcEvidence, ClosedFormEvidence, ClosedFormOutcome, Criticality, HighModeMiss, MissEvidence,
    ScheduleSubject, Task, TaskFixpoint,
};

use super::arith::{ceil, int, quotient};
use super::busy_period::{jobs, Jobs, Level, Term};
use super::{Analysed, Pace};

/// Low mode: every budget is `C(LO)`.
fn low_level<'a>(subject: &'a ScheduleSubject, task: &'a Task) -> Level<'a> {
    Level {
        own: task.wcet.lo(),
        blocking: &task.blocking,
        constant: int(0),
        terms: subject
            .higher_priority(task)
            .map(|other| Term {
                period: other.arrival.interval(),
                jitter: &other.jitter,
                budget: other.wcet.lo(),
            })
            .collect(),
    }
}

/// High mode of a `HI` task: `C(HI)` over higher-priority `HI` tasks, and
/// higher-priority `LO` tasks charged only up to `low_response`, the task's
/// low-mode response time.
fn high_level<'a>(
    subject: &'a ScheduleSubject,
    task: &'a Task,
    low_response: &Rational,
) -> Level<'a> {
    let mut constant = int(0);
    let mut terms = Vec::new();
    for other in subject.higher_priority(task) {
        match other.criticality {
            Criticality::Hi => terms.push(Term {
                period: other.arrival.interval(),
                jitter: &other.jitter,
                budget: other.wcet.hi(),
            }),
            Criticality::Lo => {
                let count = ceil(&quotient(
                    &low_response.add(&other.jitter),
                    other.arrival.interval(),
                ));
                constant = constant.add(&count.mul(other.wcet.lo()));
            }
        }
    }
    Level {
        own: task.wcet.hi(),
        blocking: &task.blocking,
        constant,
        terms,
    }
}

pub(super) fn analyse(
    subject: &ScheduleSubject,
    pace: &mut Pace<'_>,
) -> Analysed<ClosedFormOutcome> {
    let mut low = Vec::new();
    let mut low_responses: Vec<(&Identifier, Rational)> = Vec::new();
    for task in subject.by_priority() {
        match jobs(task, &low_level(subject, task), &task.deadline, pace)? {
            Jobs::Met(jobs) => {
                if let Some(fixpoint) = jobs.first().and_then(|job| job.last()) {
                    low_responses.push((&task.name, fixpoint.clone()));
                }
                low.push(TaskFixpoint {
                    task: task.name.clone(),
                    jobs,
                });
            }
            Jobs::Missed { job, iterates } => {
                return Ok(ClosedFormOutcome::Miss(MissEvidence::FixedPriority {
                    task: task.name.clone(),
                    job,
                    iterates,
                }))
            }
        }
    }
    let mut high = Vec::new();
    for task in subject
        .by_priority()
        .into_iter()
        .filter(|task| task.criticality == Criticality::Hi)
    {
        let low_response = low_responses
            .iter()
            .find(|(name, _)| **name == task.name)
            .map_or_else(|| int(0), |(_, response)| response.clone());
        match jobs(
            task,
            &high_level(subject, task, &low_response),
            &task.deadline,
            pace,
        )? {
            Jobs::Met(jobs) => high.push(TaskFixpoint {
                task: task.name.clone(),
                jobs,
            }),
            Jobs::Missed { iterates, .. } => {
                return Ok(ClosedFormOutcome::SufficientTestFailed(
                    ClosedFormEvidence::Amc(AmcEvidence {
                        low,
                        high,
                        failing: Some(HighModeMiss {
                            task: task.name.clone(),
                            iterates,
                        }),
                    }),
                ))
            }
        }
    }
    Ok(ClosedFormOutcome::Schedulable(ClosedFormEvidence::Amc(
        AmcEvidence {
            low,
            high,
            failing: None,
        },
    )))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedulability::test_support::{assert_responses, id, n, run, subject, task};
    use fsl_replay::{Arrival, SchedulingPolicy, Wcet};
    use ix_trace_rs::trace;

    fn hi_task(name: &str, lo: i64, hi: i64, period: i64, deadline: i64, priority: u64) -> Task {
        Task {
            wcet: Wcet::Dual {
                lo: n(lo),
                hi: n(hi),
            },
            criticality: Criticality::Hi,
            ..task(name, lo, period, deadline, priority)
        }
    }

    fn sporadic(tasks: Vec<Task>) -> Vec<Task> {
        tasks
            .into_iter()
            .map(|task| Task {
                arrival: Arrival::Sporadic {
                    min_interarrival: task.arrival.interval().clone(),
                },
                ..task
            })
            .collect()
    }

    // Baruah, Burns and Davis, RTSS 2011, Example 2 modified in Section IV:
    // https://www-users.york.ac.uk/~rd17/papers/MC_RTSS2011.pdf
    // (criticality,CLO,CHI,T=D): (LO,1,-,2),(HI,1,5,10),(HI,20,20,100).
    // Published low R=(1,2,50); Section IV.B Eq. 7 gives AMC-rtb R3*=85.
    // R2*=6 for the identical prefix is published in Bate/Burns/Davis (2022),
    // Appendix A, https://eprints.whiterose.ac.uk/186541/1/AMCR_RTAS.pdf .
    // It includes LO carry-in: 5+ceil(2/2)*1=6, unlike steady-high-mode R2=5.
    #[trace("TC-702", "FR-247-AC-12")]
    #[test]
    fn baruah_burns_davis_example_two_has_amc_rtb_bound_85() {
        let claim = subject(
            "BaruahExampleTwo",
            sporadic(vec![
                task("tau1", 1, 2, 2, 1),
                hi_task("tau2", 1, 5, 10, 10, 2),
                hi_task("tau3", 20, 20, 100, 100, 3),
            ]),
            SchedulingPolicy::Amc,
        );
        let outcome = run(&claim);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::Amc(evidence)) = outcome else {
            panic!("expected published AMC-rtb acceptance: {outcome:?}");
        };
        assert_responses(&evidence.low, &[("tau1", 1), ("tau2", 2), ("tau3", 50)]);
        assert_responses(&evidence.high, &[("tau2", 6), ("tau3", 85)]);
        assert_eq!(evidence.failing, None);
    }

    // Bate, Burns and Davis, RTAS 2022, Appendix A, pp. 12-13 of the PDF:
    // https://eprints.whiterose.ac.uk/186541/1/AMCR_RTAS.pdf
    // (criticality,CLO,CHI,T,D): (LO,1,-,2,2),(HI,1,5,10,10),(HI,4,4,100,18).
    // Published R3LO=10, R2HI=6, AMC-rtb R3HI=19>D3=18. This feasible set
    // fails the sufficient test; it is not a proven deadline miss.
    // R1LO=1/R2LO=2 share the 2011 prefix above. High task 3's working:
    // LO carry=ceil(10/2)*1=5; w0=4+5=9; w1=9+ceil(9/10)*5=14;
    // w2=9+ceil(14/10)*5=19, the first iterate beyond deadline 18.
    #[trace("TC-702", "FR-247-AC-13")]
    #[test]
    fn bate_burns_davis_appendix_a_conservatively_rejects_bound_19() {
        let claim = subject(
            "BateAppendixA",
            sporadic(vec![
                task("tau1", 1, 2, 2, 1),
                hi_task("tau2", 1, 5, 10, 10, 2),
                hi_task("tau3", 4, 4, 100, 18, 3),
            ]),
            SchedulingPolicy::Amc,
        );
        let outcome = run(&claim);
        let ClosedFormOutcome::SufficientTestFailed(ClosedFormEvidence::Amc(evidence)) = outcome
        else {
            panic!("expected conservative AMC-rtb failure, not Miss: {outcome:?}");
        };
        assert_responses(&evidence.low, &[("tau1", 1), ("tau2", 2), ("tau3", 10)]);
        assert_responses(&evidence.high, &[("tau2", 6)]);
        assert_eq!(
            evidence.failing,
            Some(HighModeMiss {
                task: id("tau3"),
                iterates: vec![n(9), n(14), n(19)],
            })
        );
    }
}
