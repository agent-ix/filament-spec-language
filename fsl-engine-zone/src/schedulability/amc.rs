// SPDX-License-Identifier: AGPL-3.0-or-later
//! AMC-rtb (ADR-026 RT-6; Baruah, Burns and Davis).

use ix_trace_rs::implements;

use crate::numbers::Numbers;
use crate::task_admission::schedule as admission;

use filament_checked::model::task::Criticality;
use filament_exact::{Identifier, Rational};
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::{
    ClosedFormTask, ScheduleSubject,
};
use fsl_replay_base::proof_result::closed_form_outcome::{
    AmcEvidence, ClosedFormEvidence, ClosedFormOutcome, HighModeMiss, MissEvidence, TaskFixpoint,
};

use super::arith::ceil_quotient;
use super::busy_period::{jobs, Jobs, Level, Term};
use super::{Analysed, Pace};

/// Low mode: every budget is `C(LO)`.
#[implements("FR-247-AC-3")]
fn low_level<'a>(
    num: &Numbers<'_>,
    subject: &'a ScheduleSubject,
    task: &'a ClosedFormTask,
) -> Analysed<Level<'a>> {
    Ok(Level {
        own: admission::low_budget(&task.wcet),
        blocking: &task.blocking,
        constant: num.zero()?,
        terms: admission::higher_priority(subject, task)
            .map(|other| Term {
                period: admission::interval(&other.arrival),
                jitter: &other.jitter,
                budget: admission::low_budget(&other.wcet),
            })
            .collect(),
    })
}

/// High mode of a `HI` task: `C(HI)` over higher-priority `HI` tasks, and
/// higher-priority `LO` tasks charged only up to `low_response`, the task's
/// low-mode response time.
#[implements("FR-247-AC-3")]
fn high_level<'a>(
    num: &Numbers<'_>,
    subject: &'a ScheduleSubject,
    task: &'a ClosedFormTask,
    low_response: &Rational,
) -> Analysed<Level<'a>> {
    let mut constant = num.zero()?;
    let mut terms = Vec::new();
    for other in admission::higher_priority(subject, task) {
        match other.criticality {
            Criticality::Hi => terms.push(Term {
                period: admission::interval(&other.arrival),
                jitter: &other.jitter,
                budget: admission::high_budget(&other.wcet),
            }),
            Criticality::Lo => {
                let count = ceil_quotient(
                    num,
                    &num.add(low_response, &other.jitter)?,
                    admission::interval(&other.arrival),
                )?;
                constant = num.add(
                    &constant,
                    &num.mul(&count, admission::low_budget(&other.wcet))?,
                )?;
            }
        }
    }
    Ok(Level {
        own: admission::high_budget(&task.wcet),
        blocking: &task.blocking,
        constant,
        terms,
    })
}

#[implements("FR-247-AC-3")]
pub(super) fn analyse(
    subject: &ScheduleSubject,
    pace: &mut Pace<'_>,
) -> Analysed<ClosedFormOutcome> {
    let num = pace.num;
    let mut low = Vec::new();
    let mut low_responses: Vec<(&Identifier, Rational)> = Vec::new();
    for task in admission::by_priority(subject) {
        match jobs(
            task,
            &low_level(&num, subject, task)?,
            &task.deadline,
            pace,
        )? {
            Jobs::Met(jobs) => {
                if let Some(fixpoint) = jobs.first().and_then(|job| job.last()) {
                    low_responses.push((&task.name, num.copy(fixpoint)?));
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
    for task in admission::by_priority(subject)
        .into_iter()
        .filter(|task| task.criticality == Criticality::Hi)
    {
        let low_response = match low_responses.iter().find(|(name, _)| **name == task.name) {
            Some((_, response)) => num.copy(response)?,
            None => num.zero()?,
        };
        match jobs(
            task,
            &high_level(&num, subject, task, &low_response)?,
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
    use filament_checked::model::task::{Arrival, SchedulingPolicy, Wcet};
    use ix_trace_rs::trace;

    fn hi_task(
        name: &str,
        lo: i64,
        hi: i64,
        period: i64,
        deadline: i64,
        priority: u64,
    ) -> ClosedFormTask {
        ClosedFormTask {
            wcet: Wcet::Dual {
                lo: n(lo),
                hi: n(hi),
            },
            criticality: Criticality::Hi,
            ..task(name, lo, period, deadline, priority)
        }
    }

    fn sporadic(tasks: Vec<ClosedFormTask>) -> Vec<ClosedFormTask> {
        tasks
            .into_iter()
            .map(|task| ClosedFormTask {
                arrival: Arrival::Sporadic {
                    min_interarrival: crate::zone_check::test_exec::numbers()
                        .copy(admission::interval(&task.arrival))
                        .expect("copy"),
                },
                ..task
            })
            .collect()
    }

    // Bate, Burns and Davis, A Bailout Protocol for Mixed Criticality Systems
    // (ECRTS 2015), Section IV's unnumbered four-task table, PDF p. 4:
    // https://www-users.york.ac.uk/~rd17/papers/BailoutECRTS2015.pdf
    // (criticality,CLO,CHI,T,D), in descending priority:
    // (LO,8,-,24,12),(LO,4,-,26,12),(HI,4,10,48,24),(HI,8,8,32,32).
    // Published AMC-rtb acceptance, low R=(8,12,16,24), high R=(22,30).
    #[trace("TC-702", "FR-247-AC-12")]
    #[test]
    fn bate_burns_davis_bailout_example_has_published_amc_bounds() {
        let claim = subject(
            "BateBailoutExample",
            sporadic(vec![
                task("tau1", 8, 24, 12, 1),
                task("tau2", 4, 26, 12, 2),
                hi_task("tau3", 4, 10, 48, 24, 3),
                hi_task("tau4", 8, 8, 32, 32, 4),
            ]),
            SchedulingPolicy::Amc,
        );
        let outcome = run(&claim);
        let ClosedFormOutcome::Schedulable(ClosedFormEvidence::Amc(evidence)) = outcome else {
            panic!("expected published AMC-rtb acceptance: {outcome:?}");
        };
        assert_responses(
            &evidence.low,
            &[("tau1", 8), ("tau2", 12), ("tau3", 16), ("tau4", 24)],
        );
        assert_responses(&evidence.high, &[("tau3", 22), ("tau4", 30)]);
        assert_eq!(evidence.failing, None);
    }

    // Bate, Burns and Davis, RTAS 2022, Appendix A, pp. 12-13 of the PDF:
    // https://eprints.whiterose.ac.uk/186541/1/AMCR_RTAS.pdf
    // (criticality,CLO,CHI,T,D): (LO,1,-,2,2),(HI,1,5,10,10),(HI,4,4,100,18).
    // Published R3LO=10, R2HI=6, AMC-rtb R3HI=19>D3=18. This feasible set
    // fails the sufficient test; it is not a proven deadline miss.
    // Prefix low responses: R1=1, R2=1+ceil(2/2)*1=2. High task 3's working:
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
