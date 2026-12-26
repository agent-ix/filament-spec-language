// SPDX-License-Identifier: AGPL-3.0-or-later
//! The fixed-priority recurrence over the jobs of a task's level-`i` busy
//! period (ADR-026 RT-4), shared by fixed priority and both AMC modes.

use ix_trace_rs::implements;

use crate::numbers::Numbers;
use crate::task_admission::schedule as admission;

use filament_exact::Rational;
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::ClosedFormTask;
use fsl_replay_base::proof_result::closed_form_outcome::JobIterates;

use super::arith::ceil_quotient;
use super::{Analysed, Pace};

/// One higher-priority task's term: `ceil((w + J) / T) * C`.
pub(super) struct Term<'a> {
    pub(super) period: &'a Rational,
    pub(super) jitter: &'a Rational,
    pub(super) budget: &'a Rational,
}

/// What a task's recurrence is built from. The window of job `q` is
/// `(q + 1) * own + blocking + constant + sum of its terms`.
pub(super) struct Level<'a> {
    pub(super) own: &'a Rational,
    pub(super) blocking: &'a Rational,
    pub(super) constant: Rational,
    pub(super) terms: Vec<Term<'a>>,
}

impl Level<'_> {
    fn start(&self, num: &Numbers<'_>, job: u64) -> Analysed<Rational> {
        let jobs = num.add(&num.count(job)?, &num.one()?)?;
        let own = num.mul(&jobs, self.own)?;
        let blocked = num.add(&own, self.blocking)?;
        Ok(num.add(&blocked, &self.constant)?)
    }

    fn step(&self, num: &Numbers<'_>, job: u64, window: &Rational) -> Analysed<Rational> {
        let mut sum = self.start(num, job)?;
        for term in &self.terms {
            let count = ceil_quotient(num, &num.add(window, term.jitter)?, term.period)?;
            sum = num.add(&sum, &num.mul(&count, term.budget)?)?;
        }
        Ok(sum)
    }
}

/// How a task's jobs ended.
pub(super) enum Jobs {
    /// Every job of the busy period met `bound`.
    Met(Vec<JobIterates>),
    /// Job `job` passed `bound`, with the iterates up to the first that did.
    Missed { job: u64, iterates: Vec<Rational> },
}

/// Iterate each job of `task`'s busy period until the busy period closes or
/// a job's response time `w + J - q * T` passes `bound`.
#[implements("FR-247-AC-5", "FR-247-AC-9")]
pub(super) fn jobs(
    task: &ClosedFormTask,
    level: &Level<'_>,
    bound: &Rational,
    pace: &mut Pace<'_>,
) -> Analysed<Jobs> {
    let num = pace.num;
    let period = admission::interval(&task.arrival);
    let mut met = Vec::new();
    for job in 0_u64.. {
        let shift = num.sub(&task.jitter, &num.mul(&num.count(job)?, period)?)?;
        let mut window = level.start(&num, job)?;
        let mut iterates = vec![num.copy(&window)?];
        loop {
            pace.step()?;
            if num.greater(&num.add(&window, &shift)?, bound)? {
                return Ok(Jobs::Missed { job, iterates });
            }
            let next = level.step(&num, job, &window)?;
            iterates.push(num.copy(&next)?);
            if next == window {
                break;
            }
            window = next;
        }
        // The next job is released at (q + 1) * T - J; the busy period
        // stays open while this job completes after that.
        let released = num.sub(
            &num.mul(&num.add(&num.count(job)?, &num.one()?)?, period)?,
            &task.jitter,
        )?;
        let open = num.greater(&window, &released)?;
        met.push(JobIterates(iterates));
        if !open {
            break;
        }
    }
    Ok(Jobs::Met(met))
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::schedulability::test_support::{burns_table_one, n};
    use filament_exact::Cancel;
    use ix_trace_rs::trace;

    // Burns, Wellings and Zhang (2009), Table 1 and Section 4, p. 8:
    // https://www.cs.york.ac.uk/rts/static/papers/R%3ABurns%3A2009.pdf
    // Published synchronous busy period LB=988 for the ten literal tasks.
    // tau10 contributes C=80 once: LB<T10=1500; the other nine recur.
    // Bound 1500 measures the window; it does not assert FP meets D10=900.
    #[trace("TC-702", "FR-247-AC-9")]
    #[test]
    fn burns_ten_task_synchronous_busy_period_is_988() {
        let tasks = burns_table_one();
        let (own, others) = tasks.split_last().expect("ten literal tasks");
        let level = Level {
            own: admission::high_budget(&own.wcet),
            blocking: &own.blocking,
            constant: n(0),
            terms: others
                .iter()
                .map(|other| Term {
                    period: admission::interval(&other.arrival),
                    jitter: &other.jitter,
                    budget: admission::high_budget(&other.wcet),
                })
                .collect(),
        };
        let bounds = crate::zone_check::test_exec::bounds(Cancel::new());
        let exec =
            fsl_foundation::exec::Exec::route_root(&bounds, crate::zone_check::test_exec::owner());
        let mut pace = Pace::new(&exec, super::super::DEFAULT_MAX_DEMAND_POINTS);
        let Ok(Jobs::Met(windows)) = jobs(own, &level, &n(1500), &mut pace) else {
            panic!("published busy window must close below the measurement bound");
        };
        assert_eq!(windows.len(), 1);
        assert_eq!(windows[0].last(), Some(&n(988)));
    }
}
