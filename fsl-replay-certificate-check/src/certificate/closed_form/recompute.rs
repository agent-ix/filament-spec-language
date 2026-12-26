// SPDX-License-Identifier: AGPL-3.0-or-later
//! The closed-form checker's recomputation (ADR-026 RT-7, FR-248): every
//! fixpoint, iterate, utilization and demand point of an EN-7 outcome is
//! recomputed here, in exact rationals, from the task set. The code is the
//! checker's own and calls nothing of `fsl-engine-zone` (ADR-026 CF-6): it
//! verifies stated evidence step by step and never searches, so its work is
//! linear in the evidence, except that a miss for a job `q > 0` also
//! computes the completion of each earlier job.
//!
//! A chain of iterates is the least fixpoint exactly when it starts at the
//! recurrence's start and each entry is the recurrence applied to the one
//! before, because the recurrence is monotone: so "that no smaller value
//! satisfies it" is the chain check, not a second search.

use filament_exact::{Identifier, Integer, IntegerArithmetic, Rational, RationalArithmetic, Stop};
use fsl_eval::context::EvalContext;
use fsl_foundation::stop_record::{NotAStop, StopRecord};
use ix_trace_rs::implements;

use crate::certificate::closed_form::task_set::{
    analysed, analysis, bound, by_priority, higher_priority, ArrivalInterval, ClosedFormTask,
    ScheduleSubject, WcetBudgets,
};
use crate::certificate::exact_ops::{self, Route};
use filament_checked::model::task::Criticality;
use fsl_replay_base::proof_result::claim_forms::ClosedFormAnalysis;
use fsl_replay_base::proof_result::closed_form_outcome::{
    AmcEvidence, ClosedFormEvidence, ClosedFormOutcome, DemandWitness, HighModeMiss, MissEvidence,
    TaskFixpoint,
};

/// Why the checker disagrees with an outcome (FR-248): the first stated
/// fact that recomputation does not reproduce.
#[derive(Debug, Eq, PartialEq)]
pub enum ClosedFormDisagreement {
    /// The outcome's evidence is of another analysis than the claim names.
    Shape,
    /// The evidence names a task the analysis does not cover, names one
    /// twice, or omits one.
    Coverage {
        /// The task.
        task: Identifier,
    },
    /// A stated iterate is not the recurrence's start or step.
    Iterate {
        /// The task.
        task: Identifier,
        /// The job.
        job: u64,
        /// The position among the job's iterates.
        index: usize,
    },
    /// A satisfied job's iterates do not end in a repeated fixpoint.
    NotFixpoint {
        /// The task.
        task: Identifier,
        /// The job.
        job: u64,
    },
    /// A satisfied job's response time exceeds its bound.
    OverBound {
        /// The task.
        task: Identifier,
        /// The job.
        job: u64,
    },
    /// Job `job` closes the level-`i` busy period, so a later job lies past
    /// it.
    BusyPeriodClosed {
        /// The task.
        task: Identifier,
        /// The first job whose completion does not exceed the next release.
        job: u64,
    },
    /// The last job stated for a satisfied task keeps the busy period open.
    BusyPeriodOpen {
        /// The task.
        task: Identifier,
        /// The last stated job.
        job: u64,
    },
    /// A miss's iterates do not end at the first response time past the
    /// bound.
    MissBound {
        /// The task.
        task: Identifier,
        /// The job.
        job: u64,
    },
    /// A failing high-mode criterion names a task that is not `HI`.
    NotHighCriticality {
        /// The task.
        task: Identifier,
    },
    /// The stated utilization is not the task set's, or is not above 1
    /// where a miss says so, or is above 1 where a schedule says not.
    Utilization,
    /// The stated busy-period length is not the synchronous busy period's.
    BusyPeriodLength,
    /// QPA's check sequence is not the one the stepping rule gives.
    QpaSequence {
        /// The position in the sequence.
        index: usize,
    },
    /// `dbf(t)` exceeds `t` at a point a schedule checks, or does not at
    /// the point a miss names.
    Demand {
        /// The point.
        t: Rational,
    },
}

/// The checker's answer on an outcome (FR-248).
#[derive(Debug, Eq, PartialEq)]
pub enum ClosedFormCheck {
    /// Recomputation reproduces the outcome. A [`ClosedFormOutcome::Stopped`]
    /// holds no evidence and agrees trivially.
    Agrees,
    /// Recomputation does not reproduce the outcome.
    Disagrees(ClosedFormDisagreement),
    /// The route stopped the check (cancel, deadline or a bound); it
    /// establishes nothing about the outcome.
    Stopped(Box<StopRecord>),
    /// The kernel ended the recomputation on a semantic refusal or a
    /// physical allocation or capacity failure, which has no stop record;
    /// it establishes nothing about the outcome.
    Kernel(Stop),
}

enum Halt {
    Disagree(Box<ClosedFormDisagreement>),
    Stopped(Box<StopRecord>),
    Kernel(Stop),
}

impl From<ClosedFormDisagreement> for Halt {
    fn from(disagreement: ClosedFormDisagreement) -> Self {
        Self::Disagree(Box::new(disagreement))
    }
}

type Checked<T> = Result<T, Halt>;

/// Recompute `outcome`'s evidence from `subject` in exact rationals. The
/// layer-6 entry `check_closed_form` reads `subject` from the recompiled
/// package; this is its recomputation.
#[implements("FR-248-AC-1", "FR-248-AC-2", "FR-248-AC-3")]
pub(crate) fn recompute(
    subject: &ScheduleSubject,
    outcome: &ClosedFormOutcome,
    exec: &EvalContext<'_>,
) -> ClosedFormCheck {
    match verify(subject, outcome, exec) {
        Ok(()) => ClosedFormCheck::Agrees,
        Err(Halt::Disagree(disagreement)) => ClosedFormCheck::Disagrees(*disagreement),
        Err(Halt::Stopped(record)) => ClosedFormCheck::Stopped(record),
        Err(Halt::Kernel(stop)) => ClosedFormCheck::Kernel(stop),
    }
}

fn verify(
    subject: &ScheduleSubject,
    outcome: &ClosedFormOutcome,
    exec: &EvalContext<'_>,
) -> Checked<()> {
    let analysis = analysis(subject);
    match (outcome, analysis) {
        (ClosedFormOutcome::Stopped(..) | ClosedFormOutcome::StoppedShared(..), _) => Ok(()),
        (
            ClosedFormOutcome::Schedulable(ClosedFormEvidence::FixedPoints(listed)),
            ClosedFormAnalysis::FixedPriorityRta,
        ) => fixpoints(subject, listed, Mode::Plain, &[], exec).map(|_| ()),
        (
            ClosedFormOutcome::Schedulable(ClosedFormEvidence::Demand {
                busy_period,
                qpa_sequence,
            }),
            ClosedFormAnalysis::EdfQpa,
        ) => demand(subject, busy_period, qpa_sequence, exec),
        (
            ClosedFormOutcome::Schedulable(ClosedFormEvidence::Amc(AmcEvidence {
                low,
                high,
                failing: None,
            })),
            ClosedFormAnalysis::AmcRtb,
        ) => amc(subject, low, high, None, exec),
        (
            ClosedFormOutcome::SufficientTestFailed(ClosedFormEvidence::Amc(AmcEvidence {
                low,
                high,
                failing: Some(failing),
            })),
            ClosedFormAnalysis::AmcRtb,
        ) => amc(subject, low, high, Some(failing), exec),
        (
            ClosedFormOutcome::Miss(MissEvidence::FixedPriority {
                task,
                job,
                iterates,
            }),
            ClosedFormAnalysis::FixedPriorityRta | ClosedFormAnalysis::AmcRtb,
        ) => fixed_priority_miss(subject, task, *job, iterates, exec),
        (
            ClosedFormOutcome::Miss(MissEvidence::Utilization(stated)),
            ClosedFormAnalysis::EdfQpa,
        ) => {
            let actual = utilization(subject, exec)?;
            if actual == *stated && greater(&actual, &int(1, exec)?, exec)? {
                Ok(())
            } else {
                Err(ClosedFormDisagreement::Utilization.into())
            }
        }
        (
            ClosedFormOutcome::Miss(MissEvidence::Edf(DemandWitness { t, demand })),
            ClosedFormAnalysis::EdfQpa,
        ) => {
            if demand_bound(subject, t, exec)? == *demand
                && greater(demand, t, exec)?
                && greater(t, &int(0, exec)?, exec)?
            {
                Ok(())
            } else {
                Err(ClosedFormDisagreement::Demand { t: copy(t, exec)? }.into())
            }
        }
        (
            ClosedFormOutcome::Schedulable(_)
            | ClosedFormOutcome::Miss(_)
            | ClosedFormOutcome::SufficientTestFailed(_),
            _,
        ) => Err(ClosedFormDisagreement::Shape.into()),
    }
}

fn poll(exec: &EvalContext<'_>) -> Checked<()> {
    exec.poll().map_err(Halt::Stopped)
}

/// A kernel stop, carried unchanged: as the route's stop record when it has
/// one, else as the stop itself.
fn halt(exec: &EvalContext<'_>, stop: Stop) -> Halt {
    match exec.route().stop_record(stop) {
        Ok(record) => Halt::Stopped(record),
        Err(NotAStop(stop)) => Halt::Kernel(stop),
    }
}

/// `result`, its stop carried as a [`Halt`].
fn kernel<T>(exec: &EvalContext<'_>, result: Result<T, Stop>) -> Checked<T> {
    result.map_err(|stop| halt(exec, stop))
}

fn int(value: u64, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(exec, exact_ops::whole(&Integer::from(value), exec))
}

fn add(left: &Rational, right: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(
        exec,
        exact_ops::rational(RationalArithmetic::Add(left, right), exec),
    )
}

fn sub(left: &Rational, right: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(
        exec,
        exact_ops::rational(RationalArithmetic::Subtract(left, right), exec),
    )
}

fn mul(left: &Rational, right: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(
        exec,
        exact_ops::rational(RationalArithmetic::Multiply(left, right), exec),
    )
}

fn copy(value: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(exec, exact_ops::copy_rational(value, exec))
}

/// Whether `left > right`.
fn greater(left: &Rational, right: &Rational, exec: &EvalContext<'_>) -> Checked<bool> {
    Ok(kernel(exec, exact_ops::order(left, right, exec))?.is_gt())
}

/// Whether `left < right`.
fn less(left: &Rational, right: &Rational, exec: &EvalContext<'_>) -> Checked<bool> {
    Ok(kernel(exec, exact_ops::order(left, right, exec))?.is_lt())
}

fn ceil(value: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(exec, ceil_of(value, exec))
}

fn floor(value: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
    kernel(exec, floor_of(value, exec))
}

fn ratio_or_zero(
    numerator: &Rational,
    denominator: &Rational,
    exec: &EvalContext<'_>,
) -> Checked<Rational> {
    kernel(exec, ratio_or_zero_of(numerator, denominator, exec))
}

/// Integer division of the bounded machine-integer Kani model.
#[cfg(kani)]
trait PositiveDivision: Sized {
    fn floor_by_positive(&self, denominator: &Self) -> Self;
    fn ceil_by_positive(&self, denominator: &Self) -> Self;
}

#[cfg(kani)]
impl PositiveDivision for i64 {
    fn floor_by_positive(&self, denominator: &Self) -> Self {
        let quotient = self / denominator;
        let remainder = self % denominator;
        quotient - if remainder != 0 && *self < 0 { 1 } else { 0 }
    }

    fn ceil_by_positive(&self, denominator: &Self) -> Self {
        let quotient = self / denominator;
        let remainder = self % denominator;
        quotient + if remainder != 0 && *self > 0 { 1 } else { 0 }
    }
}

/// The least integer at or above `value`; a rational's denominator is
/// positive.
#[implements("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
fn ceil_of(value: &Rational, route: &(impl Route + ?Sized)) -> Result<Rational, Stop> {
    let (quotient, remainder) =
        exact_ops::floor_div_mod(value.numerator(), value.denominator(), route)?;
    if remainder.is_zero() {
        exact_ops::whole(&quotient, route)
    } else {
        let above = exact_ops::integer(IntegerArithmetic::Add(&quotient, &Integer::one()), route)?;
        exact_ops::whole(&above, route)
    }
}

/// The greatest integer at or below `value`.
#[implements("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
fn floor_of(value: &Rational, route: &(impl Route + ?Sized)) -> Result<Rational, Stop> {
    let (quotient, _) = exact_ops::floor_div_mod(value.numerator(), value.denominator(), route)?;
    exact_ops::whole(&quotient, route)
}

/// `numerator / denominator`, or `None` for a zero denominator.
fn ratio_of(
    numerator: &Rational,
    denominator: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<Option<Rational>, Stop> {
    if denominator.numerator().is_zero() {
        return Ok(None);
    }
    exact_ops::rational(RationalArithmetic::Divide(numerator, denominator), route).map(Some)
}

/// A period is positive by admission, so the division always has a value.
fn ratio_or_zero_of(
    numerator: &Rational,
    denominator: &Rational,
    route: &(impl Route + ?Sized),
) -> Result<Rational, Stop> {
    match ratio_of(numerator, denominator, route)? {
        Some(ratio) => Ok(ratio),
        None => exact_ops::whole(&Integer::zero(), route),
    }
}

/// How a task's recurrence is built (ADR-026 RT-4, RT-6).
#[derive(Clone, Copy)]
enum Mode {
    /// Fixed priority: every budget is the task's highest.
    Plain,
    /// AMC-rtb low mode: `C(LO)` throughout.
    Low,
    /// AMC-rtb high mode for a `HI` task.
    High,
}

/// One higher-priority task's term of a recurrence.
struct Interferer<'a> {
    period: &'a Rational,
    jitter: &'a Rational,
    budget: &'a Rational,
}

/// `w = base + sum over varying of ceil((w + J) / T) * C`.
struct Recurrence<'a> {
    base: Rational,
    varying: Vec<Interferer<'a>>,
}

impl Recurrence<'_> {
    #[implements("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn step(&self, window: &Rational, exec: &EvalContext<'_>) -> Checked<Rational> {
        kernel(
            exec,
            recurrence_step(
                &self.base,
                window,
                self.varying
                    .iter()
                    .map(|term| (term.jitter, term.period, term.budget)),
                exec,
            ),
        )
    }
}

/// The arithmetic of a recurrence step, each operation admitted against the
/// caller's route: exact rationals for the checker, a machine integer only
/// in the Kani harnesses.
trait RecurrenceTerm: Sized {
    fn add(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    fn ceil_ratio(&self, denominator: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    fn mul(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;
    fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop>;

    #[implements("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn term(
        window: &Self,
        jitter: &Self,
        period: &Self,
        budget: &Self,
        route: &(impl Route + ?Sized),
    ) -> Result<Self, Stop> {
        window
            .add(jitter, route)?
            .ceil_ratio(period, route)?
            .mul(budget, route)
    }
}

impl RecurrenceTerm for Rational {
    fn add(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::rational(RationalArithmetic::Add(self, other), route)
    }

    fn ceil_ratio(&self, denominator: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        ceil_of(&ratio_or_zero_of(self, denominator, route)?, route)
    }

    fn mul(&self, other: &Self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::rational(RationalArithmetic::Multiply(self, other), route)
    }

    fn copy(&self, route: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        exact_ops::copy_rational(self, route)
    }
}

#[cfg(kani)]
impl RecurrenceTerm for i64 {
    fn add(&self, other: &Self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self + other)
    }

    fn ceil_ratio(&self, denominator: &Self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self.ceil_by_positive(denominator))
    }

    fn mul(&self, other: &Self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(self * other)
    }

    fn copy(&self, _: &(impl Route + ?Sized)) -> Result<Self, Stop> {
        Ok(*self)
    }
}

#[implements("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
fn recurrence_step<'a, W, I>(
    base: &W,
    window: &W,
    terms: I,
    route: &(impl Route + ?Sized),
) -> Result<W, Stop>
where
    W: RecurrenceTerm + 'a,
    I: IntoIterator<Item = (&'a W, &'a W, &'a W)>,
{
    let mut sum = base.copy(route)?;
    for (jitter, period, budget) in terms {
        sum = sum.add(&W::term(window, jitter, period, budget, route)?, route)?;
    }
    Ok(sum)
}

/// The recurrence for job `job` of `task`. `lows` holds each task's
/// low-mode fixpoint, which high mode charges its `LO` interferers up to.
fn recurrence<'a>(
    subject: &'a ScheduleSubject,
    task: &'a ClosedFormTask,
    job: u64,
    mode: Mode,
    lows: &[(Identifier, Rational)],
    exec: &EvalContext<'_>,
) -> Checked<Recurrence<'a>> {
    let own = match mode {
        Mode::Plain | Mode::High => task.wcet.hi(),
        Mode::Low => task.wcet.lo(),
    };
    let jobs = add(&int(job, exec)?, &int(1, exec)?, exec)?;
    let mut base = add(&mul(&jobs, own, exec)?, &task.blocking, exec)?;
    let mut varying = Vec::new();
    for other in higher_priority(subject, task) {
        let term = |budget| Interferer {
            period: other.arrival.interval(),
            jitter: &other.jitter,
            budget,
        };
        let budget = match (mode, other.criticality) {
            (Mode::Plain, _) | (Mode::High, Criticality::Hi) => other.wcet.hi(),
            (Mode::Low, _) => other.wcet.lo(),
            (Mode::High, Criticality::Lo) => {
                let low = match lows.iter().find(|(name, _)| *name == task.name) {
                    Some((_, response)) => copy(response, exec)?,
                    None => int(0, exec)?,
                };
                let count = ceil(
                    &ratio_or_zero(
                        &add(&low, &other.jitter, exec)?,
                        other.arrival.interval(),
                        exec,
                    )?,
                    exec,
                )?;
                base = add(&base, &mul(&count, other.wcet.lo(), exec)?, exec)?;
                continue;
            }
        };
        kernel(exec, exact_ops::growth(&mut varying, 1, exec))?;
        varying.push(term(budget));
    }
    Ok(Recurrence { base, varying })
}

/// `J_i - q * T_i`, which turns a job's iterate into its response time.
fn shift(task: &ClosedFormTask, job: u64, exec: &EvalContext<'_>) -> Checked<Rational> {
    let jobs = mul(&int(job, exec)?, task.arrival.interval(), exec)?;
    sub(&task.jitter, &jobs, exec)
}

/// The time the job after `job` is released, relative to the critical
/// instant: the busy period stays open while `job` completes after it.
fn next_release(task: &ClosedFormTask, job: u64, exec: &EvalContext<'_>) -> Checked<Rational> {
    let jobs = add(&int(job, exec)?, &int(1, exec)?, exec)?;
    sub(
        &mul(&jobs, task.arrival.interval(), exec)?,
        &task.jitter,
        exec,
    )
}

/// Check each listed task's jobs against its recurrence. Returns each
/// task's job-0 fixpoint, in listed order.
fn fixpoints(
    subject: &ScheduleSubject,
    listed: &[TaskFixpoint],
    mode: Mode,
    lows: &[(Identifier, Rational)],
    exec: &EvalContext<'_>,
) -> Checked<Vec<(Identifier, Rational)>> {
    let expected = match mode {
        Mode::Plain => analysed(subject),
        Mode::Low => by_priority(subject),
        Mode::High => by_priority(subject)
            .into_iter()
            .filter(|task| task.criticality == Criticality::Hi)
            .collect(),
    };
    covers(&expected, listed, true)?;
    let mut found = Vec::new();
    kernel(exec, exact_ops::growth(&mut found, listed.len(), exec))?;
    for entry in listed {
        let task = expected
            .iter()
            .find(|task| task.name == entry.task)
            .ok_or_else(|| coverage(&entry.task))?;
        found.push(job_fixpoints(subject, task, entry, mode, lows, exec)?);
    }
    Ok(found)
}

fn coverage(task: &Identifier) -> Halt {
    ClosedFormDisagreement::Coverage { task: task.clone() }.into()
}

/// The listed entries name distinct tasks among `expected`, and, when
/// `exact`, every one of them.
fn covers(expected: &[&ClosedFormTask], listed: &[TaskFixpoint], exact: bool) -> Checked<()> {
    for (index, entry) in listed.iter().enumerate() {
        let known = expected.iter().any(|task| task.name == entry.task);
        let repeated = listed[..index].iter().any(|seen| seen.task == entry.task);
        if !known || repeated {
            return Err(coverage(&entry.task));
        }
    }
    if exact {
        if let Some(task) = expected
            .iter()
            .find(|task| !listed.iter().any(|entry| entry.task == task.name))
        {
            return Err(coverage(&task.name));
        }
    }
    Ok(())
}

fn job_fixpoints(
    subject: &ScheduleSubject,
    task: &ClosedFormTask,
    entry: &TaskFixpoint,
    mode: Mode,
    lows: &[(Identifier, Rational)],
    exec: &EvalContext<'_>,
) -> Checked<(Identifier, Rational)> {
    let bound = bound(subject, task);
    let fault = |job: u64| ClosedFormDisagreement::NotFixpoint {
        task: task.name.clone(),
        job,
    };
    let mut first = None;
    for (number, job) in (0_u64..).zip(&entry.jobs) {
        poll(exec)?;
        let recurrence = recurrence(subject, task, number, mode, lows, exec)?;
        chain(task, number, &recurrence, &job.0, exec)?;
        let [.., before, last] = job.0.as_slice() else {
            return Err(fault(number).into());
        };
        if before != last {
            return Err(fault(number).into());
        }
        let response = add(last, &shift(task, number, exec)?, exec)?;
        if greater(&response, bound, exec)? {
            return Err(ClosedFormDisagreement::OverBound {
                task: task.name.clone(),
                job: number,
            }
            .into());
        }
        let open = greater(last, &next_release(task, number, exec)?, exec)?;
        let final_job = usize::try_from(number).is_ok_and(|n| n + 1 == entry.jobs.len());
        if open == final_job {
            let task_name = task.name.clone();
            return Err(if final_job {
                ClosedFormDisagreement::BusyPeriodOpen {
                    task: task_name,
                    job: number,
                }
            } else {
                ClosedFormDisagreement::BusyPeriodClosed {
                    task: task_name,
                    job: number,
                }
            }
            .into());
        }
        if first.is_none() {
            first = Some(copy(last, exec)?);
        }
    }
    first
        .map(|fixpoint| (task.name.clone(), fixpoint))
        .ok_or_else(|| fault(0).into())
}

/// The first iterate is the recurrence's start and each next one is the
/// recurrence applied to the one before.
fn chain(
    task: &ClosedFormTask,
    job: u64,
    recurrence: &Recurrence<'_>,
    iterates: &[Rational],
    exec: &EvalContext<'_>,
) -> Checked<()> {
    let wrong = |index| ClosedFormDisagreement::Iterate {
        task: task.name.clone(),
        job,
        index,
    };
    match iterates.first() {
        Some(start) if *start == recurrence.base => {}
        _ => return Err(wrong(0).into()),
    }
    for (index, pair) in iterates.windows(2).enumerate() {
        if let [before, after] = pair {
            if recurrence.step(before, exec)? != *after {
                return Err(wrong(index + 1).into());
            }
        }
    }
    Ok(())
}

/// A chain that misses: only its last iterate gives a response time above
/// `bound`.
fn missing_chain(
    task: &ClosedFormTask,
    job: u64,
    recurrence: &Recurrence<'_>,
    iterates: &[Rational],
    bound: &Rational,
    exec: &EvalContext<'_>,
) -> Checked<()> {
    chain(task, job, recurrence, iterates, exec)?;
    let shift = shift(task, job, exec)?;
    let Some((last, earlier)) = iterates.split_last() else {
        return Err(ClosedFormDisagreement::Iterate {
            task: task.name.clone(),
            job,
            index: 0,
        }
        .into());
    };
    let exceeds = |iterate: &Rational| -> Checked<bool> {
        greater(&add(iterate, &shift, exec)?, bound, exec)
    };
    let mut early = false;
    for iterate in earlier {
        if exceeds(iterate)? {
            early = true;
            break;
        }
    }
    if early || !exceeds(last)? {
        return Err(ClosedFormDisagreement::MissBound {
            task: task.name.clone(),
            job,
        }
        .into());
    }
    Ok(())
}

fn fixed_priority_miss(
    subject: &ScheduleSubject,
    named: &Identifier,
    job: u64,
    iterates: &[Rational],
    exec: &EvalContext<'_>,
) -> Checked<()> {
    let mode = match analysis(subject) {
        ClosedFormAnalysis::AmcRtb => Mode::Low,
        ClosedFormAnalysis::FixedPriorityRta | ClosedFormAnalysis::EdfQpa => Mode::Plain,
    };
    let task = analysed(subject)
        .into_iter()
        .find(|task| task.name == *named)
        .ok_or_else(|| coverage(named))?;
    missing_chain(
        task,
        job,
        &recurrence(subject, task, job, mode, &[], exec)?,
        iterates,
        bound(subject, task),
        exec,
    )?;
    // Job `q` is in the busy period only if every earlier job keeps it
    // open; otherwise its recurrence overstates its completion.
    for earlier in 0..job {
        poll(exec)?;
        let recurrence = recurrence(subject, task, earlier, mode, &[], exec)?;
        let release = next_release(task, earlier, exec)?;
        let mut window = copy(&recurrence.base, exec)?;
        loop {
            // The iterates rise, so passing the release proves the
            // completion is past it without finding the fixpoint.
            if greater(&window, &release, exec)? {
                break;
            }
            let next = recurrence.step(&window, exec)?;
            if next == window {
                return Err(ClosedFormDisagreement::BusyPeriodClosed {
                    task: task.name.clone(),
                    job: earlier,
                }
                .into());
            }
            window = next;
            poll(exec)?;
        }
    }
    Ok(())
}

fn amc(
    subject: &ScheduleSubject,
    low: &[TaskFixpoint],
    high: &[TaskFixpoint],
    failing: Option<&HighModeMiss>,
    exec: &EvalContext<'_>,
) -> Checked<()> {
    let lows = fixpoints(subject, low, Mode::Low, &[], exec)?;
    match failing {
        None => {
            fixpoints(subject, high, Mode::High, &lows, exec)?;
            Ok(())
        }
        Some(failing) => {
            let high_tasks: Vec<&ClosedFormTask> = by_priority(subject)
                .into_iter()
                .filter(|task| task.criticality == Criticality::Hi)
                .collect();
            covers(&high_tasks, high, false)?;
            for entry in high {
                let task = high_tasks
                    .iter()
                    .find(|task| task.name == entry.task)
                    .ok_or_else(|| coverage(&entry.task))?;
                job_fixpoints(subject, task, entry, Mode::High, &lows, exec)?;
            }
            let task = subject
                .task_set()
                .task(&failing.task)
                .ok_or_else(|| coverage(&failing.task))?;
            if task.criticality != Criticality::Hi {
                return Err(ClosedFormDisagreement::NotHighCriticality {
                    task: task.name.clone(),
                }
                .into());
            }
            if high.iter().any(|entry| entry.task == failing.task) {
                return Err(coverage(&failing.task));
            }
            missing_chain(
                task,
                0,
                &recurrence(subject, task, 0, Mode::High, &lows, exec)?,
                &failing.iterates,
                &task.deadline,
                exec,
            )
        }
    }
}

fn utilization(subject: &ScheduleSubject, exec: &EvalContext<'_>) -> Checked<Rational> {
    let mut sum = int(0, exec)?;
    for task in subject.task_set().tasks() {
        let share = ratio_or_zero(task.wcet.hi(), task.arrival.interval(), exec)?;
        sum = add(&sum, &share, exec)?;
    }
    Ok(sum)
}

/// `dbf(t) = sum of max(0, floor((t - D) / T) + 1) * C`.
fn demand_bound(
    subject: &ScheduleSubject,
    t: &Rational,
    exec: &EvalContext<'_>,
) -> Checked<Rational> {
    let zero = int(0, exec)?;
    let mut sum = int(0, exec)?;
    for task in subject.task_set().tasks() {
        let elapsed = sub(t, &task.deadline, exec)?;
        let whole = floor(
            &ratio_or_zero(&elapsed, task.arrival.interval(), exec)?,
            exec,
        )?;
        let jobs = add(&whole, &int(1, exec)?, exec)?;
        if greater(&jobs, &zero, exec)? {
            sum = add(&sum, &mul(&jobs, task.wcet.hi(), exec)?, exec)?;
        }
    }
    Ok(sum)
}

/// The synchronous busy period: the least `w` with
/// `w = sum of ceil(w / T) * C`.
fn busy_period(subject: &ScheduleSubject, exec: &EvalContext<'_>) -> Checked<Rational> {
    let tasks = subject.task_set().tasks();
    let mut window = int(0, exec)?;
    for task in tasks {
        window = add(&window, task.wcet.hi(), exec)?;
    }
    loop {
        poll(exec)?;
        let mut next = int(0, exec)?;
        for task in tasks {
            let count = ceil(
                &ratio_or_zero(&window, task.arrival.interval(), exec)?,
                exec,
            )?;
            next = add(&next, &mul(&count, task.wcet.hi(), exec)?, exec)?;
        }
        if next == window {
            return Ok(window);
        }
        window = next;
    }
}

/// The greatest absolute deadline strictly below `t`.
fn deadline_below(
    subject: &ScheduleSubject,
    t: &Rational,
    exec: &EvalContext<'_>,
) -> Checked<Option<Rational>> {
    let mut greatest: Option<Rational> = None;
    for task in subject.task_set().tasks() {
        if !greater(t, &task.deadline, exec)? {
            continue;
        }
        let elapsed = sub(t, &task.deadline, exec)?;
        let periods = ceil(
            &ratio_or_zero(&elapsed, task.arrival.interval(), exec)?,
            exec,
        )?;
        let before = sub(&periods, &int(1, exec)?, exec)?;
        let deadline = add(
            &task.deadline,
            &mul(&before, task.arrival.interval(), exec)?,
            exec,
        )?;
        let above = match &greatest {
            Some(current) => greater(&deadline, current, exec)?,
            None => true,
        };
        if above {
            greatest = Some(deadline);
        }
    }
    Ok(greatest)
}

/// The least task deadline, or `None` for an empty task set.
fn shortest_deadline(
    subject: &ScheduleSubject,
    exec: &EvalContext<'_>,
) -> Checked<Option<Rational>> {
    let mut least: Option<&Rational> = None;
    for task in subject.task_set().tasks() {
        let below = match least {
            Some(current) => less(&task.deadline, current, exec)?,
            None => true,
        };
        if below {
            least = Some(&task.deadline);
        }
    }
    least.map(|deadline| copy(deadline, exec)).transpose()
}

fn demand(
    subject: &ScheduleSubject,
    stated_busy_period: &Rational,
    sequence: &[Rational],
    exec: &EvalContext<'_>,
) -> Checked<()> {
    if greater(&utilization(subject, exec)?, &int(1, exec)?, exec)? {
        return Err(ClosedFormDisagreement::Utilization.into());
    }
    let length = busy_period(subject, exec)?;
    if length != *stated_busy_period {
        return Err(ClosedFormDisagreement::BusyPeriodLength.into());
    }
    let Some(shortest) = shortest_deadline(subject, exec)? else {
        return Ok(());
    };
    let mut expected = deadline_below(subject, &length, exec)?;
    for (index, stated) in sequence.iter().enumerate() {
        poll(exec)?;
        if expected.as_ref() != Some(stated) {
            return Err(ClosedFormDisagreement::QpaSequence { index }.into());
        }
        let demand = demand_bound(subject, stated, exec)?;
        if greater(&demand, stated, exec)? {
            return Err(ClosedFormDisagreement::Demand {
                t: copy(stated, exec)?,
            }
            .into());
        }
        let last = index + 1 == sequence.len();
        if !greater(&demand, &shortest, exec)? {
            return if last {
                Ok(())
            } else {
                Err(ClosedFormDisagreement::QpaSequence { index: index + 1 }.into())
            };
        }
        expected = if less(&demand, stated, exec)? {
            Some(demand)
        } else {
            deadline_below(subject, stated, exec)?
        };
    }
    // The sequence ended with a point still to check, or began with none
    // while a deadline lies below the busy period's end.
    match expected {
        None => Ok(()),
        Some(_) => Err(ClosedFormDisagreement::QpaSequence {
            index: sequence.len(),
        }
        .into()),
    }
}

#[cfg(kani)]
mod division_proofs {
    use super::PositiveDivision;
    use crate::certificate::exact_ops::RouteParts;
    use filament_exact::{Bounds, Cancel, StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    fn numerator() -> i64 {
        kani::any_where(|value: &i64| (-64..=64).contains(value))
    }

    fn denominator() -> i64 {
        kani::any_where(|value: &i64| (1..=16).contains(value))
    }

    #[kani::proof]
    #[trace("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn ceil_floor_bracket_the_value() {
        let numerator = numerator();
        let denominator = denominator();
        let floor = numerator.floor_by_positive(&denominator);
        let ceil = numerator.ceil_by_positive(&denominator);
        assert!(floor * denominator <= numerator);
        assert!(numerator < (floor + 1) * denominator);
        assert!((ceil - 1) * denominator < numerator);
        assert!(numerator <= ceil * denominator);
    }

    #[kani::proof]
    #[trace("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn ceil_minus_floor_is_zero_or_one() {
        let numerator = numerator();
        let denominator = denominator();
        let floor = numerator.floor_by_positive(&denominator);
        let ceil = numerator.ceil_by_positive(&denominator);
        assert_eq!(
            ceil - floor,
            if numerator % denominator == 0 { 0 } else { 1 }
        );
    }

    // Totality of the `#[cfg(kani)]` i64 model of the division kernel: no
    // overflow and no panic. The production path divides BigInts, which cannot
    // overflow, and its only panic is a zero divisor, which `ratio` refuses.
    //
    // The unbounded i64 numerator with a symbolic positive i64 denominator ran
    // 5 h in CBMC without a result (symbolic 64-bit division is intractable).
    // The full-range numerator x 1..=16 run was stopped at the 15-minute cap.
    // The +-2^31 numerator bound exists only so the proof finishes; the extreme
    // numerators are covered against a handful of denominators.
    fn assert_total(numerator: i64, denominator: i64) {
        let floor = numerator.floor_by_positive(&denominator);
        let ceil = numerator.ceil_by_positive(&denominator);
        let gap = ceil.checked_sub(floor);
        assert!(matches!(gap, Some(0) | Some(1)));
    }

    #[kani::proof]
    #[trace("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn division_kernel_is_total() {
        let numerator =
            kani::any_where(|value: &i64| (-(1_i64 << 31)..=(1_i64 << 31)).contains(value));
        assert_total(numerator, denominator());
    }

    #[kani::proof]
    #[trace("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn division_kernel_is_total_at_edge_values() {
        const NUMERATORS: [i64; 7] = [i64::MIN, i64::MIN + 1, -1, 0, 1, i64::MAX - 1, i64::MAX];
        const DENOMINATORS: [i64; 4] = [1, 2, 3, 16];
        let numerator = NUMERATORS[kani::any_where(|index: &usize| *index < NUMERATORS.len())];
        let denominator =
            DENOMINATORS[kani::any_where(|index: &usize| *index < DENOMINATORS.len())];
        assert_total(numerator, denominator);
    }

    #[kani::proof]
    #[trace("FR-247-AC-1", "FR-247-AC-2", "FR-247-AC-3")]
    fn recurrence_step_is_monotone() {
        let bounds = Bounds::new(fsl_foundation::default_value_limits(), Cancel::new());
        let route = RouteParts {
            bounds: &bounds,
            storage: StorageBudget::new(StorageClass::Builder, 1024 * 1024),
        };
        let earlier = kani::any_where(|value: &i64| (0..=32).contains(value));
        let later = kani::any_where(|value: &i64| *value >= earlier && *value <= 32);
        let jitter = kani::any_where(|value: &i64| (0..=8).contains(value));
        let second_jitter = kani::any_where(|value: &i64| (0..=8).contains(value));
        let period = denominator();
        let second_period = denominator();
        let budget = kani::any_where(|value: &i64| (0..=8).contains(value));
        let second_budget = kani::any_where(|value: &i64| (0..=8).contains(value));
        let terms = [
            (jitter, period, budget),
            (second_jitter, second_period, second_budget),
        ];
        let earlier_step = super::recurrence_step(
            &0,
            &earlier,
            terms
                .iter()
                .map(|(jitter, period, budget)| (jitter, period, budget)),
            &route,
        )
        .expect("the bounded recurrence step completes");
        let later_step = super::recurrence_step(
            &0,
            &later,
            terms
                .iter()
                .map(|(jitter, period, budget)| (jitter, period, budget)),
            &route,
        )
        .expect("the bounded recurrence step completes");
        assert!(earlier_step <= later_step);
    }
}

#[cfg(test)]
mod arithmetic_tests {
    use super::{ratio_of, ratio_or_zero_of};
    use crate::certificate::exact_ops;
    use filament_exact::Integer;
    use ix_trace_rs::trace;

    #[test]
    #[trace("FR-247-AC-1")]
    fn a_zero_period_has_no_ratio() {
        fsl_eval::simulation::test_route::with_ctx(|exec| {
            let zero = exact_ops::whole(&Integer::zero(), exec).expect("zero fits");
            let one = exact_ops::whole(&Integer::one(), exec).expect("one fits");
            assert_eq!(ratio_of(&one, &zero, exec), Ok(None));
            assert_eq!(ratio_or_zero_of(&one, &zero, exec), Ok(zero));
        });
    }
}
