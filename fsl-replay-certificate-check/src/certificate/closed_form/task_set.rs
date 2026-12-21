// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-246: the checked task set and the schedulability claim over it
//! (ADR-026 RT-1 to RT-3).
//!
//! [`ScheduleSubject`] is the subject EN-7 analyses and the closed-form
//! checker recomputes: a [`TaskSet`] and a [`ClosedFormScheduleClaim`], admitted
//! together so that no analysis divides by a zero period, ranks a task
//! with no priority, or names a task the set does not hold. Every time
//! value is an exact rational in the task set's one unit; WCETs, blocking
//! terms and jitter are the stated premises of the claim (RT-2).

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Identifier, Integer, Rational, Stop};
use fsl_foundation::diagnostic::Code;
use ix_trace_rs::implements;

use fsl_foundation::QualifiedName;
use fsl_replay_base::proof_result::claim_forms::ClosedFormAnalysis;

use crate::certificate::exact_ops::{self, Route};

use fsl_replay_base::certificate::closed_form::task_set::vocabulary;
pub use vocabulary::{
    ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject, TaskSet, TaskSetRefusal, TimeMember,
};

/// The accessors the closed-form recomputation reads off the provider's
/// checked arrival model.
pub(crate) trait ArrivalInterval {
    /// The period or minimum inter-arrival time `T`.
    fn interval(&self) -> &Rational;
}

impl ArrivalInterval for Arrival {
    fn interval(&self) -> &Rational {
        match self {
            Self::Periodic { period } => period,
            Self::Sporadic { min_interarrival } => min_interarrival,
        }
    }
}

/// The accessors the closed-form recomputation reads off the provider's
/// checked execution-time budget.
pub(crate) trait WcetBudgets {
    /// `C(LO)`, or the one budget.
    fn lo(&self) -> &Rational;
    /// `C(HI)`, or the one budget.
    fn hi(&self) -> &Rational;
}

impl WcetBudgets for Wcet {
    fn lo(&self) -> &Rational {
        match self {
            Self::Single(budget) | Self::Dual { lo: budget, .. } => budget,
        }
    }

    fn hi(&self) -> &Rational {
        match self {
            Self::Single(budget) | Self::Dual { hi: budget, .. } => budget,
        }
    }
}

/// The catalog code of a task-set refusal.
#[implements("FR-246-AC-2")]
pub fn refusal_code(refusal: &TaskSetRefusal) -> Code {
    match refusal {
        TaskSetRefusal::DuplicateTask { .. } => Code::ConflictingDeclaration,
        TaskSetRefusal::UnknownTask { .. } => Code::MissingDeclaration,
        TaskSetRefusal::Empty { .. }
        | TaskSetRefusal::NotPositive { .. }
        | TaskSetRefusal::Negative { .. }
        | TaskSetRefusal::BudgetOrder { .. }
        | TaskSetRefusal::LoDualBudgets { .. }
        | TaskSetRefusal::MissingPriority { .. }
        | TaskSetRefusal::PriorityClash { .. }
        | TaskSetRefusal::EdfIgnoresTerm { .. }
        | TaskSetRefusal::AmcDeadlineBeyondPeriod { .. } => Code::InvalidTimedModel,
    }
}

/// The catalog cause for a task-set refusal.
#[implements("FR-246-AC-2")]
pub fn refusal_cause(refusal: &TaskSetRefusal) -> &'static str {
    match refusal {
        TaskSetRefusal::DuplicateTask { .. } => "duplicate-declaration",
        TaskSetRefusal::UnknownTask { .. } => "missing-name",
        TaskSetRefusal::Empty { .. }
        | TaskSetRefusal::NotPositive { .. }
        | TaskSetRefusal::Negative { .. }
        | TaskSetRefusal::BudgetOrder { .. }
        | TaskSetRefusal::LoDualBudgets { .. }
        | TaskSetRefusal::MissingPriority { .. }
        | TaskSetRefusal::PriorityClash { .. }
        | TaskSetRefusal::EdfIgnoresTerm { .. }
        | TaskSetRefusal::AmcDeadlineBeyondPeriod { .. } => "invalid-task-set",
    }
}

/// Admit `tasks` as the task set `name`.
#[implements("FR-246-AC-2")]
pub(crate) fn admit_task_set(
    name: QualifiedName,
    tasks: Vec<ClosedFormTask>,
    route: &(impl Route + ?Sized),
) -> Result<Result<TaskSet, TaskSetRefusal>, Stop> {
    if tasks.is_empty() {
        return Ok(Err(TaskSetRefusal::Empty { task_set: name }));
    }
    for (index, task) in tasks.iter().enumerate() {
        if tasks[..index].iter().any(|seen| seen.name == task.name) {
            return Ok(Err(TaskSetRefusal::DuplicateTask {
                task: task.name.clone(),
            }));
        }
        if let Err(refusal) = check_task(task, route)? {
            return Ok(Err(refusal));
        }
    }
    Ok(Ok(TaskSet { name, tasks }))
}

/// Whether `value` is above zero: a rational's denominator is positive.
fn above_zero(value: &Rational) -> bool {
    *value.numerator() > Integer::zero()
}

fn check_task(
    task: &ClosedFormTask,
    route: &(impl Route + ?Sized),
) -> Result<Result<(), TaskSetRefusal>, Stop> {
    let positive = |value: &Rational, member| {
        if above_zero(value) {
            Ok(())
        } else {
            Err(TaskSetRefusal::NotPositive {
                task: task.name.clone(),
                member,
            })
        }
    };
    let non_negative = |value: &Rational, member| {
        if above_zero(value) || value.is_zero() {
            Ok(())
        } else {
            Err(TaskSetRefusal::Negative {
                task: task.name.clone(),
                member,
            })
        }
    };
    let members = || -> Result<(), TaskSetRefusal> {
        positive(task.arrival.interval(), TimeMember::Period)?;
        positive(&task.deadline, TimeMember::Deadline)?;
        positive(task.wcet.lo(), TimeMember::Wcet)?;
        positive(task.wcet.hi(), TimeMember::Wcet)?;
        non_negative(&task.jitter, TimeMember::Jitter)?;
        non_negative(&task.blocking, TimeMember::Blocking)
    };
    if let Err(refusal) = members() {
        return Ok(Err(refusal));
    }
    Ok(match (&task.wcet, task.criticality) {
        (Wcet::Dual { .. }, Criticality::Lo) => Err(TaskSetRefusal::LoDualBudgets {
            task: task.name.clone(),
        }),
        (Wcet::Dual { lo, hi }, Criticality::Hi) if exact_ops::order(lo, hi, route)?.is_gt() => {
            Err(TaskSetRefusal::BudgetOrder {
                task: task.name.clone(),
            })
        }
        _ => Ok(()),
    })
}

/// Admit `claim` over `task_set`, checking the analysis preconditions.
#[implements("FR-246-AC-2")]
pub(crate) fn admit_schedule_subject(
    task_set: TaskSet,
    claim: ClosedFormScheduleClaim,
    route: &(impl Route + ?Sized),
) -> Result<Result<ScheduleSubject, TaskSetRefusal>, Stop> {
    if let Err(refusal) = subject_preconditions(&task_set, &claim, route)? {
        return Ok(Err(refusal));
    }
    Ok(Ok(ScheduleSubject { task_set, claim }))
}

/// The analysis preconditions of `claim` over `task_set`.
fn subject_preconditions(
    task_set: &TaskSet,
    claim: &ClosedFormScheduleClaim,
    route: &(impl Route + ?Sized),
) -> Result<Result<(), TaskSetRefusal>, Stop> {
    match claim {
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => {
            for task in task_set.tasks() {
                for (member, value) in [
                    (TimeMember::Jitter, &task.jitter),
                    (TimeMember::Blocking, &task.blocking),
                ] {
                    if !value.is_zero() {
                        return Ok(Err(TaskSetRefusal::EdfIgnoresTerm {
                            task: task.name.clone(),
                            member,
                        }));
                    }
                }
            }
        }
        ClosedFormScheduleClaim::Schedulable(policy) => {
            if let Err(refusal) = check_priorities(task_set) {
                return Ok(Err(refusal));
            }
            if *policy == SchedulingPolicy::Amc {
                for task in task_set.tasks() {
                    if exact_ops::order(&task.deadline, task.arrival.interval(), route)?.is_gt() {
                        return Ok(Err(TaskSetRefusal::AmcDeadlineBeyondPeriod {
                            task: task.name.clone(),
                        }));
                    }
                }
            }
        }
        ClosedFormScheduleClaim::Response { task, .. } => {
            if let Err(refusal) = check_priorities(task_set) {
                return Ok(Err(refusal));
            }
            if task_set.task(task).is_none() {
                return Ok(Err(TaskSetRefusal::UnknownTask { task: task.clone() }));
            }
        }
    }
    Ok(Ok(()))
}

/// The closed-form analysis the claim names (RT-7).
#[implements("FR-248-AC-1", "FR-248-AC-3")]
pub(crate) fn analysis(subject: &ScheduleSubject) -> ClosedFormAnalysis {
    match subject.claim() {
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => ClosedFormAnalysis::EdfQpa,
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Amc) => ClosedFormAnalysis::AmcRtb,
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
        | ClosedFormScheduleClaim::Response { .. } => ClosedFormAnalysis::FixedPriorityRta,
    }
}

/// The tasks a fixed-priority or AMC analysis visits, highest priority first.
#[implements("FR-248-AC-1")]
pub(crate) fn by_priority(subject: &ScheduleSubject) -> Vec<&ClosedFormTask> {
    let mut tasks: Vec<&ClosedFormTask> = subject.task_set().tasks().iter().collect();
    tasks.sort_by_key(|task| task.priority);
    tasks
}

/// The tasks of higher priority than `task`.
#[implements("FR-248-AC-1")]
pub(crate) fn higher_priority<'a>(
    subject: &'a ScheduleSubject,
    task: &'a ClosedFormTask,
) -> impl Iterator<Item = &'a ClosedFormTask> {
    subject
        .task_set()
        .tasks()
        .iter()
        .filter(move |other| other.priority < task.priority)
}

/// The bound a task's response time is held to: the claim's `d` for the
/// task a response claim names, the task's deadline otherwise.
#[implements("FR-248-AC-1")]
pub(crate) fn bound<'a>(subject: &'a ScheduleSubject, task: &'a ClosedFormTask) -> &'a Rational {
    match subject.claim() {
        ClosedFormScheduleClaim::Response { task: named, bound } if *named == task.name => bound,
        ClosedFormScheduleClaim::Response { .. } | ClosedFormScheduleClaim::Schedulable(_) => {
            &task.deadline
        }
    }
}

/// The tasks the claim's fixed-priority analysis covers, in analysis order.
#[implements("FR-248-AC-1")]
pub(crate) fn analysed(subject: &ScheduleSubject) -> Vec<&ClosedFormTask> {
    match subject.claim() {
        ClosedFormScheduleClaim::Response { task, .. } => {
            subject.task_set().task(task).into_iter().collect()
        }
        ClosedFormScheduleClaim::Schedulable(_) => by_priority(subject),
    }
}

fn check_priorities(task_set: &TaskSet) -> Result<(), TaskSetRefusal> {
    let mut seen: Vec<(u64, &Identifier)> = Vec::new();
    for task in task_set.tasks() {
        let Some(priority) = task.priority else {
            return Err(TaskSetRefusal::MissingPriority {
                task: task.name.clone(),
            });
        };
        if let Some((_, first)) = seen.iter().find(|(held, _)| *held == priority) {
            return Err(TaskSetRefusal::PriorityClash {
                first: (*first).clone(),
                second: task.name.clone(),
                priority,
            });
        }
        seen.push((priority, &task.name));
    }
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn n(value: i64) -> Rational {
        fixture_rational(value, 1)
    }

    fn id(name: &str) -> Identifier {
        let fixture = FixtureContext::new();
        Identifier::construct(name.to_owned(), fixture.bounds(), fixture.storage())
            .expect("an identifier")
    }

    fn set_name() -> QualifiedName {
        QualifiedName::new(vec![id("Set")]).expect("one segment")
    }

    fn task(name: &str, wcet: i64, period: i64, priority: Option<u64>) -> ClosedFormTask {
        ClosedFormTask {
            name: id(name),
            arrival: Arrival::Periodic { period: n(period) },
            deadline: n(period),
            wcet: Wcet::Single(n(wcet)),
            priority,
            criticality: Criticality::Lo,
            jitter: n(0),
            blocking: n(0),
        }
    }

    const FIXED: ClosedFormScheduleClaim =
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority);

    #[trace("FR-246-AC-2")]
    #[test]
    fn an_empty_task_set_is_refused() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        assert!(matches!(
            admit_task_set(set_name(), Vec::new(), &ctx)
                .expect("the fixture task set fits the bounded route"),
            Err(TaskSetRefusal::Empty { .. })
        ));
    }

    #[trace("FR-246-AC-2")]
    #[test]
    fn a_duplicate_task_is_refused() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let tasks = vec![task("a", 1, 4, Some(1)), task("a", 1, 6, Some(2))];
        assert!(matches!(
            admit_task_set(set_name(), tasks, &ctx)
                .expect("the fixture task set fits the bounded route"),
            Err(TaskSetRefusal::DuplicateTask { .. })
        ));
    }

    #[trace("FR-246-AC-2")]
    #[test]
    fn a_non_positive_time_is_refused() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let zero_period = vec![task("a", 1, 0, Some(1))];
        assert!(matches!(
            admit_task_set(set_name(), zero_period, &ctx)
                .expect("the fixture task set fits the bounded route"),
            Err(TaskSetRefusal::NotPositive {
                member: TimeMember::Period,
                ..
            })
        ));
        let zero_wcet = vec![task("a", 0, 4, Some(1))];
        assert!(matches!(
            admit_task_set(set_name(), zero_wcet, &ctx)
                .expect("the fixture task set fits the bounded route"),
            Err(TaskSetRefusal::NotPositive {
                member: TimeMember::Wcet,
                ..
            })
        ));
    }

    #[trace("FR-246-AC-2")]
    #[test]
    fn a_fixed_priority_claim_needs_distinct_stated_priorities() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let missing = admit_task_set(
            set_name(),
            vec![task("a", 1, 4, Some(1)), task("b", 1, 6, None)],
            &ctx,
        )
        .expect("the fixture task set fits the bounded route")
        .expect("the set itself is admitted");
        assert!(matches!(
            admit_schedule_subject(missing, FIXED, &ctx)
                .expect("the fixture schedule fits the bounded route"),
            Err(TaskSetRefusal::MissingPriority { .. })
        ));
        let clash = admit_task_set(
            set_name(),
            vec![task("a", 1, 4, Some(1)), task("b", 1, 6, Some(1))],
            &ctx,
        )
        .expect("the fixture task set fits the bounded route")
        .expect("the set itself is admitted");
        assert!(matches!(
            admit_schedule_subject(clash, FIXED, &ctx)
                .expect("the fixture schedule fits the bounded route"),
            Err(TaskSetRefusal::PriorityClash { priority: 1, .. })
        ));
    }

    #[trace("FR-246-AC-2")]
    #[test]
    fn a_response_claim_names_a_task_of_the_set() {
        let root = crate::exec_fixture::Root::new();
        let ctx = root.ctx();
        let set = admit_task_set(set_name(), vec![task("a", 1, 4, Some(1))], &ctx)
            .expect("the fixture task set fits the bounded route")
            .expect("an admitted task set");
        assert!(matches!(
            admit_schedule_subject(
                admit_task_set(set_name(), vec![task("a", 1, 4, Some(1))], &ctx)
                    .expect("the fixture task set fits the bounded route")
                    .expect("an admitted task set"),
                ClosedFormScheduleClaim::Response {
                    task: id("ghost"),
                    bound: n(4),
                },
                &ctx,
            ),
            Ok(Err(TaskSetRefusal::UnknownTask { .. }))
        ));
        assert!(admit_schedule_subject(
            set,
            ClosedFormScheduleClaim::Response {
                task: id("a"),
                bound: n(4),
            },
            &ctx,
        )
        .expect("the fixture schedule fits the bounded route")
        .is_ok());
    }
}
