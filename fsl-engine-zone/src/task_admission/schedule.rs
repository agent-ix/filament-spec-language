// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-246 task admission and EN-7 selection from native stored members.

use ix_trace_rs::implements;

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Integer, Rational};
use fsl_foundation::QualifiedName;
use fsl_replay_base::certificate::closed_form::task_set::vocabulary::{
    ClosedFormScheduleClaim, ClosedFormTask, ScheduleSubject, TaskSet, TaskSetRefusal, TimeMember,
};
use fsl_replay_base::proof_result::claim_forms::ClosedFormAnalysis;

/// Validate declarations before storing the native task-set members.
#[implements("FR-246-AC-2")]
pub fn task_set(
    name: QualifiedName,
    tasks: Vec<ClosedFormTask>,
) -> Result<TaskSet, TaskSetRefusal> {
    if tasks.is_empty() {
        return Err(TaskSetRefusal::Empty { task_set: name });
    }
    let zero = Rational::from_integer(Integer::zero());
    for (index, task) in tasks.iter().enumerate() {
        if tasks[..index]
            .iter()
            .any(|earlier| earlier.name == task.name)
        {
            return Err(TaskSetRefusal::DuplicateTask {
                task: task.name.clone(),
            });
        }
        for (member, value) in [
            (TimeMember::Period, interval(&task.arrival)),
            (TimeMember::Deadline, &task.deadline),
            (TimeMember::Wcet, low_budget(&task.wcet)),
            (TimeMember::Wcet, high_budget(&task.wcet)),
        ] {
            if value <= &zero {
                return Err(TaskSetRefusal::NotPositive {
                    task: task.name.clone(),
                    member,
                });
            }
        }
        for (member, value) in [
            (TimeMember::Jitter, &task.jitter),
            (TimeMember::Blocking, &task.blocking),
        ] {
            if value < &zero {
                return Err(TaskSetRefusal::Negative {
                    task: task.name.clone(),
                    member,
                });
            }
        }
        match (&task.wcet, task.criticality) {
            (Wcet::Dual { .. }, Criticality::Lo) => {
                return Err(TaskSetRefusal::LoDualBudgets {
                    task: task.name.clone(),
                });
            }
            (Wcet::Dual { lo, hi }, Criticality::Hi) if lo > hi => {
                return Err(TaskSetRefusal::BudgetOrder {
                    task: task.name.clone(),
                });
            }
            (Wcet::Single(_), _) | (Wcet::Dual { .. }, Criticality::Hi) => {}
        }
    }
    Ok(TaskSet { name, tasks })
}

/// Validate policy premises before storing the native subject members.
#[implements("FR-246-AC-2")]
pub fn subject(
    task_set: TaskSet,
    claim: ClosedFormScheduleClaim,
) -> Result<ScheduleSubject, TaskSetRefusal> {
    let tasks = task_set.tasks();
    match &claim {
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => {
            let zero = Rational::from_integer(Integer::zero());
            for task in tasks {
                for (member, value) in [
                    (TimeMember::Jitter, &task.jitter),
                    (TimeMember::Blocking, &task.blocking),
                ] {
                    if value != &zero {
                        return Err(TaskSetRefusal::EdfIgnoresTerm {
                            task: task.name.clone(),
                            member,
                        });
                    }
                }
            }
        }
        ClosedFormScheduleClaim::Schedulable(
            SchedulingPolicy::FixedPriority | SchedulingPolicy::Amc,
        )
        | ClosedFormScheduleClaim::Response { .. } => {
            for (index, task) in tasks.iter().enumerate() {
                let Some(priority) = task.priority else {
                    return Err(TaskSetRefusal::MissingPriority {
                        task: task.name.clone(),
                    });
                };
                if let Some(first) = tasks[..index]
                    .iter()
                    .find(|earlier| earlier.priority == Some(priority))
                {
                    return Err(TaskSetRefusal::PriorityClash {
                        first: first.name.clone(),
                        second: task.name.clone(),
                        priority,
                    });
                }
            }
            match &claim {
                ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Amc) => {
                    if let Some(task) = tasks
                        .iter()
                        .find(|task| &task.deadline > interval(&task.arrival))
                    {
                        return Err(TaskSetRefusal::AmcDeadlineBeyondPeriod {
                            task: task.name.clone(),
                        });
                    }
                }
                ClosedFormScheduleClaim::Response { task: named, .. } => {
                    if !tasks.iter().any(|task| task.name == *named) {
                        return Err(TaskSetRefusal::UnknownTask {
                            task: named.clone(),
                        });
                    }
                }
                ClosedFormScheduleClaim::Schedulable(
                    SchedulingPolicy::FixedPriority | SchedulingPolicy::Edf,
                ) => {}
            }
        }
    }
    Ok(ScheduleSubject { task_set, claim })
}

/// The declared arrival interval, without checker-side interpretation.
#[implements("FR-247-AC-1")]
pub fn interval(arrival: &Arrival) -> &Rational {
    match arrival {
        Arrival::Periodic { period } => period,
        Arrival::Sporadic { min_interarrival } => min_interarrival,
    }
}

/// The low-mode execution budget selected by EN-7.
#[implements("FR-247-AC-3")]
pub(crate) fn low_budget(wcet: &Wcet) -> &Rational {
    match wcet {
        Wcet::Single(value) | Wcet::Dual { lo: value, .. } => value,
    }
}

/// The high-mode execution budget selected by EN-7.
#[implements("FR-247-AC-3")]
pub(crate) fn high_budget(wcet: &Wcet) -> &Rational {
    match wcet {
        Wcet::Single(value) | Wcet::Dual { hi: value, .. } => value,
    }
}

/// Tasks in ascending numeric priority, preserving declaration order on ties.
#[implements("FR-247-AC-1")]
pub(crate) fn by_priority(subject: &ScheduleSubject) -> Vec<&ClosedFormTask> {
    let mut tasks: Vec<_> = subject.task_set().tasks().iter().collect();
    tasks.sort_by_key(|task| task.priority);
    tasks
}

/// Interference candidates in declaration order.
#[implements("FR-247-AC-1")]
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

/// A response claim selects its named task; other claims visit priority order.
#[implements("FR-247-AC-1")]
pub(crate) fn analysed(subject: &ScheduleSubject) -> Vec<&ClosedFormTask> {
    match subject.claim() {
        ClosedFormScheduleClaim::Response { task: named, .. } => subject
            .task_set()
            .tasks()
            .iter()
            .find(|task| task.name == *named)
            .into_iter()
            .collect(),
        ClosedFormScheduleClaim::Schedulable(_) => by_priority(subject),
    }
}

/// The response claim's explicit bound, or the task's declared deadline.
#[implements("FR-247-AC-1")]
pub(crate) fn bound<'a>(subject: &'a ScheduleSubject, task: &'a ClosedFormTask) -> &'a Rational {
    match subject.claim() {
        ClosedFormScheduleClaim::Response { task: named, bound } if *named == task.name => bound,
        ClosedFormScheduleClaim::Response { .. } | ClosedFormScheduleClaim::Schedulable(_) => {
            &task.deadline
        }
    }
}

/// The analysis named by the stored native claim.
#[implements("FR-248-AC-1", "FR-248-AC-3")]
pub fn analysis(subject: &ScheduleSubject) -> ClosedFormAnalysis {
    match subject.claim() {
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => ClosedFormAnalysis::EdfQpa,
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Amc) => ClosedFormAnalysis::AmcRtb,
        ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
        | ClosedFormScheduleClaim::Response { .. } => ClosedFormAnalysis::FixedPriorityRta,
    }
}
