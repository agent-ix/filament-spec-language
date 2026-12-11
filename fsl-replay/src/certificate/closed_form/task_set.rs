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
use filament_exact::{Identifier, Rational};
use fsl_foundation::diagnostic::Code;

use crate::proof_result::claim_forms::ClosedFormAnalysis;
use fsl_foundation::QualifiedName;

mod vocabulary;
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

impl TaskSetRefusal {
    /// The catalog code of this refusal.
    pub fn code(&self) -> Code {
        match self {
            Self::DuplicateTask { .. } => Code::ConflictingDeclaration,
            Self::UnknownTask { .. } => Code::MissingDeclaration,
            Self::Empty { .. }
            | Self::NotPositive { .. }
            | Self::Negative { .. }
            | Self::BudgetOrder { .. }
            | Self::LoDualBudgets { .. }
            | Self::MissingPriority { .. }
            | Self::PriorityClash { .. }
            | Self::EdfIgnoresTerm { .. }
            | Self::AmcDeadlineBeyondPeriod { .. } => Code::InvalidTimedModel,
        }
    }

    /// The catalog cause under [`Self::code`].
    pub fn cause(&self) -> &'static str {
        match self {
            Self::DuplicateTask { .. } => "duplicate-declaration",
            Self::UnknownTask { .. } => "missing-name",
            Self::Empty { .. }
            | Self::NotPositive { .. }
            | Self::Negative { .. }
            | Self::BudgetOrder { .. }
            | Self::LoDualBudgets { .. }
            | Self::MissingPriority { .. }
            | Self::PriorityClash { .. }
            | Self::EdfIgnoresTerm { .. }
            | Self::AmcDeadlineBeyondPeriod { .. } => "invalid-task-set",
        }
    }
}

impl TaskSet {
    /// Admit `tasks` as the task set `name`.
    pub fn new(name: QualifiedName, tasks: Vec<ClosedFormTask>) -> Result<Self, TaskSetRefusal> {
        if tasks.is_empty() {
            return Err(TaskSetRefusal::Empty { task_set: name });
        }
        for (index, task) in tasks.iter().enumerate() {
            if tasks[..index].iter().any(|seen| seen.name == task.name) {
                return Err(TaskSetRefusal::DuplicateTask {
                    task: task.name.clone(),
                });
            }
            check_task(task)?;
        }
        Ok(Self { name, tasks })
    }

    /// The task set's name.
    pub fn name(&self) -> &QualifiedName {
        &self.name
    }

    /// The tasks, in declared order.
    pub fn tasks(&self) -> &[ClosedFormTask] {
        &self.tasks
    }

    /// The task named `name`.
    pub fn task(&self, name: &Identifier) -> Option<&ClosedFormTask> {
        self.tasks.iter().find(|task| &task.name == name)
    }
}

fn check_task(task: &ClosedFormTask) -> Result<(), TaskSetRefusal> {
    let zero = Rational::from_integer(filament_exact::Integer::zero());
    let positive = |value: &Rational, member| {
        if *value > zero {
            Ok(())
        } else {
            Err(TaskSetRefusal::NotPositive {
                task: task.name.clone(),
                member,
            })
        }
    };
    let non_negative = |value: &Rational, member| {
        if *value >= zero {
            Ok(())
        } else {
            Err(TaskSetRefusal::Negative {
                task: task.name.clone(),
                member,
            })
        }
    };
    positive(task.arrival.interval(), TimeMember::Period)?;
    positive(&task.deadline, TimeMember::Deadline)?;
    positive(task.wcet.lo(), TimeMember::Wcet)?;
    positive(task.wcet.hi(), TimeMember::Wcet)?;
    non_negative(&task.jitter, TimeMember::Jitter)?;
    non_negative(&task.blocking, TimeMember::Blocking)?;
    match (&task.wcet, task.criticality) {
        (Wcet::Dual { .. }, Criticality::Lo) => Err(TaskSetRefusal::LoDualBudgets {
            task: task.name.clone(),
        }),
        (Wcet::Dual { lo, hi }, Criticality::Hi) if lo > hi => Err(TaskSetRefusal::BudgetOrder {
            task: task.name.clone(),
        }),
        _ => Ok(()),
    }
}

impl ScheduleSubject {
    /// Admit `claim` over `task_set`: a fixed-priority, AMC or response
    /// claim needs a distinct priority on every task, a response claim
    /// names a task of the set, and an `edf` claim reads no priority and
    /// refuses a task with jitter or blocking, which its test ignores.
    pub fn new(task_set: TaskSet, claim: ClosedFormScheduleClaim) -> Result<Self, TaskSetRefusal> {
        match &claim {
            ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => {
                let zero = Rational::from_integer(filament_exact::Integer::zero());
                for task in task_set.tasks() {
                    for (member, value) in [
                        (TimeMember::Jitter, &task.jitter),
                        (TimeMember::Blocking, &task.blocking),
                    ] {
                        if *value != zero {
                            return Err(TaskSetRefusal::EdfIgnoresTerm {
                                task: task.name.clone(),
                                member,
                            });
                        }
                    }
                }
            }
            ClosedFormScheduleClaim::Schedulable(policy) => {
                check_priorities(&task_set)?;
                if *policy == SchedulingPolicy::Amc {
                    if let Some(task) = task_set
                        .tasks()
                        .iter()
                        .find(|task| task.deadline > *task.arrival.interval())
                    {
                        return Err(TaskSetRefusal::AmcDeadlineBeyondPeriod {
                            task: task.name.clone(),
                        });
                    }
                }
            }
            ClosedFormScheduleClaim::Response { task, .. } => {
                check_priorities(&task_set)?;
                if task_set.task(task).is_none() {
                    return Err(TaskSetRefusal::UnknownTask { task: task.clone() });
                }
            }
        }
        Ok(Self { task_set, claim })
    }

    /// The task set.
    pub fn task_set(&self) -> &TaskSet {
        &self.task_set
    }

    /// The claim.
    pub fn claim(&self) -> &ClosedFormScheduleClaim {
        &self.claim
    }

    /// The closed-form analysis the claim names (RT-7).
    pub fn analysis(&self) -> ClosedFormAnalysis {
        match &self.claim {
            ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Edf) => {
                ClosedFormAnalysis::EdfQpa
            }
            ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::Amc) => {
                ClosedFormAnalysis::AmcRtb
            }
            ClosedFormScheduleClaim::Schedulable(SchedulingPolicy::FixedPriority)
            | ClosedFormScheduleClaim::Response { .. } => ClosedFormAnalysis::FixedPriorityRta,
        }
    }

    /// The tasks a fixed-priority or AMC analysis visits, highest priority
    /// first. Every task of such a subject has a priority.
    pub fn by_priority(&self) -> Vec<&ClosedFormTask> {
        let mut tasks: Vec<&ClosedFormTask> = self.task_set.tasks().iter().collect();
        tasks.sort_by_key(|task| task.priority);
        tasks
    }

    /// The tasks of higher priority than `task`.
    pub fn higher_priority<'a>(
        &'a self,
        task: &'a ClosedFormTask,
    ) -> impl Iterator<Item = &'a ClosedFormTask> {
        self.task_set
            .tasks()
            .iter()
            .filter(move |other| other.priority < task.priority)
    }

    /// The bound a task's response time is held to: the claim's `d` for the
    /// task a response claim names, the task's deadline otherwise.
    pub fn bound<'a>(&'a self, task: &'a ClosedFormTask) -> &'a Rational {
        match &self.claim {
            ClosedFormScheduleClaim::Response { task: named, bound } if *named == task.name => {
                bound
            }
            ClosedFormScheduleClaim::Response { .. } | ClosedFormScheduleClaim::Schedulable(_) => {
                &task.deadline
            }
        }
    }

    /// The tasks the claim's fixed-priority analysis covers: the named task
    /// for a response claim, every task otherwise, highest priority first.
    pub fn analysed(&self) -> Vec<&ClosedFormTask> {
        match &self.claim {
            ClosedFormScheduleClaim::Response { task, .. } => {
                self.task_set.task(task).into_iter().collect()
            }
            ClosedFormScheduleClaim::Schedulable(_) => self.by_priority(),
        }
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
