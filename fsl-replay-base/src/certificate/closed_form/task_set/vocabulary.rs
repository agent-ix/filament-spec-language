// SPDX-License-Identifier: AGPL-3.0-or-later
//! Plain task-set and claim records shared with the zone engine (FR-246).

use filament_checked::model::task::{Arrival, Criticality, SchedulingPolicy, Wcet};
use filament_exact::{Identifier, Rational};
use fsl_foundation::QualifiedName;

impl TaskSet {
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

impl ScheduleSubject {
    /// The task set.
    pub fn task_set(&self) -> &TaskSet {
        &self.task_set
    }

    /// The claim.
    pub fn claim(&self) -> &ClosedFormScheduleClaim {
        &self.claim
    }
}

/// One task of a task set (RT-1). A smaller `priority` is a higher
/// priority (FSpec FR-419).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ClosedFormTask {
    /// The task's name.
    pub name: Identifier,
    /// Its arrival and `T`.
    pub arrival: Arrival,
    /// Its relative deadline `D`.
    pub deadline: Rational,
    /// Its WCET.
    pub wcet: Wcet,
    /// Its priority, stated for fixed-priority and AMC claims.
    pub priority: Option<u64>,
    /// Its criticality.
    pub criticality: Criticality,
    /// Its release jitter `J`; zero when undeclared.
    pub jitter: Rational,
    /// Its blocking term `B`; zero when undeclared.
    pub blocking: Rational,
}

/// A claim over a task set (RT-3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum ClosedFormScheduleClaim {
    /// `schedulable S under P`.
    Schedulable(SchedulingPolicy),
    /// `response S.τ <= d under fixed-priority`.
    Response {
        /// The task whose worst-case response time is bounded.
        task: Identifier,
        /// The bound `d`.
        bound: Rational,
    },
}

/// A time member a task states, for a refusal to name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TimeMember {
    /// The period or minimum inter-arrival time.
    Period,
    /// The relative deadline.
    Deadline,
    /// A WCET budget.
    Wcet,
    /// The release jitter.
    Jitter,
    /// The blocking term.
    Blocking,
}

/// FR-246's refusals of a task set or a claim over it, each with the
/// catalog code and cause it carries. The span a frontend attaches is the
/// frontend's.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskSetRefusal {
    /// The task set declares no task.
    #[error(
        "invalid_timed_model/invalid-task-set: task set {task_set} declares no task",
        task_set = .task_set.render_dotted()
    )]
    Empty {
        /// The task set.
        task_set: QualifiedName,
    },
    /// A period, minimum inter-arrival time, deadline or WCET is not
    /// positive.
    #[error("invalid_timed_model/invalid-task-set: task {} states a non-positive {member:?}", .task.as_str())]
    NotPositive {
        /// The task.
        task: Identifier,
        /// The member.
        member: TimeMember,
    },
    /// A jitter or blocking term is negative.
    #[error("invalid_timed_model/invalid-task-set: task {} states a negative {member:?}", .task.as_str())]
    Negative {
        /// The task.
        task: Identifier,
        /// The member.
        member: TimeMember,
    },
    /// A `HI` task's `C(LO)` exceeds its `C(HI)`.
    #[error("invalid_timed_model/invalid-task-set: task {} has C(LO) above C(HI)", .task.as_str())]
    BudgetOrder {
        /// The task.
        task: Identifier,
    },
    /// A `LO` task states dual budgets.
    #[error("invalid_timed_model/invalid-task-set: LO task {} states dual budgets", .task.as_str())]
    LoDualBudgets {
        /// The task.
        task: Identifier,
    },
    /// Two tasks share a name.
    #[error("conflicting_declaration/duplicate-declaration: two tasks are named {}", .task.as_str())]
    DuplicateTask {
        /// The shared name.
        task: Identifier,
    },
    /// A fixed-priority or AMC claim over a task with no priority.
    #[error("invalid_timed_model/invalid-task-set: task {} states no priority", .task.as_str())]
    MissingPriority {
        /// The task.
        task: Identifier,
    },
    /// A fixed-priority or AMC claim over two tasks of one priority.
    #[error("invalid_timed_model/invalid-task-set: tasks {} and {} share priority {priority}", .first.as_str(), .second.as_str())]
    PriorityClash {
        /// The earlier task.
        first: Identifier,
        /// The later task.
        second: Identifier,
        /// The shared priority.
        priority: u64,
    },
    /// A response claim names a task the set does not hold.
    #[error("missing_declaration/missing-name: the task set holds no task {}", .task.as_str())]
    UnknownTask {
        /// The named task.
        task: Identifier,
    },
    /// An `edf` claim over a task that states jitter or blocking, which the
    /// processor-demand test does not account for: it would settle a
    /// schedule that fixed priority refutes.
    #[error("invalid_timed_model/invalid-task-set: an edf claim ignores {member:?}, task {} states one", .task.as_str())]
    EdfIgnoresTerm {
        /// The task.
        task: Identifier,
        /// The member the test does not account for.
        member: TimeMember,
    },
    /// An AMC claim over a task whose deadline exceeds its period, which
    /// AMC-rtb does not cover.
    #[error("invalid_timed_model/invalid-task-set: AMC-rtb covers no deadline beyond the period, task {} states one", .task.as_str())]
    AmcDeadlineBeyondPeriod {
        /// The task.
        task: Identifier,
    },
}

/// Native declarations of a task set for one preemptive uniprocessor.
/// Each producer or checker admits these members before judging a claim.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSet {
    /// The supplied task-set identity.
    pub name: QualifiedName,
    /// ClosedFormTask declarations in their supplied order.
    pub tasks: Vec<ClosedFormTask>,
}

/// Native task-set and claim members, admitted independently by EN-7 and
/// the closed-form checker (FR-246). Its obligation identity binds every
/// premise (RT-2); CG mints that identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ScheduleSubject {
    /// The supplied task-set declarations.
    pub task_set: TaskSet,
    /// The supplied scheduling claim.
    pub claim: ClosedFormScheduleClaim,
}
