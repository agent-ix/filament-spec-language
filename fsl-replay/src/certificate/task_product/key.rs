// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native scheduler-control and refusal data shared by independent key writers.

use filament_semantic_value::model_transition::ModelTransition;
use fsl_eval::simulation::model::{AllowancePhase, CriticalityMode};

/// Whether a task has been activated yet. The age since its last arrival is
/// an arrival clock, so only the phase is discrete.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TaskArrivalPhase {
    /// No activation has happened yet.
    NotArrived,
    /// At least one activation has happened; its age is the arrival clock.
    Arrived,
}

/// Where a live job is in the scheduler.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum TaskJobPhase {
    /// Activated and waiting out its release jitter.
    Pending,
    /// Released and waiting in the ready queue.
    Ready,
    /// Running on the processor.
    Running,
}

/// One live job, by its finite identity.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskLiveJob {
    /// The task's position in the task set.
    pub task: usize,
    /// Zero-based canonical rank among this task's live jobs.
    pub rank: u64,
    /// The finite slot bound to the rank.
    pub slot: u64,
    /// Pending, ready or running.
    pub phase: TaskJobPhase,
    /// Whether the job has received service. Its service clock is live
    /// exactly then, and a DBM cannot tell a live clock at zero from a dead
    /// one, so the key states it.
    pub started: bool,
    /// The execution allowance available to the job.
    pub allowance: AllowancePhase,
    /// The source operation that activated the job.
    pub release: ModelTransition,
}

/// A mode switch that has not yet raised a live job's allowance.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskPendingBudgetChange {
    /// The task's position in the task set.
    pub task: usize,
    /// The affected job's rank.
    pub rank: u64,
    /// The source transition of the entry into HI.
    pub source_transition: ModelTransition,
}

/// The scheduler control of a task-product state.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSchedulerControl {
    /// Each task's arrival phase, in task-set order.
    pub arrivals: Vec<TaskArrivalPhase>,
    /// The live jobs.
    pub jobs: Vec<TaskLiveJob>,
    /// The ready queue, front first, as `(task, rank)` of each `Ready` job.
    pub queue: Vec<(usize, u64)>,
    /// The monotone criticality mode.
    pub mode: CriticalityMode,
    /// The pending allowance changes.
    pub pending_budget_changes: Vec<TaskPendingBudgetChange>,
    /// The deadline-miss latch.
    pub missed: bool,
}

/// Why a scheduler control is not a canonical product key.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TaskProductKeyRefusal {
    /// A job or change names a task outside the arrival list.
    #[error("a live job names task {task}, outside the task set")]
    UnknownTask {
        /// The named task.
        task: usize,
    },
    /// A task's ranks are not `0..n` without repeats.
    #[error("task {task}'s live-job ranks are not 0..n")]
    RankNotDense {
        /// The task.
        task: usize,
    },
    /// Two live jobs of one task share a slot.
    #[error("task {task} has two live jobs in slot {slot}")]
    SlotShared {
        /// The task.
        task: usize,
        /// The shared slot.
        slot: u64,
    },
    /// More than one job is running.
    #[error("more than one job is running")]
    MultipleRunning,
    /// The queue is not exactly the ready jobs, each once.
    #[error("the ready queue is not the set of ready jobs")]
    QueueMismatch,
    /// A pending change names no live job.
    #[error("a pending budget change names no live job")]
    DanglingChange,
    /// Two pending changes name one job.
    #[error("two pending budget changes name one job")]
    DuplicateChange,
    /// A source transition has no canonical spelling.
    #[error("a source transition has no canonical identity")]
    Transition,
}
