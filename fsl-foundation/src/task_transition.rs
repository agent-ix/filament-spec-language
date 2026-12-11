// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared task-product transition data used by evaluation, production and replay.

use alloc::{boxed::Box, string::String};

use filament_exact::Rational;
use filament_semantic_value::model_transition::ModelTransition;

/// An action in the task-product scheduler (FSpec FR-419).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskTransitionAction {
    /// A source transition nominally activates one task job.
    Activate,
    /// The job becomes available after its selected release jitter.
    Release,
    /// The scheduler starts running the job.
    Dispatch,
    /// The scheduler stops the job because a higher-ranked job is ready.
    Preempt,
    /// The scheduler starts a previously preempted job again.
    Resume,
    /// The job has received its selected total demand.
    Complete,
    /// A source mode change increases a live high-criticality job's allowance.
    BudgetChange,
    /// The job's nominal deadline is reached with positive remaining work.
    DeadlineMiss,
}

/// Exact identity and provenance of one derived task-scheduler step
/// (FSpec FR-181/FR-419).
///
/// The identity repeats immutable job fields on each step. `job` is the
/// zero-based occurrence among all nominal activations of the task, regardless
/// of which bound source operation activated it. `slot` and `generation`
/// identify its storage while live. Certificate edges use FR-418's finite
/// template instead.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskTransitionIdentity {
    /// The scheduler action.
    pub action: TaskTransitionAction,
    /// The checked task-set name.
    pub task_set: String,
    /// The checked task name.
    pub task: String,
    /// The exact activation occurrence shared across this task's release operations.
    pub job: u64,
    /// The finite slot that stores this live job.
    pub slot: u64,
    /// The number of times this slot has been reused.
    pub generation: u64,
    /// The source operation whose transition activated the job.
    pub release: ModelTransition,
    /// The source transition that enabled this scheduler step, when present.
    pub source_transition: Option<ModelTransition>,
    /// The exact demand selected for this job.
    pub demand: Rational,
    /// The exact release delay selected for this job.
    pub jitter: Rational,
    /// The absolute deadline measured from nominal activation.
    pub deadline: Rational,
    /// The declared priority, absent when the task has none.
    pub priority: Option<u64>,
    /// The exact high-mode allowance increase on a budget-change step only.
    pub budget_delta: Option<Rational>,
}

/// A transition on the lowered task-product subject, preserving the existing
/// source-transition and FR-364 task-transition wire arms.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TaskProductTransition {
    /// A source transition that activates no checked task.
    Source(ModelTransition),
    /// A source-synchronized or autonomous scheduler action.
    Task(Box<TaskTransitionIdentity>),
    /// The timed source is quiescent and lets time elapse forever without a
    /// discrete source or scheduler step (FR-181 terminal stutter).
    TerminalStutter,
}
