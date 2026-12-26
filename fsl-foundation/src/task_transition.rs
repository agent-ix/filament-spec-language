// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared task-product transition data used by evaluation, production and replay.

use alloc::{boxed::Box, string::String};

use filament_exact::{Rational, StorageBox};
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
///
/// The four exact job quantities are each held in a [`StorageBox`] admitted
/// under the producer's bounds and storage owner (`StorageBox::admitted`):
/// their bytes are reserved before the allocation, a clone shares the
/// allocation and its lease, and the bytes are released when the last clone
/// drops.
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
    pub demand: StorageBox<Rational>,
    /// The exact release delay selected for this job.
    pub jitter: StorageBox<Rational>,
    /// The absolute deadline measured from nominal activation.
    pub deadline: StorageBox<Rational>,
    /// The declared priority, absent when the task has none.
    pub priority: Option<u64>,
    /// The exact high-mode allowance increase on a budget-change step only.
    pub budget_delta: Option<StorageBox<Rational>>,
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

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::vec::Vec;
    use filament_exact::{Bounds, Integer, Stop, StorageBudget, StorageClass};
    use ix_trace_rs::trace;

    fn rational(numerator: i64, bounds: &Bounds, scratch: &StorageBudget) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(1_i64),
            bounds,
            scratch,
        )
        .expect("a small rational")
    }

    /// One job quantity admitted under `storage`, as a task-product producer
    /// admits it.
    fn quantity(
        numerator: i64,
        bounds: &Bounds,
        scratch: &StorageBudget,
        storage: &StorageBudget,
    ) -> Result<StorageBox<Rational>, Stop> {
        StorageBox::admitted(rational(numerator, bounds, scratch), bounds, storage)
    }

    fn identity(
        bounds: &Bounds,
        scratch: &StorageBudget,
        storage: &StorageBudget,
    ) -> Result<TaskTransitionIdentity, Stop> {
        let release = ModelTransition::new(
            String::from(r#""tick""#),
            None,
            Vec::new(),
            filament_canonical::Limits::new(64),
        )
        .expect("a canonical transition");
        Ok(TaskTransitionIdentity {
            action: TaskTransitionAction::BudgetChange,
            task_set: String::from("tasks"),
            task: String::from("t"),
            job: 0,
            slot: 0,
            generation: 0,
            release,
            source_transition: None,
            demand: quantity(3, bounds, scratch, storage)?,
            jitter: quantity(1, bounds, scratch, storage)?,
            deadline: quantity(7, bounds, scratch, storage)?,
            priority: None,
            budget_delta: Some(quantity(2, bounds, scratch, storage)?),
        })
    }

    #[test]
    #[trace("FR-255-AC-8")]
    fn task_quantities_hold_their_reserved_bytes_and_a_clone_shares_them() {
        let (bounds, scratch) = crate::test_context::context();
        let storage = StorageBudget::new(StorageClass::Builder, 1 << 16);
        let one = quantity(1, &bounds, &scratch, &storage).expect("one quantity");
        let per_quantity = storage.live();
        assert!(
            per_quantity > 0,
            "a quantity reserves its shared allocation"
        );
        drop(one);
        assert_eq!(storage.live(), 0);

        let held = 4 * per_quantity;
        let admitted = identity(&bounds, &scratch, &storage).expect("admitted");
        assert_eq!(storage.live(), held);
        let copy = TaskProductTransition::Task(Box::new(admitted.clone()));
        assert_eq!(storage.live(), held, "a clone shares the leases");
        drop(admitted);
        assert_eq!(storage.live(), held, "the clone still holds the bytes");
        drop(copy);
        assert_eq!(storage.live(), 0);

        let exact = StorageBudget::new(StorageClass::Builder, held);
        assert!(identity(&bounds, &scratch, &exact).is_ok());
        let short = StorageBudget::new(StorageClass::Builder, held - 1);
        let stop = identity(&bounds, &scratch, &short).expect_err("one byte short");
        assert!(matches!(
            stop,
            Stop::Physical(filament_exact::PhysicalStop::WorkspaceLimit { bound, .. })
                if bound == held - 1
        ));
        assert_eq!(short.live(), 0, "a refused identity retains nothing");
    }
}
