// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's task-product certificate member.

use filament_exact::{Integer, NonZeroInteger, Rational};

mod vocabulary;
pub use vocabulary::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskDiagonalOperator, TaskProductCertificate, TaskQueueBound,
    TaskSubtraction, TaskTimeProgress,
};

mod key;
mod replay;
mod wire;

pub(crate) use crate::proof_result::certificate_refusals::{
    TaskProductKeyRefusal, TaskProductWireError,
};
pub(crate) use crate::reference_codec::TaskProductReferenceError;
pub(crate) use crate::task_transition::{action_name, TaskTransitionTemplate, ACTIONS};
pub use key::{
    TaskArrivalPhase, TaskJobPhase, TaskLiveJob, TaskPendingBudgetChange, TaskSchedulerControl,
};
pub use replay::{replay_task_product_trace, TaskProductTraceReplayRefusal};
pub(crate) use wire::same_source_transition;
pub(crate) use wire::{
    child, member, read_task_transition_template, refuse, source_transition,
    source_transition_wire, WireResources,
};
pub use wire::{
    TaskProductShapeReason, TaskProductShapeRefusal, TaskProductShapeRejection,
    TaskTransitionTemplateWire,
};

// Certificate construction and checking stay in this module. The plain
// FR-418 value vocabulary is owned by rank 0 in `vocabulary`.

impl TaskQueueBound {
    /// FR-419's candidate per-task finite slot bound, `ceil(D / T) + 1`.
    ///
    /// The source reader still has to verify this against the checked task
    /// declaration. A missing result means the quantities are non-positive
    /// or the exact bound does not fit the wire's `u64` count.
    pub fn candidate_max_jobs(
        interarrival: &Rational,
        relative_deadline: &Rational,
    ) -> Option<u64> {
        let zero = Rational::from_integer(Integer::zero());
        if interarrival <= &zero || relative_deadline <= &zero {
            return None;
        }
        let periods = relative_deadline.div(interarrival)?;
        let denominator = NonZeroInteger::try_from(periods.denominator()).ok()?;
        let (floor, remainder) = periods.numerator().div_mod_floor(denominator);
        let ceiling = if remainder.is_zero() {
            floor
        } else {
            floor.add(&Integer::one())
        };
        ceiling.to_u64()?.checked_add(1)
    }

    /// Builds the FR-418 queue rows for one S3-checked task set, in its task
    /// source order. Every row is derived from the checked declaration; the
    /// certificate reader independently recomputes it before acceptance.
    pub fn from_evaluator_task_set(
        task_set: &filament_checked::model::task::CheckedTaskSet,
    ) -> Option<Vec<Self>> {
        task_set
            .tasks()
            .iter()
            .map(|task| {
                let (arrival, interarrival) = match task.arrival() {
                    filament_checked::model::task::Arrival::Periodic { period } => {
                        (TaskArrivalKind::Periodic, period.clone())
                    }
                    filament_checked::model::task::Arrival::Sporadic { min_interarrival } => {
                        (TaskArrivalKind::Sporadic, min_interarrival.clone())
                    }
                };
                let work_upper = match (task.wcet(), task.criticality()) {
                    (
                        filament_checked::model::task::Wcet::Single(wcet),
                        filament_checked::model::task::Criticality::Lo,
                    ) => wcet.clone(),
                    (
                        filament_checked::model::task::Wcet::Dual { hi, .. },
                        filament_checked::model::task::Criticality::Hi,
                    ) => hi.clone(),
                    _ => return None,
                };
                let max_jobs = Self::candidate_max_jobs(&interarrival, task.deadline())?;
                Some(Self {
                    task_set: task_set.name().to_owned(),
                    task: task.name().to_owned(),
                    arrival,
                    interarrival,
                    relative_deadline: task.deadline().clone(),
                    max_jitter: task.jitter().clone(),
                    work_lower: task.bcet().clone(),
                    work_upper,
                    max_jobs,
                })
            })
            .collect()
    }
}
impl TaskProductCertificate {
    /// FSpec FR-415/FR-418's bounded-subtraction abstraction discriminator.
    pub const ABSTRACTION: &'static str = "bounded-subtraction-diagonal/v1";

    /// Whether the task rows exactly reproduce the selected S3-checked task
    /// set. This is only the checked-input part of FR-418; a reader must also
    /// recompute task-product successors, clocks and closure evidence.
    #[ix_trace_rs::string_edge]
    pub fn matches_checked_task_set(
        &self,
        task_set: &filament_checked::model::task::CheckedTaskSet,
    ) -> bool {
        self.abstraction == Self::ABSTRACTION
            && TaskQueueBound::from_evaluator_task_set(task_set)
                .is_some_and(|rows| rows == self.queue_bounds)
    }

    /// Builds a finite-product certificate member when every checked queue
    /// row has singleton work and its finite slot cap sums without overflow.
    /// The certificate checker still recomputes the product closure.
    pub fn closed_finite_product(
        queue_bounds: Vec<TaskQueueBound>,
        clock_ceilings: Vec<TaskClockCeiling>,
        diagonal_constraints: Vec<TaskDiagonalConstraint>,
        subtractions: Vec<TaskSubtraction>,
    ) -> Option<Self> {
        if queue_bounds.is_empty()
            || queue_bounds
                .iter()
                .any(|row| row.work_lower != row.work_upper || row.max_jobs == 0)
        {
            return None;
        }
        let live_job_cap = queue_bounds
            .iter()
            .try_fold(0_u64, |sum, row| sum.checked_add(row.max_jobs))?;
        (live_job_cap > 0).then_some(Self {
            abstraction: Self::ABSTRACTION,
            queue_bounds,
            clock_ceilings,
            diagonal_constraints,
            subtractions,
            time_progress: TaskTimeProgress {
                method: TaskClosureMethod::ClosedFiniteProduct,
                live_job_cap,
                closure: TaskClosureEvidence::RecomputeAllReachableSuccessors,
            },
        })
    }

    /// Builds the certificate member for a closed source graph only when
    /// the caller has separately established that no checked task release is
    /// reachable. The FR-418 reader must independently reprove that fact.
    pub fn closed_no_release_product(queue_bounds: Vec<TaskQueueBound>) -> Option<Self> {
        if queue_bounds.is_empty() {
            return None;
        }
        Some(Self {
            abstraction: Self::ABSTRACTION,
            queue_bounds,
            clock_ceilings: Vec::new(),
            diagonal_constraints: Vec::new(),
            subtractions: Vec::new(),
            time_progress: TaskTimeProgress {
                method: TaskClosureMethod::ClosedNoReleaseProduct,
                live_job_cap: 0,
                closure: TaskClosureEvidence::RecomputeAllSourceSuccessorsNoTaskRelease,
            },
        })
    }

    /// Builds the FR-418 no-release closure candidate from the selected
    /// checked task plan. The independent reader must still prove that the
    /// source graph reaches no release binding before accepting it.
    pub fn no_release_from_plan(
        plan: &fsl_eval::simulation::model::TaskProductPlan<'_>,
    ) -> Option<Self> {
        if !plan.releases.is_empty() {
            return None;
        }
        let queue_bounds = TaskQueueBound::from_evaluator_task_set(plan.task_set)?;
        Self::closed_no_release_product(queue_bounds)
    }
}
