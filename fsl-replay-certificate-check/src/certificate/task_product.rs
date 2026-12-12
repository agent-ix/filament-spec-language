// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's task-product certificate member.

use filament_exact::{Integer, NonZeroInteger, Rational};
use ix_trace_rs::implements;

use fsl_replay_base::certificate::task_product::vocabulary;
pub use vocabulary::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskDiagonalOperator, TaskProductCertificate, TaskQueueBound,
    TaskSubtraction, TaskTimeProgress,
};

use fsl_replay_base::certificate::task_product::key;
mod replay;
pub mod wire;

pub(crate) use self::wire::{
    task_product_from_wire, task_product_from_wire_with_references, task_product_to_wire,
    task_product_to_wire_with_references,
};
pub use self::wire::{TaskProductShapeReason, TaskProductShapeRefusal, TaskTransitionTemplateWire};
<<<<<<< HEAD:fsl-replay-certificate-check/src/certificate/task_product.rs
pub(crate) use crate::proof_result::certificate_refusals::{
    TaskProductKeyRefusal,
};
pub(crate) use fsl_replay_base::reference_codec::TaskProductWireError;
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

// Certificate construction and checking stay in this module. The plain
// FR-418 value vocabulary is owned by rank 0 in `vocabulary`.

/// FR-419's candidate per-task finite slot bound, `ceil(D / T) + 1`.
///
/// The source reader still has to verify this against the checked task
/// declaration. A missing result means the quantities are non-positive
/// or the exact bound does not fit the wire's `u64` count.
pub fn task_queue_bound_candidate_max_jobs(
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
#[implements("FR-249-AC-1")]
pub fn task_queue_bounds_from_evaluator_task_set(
    task_set: &filament_checked::model::task::CheckedTaskSet,
) -> Option<Vec<TaskQueueBound>> {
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
            let max_jobs = task_queue_bound_candidate_max_jobs(&interarrival, task.deadline())?;
            Some(TaskQueueBound {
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
/// Whether the task rows exactly reproduce the selected S3-checked task
/// set. This is only the checked-input part of FR-418; a reader must also
/// recompute task-product successors, clocks and closure evidence.
#[ix_trace_rs::string_edge]
pub fn task_product_matches_checked_task_set(
    certificate: &TaskProductCertificate,
    task_set: &filament_checked::model::task::CheckedTaskSet,
) -> bool {
    certificate.abstraction == TaskProductCertificate::ABSTRACTION
        && task_queue_bounds_from_evaluator_task_set(task_set)
            .is_some_and(|rows| rows == certificate.queue_bounds)
}

/// Builds a finite-product certificate member when every checked queue
/// row has singleton work and its finite slot cap sums without overflow.
/// The certificate checker still recomputes the product closure.
#[implements("FSpec-FR-418-AC-11")]
pub fn task_product_closed_finite_product(
    queue_bounds: Vec<TaskQueueBound>,
    clock_ceilings: Vec<TaskClockCeiling>,
    diagonal_constraints: Vec<TaskDiagonalConstraint>,
    subtractions: Vec<TaskSubtraction>,
) -> Option<TaskProductCertificate> {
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
    (live_job_cap > 0).then_some(TaskProductCertificate {
        abstraction: TaskProductCertificate::ABSTRACTION,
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
#[implements("FSpec-FR-418-AC-14")]
pub fn task_product_closed_no_release_product(
    queue_bounds: Vec<TaskQueueBound>,
) -> Option<TaskProductCertificate> {
    if queue_bounds.is_empty() {
        return None;
    }
    Some(TaskProductCertificate {
        abstraction: TaskProductCertificate::ABSTRACTION,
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
#[implements("FSpec-FR-418-AC-14")]
pub fn task_product_no_release_from_plan(
    plan: &fsl_eval::simulation::model::TaskProductPlan<'_>,
) -> Option<TaskProductCertificate> {
    if !plan.releases.is_empty() {
        return None;
    }
    let queue_bounds = task_queue_bounds_from_evaluator_task_set(plan.task_set)?;
    task_product_closed_no_release_product(queue_bounds)
}
