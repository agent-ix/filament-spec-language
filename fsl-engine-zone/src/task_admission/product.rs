// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer-derived FR-418 queue rows and finite-product closure members.

use ix_trace_rs::implements;

use filament_checked::model::task::{Arrival, CheckedTaskSet, Criticality, Wcet};
use filament_exact::{Integer, NonZeroInteger, Rational};
use fsl_replay_base::certificate::task_product::vocabulary::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskProductCertificate, TaskQueueBound, TaskSubtraction,
    TaskTimeProgress,
};

#[implements("FR-249-AC-7")]
fn slots(interarrival: &Rational, deadline: &Rational) -> Option<u64> {
    let zero = Rational::from_integer(Integer::zero());
    if interarrival <= &zero || deadline <= &zero {
        return None;
    }
    let ratio = deadline.div(interarrival)?;
    let denominator = NonZeroInteger::try_from(ratio.denominator()).ok()?;
    let (whole, remainder) = ratio.numerator().div_mod_floor(denominator);
    let rounded = if remainder.is_zero() {
        whole
    } else {
        whole.add(&Integer::one())
    };
    rounded.to_u64()?.checked_add(1)
}

/// Derive queue rows in checked declaration order using exact `ceil(D/T)+1`.
#[implements("FR-249-AC-7")]
pub fn queue_bounds(task_set: &CheckedTaskSet) -> Option<Vec<TaskQueueBound>> {
    let mut rows = Vec::with_capacity(task_set.tasks().len());
    for task in task_set.tasks() {
        let (arrival, interarrival) = match task.arrival() {
            Arrival::Periodic { period } => (TaskArrivalKind::Periodic, period),
            Arrival::Sporadic { min_interarrival } => (TaskArrivalKind::Sporadic, min_interarrival),
        };
        let work_upper = match (task.wcet(), task.criticality()) {
            (Wcet::Single(value), Criticality::Lo) => value,
            (Wcet::Dual { hi, .. }, Criticality::Hi) => hi,
            (Wcet::Single(_), Criticality::Hi) | (Wcet::Dual { .. }, Criticality::Lo) => {
                return None
            }
        };
        rows.push(TaskQueueBound {
            task_set: task_set.name().to_owned(),
            task: task.name().to_owned(),
            arrival,
            interarrival: interarrival.clone(),
            relative_deadline: task.deadline().clone(),
            max_jitter: task.jitter().clone(),
            work_lower: task.bcet().clone(),
            work_upper: work_upper.clone(),
            max_jobs: slots(interarrival, task.deadline())?,
        });
    }
    Some(rows)
}

/// State a finite-product closure only for singleton work and a finite live cap.
#[implements("FR-249-AC-1")]
pub fn closed_finite_product(
    queue_bounds: Vec<TaskQueueBound>,
    clock_ceilings: Vec<TaskClockCeiling>,
    diagonal_constraints: Vec<TaskDiagonalConstraint>,
    subtractions: Vec<TaskSubtraction>,
) -> Option<TaskProductCertificate> {
    if queue_bounds.is_empty() {
        return None;
    }
    let mut live_job_cap = 0_u64;
    for row in &queue_bounds {
        if row.work_lower != row.work_upper || row.max_jobs == 0 {
            return None;
        }
        live_job_cap = live_job_cap.checked_add(row.max_jobs)?;
    }
    Some(TaskProductCertificate {
        abstraction: "bounded-subtraction-diagonal/v1",
        clock_ceilings,
        diagonal_constraints,
        queue_bounds,
        subtractions,
        time_progress: TaskTimeProgress {
            method: TaskClosureMethod::ClosedFiniteProduct,
            live_job_cap,
            closure: TaskClosureEvidence::RecomputeAllReachableSuccessors,
        },
    })
}

/// State source closure after the producer has proved no release reachable.
pub fn closed_no_release_product(
    queue_bounds: Vec<TaskQueueBound>,
) -> Option<TaskProductCertificate> {
    if queue_bounds.is_empty() {
        return None;
    }
    Some(TaskProductCertificate {
        abstraction: "bounded-subtraction-diagonal/v1",
        clock_ceilings: Vec::new(),
        diagonal_constraints: Vec::new(),
        queue_bounds,
        subtractions: Vec::new(),
        time_progress: TaskTimeProgress {
            method: TaskClosureMethod::ClosedNoReleaseProduct,
            live_job_cap: 0,
            closure: TaskClosureEvidence::RecomputeAllSourceSuccessorsNoTaskRelease,
        },
    })
}
