// SPDX-License-Identifier: AGPL-3.0-or-later
//! Producer construction of task rows and closure candidates.

use filament_exact::{
    divide, evaluate_integer_arithmetic, evaluate_rational_arithmetic, Bounds, DivisionMember,
    DivisionProfile, Integer, IntegerArithmetic, IntegerDomain, Outcome, Rational,
    RationalArithmetic, Stop, StorageBudget,
};
use fsl_replay_base::certificate::task_product::vocabulary;
use ix_trace_rs::implements;
use vocabulary::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskProductCertificate, TaskQueueBound, TaskSubtraction,
    TaskTimeProgress,
};

/// FR-419's candidate per-task finite slot bound, `ceil(D / T) + 1`.
///
/// The source reader still has to verify this against the checked task
/// declaration. A missing result means the quantities are non-positive
/// or the exact bound does not fit the wire's `u64` count.
///
/// # Errors
/// The kernel stop the division raised under the caller's bounds.
#[implements("FR-249-AC-1")]
pub fn task_queue_bound_candidate_max_jobs(
    interarrival: &Rational,
    relative_deadline: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<u64>, Stop> {
    let positive = |value: &Rational| !value.numerator().is_negative() && !value.is_zero();
    if !positive(interarrival) || !positive(relative_deadline) {
        return Ok(None);
    }
    let periods = match evaluate_rational_arithmetic(
        RationalArithmetic::Divide(relative_deadline, interarrival),
        None,
        bounds,
        storage,
    ) {
        Outcome::Completed(periods) => periods,
        Outcome::Stopped(stop) => return Err(stop),
    };
    let divide_periods = |member| match divide(
        DivisionProfile::Floor,
        member,
        periods.numerator(),
        periods.denominator(),
        &IntegerDomain::Mathematical,
        bounds,
        storage,
    ) {
        Outcome::Completed(value) => Ok(value),
        Outcome::Stopped(stop) => Err(stop),
    };
    let floor = divide_periods(DivisionMember::Quotient)?;
    let remainder = divide_periods(DivisionMember::Remainder)?;
    let ceiling = if remainder.is_zero() {
        floor
    } else {
        match evaluate_integer_arithmetic(
            IntegerArithmetic::Add(&floor, &Integer::one()),
            None,
            bounds,
            storage,
        ) {
            Outcome::Completed(ceiling) => ceiling,
            Outcome::Stopped(stop) => return Err(stop),
        }
    };
    Ok(ceiling.to_u64().and_then(|count| count.checked_add(1)))
}

/// Builds the FR-418 queue rows for one S3-checked task set, in its task
/// source order. Every row is derived from the checked declaration; the
/// certificate reader independently recomputes it before acceptance.
///
/// # Errors
/// The kernel stop a copy or the slot bound raised under the caller's bounds.
#[implements("FR-249-AC-1")]
pub fn task_queue_bounds_from_evaluator_task_set(
    task_set: &filament_checked::model::task::CheckedTaskSet,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<TaskQueueBound>>, Stop> {
    let copy = |value: &Rational| value.checked_copy(bounds, storage);
    let mut rows = Vec::new();
    rows.try_reserve_exact(task_set.tasks().len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: task_set
                .tasks()
                .len()
                .saturating_mul(size_of::<TaskQueueBound>()),
        })
    })?;
    for task in task_set.tasks() {
        bounds.poll()?;
        let (arrival, interarrival) = match task.arrival() {
            filament_checked::model::task::Arrival::Periodic { period } => {
                (TaskArrivalKind::Periodic, copy(period)?)
            }
            filament_checked::model::task::Arrival::Sporadic { min_interarrival } => {
                (TaskArrivalKind::Sporadic, copy(min_interarrival)?)
            }
        };
        let work_upper = match (task.wcet(), task.criticality()) {
            (
                filament_checked::model::task::Wcet::Single(wcet),
                filament_checked::model::task::Criticality::Lo,
            ) => copy(wcet)?,
            (
                filament_checked::model::task::Wcet::Dual { hi, .. },
                filament_checked::model::task::Criticality::Hi,
            ) => copy(hi)?,
            _ => return Ok(None),
        };
        let Some(max_jobs) =
            task_queue_bound_candidate_max_jobs(&interarrival, task.deadline(), bounds, storage)?
        else {
            return Ok(None);
        };
        rows.push(TaskQueueBound {
            task_set: task_set.name().to_owned(),
            task: task.name().to_owned(),
            arrival,
            interarrival,
            relative_deadline: copy(task.deadline())?,
            max_jitter: copy(task.jitter())?,
            work_lower: copy(task.bcet())?,
            work_upper,
            max_jobs,
        });
    }
    Ok(Some(rows))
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
///
/// # Errors
/// The kernel stop a queue row raised under the caller's bounds.
#[implements("FSpec-FR-418-AC-14")]
pub fn task_product_no_release_from_plan(
    plan: &fsl_eval::simulation::model::TaskProductPlan<'_>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<TaskProductCertificate>, Stop> {
    if !plan.releases.is_empty() {
        return Ok(None);
    }
    let Some(queue_bounds) = task_queue_bounds_from_evaluator_task_set(plan.task_set, bounds, storage)?
    else {
        return Ok(None);
    };
    Ok(task_product_closed_no_release_product(queue_bounds))
}
