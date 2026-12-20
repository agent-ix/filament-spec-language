// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's task-product certificate member.

use filament_exact::{Integer, Rational, RationalArithmetic, Stop};
use fsl_eval::context::EvalContext;

use super::exact_ops::{is_positive, order, rational, whole};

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
pub(crate) use crate::proof_result::certificate_refusals::TaskProductKeyRefusal;
pub(crate) use crate::task_transition::TaskTransitionTemplate;
pub use key::{
    TaskArrivalPhase, TaskJobPhase, TaskLiveJob, TaskPendingBudgetChange, TaskSchedulerControl,
};
pub use replay::{replay_task_product_trace, TaskProductTraceReplayRefusal};
pub(crate) use wire::same_source_transition;
pub(crate) use wire::{
    child, member, read_task_transition_template, refuse, source_transition,
    source_transition_wire, WireResources,
};

// Preserve the public candidate API while keeping its implementation producer-owned.
pub use crate::task_candidates::*;

/// Whether the task rows exactly reproduce the selected S3-checked task
/// set. This is only the checked-input part of FR-418; a reader must also
/// recompute task-product successors, clocks and closure evidence. Every
/// exact product and order is admitted against `ctx`'s route; a stop is
/// returned unchanged.
///
/// # Errors
/// The route's stop.
#[ix_trace_rs::string_edge]
pub fn task_product_matches_checked_task_set(
    certificate: &TaskProductCertificate,
    task_set: &filament_checked::model::task::CheckedTaskSet,
    ctx: &EvalContext<'_>,
) -> Result<bool, Stop> {
    use filament_checked::model::task::{Arrival, Criticality, Wcet};

    let rows = &certificate.queue_bounds;
    if certificate.abstraction != TaskProductCertificate::ABSTRACTION
        || rows.len() != task_set.tasks().len()
    {
        return Ok(false);
    }
    for (row, task) in rows.iter().zip(task_set.tasks()) {
        ctx.bounds().poll()?;
        let (arrival, spacing) = match task.arrival() {
            Arrival::Periodic { period } => (TaskArrivalKind::Periodic, period),
            Arrival::Sporadic { min_interarrival } => (TaskArrivalKind::Sporadic, min_interarrival),
        };
        let upper = match (task.criticality(), task.wcet()) {
            (Criticality::Lo, Wcet::Single(work)) => work,
            (Criticality::Hi, Wcet::Dual { hi, .. }) => hi,
            _ => return Ok(false),
        };
        if row.task_set != task_set.name()
            || row.task != task.name()
            || row.arrival != arrival
            || &row.interarrival != spacing
            || &row.relative_deadline != task.deadline()
            || &row.max_jitter != task.jitter()
            || &row.work_lower != task.bcet()
            || &row.work_upper != upper
            || !is_positive(spacing)
            || !is_positive(task.deadline())
            || row.max_jobs < 2
        {
            return Ok(false);
        }
        // For n = ceil(D / T) + 1, (n - 2)T < D <= (n - 1)T.
        // Check the submitted count without repeating the producer's division.
        let multiple = |n: u64| -> Result<Rational, Stop> {
            let count = whole(&Integer::from(n), ctx)?;
            rational(RationalArithmetic::Multiply(spacing, &count), ctx)
        };
        if order(&multiple(row.max_jobs - 2)?, task.deadline(), ctx)?.is_ge()
            || order(task.deadline(), &multiple(row.max_jobs - 1)?, ctx)?.is_gt()
        {
            return Ok(false);
        }
    }
    Ok(true)
}
