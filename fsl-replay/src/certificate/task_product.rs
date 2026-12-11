// SPDX-License-Identifier: AGPL-3.0-or-later
//! FSpec FR-418's task-product certificate member.

mod key;
mod replay;
mod vocabulary;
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
pub use vocabulary::{
    TaskArrivalKind, TaskClockCeiling, TaskClosureEvidence, TaskClosureMethod,
    TaskDiagonalConstraint, TaskDiagonalOperator, TaskProductCertificate, TaskQueueBound,
    TaskSubtraction, TaskTimeProgress,
};
pub(crate) use wire::same_source_transition;
pub(crate) use wire::{
    child, member, refuse, source_transition, source_transition_wire, WireResources,
};
pub use wire::{TaskProductShapeReason, TaskProductShapeRefusal};

/// A no-release closure member over `queue_bounds`, for codec tests.
#[cfg(test)]
pub(crate) fn closed_no_release_product(
    queue_bounds: Vec<TaskQueueBound>,
) -> Option<TaskProductCertificate> {
    (!queue_bounds.is_empty()).then(|| TaskProductCertificate {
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
