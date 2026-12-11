// SPDX-License-Identifier: AGPL-3.0-or-later
//! The plain data of FSpec FR-418's task-product certificate member, which the
//! zone engine writes and the certificate checker reads. Nothing here derives
//! or accepts a row.

use filament_exact::{Integer, Rational};

use crate::task_transition::TaskTransitionTemplate;

/// A checked arrival rule copied into the FR-418 task-product certificate.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskArrivalKind {
    /// A release is enabled exactly at every period.
    Periodic,
    /// Releases are separated by at least the stated interarrival time.
    Sporadic,
}

impl TaskArrivalKind {
    /// The exact FSpec FR-418 JSON spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Periodic => "periodic",
            Self::Sporadic => "sporadic",
        }
    }
}

/// The queue and work bounds for one checked task (FSpec FR-418).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskQueueBound {
    /// The task-set name.
    pub task_set: String,
    /// The task name.
    pub task: String,
    /// The declared arrival kind.
    pub arrival: TaskArrivalKind,
    /// The enforced minimum interarrival time.
    pub interarrival: Rational,
    /// The nominal relative deadline.
    pub relative_deadline: Rational,
    /// The maximum release jitter.
    pub max_jitter: Rational,
    /// The declared lower work bound.
    pub work_lower: Rational,
    /// The declared upper work bound.
    pub work_upper: Rational,
    /// The checked finite candidate slot bound.
    pub max_jobs: u64,
}

/// One scheduler-clock ceiling in FR-418's certificate.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskClockCeiling {
    /// The auxiliary clock name.
    pub clock: String,
    /// Its positive ceiling in scaled clock units, of any size (FR-418
    /// writes it as an arbitrary-precision integer string).
    pub maximum: Integer,
}

/// The comparison used by an FR-418 diagonal constraint.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskDiagonalOperator {
    /// `<`.
    Less,
    /// `<=`.
    LessOrEqual,
    /// `>`.
    Greater,
    /// `>=`.
    GreaterOrEqual,
}

impl TaskDiagonalOperator {
    /// The exact FSpec FR-418 JSON spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Less => "<",
            Self::LessOrEqual => "<=",
            Self::Greater => ">",
            Self::GreaterOrEqual => ">=",
        }
    }
}

/// One FSpec FR-418 diagonal constraint.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskDiagonalConstraint {
    /// The left auxiliary clock.
    pub left: String,
    /// Its comparison with `right`.
    pub operator: TaskDiagonalOperator,
    /// The right auxiliary clock.
    pub right: String,
    /// The scaled integer constant.
    pub constant: Integer,
}

/// One bounded-subtraction update in the exact finite abstraction.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskSubtraction {
    /// The finite task scheduler edge.
    pub transition: TaskTransitionTemplate,
    /// The clock place updated.
    pub clock: String,
    /// The strictly positive scaled amount, of any size.
    pub constant: Integer,
}

/// The independently checked closure claim the producer supplies for
/// FR-418 to rederive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskClosureMethod {
    /// Complete finite source-plus-scheduler product.
    ClosedFiniteProduct,
    /// Complete source graph with no reachable task-release binding.
    ClosedNoReleaseProduct,
}

impl TaskClosureMethod {
    /// The exact FSpec FR-418 JSON spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ClosedFiniteProduct => "closed-finite-product/v1",
            Self::ClosedNoReleaseProduct => "closed-no-release-product/v1",
        }
    }
}

/// The closure check the certificate reader must recompute (FSpec FR-418).
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TaskClosureEvidence {
    /// Recompute every reachable product successor.
    RecomputeAllReachableSuccessors,
    /// Recompute the closed source graph and prove no task release is reachable.
    RecomputeAllSourceSuccessorsNoTaskRelease,
}

impl TaskClosureEvidence {
    /// The exact FSpec FR-418 JSON spelling.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::RecomputeAllReachableSuccessors => "recompute-all-reachable-successors/v1",
            Self::RecomputeAllSourceSuccessorsNoTaskRelease => {
                "recompute-all-source-successors-no-task-release/v1"
            }
        }
    }
}

/// FR-418's typed task-product certificate member.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TaskProductCertificate {
    /// The FSpec FR-415 bounded subtraction abstraction discriminator.
    pub abstraction: &'static str,
    /// The task-specific clock ceilings.
    pub clock_ceilings: Vec<TaskClockCeiling>,
    /// The auxiliary diagonal constraints.
    pub diagonal_constraints: Vec<TaskDiagonalConstraint>,
    /// Checked task queue bounds, in source order.
    pub queue_bounds: Vec<TaskQueueBound>,
    /// Bounded subtraction updates, in canonical transition order.
    pub subtractions: Vec<TaskSubtraction>,
    /// The closure method and declared live-job cap, which FR-418 recomputes.
    pub time_progress: TaskTimeProgress,
}

impl TaskProductCertificate {
    /// FSpec FR-415/FR-418's bounded-subtraction abstraction discriminator.
    pub const ABSTRACTION: &'static str = "bounded-subtraction-diagonal/v1";
}

/// The structured `time_progress` member of FR-418's task-product schema.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TaskTimeProgress {
    /// The selected finite closure rule.
    pub method: TaskClosureMethod,
    /// The claimed number of simultaneously live job slots.
    pub live_job_cap: u64,
    /// The closure witness the reader must recompute.
    pub closure: TaskClosureEvidence,
}
