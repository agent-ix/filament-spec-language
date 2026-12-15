// SPDX-License-Identifier: AGPL-3.0-or-later
//! Native task premises supplied by the admitted package reader.

use filament_checked::construct;
use filament_checked::model::task::{
    Arrival, CheckedModeSwitch, CheckedRelease, CheckedScheduleClaim, CheckedTaskSet,
    CheckedTaskSets, Criticality, ProbabilisticOperation, ScheduleClaim, Task, Wcet,
};
use filament_exact::{NodeKey, Rational};
use ix_trace_rs::implements;

/// A native task member that an authenticated row cannot represent.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum PackageTaskRefusal {
    /// A task time member is not an exact integer or rational.
    #[error("the admitted task has a non-rational time member")]
    Time,
    /// A priority does not fit the provider's priority representation.
    #[error("the admitted task priority does not fit u64")]
    Priority,
    /// A response row lacks its admitted task or bound.
    #[error("the admitted response claim lacks its task or bound")]
    Response,
    /// A strictly admitted task body no longer has its declared closed shape.
    #[error("the admitted task body lacks its declared binding")]
    Shape,
}

/// One admitted task in the selected task set's unit. The package reader
/// supplies the exact native values before retaining the checked task.
pub struct PackageTask {
    /// Authored task name.
    pub name: String,
    /// Period or minimum interarrival time.
    pub arrival: Arrival,
    /// Relative deadline.
    pub deadline: Rational,
    /// Best-case execution time.
    pub bcet: Rational,
    /// Single or dual worst-case execution time.
    pub wcet: Wcet,
    /// Priority when supplied by the declaration.
    pub priority: Option<u64>,
    /// Declared criticality level.
    pub criticality: Criticality,
    /// Release jitter.
    pub jitter: Rational,
    /// Blocking time.
    pub blocking: Rational,
}

impl From<PackageTask> for Task {
    #[implements("FR-940-AC-76")]
    fn from(task: PackageTask) -> Self {
        construct::task(
            task.name,
            task.arrival,
            task.deadline,
            task.bcet,
            task.wcet,
            task.priority,
            task.criticality,
            task.jitter,
            task.blocking,
        )
    }
}

/// Retain authenticated task premises using the shared constructor.
#[implements("FR-940-AC-76")]
pub fn package_task_set(
    name: String,
    unit: Option<String>,
    unit_node: Option<NodeKey>,
    dimension_node: Option<NodeKey>,
    tasks: Vec<Task>,
) -> CheckedTaskSet {
    construct::checked_task_set(name, unit, unit_node, dimension_node, tasks)
}

/// Preserve the admitted claim's original declaration and occurrence.
#[implements("FR-940-AC-76")]
pub fn package_schedule_claim(
    name: String,
    task_set: String,
    kind: ScheduleClaim,
    node: NodeKey,
    ordinal: u64,
) -> CheckedScheduleClaim {
    construct::checked_schedule_claim(name, task_set, kind, Some(node), ordinal)
}

/// Attach an authenticated task binding to its resolved selected operation.
#[implements("FR-940-AC-76")]
pub fn package_task_release(
    task_set: &str,
    task: &str,
    operation: ProbabilisticOperation,
) -> CheckedRelease {
    construct::checked_release(task_set.to_owned(), task.to_owned(), operation)
}

/// Attach an authenticated mode binding to its resolved selected operation.
#[implements("FR-940-AC-76")]
pub fn package_task_mode_switch(
    task_set: &str,
    operation: ProbabilisticOperation,
) -> CheckedModeSwitch {
    construct::checked_mode_switch(task_set.to_owned(), operation)
}

/// Publish the task premises with their existing shared provider representation.
#[implements("FR-940-AC-76")]
pub fn package_task_sets(
    sets: Vec<CheckedTaskSet>,
    claims: Vec<CheckedScheduleClaim>,
    releases: Vec<CheckedRelease>,
    switches: Vec<CheckedModeSwitch>,
) -> CheckedTaskSets {
    construct::checked_task_sets(sets, claims, releases, switches)
}
