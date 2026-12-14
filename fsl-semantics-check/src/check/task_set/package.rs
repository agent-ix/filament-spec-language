// SPDX-License-Identifier: AGPL-3.0-or-later
//! Task declarations read from authenticated package schedulability rows.

use filament_checked::construct;
use filament_checked::model::task::{
    Arrival, CheckedModeSwitch, CheckedRelease, CheckedScheduleClaim, CheckedTaskSet,
    CheckedTaskSets, Criticality, ProbabilisticOperation, ScheduleClaim, SchedulingPolicy, Wcet,
};
use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedSchedulabilityClaimRef,
    CheckedSchedulabilityKind, CheckedSchedulingPolicy, CheckedTaskArrival, CheckedTaskCriticality,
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
}

#[implements("FR-940-AC-76")]
fn rational(read: CheckedLiteralRead<'_>) -> Result<Rational, PackageTaskRefusal> {
    match read.value {
        CheckedLiteralValue::Integer(value) => Ok(Rational::from_integer(value)),
        CheckedLiteralValue::Rational {
            numerator,
            denominator,
        } => Rational::new(numerator, denominator).map_err(|_| PackageTaskRefusal::Time),
        _ => Err(PackageTaskRefusal::Time),
    }
}

/// Retain the authenticated task premises in the provider's shared task set.
#[implements("FR-940-AC-76")]
pub fn package_task_set(
    claim: CheckedSchedulabilityClaimRef<'_>,
    unit: Option<String>,
    unit_node: Option<NodeKey>,
    dimension_node: Option<NodeKey>,
) -> Result<CheckedTaskSet, PackageTaskRefusal> {
    let tasks = claim
        .tasks()
        .map(|task| {
            let period = rational(task.period())?;
            let wcet = rational(task.wcet())?;
            let wcet = match task.wcet_hi() {
                Some(hi) => Wcet::Dual {
                    lo: wcet,
                    hi: rational(hi)?,
                },
                None => Wcet::Single(wcet),
            };
            let priority = task
                .priority()
                .map(|priority| match priority.value {
                    CheckedLiteralValue::Integer(value) => {
                        value.to_u64().ok_or(PackageTaskRefusal::Priority)
                    }
                    _ => Err(PackageTaskRefusal::Priority),
                })
                .transpose()?;
            Ok(construct::task(
                task.name().to_owned(),
                match task.arrival() {
                    CheckedTaskArrival::Periodic => Arrival::Periodic { period },
                    CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                        min_interarrival: period,
                    },
                },
                rational(task.deadline())?,
                rational(task.bcet())?,
                wcet,
                priority,
                match task.criticality() {
                    CheckedTaskCriticality::Lo => Criticality::Lo,
                    CheckedTaskCriticality::Hi => Criticality::Hi,
                },
                rational(task.jitter())?,
                rational(task.blocking())?,
            ))
        })
        .collect::<Result<Vec<_>, PackageTaskRefusal>>()?;
    Ok(construct::checked_task_set(
        claim.task_set().to_owned(),
        unit,
        unit_node,
        dimension_node,
        tasks,
    ))
}

/// Preserve the admitted claim's original identity and policy.
#[implements("FR-940-AC-76")]
pub fn package_schedule_claim(
    name: String,
    claim: CheckedSchedulabilityClaimRef<'_>,
    node: NodeKey,
) -> Result<CheckedScheduleClaim, PackageTaskRefusal> {
    let policy = match claim.policy() {
        CheckedSchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
        CheckedSchedulingPolicy::Edf => SchedulingPolicy::Edf,
        CheckedSchedulingPolicy::Amc => SchedulingPolicy::Amc,
    };
    let kind = match claim.kind() {
        CheckedSchedulabilityKind::Schedulable => ScheduleClaim::Schedulable(policy),
        CheckedSchedulabilityKind::Response => ScheduleClaim::Response {
            task: claim
                .response_task()
                .ok_or(PackageTaskRefusal::Response)?
                .to_owned(),
            bound: rational(claim.response_bound().ok_or(PackageTaskRefusal::Response)?)?,
        },
    };
    Ok(construct::checked_schedule_claim(
        name,
        claim.task_set().to_owned(),
        kind,
        Some(node),
        claim.occurrence().ordinal,
    ))
}

/// Attach an authenticated task binding to its resolved selected operation.
#[implements("FR-940-AC-76")]
pub fn package_task_release(
    claim: CheckedSchedulabilityClaimRef<'_>,
    binding: filament_contract_model::CheckedSchedulabilityReleaseBindingRef<'_>,
    operation: ProbabilisticOperation,
) -> CheckedRelease {
    construct::checked_release(
        claim.task_set().to_owned(),
        binding.task_name().to_owned(),
        operation,
    )
}

/// Attach an authenticated mode binding to its resolved selected operation.
#[implements("FR-940-AC-76")]
pub fn package_task_mode_switch(
    claim: CheckedSchedulabilityClaimRef<'_>,
    operation: ProbabilisticOperation,
) -> CheckedModeSwitch {
    construct::checked_mode_switch(claim.task_set().to_owned(), operation)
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
