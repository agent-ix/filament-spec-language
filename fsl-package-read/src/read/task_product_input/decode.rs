// SPDX-License-Identifier: AGPL-3.0-or-later
//! Task declarations read from authenticated package schedulability rows.

use filament_checked::model::task::{
    Arrival, CheckedScheduleClaim, CheckedTaskSet, Criticality, ScheduleClaim, SchedulingPolicy,
    Wcet,
};
use filament_contract_model::{
    CheckedLiteralRead, CheckedLiteralValue, CheckedSchedulabilityClaimRef,
    CheckedSchedulabilityKind, CheckedSchedulingPolicy, CheckedTaskArrival, CheckedTaskCriticality,
};
use filament_exact::{NodeKey, Rational};
use fsl_semantics::source::{
    package_schedule_claim, package_task_set, PackageTask, PackageTaskRefusal,
};
use ix_trace_rs::implements;

use super::{TaskFunding, TaskInputRefusal};

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn binding<'a>(
    body: &'a filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<&'a filament_contract_model::CheckedTerm, TaskInputRefusal> {
    use filament_contract_model::{CheckedTerm, NativeJoinChargeKind::Work};
    let CheckedTerm::Aggregate { members, .. } = body else {
        return Err(PackageTaskRefusal::Shape.into());
    };
    for member in members {
        funding.charge(Work, 1)?;
        if let CheckedTerm::Binding { name, value, .. } = member {
            funding.charge(Work, name.len() as u128 + field.len() as u128)?;
            if name.as_ref() == field {
                return Ok(value);
            }
        }
    }
    Err(PackageTaskRefusal::Shape.into())
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn literal<'a>(
    body: &'a filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<CheckedLiteralRead<'a>, TaskInputRefusal> {
    let term = binding(body, field, funding)?;
    funding
        .literal(term)?
        .ok_or_else(|| PackageTaskRefusal::Time.into())
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn time(
    body: &filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<Rational, TaskInputRefusal> {
    let read = literal(body, field, funding)?;
    funding.rational(read)
}

/// The first admitted task's time-type identity, without scalar parsing.
///
/// # Errors
/// Preserves the closed-shape fault or original caller stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub(super) fn time_type<'a>(
    claim: CheckedSchedulabilityClaimRef<'a>,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<&'a filament_contract_model::CheckedNodeId, TaskInputRefusal> {
    use filament_contract_model::CheckedTerm;
    let CheckedTerm::Aggregate { members, .. } = binding(claim.body(), "tasks", funding)? else {
        return Err(PackageTaskRefusal::Shape.into());
    };
    funding.charge(filament_contract_model::NativeJoinChargeKind::Work, 1)?;
    let first = members.first().ok_or(PackageTaskRefusal::Shape)?;
    let CheckedTerm::Literal { type_id, .. } = binding(first, "deadline", funding)? else {
        return Err(PackageTaskRefusal::Shape.into());
    };
    Ok(type_id)
}

/// Convert the same original task fields under the caller's admission.
///
/// # Errors
/// Preserves the task conversion fault or the caller's first stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub(super) fn task_set(
    claim: CheckedSchedulabilityClaimRef<'_>,
    unit: Option<String>,
    unit_node: Option<NodeKey>,
    dimension_node: Option<NodeKey>,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<CheckedTaskSet, TaskInputRefusal> {
    use filament_contract_model::{
        CheckedTerm,
        NativeJoinChargeKind::{Storage, Work},
    };
    let CheckedTerm::Aggregate {
        members: task_bodies,
        ..
    } = binding(claim.body(), "tasks", funding)?
    else {
        return Err(PackageTaskRefusal::Shape.into());
    };
    let mut tasks = Vec::new();
    for (task, body) in claim.tasks().zip(task_bodies) {
        funding.charge(Work, 1)?;
        funding.charge(Storage, 1 + task.name().len() as u128)?;
        let period = time(body, "period", funding)?;
        let lo = time(body, "wcet", funding)?;
        let high = binding(body, "wcet_hi", funding)?;
        let wcet = match funding.literal(high)? {
            Some(read) => Wcet::Dual {
                lo,
                hi: funding.rational(read)?,
            },
            None => Wcet::Single(lo),
        };
        let priority = binding(body, "priority", funding)?;
        let priority = match funding.literal(priority)? {
            None => None,
            Some(read) => {
                funding.charge(Work, 1)?;
                Some(match read.value {
                    CheckedLiteralValue::Integer(value) => {
                        value.to_u64().ok_or(PackageTaskRefusal::Priority)?
                    }
                    _ => return Err(PackageTaskRefusal::Priority.into()),
                })
            }
        };
        let deadline = time(body, "deadline", funding)?;
        let bcet = time(body, "bcet", funding)?;
        let jitter = time(body, "jitter", funding)?;
        let blocking = time(body, "blocking", funding)?;
        funding.charge(Work, 2 + task.name().len() as u128)?;
        funding.charge(Storage, 1)?;
        tasks.push(
            PackageTask {
                name: task.name().to_owned(),
                arrival: match task.arrival() {
                    CheckedTaskArrival::Periodic => Arrival::Periodic { period },
                    CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                        min_interarrival: period,
                    },
                },
                deadline,
                bcet,
                wcet,
                priority,
                criticality: match task.criticality() {
                    CheckedTaskCriticality::Lo => Criticality::Lo,
                    CheckedTaskCriticality::Hi => Criticality::Hi,
                },
                jitter,
                blocking,
            }
            .into(),
        );
    }
    funding.charge(Work, claim.task_set().len() as u128)?;
    funding.charge(Storage, 1 + claim.task_set().len() as u128)?;
    Ok(package_task_set(
        claim.task_set().to_owned(),
        unit,
        unit_node,
        dimension_node,
        tasks,
    ))
}

/// Preserve that same claim through the original funded scalar readers.
///
/// # Errors
/// The original typed response fault or caller stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub(super) fn schedule_claim(
    name: String,
    claim: CheckedSchedulabilityClaimRef<'_>,
    node: NodeKey,
    funding: &mut TaskFunding<'_, '_>,
) -> Result<CheckedScheduleClaim, TaskInputRefusal> {
    use filament_contract_model::NativeJoinChargeKind::{Storage, Work};
    funding.charge(Work, 1)?;
    let policy = match claim.policy() {
        CheckedSchedulingPolicy::FixedPriority => SchedulingPolicy::FixedPriority,
        CheckedSchedulingPolicy::Edf => SchedulingPolicy::Edf,
        CheckedSchedulingPolicy::Amc => SchedulingPolicy::Amc,
    };
    funding.charge(Work, 1)?;
    let kind = match claim.kind() {
        CheckedSchedulabilityKind::Schedulable => ScheduleClaim::Schedulable(policy),
        CheckedSchedulabilityKind::Response => {
            let task = claim.response_task().ok_or(PackageTaskRefusal::Response)?;
            funding.charge(Work, task.len() as u128)?;
            funding.charge(Storage, 1 + task.len() as u128)?;
            ScheduleClaim::Response {
                task: task.to_owned(),
                bound: time(claim.body(), "bound", funding)?,
            }
        }
    };
    funding.charge(Work, claim.task_set().len() as u128)?;
    funding.charge(Storage, 1 + claim.task_set().len() as u128)?;
    Ok(package_schedule_claim(
        name,
        claim.task_set().to_owned(),
        kind,
        node,
        claim.occurrence().ordinal,
    ))
}
