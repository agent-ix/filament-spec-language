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
    /// A strictly admitted task body no longer has its declared closed shape.
    #[error("the admitted task body lacks its declared binding")]
    Shape,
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

/// Original admission at each task field lookup and scalar constructor.
/// The capability carries no task semantics or replacement allowance.
pub trait PackageTaskFunding {
    /// The original caller stop or the same typed task conversion fault.
    type Error: From<PackageTaskRefusal>;
    /// Admit this actual field visit or retained output before performing it.
    fn charge(
        &mut self,
        kind: filament_contract_model::NativeJoinChargeKind,
        amount: u128,
    ) -> Result<(), Self::Error>;
    /// Read the original literal with the caller's native decoder.
    fn literal<'a>(
        &mut self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<CheckedLiteralRead<'a>>, Self::Error>;
    /// Construct the same native rational under the original caller.
    fn rational(&mut self, read: CheckedLiteralRead<'_>) -> Result<Rational, Self::Error>;
}

struct OrdinaryTaskFunding;
impl PackageTaskFunding for OrdinaryTaskFunding {
    type Error = PackageTaskRefusal;
    fn charge(
        &mut self,
        _: filament_contract_model::NativeJoinChargeKind,
        _: u128,
    ) -> Result<(), Self::Error> {
        Ok(())
    }
    fn literal<'a>(
        &mut self,
        term: &'a filament_contract_model::CheckedTerm,
    ) -> Result<Option<CheckedLiteralRead<'a>>, Self::Error> {
        Ok(term.literal_read())
    }
    fn rational(&mut self, read: CheckedLiteralRead<'_>) -> Result<Rational, Self::Error> {
        rational(read)
    }
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn binding<'a, F: PackageTaskFunding>(
    body: &'a filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut F,
) -> Result<&'a filament_contract_model::CheckedTerm, F::Error> {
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
fn literal<'a, F: PackageTaskFunding>(
    body: &'a filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut F,
) -> Result<CheckedLiteralRead<'a>, F::Error> {
    let term = binding(body, field, funding)?;
    funding
        .literal(term)?
        .ok_or_else(|| PackageTaskRefusal::Time.into())
}

#[implements("FR-940-AC-76", "FR-940-AC-67")]
fn time<F: PackageTaskFunding>(
    body: &filament_contract_model::CheckedTerm,
    field: &str,
    funding: &mut F,
) -> Result<Rational, F::Error> {
    let read = literal(body, field, funding)?;
    funding.rational(read)
}

/// The first admitted task's time-type identity, without scalar parsing.
///
/// # Errors
/// Preserves the closed-shape fault or original caller stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub fn package_task_time_type_with<'a, F: PackageTaskFunding>(
    claim: CheckedSchedulabilityClaimRef<'a>,
    funding: &mut F,
) -> Result<&'a filament_contract_model::CheckedNodeId, F::Error> {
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

/// Retain authenticated task premises using the same shared constructor.
///
/// # Errors
/// Preserves the original native task representation refusal.
#[implements("FR-940-AC-76")]
pub fn package_task_set(
    claim: CheckedSchedulabilityClaimRef<'_>,
    unit: Option<String>,
    unit_node: Option<NodeKey>,
    dimension_node: Option<NodeKey>,
) -> Result<CheckedTaskSet, PackageTaskRefusal> {
    package_task_set_with(
        claim,
        unit,
        unit_node,
        dimension_node,
        &mut OrdinaryTaskFunding,
    )
}

/// Convert the same original task fields under the caller's admission.
///
/// # Errors
/// Preserves the task conversion fault or the caller's first stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub fn package_task_set_with<F: PackageTaskFunding>(
    claim: CheckedSchedulabilityClaimRef<'_>,
    unit: Option<String>,
    unit_node: Option<NodeKey>,
    dimension_node: Option<NodeKey>,
    funding: &mut F,
) -> Result<CheckedTaskSet, F::Error> {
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
        tasks.push(construct::task(
            task.name().to_owned(),
            match task.arrival() {
                CheckedTaskArrival::Periodic => Arrival::Periodic { period },
                CheckedTaskArrival::Sporadic => Arrival::Sporadic {
                    min_interarrival: period,
                },
            },
            deadline,
            bcet,
            wcet,
            priority,
            match task.criticality() {
                CheckedTaskCriticality::Lo => Criticality::Lo,
                CheckedTaskCriticality::Hi => Criticality::Hi,
            },
            jitter,
            blocking,
        ));
    }
    funding.charge(Work, claim.task_set().len() as u128)?;
    funding.charge(Storage, 1 + claim.task_set().len() as u128)?;
    Ok(construct::checked_task_set(
        claim.task_set().to_owned(),
        unit,
        unit_node,
        dimension_node,
        tasks,
    ))
}

/// Preserve the admitted claim's original identity and policy.
///
/// # Errors
/// The original response bound or native task conversion refusal.
#[implements("FR-940-AC-76")]
pub fn package_schedule_claim(
    name: String,
    claim: CheckedSchedulabilityClaimRef<'_>,
    node: NodeKey,
) -> Result<CheckedScheduleClaim, PackageTaskRefusal> {
    package_schedule_claim_with(name, claim, node, &mut OrdinaryTaskFunding)
}

/// Preserve that same claim through the original funded scalar readers.
///
/// # Errors
/// The original typed response fault or caller stop.
#[implements("FR-940-AC-76", "FR-940-AC-67")]
pub fn package_schedule_claim_with<F: PackageTaskFunding>(
    name: String,
    claim: CheckedSchedulabilityClaimRef<'_>,
    node: NodeKey,
    funding: &mut F,
) -> Result<CheckedScheduleClaim, F::Error> {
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
