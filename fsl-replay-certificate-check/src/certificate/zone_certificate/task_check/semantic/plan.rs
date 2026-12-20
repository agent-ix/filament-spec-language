// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker selection of checked task declarations and finite slot bounds.

use ix_trace_rs::implements;

use super::funding::{self, Checked, Funding};
use crate::certificate::exact_ops;

use filament_checked::model::task::{Arrival, Criticality, Task, Wcet};
use filament_checked::model::temporal::TimeSourceKind;
use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{
    TaskProductModeSwitch, TaskProductPlan, TaskProductPlanRefusal, TaskProductRelease,
    TaskProductTask, TimedSystem,
};

/// Resolve the authored claim and its model/package-qualified declarations.
#[implements("FR-249-AC-7", "FR-249-AC-18", "FR-940-AC-76")]
pub(in super::super) fn select<'a>(
    timed: &TimedSystem<'_, 'a>,
    authored: &filament_checked::model::task::CheckedScheduleClaim,
    funding: &dyn Funding,
) -> Checked<TaskProductPlan<'a>> {
    funding::spend(funding, 1)?;
    if !matches!(timed.source().source(), TimeSourceKind::Dense) {
        return Err(TaskProductPlanRefusal::RequiresDenseTime.into());
    }
    let authored_node = authored
        .node()
        .ok_or(TaskProductPlanRefusal::MissingClaim)?;
    let declarations = timed
        .system()
        .input()
        .task_sets_for_identity_funded(
            authored_node,
            authored.occurrence(),
            "claim",
            &mut |units| funding::spend(funding, units),
            &mut |left, right| funding::same_key(funding, left, right),
        )?
        .ok_or(TaskProductPlanRefusal::MissingClaim)?;
    let mut claim = None;
    for candidate in declarations.claims() {
        funding::spend(
            funding,
            candidate
                .name()
                .len()
                .saturating_add(authored.name().len())
                .saturating_add(candidate.task_set().len())
                .saturating_add(authored.task_set().len())
                .saturating_add(1),
        )?;
        if candidate.name() != authored.name()
            || candidate.task_set() != authored.task_set()
            || candidate.occurrence() != authored.occurrence()
        {
            continue;
        }
        if let Some(candidate_node) = candidate.node() {
            if funding::same_key(funding, candidate_node, authored_node)? {
                claim = Some(candidate);
                break;
            }
        }
    }
    let claim = claim.ok_or(TaskProductPlanRefusal::MissingClaim)?;
    for candidate in declarations.task_sets() {
        funding::spend(
            funding,
            candidate
                .name()
                .len()
                .saturating_add(claim.task_set().len())
                .saturating_add(1),
        )?;
    }
    let task_set = declarations
        .task_sets()
        .iter()
        .find(|candidate| candidate.name() == claim.task_set())
        .ok_or(TaskProductPlanRefusal::MissingTaskSet)?;
    funding::spend(
        funding,
        declarations
            .releases()
            .len()
            .saturating_add(declarations.mode_switches().len()),
    )?;
    let operations = timed.system().operations();
    // Operation keys and timed nodes carry the checked package identity.
    // A spelling alone can denote different models in different units.
    let selected_model = timed.model().model_node().package();
    let mut releases = Vec::new();
    for release in declarations.releases() {
        funding::spend(
            funding,
            release
                .task_set()
                .len()
                .saturating_add(task_set.name().len())
                .saturating_add(release.operation().model().len())
                .saturating_add(timed.model().model().len())
                .saturating_add(1),
        )?;
        if release.task_set() != task_set.name() {
            continue;
        }
        let owner = &release.operation().key().package;
        funding::spend(funding, owner.len().saturating_add(selected_model.len()))?;
        if owner != selected_model {
            return Err(TaskProductPlanRefusal::UnknownTimedOperation.into());
        }
        funding::spend(funding, task_set.tasks().len())?;
        for candidate in task_set.tasks() {
            funding::spend(
                funding,
                candidate
                    .name()
                    .len()
                    .saturating_add(release.task().len())
                    .saturating_add(1),
            )?;
        }
        let task = task_set
            .tasks()
            .iter()
            .find(|task| task.name() == release.task())
            .ok_or(TaskProductPlanRefusal::MissingTaskSet)?;
        funding::spend(funding, operations.len())?;
        for (_, name, spelling) in &operations {
            funding::spend(
                funding,
                name.len()
                    .saturating_add(spelling.len())
                    .saturating_add(release.operation().name().len())
                    .saturating_add(1),
            )?;
        }
        let operation = operations
            .iter()
            .find(|(owner, name, _)| {
                owner == release.operation().declaring() && *name == release.operation().name()
            })
            .map(|(_, _, spelling)| (*spelling).to_owned())
            .ok_or(TaskProductPlanRefusal::UnknownTimedOperation)?;
        funding::push(
            funding,
            &mut releases,
            TaskProductRelease {
                release,
                task,
                operation,
            },
        )?;
    }
    let mut mode_switches = Vec::new();
    for declaration in declarations.mode_switches() {
        funding::spend(
            funding,
            declaration
                .task_set()
                .len()
                .saturating_add(task_set.name().len())
                .saturating_add(declaration.operation().model().len())
                .saturating_add(timed.model().model().len())
                .saturating_add(1),
        )?;
        if declaration.task_set() != task_set.name() {
            continue;
        }
        let owner = &declaration.operation().key().package;
        funding::spend(funding, owner.len().saturating_add(selected_model.len()))?;
        if owner != selected_model {
            continue;
        }
        funding::spend(funding, operations.len())?;
        for (_, name, spelling) in &operations {
            funding::spend(
                funding,
                name.len()
                    .saturating_add(spelling.len())
                    .saturating_add(declaration.operation().name().len())
                    .saturating_add(1),
            )?;
        }
        let operation = operations
            .iter()
            .find(|(owner, name, _)| {
                owner == declaration.operation().declaring()
                    && *name == declaration.operation().name()
            })
            .map(|(_, _, spelling)| (*spelling).to_owned())
            .ok_or(TaskProductPlanRefusal::UnknownTimedOperation)?;
        funding::push(
            funding,
            &mut mode_switches,
            TaskProductModeSwitch {
                declaration,
                operation,
            },
        )?;
    }
    let mut tasks = Vec::new();
    for (task_index, task) in task_set.tasks().iter().enumerate() {
        funding::spend(funding, 1)?;
        let ratio = match exact_ops::rational(
            filament_exact::RationalArithmetic::Divide(task.deadline(), spacing(task)),
            funding.route(),
        ) {
            Ok(ratio) => ratio,
            Err(filament_exact::Stop::Semantic(_)) => {
                return Err(TaskProductPlanRefusal::TaskQueueBoundOverflow.into())
            }
            Err(stop) => return Err(stop.into()),
        };
        let (whole, remainder) =
            exact_ops::floor_div_mod(ratio.numerator(), ratio.denominator(), funding.route())?;
        let ceiling = if remainder.is_zero() {
            whole
        } else {
            exact_ops::integer(
                filament_exact::IntegerArithmetic::Add(&whole, &Integer::one()),
                funding.route(),
            )?
        };
        let max_jobs = ceiling
            .to_u64()
            .and_then(|count| count.checked_add(1))
            .ok_or(TaskProductPlanRefusal::TaskQueueBoundOverflow)?;
        let mut selected_releases = Vec::new();
        for (index, release) in releases.iter().enumerate() {
            funding::spend(
                funding,
                release.task.name().len().saturating_add(task.name().len()),
            )?;
            if release.task.name() == task.name() {
                funding::push(funding, &mut selected_releases, index)?;
            }
        }
        funding::push(
            funding,
            &mut tasks,
            TaskProductTask {
                task_index,
                max_jobs,
                releases: selected_releases,
            },
        )?;
    }
    funding::spend(funding, timed.model().model().len())?;
    Ok(TaskProductPlan {
        task_set,
        claim,
        policy: claim.policy(),
        model: timed.model().model().to_owned(),
        releases,
        mode_switches,
        tasks,
    })
}

pub(super) fn spacing(task: &Task) -> &Rational {
    match task.arrival() {
        Arrival::Periodic { period } => period,
        Arrival::Sporadic { min_interarrival } => min_interarrival,
    }
}

pub(super) fn fixed_work(task: &Task) -> Option<&Rational> {
    let demand = match (task.wcet(), task.criticality()) {
        (Wcet::Single(demand), Criticality::Lo) => demand,
        (Wcet::Dual { lo, hi }, Criticality::Hi) if lo == hi => lo,
        _ => return None,
    };
    (demand == task.bcet() && exact_ops::is_positive(demand)).then_some(demand)
}

#[implements("FR-249-AC-7")]
pub(in super::super) fn queue_bounds(
    plan: &TaskProductPlan<'_>,
    funding: &dyn Funding,
) -> Checked<Vec<super::super::super::super::task_product::TaskQueueBound>> {
    use super::super::super::super::task_product::{TaskArrivalKind, TaskQueueBound};
    let mut result = Vec::new();
    for (task, bound) in plan.task_set.tasks().iter().zip(&plan.tasks) {
        funding::spend(
            funding,
            task.name()
                .len()
                .saturating_add(plan.task_set.name().len())
                .saturating_add(1),
        )?;
        let arrival = match task.arrival() {
            Arrival::Periodic { .. } => TaskArrivalKind::Periodic,
            Arrival::Sporadic { .. } => TaskArrivalKind::Sporadic,
        };
        let work_upper = match (task.wcet(), task.criticality()) {
            (Wcet::Single(work), Criticality::Lo) => work,
            (Wcet::Dual { hi, .. }, Criticality::Hi) => hi,
            _ => {
                return Err(fsl_eval::simulation::model::CertificationRefusal::NotFixedWork.into())
            }
        };
        funding::push(
            funding,
            &mut result,
            TaskQueueBound {
                task_set: plan.task_set.name().to_owned(),
                task: task.name().to_owned(),
                arrival,
                interarrival: exact_ops::copy_rational(spacing(task), funding.route())?,
                relative_deadline: exact_ops::copy_rational(task.deadline(), funding.route())?,
                max_jitter: exact_ops::copy_rational(task.jitter(), funding.route())?,
                work_lower: exact_ops::copy_rational(task.bcet(), funding.route())?,
                work_upper: exact_ops::copy_rational(work_upper, funding.route())?,
                max_jobs: bound.max_jobs,
            },
        )?;
    }
    Ok(result)
}
