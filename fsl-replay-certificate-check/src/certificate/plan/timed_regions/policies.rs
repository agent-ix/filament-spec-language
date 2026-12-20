// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read every original instance on the independently derived schedule cells.

use filament_exact::Integer;
use fsl_eval::simulation::model::{plan_zone::JointClockZone, ModelSimState};

use super::{coverage, PlanZones};
use crate::certificate::{
    plan::{types::PlanRules, RuleStop},
    zone::Zone,
};
use crate::plan_certificate_transport::TimedCertificateCell;

type Cell = Zone<Integer>;

pub(in crate::certificate::plan) fn schedules(
    owner: &mut PlanZones<'_, '_, '_>,
    rules: &mut impl PlanRules,
    undecided: Vec<Cell>,
    histories: &[Vec<&ModelSimState>],
    minimize: bool,
    claimed: &[TimedCertificateCell],
    exec: &mut EvalContext<'_>,
) -> Result<super::Schedules, RuleStop> {
    let (undecided, mut settled) = classify(owner, rules, undecided, histories, None, exec)?;
    owner.reserve(&mut settled, undecided.len())?;
    settled.extend(undecided.into_iter().map(|cell| (cell, false)));
    if !coverage::valid(owner, &settled, claimed)? {
        return Ok(None);
    }
    let mut retained = Vec::new();
    for (cell, rejects) in settled {
        if !rejects {
            let sample = owner.witness(cell, minimize)?;
            owner.reserve(&mut retained, 1)?;
            retained.push(sample);
        }
    }
    Ok(Some(retained))
}

/// The still undecided cells, and the settled cells with whether a policy
/// rejects each.
type Classified = (Vec<Cell>, Vec<(Cell, bool)>);

fn classify(
    owner: &mut PlanZones<'_, '_, '_>,
    rules: &mut impl PlanRules,
    mut undecided: Vec<Cell>,
    histories: &[Vec<&ModelSimState>],
    prefix_policy: Option<usize>,
    exec: &mut EvalContext<'_>,
) -> Result<Classified, RuleStop> {
    let mut settled = Vec::new();
    for policy in 0..rules.policy_count() {
        if prefix_policy.is_some_and(|selected| selected != policy) || !rules.is_dense_policy(policy) {
            continue;
        }
        for history in histories {
            if undecided.is_empty() {
                break;
            }
            if prefix_policy.is_none() && !rules.dense_policy_quiescent(history, exec)? {
                owner.reserve(&mut settled, undecided.len())?;
                settled.extend(undecided.drain(..).map(|cell| (cell, true)));
                break;
            }
            for instance in 0..rules.dense_policy_instances(policy, exec)? {
                let mut next = Vec::new();
                for cell in undecided {
                    let mut remaining = Vec::new();
                    owner.reserve(&mut remaining, 1)?;
                    let violations =
                        rules.dense_policy_bad(
                        owner,
                        crate::certificate::plan::types::PolicyInstance { policy, instance },
                        history,
                        &cell,
                        prefix_policy.is_some(),
                        exec,
                    )?;
                    remaining.push(cell);
                    for violation in violations {
                        let mut outside = Vec::new();
                        for phase in remaining {
                            let matched =
                                coverage::subtract(owner, phase, &violation, &mut outside)?;
                            if !matched.is_empty() {
                                owner.reserve(&mut settled, 1)?;
                                settled.push((matched, true));
                            }
                        }
                        remaining = outside;
                    }
                    owner.reserve(&mut next, remaining.len())?;
                    next.extend(remaining);
                }
                undecided = next;
                if undecided.is_empty() {
                    break;
                }
            }
        }
    }
    Ok((undecided, settled))
}

pub(in crate::certificate::plan) fn viable_prefix(
    system: &ModelSystem<'_>,
    exec: &mut EvalContext<'_>,
    rules: &mut impl PlanRules,
    regions: &Regions,
    histories: &[Vec<&ModelSimState>],
    policy: Option<usize>,
) -> Result<bool, RuleStop> {
    let mut viable = None;
    for index in 0..rules.policy_count() {
        if policy.is_some_and(|selected| selected != index) || !rules.is_dense_policy(index) {
            continue;
        }
        if !advance_prefix(system, exec, rules, regions, histories, index, &mut viable)? {
            return Ok(false);
        }
    }
    Ok(!regions.phases.is_empty())
}

pub(in crate::certificate::plan) fn advance_prefix(
    system: &ModelSystem<'_>,
    exec: &mut EvalContext<'_>,
    rules: &mut impl PlanRules,
    regions: &Regions,
    histories: &[Vec<&ModelSimState>],
    index: usize,
    viable: &mut Option<Vec<Cell>>,
) -> Result<bool, RuleStop> {
    let mut owner = PlanZones {
        system,
        exec: RouteParts::of(exec),
        scale: &regions.scale,
        cut: regions.cut,
    };
    let input = match viable.take() {
        Some(cells) => cells,
        None => {
            let mut cells = Vec::new();
            owner.reserve(&mut cells, regions.phases.len())?;
            for cell in &regions.phases {
                cells.push(owner.copy_zone(cell)?);
            }
            cells
        }
    };
    let (cells, _) = classify(&mut owner, rules, input, histories, Some(index), exec)?;
    let any = !cells.is_empty();
    *viable = Some(cells);
    Ok(any)
}

use crate::certificate::exact_ops::RouteParts;
use filament_exact::StorageBox;
use fsl_eval::automaton::grow_policy_storage;
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{ModelSystem, PlanRegionFailure};

use super::Regions;

pub(in crate::certificate::plan) fn from_regions(
    system: &ModelSystem<'_>,
    exec: &mut EvalContext<'_>,
    rules: &mut impl PlanRules,
    regions: Regions,
    histories: &[Vec<&ModelSimState>],
    minimize: bool,
    claimed: &[TimedCertificateCell],
) -> Result<super::Schedules, RuleStop> {
    let Regions { scale, cut, phases } = regions;
    let mut owner = PlanZones {
        system,
        exec: RouteParts::of(exec),
        scale: &scale,
        cut,
    };
    schedules(
        &mut owner, rules, phases, histories, minimize, claimed, exec,
    )
}

pub(in crate::certificate::plan) fn history<'s>(
    exec: &EvalContext<'_>,
    states: impl ExactSizeIterator<Item = &'s ModelSimState>,
) -> Result<Vec<&'s ModelSimState>, PlanRegionFailure> {
    let mut result = Vec::new();
    grow_policy_storage(&mut result, states.len(), exec)?;
    result.extend(states);
    Ok(result)
}

pub(in crate::certificate::plan) fn weighted_histories<'s>(
    exec: &EvalContext<'_>,
    support: impl IntoIterator<Item = &'s [StorageBox<ModelSimState>]>,
) -> Result<Vec<Vec<&'s ModelSimState>>, PlanRegionFailure> {
    let mut histories: Vec<Vec<&ModelSimState>> = Vec::new();
    for original in support {
        let mut repeated = false;
        for word in &histories {
            exec.bounds().poll().map_err(super::kernel_stop)?;
            if word.len() != original.len() {
                continue;
            }
            let mut same = true;
            for (&left, right) in word.iter().zip(original) {
                exec.bounds().poll().map_err(super::kernel_stop)?;
                if !std::ptr::eq(left, &**right) {
                    same = false;
                    break;
                }
            }
            if same {
                repeated = true;
                break;
            }
        }
        if !repeated {
            grow_policy_storage(&mut histories, 1, exec)?;
            histories.push(history(exec, original.iter().map(|state| &**state))?);
        }
    }
    Ok(histories)
}
