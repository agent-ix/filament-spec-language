// SPDX-License-Identifier: AGPL-3.0-or-later
//! Read every original instance on the independently derived schedule cells.

use filament_exact::{Integer, Rational};
use fsl_eval::simulation::model::{plan_zone::JointClockZone, ModelSimState};

use super::{coverage, PlanZones};
use crate::certificate::{
    plan::{types::PlanRules, RuleStop},
    zone::Zone,
};
use crate::plan_certificate_transport::TimedCertificateCell;

type Cell = Zone<Integer>;

pub(in crate::certificate::plan) fn schedules(
    owner: &mut PlanZones<'_, '_>,
    rules: &mut impl PlanRules,
    undecided: Vec<Cell>,
    histories: &[Vec<&ModelSimState>],
    minimize: bool,
    claimed: &[TimedCertificateCell],
) -> Result<Option<Vec<(Vec<Rational>, Rational, bool)>>, RuleStop> {
    let (undecided, mut settled) = classify(owner, rules, undecided, histories, None)?;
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

fn classify(
    owner: &mut PlanZones<'_, '_>,
    rules: &mut impl PlanRules,
    mut undecided: Vec<Cell>,
    histories: &[Vec<&ModelSimState>],
    prefix_policy: Option<usize>,
) -> Result<(Vec<Cell>, Vec<(Cell, bool)>), RuleStop> {
    let mut settled = Vec::new();
    for policy in 0..rules.policy_count() {
        if prefix_policy.is_some_and(|selected| selected != policy) || !rules.is_dense_policy(policy) {
            continue;
        }
        for history in histories {
            if undecided.is_empty() {
                break;
            }
            if prefix_policy.is_none() && !rules.dense_policy_quiescent(history)? {
                owner.reserve(&mut settled, undecided.len())?;
                settled.extend(undecided.drain(..).map(|cell| (cell, true)));
                break;
            }
            for instance in 0..rules.dense_policy_instances(policy)? {
                let mut next = Vec::new();
                for cell in undecided {
                    let mut remaining = Vec::new();
                    owner.reserve(&mut remaining, 1)?;
                    let violations =
                        rules.dense_policy_bad(owner, policy, instance, history, &cell, prefix_policy.is_some())?;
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
    cancel: &Cancel,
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
        if !advance_prefix(system, cancel, rules, regions, histories, index, &mut viable)? {
            return Ok(false);
        }
    }
    Ok(!regions.phases.is_empty())
}

pub(in crate::certificate::plan) fn advance_prefix(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    rules: &mut impl PlanRules,
    regions: &Regions,
    histories: &[Vec<&ModelSimState>],
    index: usize,
    viable: &mut Option<Vec<Cell>>,
) -> Result<bool, RuleStop> {
    let mut owner = PlanZones { system, cancel, scale: &regions.scale, cut: regions.cut };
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
    let (cells, _) = classify(&mut owner, rules, input, histories, Some(index))?;
    let any = !cells.is_empty();
    *viable = Some(cells);
    Ok(any)
}

use filament_exact::Cancel;
use fsl_eval::automaton::{fund_plan_matrix, grow_policy_storage};
use fsl_eval::simulation::model::{ModelSystem, PlanRegionFailure};
use std::sync::Arc;

use super::Regions;

pub(in crate::certificate::plan) fn from_regions(
    system: &ModelSystem<'_>,
    cancel: &Cancel,
    rules: &mut impl PlanRules,
    regions: Regions,
    histories: &[Vec<&ModelSimState>],
    minimize: bool,
    claimed: &[TimedCertificateCell],
) -> Result<Option<Vec<(Vec<Rational>, Rational, bool)>>, RuleStop> {
    let Regions { scale, cut, phases } = regions;
    let mut owner = PlanZones {
        system,
        cancel,
        scale: &scale,
        cut,
    };
    schedules(&mut owner, rules, phases, histories, minimize, claimed)
}

pub(in crate::certificate::plan) fn history<'s>(
    system: &ModelSystem<'_>,
    states: impl ExactSizeIterator<Item = &'s ModelSimState>,
) -> Result<Vec<&'s ModelSimState>, PlanRegionFailure> {
    let mut result = Vec::new();
    grow_policy_storage(&mut result, states.len(), &mut system.evaluation_meter())?;
    fund_plan_matrix(system, |admission, _| admission.work(states.len() as u64))?
        .map_err(super::reservation_stop)?;
    result.extend(states);
    Ok(result)
}

pub(in crate::certificate::plan) fn weighted_histories<'s>(
    system: &ModelSystem<'_>,
    support: impl IntoIterator<Item = &'s [Arc<ModelSimState>]>,
) -> Result<Vec<Vec<&'s ModelSimState>>, PlanRegionFailure> {
    let mut histories: Vec<Vec<&ModelSimState>> = Vec::new();
    for original in support {
        let repeated = fund_plan_matrix(system, |admission, _| {
            for word in &histories {
                admission.work(1)?;
                if word.len() != original.len() {
                    continue;
                }
                let mut same = true;
                for (&left, right) in word.iter().zip(original) {
                    admission.work(1)?;
                    if !std::ptr::eq(left, right.as_ref()) {
                        same = false;
                        break;
                    }
                }
                if same {
                    return Ok(true);
                }
            }
            Ok::<_, filament_exact::ReservationDenied>(false)
        })?
        .map_err(super::reservation_stop)?;
        if !repeated {
            grow_policy_storage(&mut histories, 1, &mut system.evaluation_meter())?;
            histories.push(history(system, original.iter().map(Arc::as_ref))?);
        }
    }
    Ok(histories)
}
