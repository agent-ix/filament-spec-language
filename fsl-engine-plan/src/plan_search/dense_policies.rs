// SPDX-License-Identifier: AGPL-3.0-or-later
//! Partition producer cells using the original timed negation on each word.

use super::plan_matrix::Matrix;
use filament_exact::Integer;
use fsl_eval::automaton::{PolicyStateError, TimedClaim};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::{plan_zone::JointClockZone, ModelSimState, PlanRegionFailure};

use super::dense_tail;
use super::timed_regions::{PlanZones, Schedules};
use crate::plan_source::PlanOperations;
use crate::route::RouteParts;

pub(super) fn partition<R, O: PlanOperations<R>>(
    owner: &mut PlanZones<'_>,
    ops: &O,
    (rules, ctx): (&mut R, &mut EvalContext<'_>),
    mut undecided: Vec<Matrix>,
    histories: &[Vec<&ModelSimState>],
    state_limit: u64,
    prefix_policy: Option<usize>,
) -> Result<(Vec<Matrix>, Vec<Matrix>), O::Stop> {
    let convert = |error| ops.timed_read_stop(error);
    let mut rejected = Vec::new();
    let mut maximum = Integer::zero();
    for bound in ops
        .dense_policy_bounds(rules)
        .filter(|_| prefix_policy.is_none())
    {
        let (_, _, value) = owner.clock_bound(0, 0, bound).map_err(convert)?;
        if owner.order(&value, &maximum).map_err(convert)?.is_gt() {
            maximum = value;
        }
    }
    for policy in prefix_policy
        .into_iter()
        .chain((0..ops.policy_count(rules)).filter(|_| prefix_policy.is_none()))
    {
        if !ops.is_dense_policy(rules, policy) {
            continue;
        }
        for history in histories {
            if undecided.is_empty() {
                break;
            }
            if prefix_policy.is_none() && !quiescent(ops, rules, ctx, history)? {
                owner
                    .reserve(&mut rejected, undecided.len())
                    .map_err(convert)?;
                rejected.append(&mut undecided);
                break;
            }
            for instance in 0..ops.dense_policy_instances(rules, ctx, policy)? {
                let (machine, words) = ops.dense_policy_words(
                    rules,
                    ctx,
                    (policy, instance),
                    history,
                    state_limit,
                    prefix_policy.is_some(),
                )?;
                for letters in &words {
                    TimedClaim::begin_plan_word(
                        machine,
                        state_limit,
                        owner.exec.bounds(),
                        owner.exec.storage(),
                    )
                    .map_err(PolicyStateError::from)
                    .map_err(PlanRegionFailure::from)
                    .map_err(convert)?;
                    let mut pieces = Vec::new();
                    for cell in &undecided {
                        let bad = dense_tail::word_violations(
                            owner,
                            machine,
                            letters,
                            cell,
                            prefix_policy.is_none().then_some(&maximum),
                        )
                        .map_err(convert)?;
                        owner.reserve(&mut pieces, bad.len()).map_err(convert)?;
                        pieces.extend(bad);
                    }
                    undecided = dense_tail::partition(owner, undecided, &pieces, &mut rejected)
                        .map_err(convert)?;
                    if undecided.is_empty() {
                        break;
                    }
                }
                if undecided.is_empty() {
                    break;
                }
            }
        }
    }
    Ok((undecided, rejected))
}

fn quiescent<R, O: PlanOperations<R>>(
    ops: &O,
    rules: &R,
    ctx: &mut EvalContext<'_>,
    history: &[&ModelSimState],
) -> Result<bool, O::Stop> {
    let timed = ops
        .dense_timed_system(rules)
        .ok_or(PolicyStateError::Invalid)?;
    let last = history.last().copied().ok_or(PolicyStateError::Invalid)?;
    fsl_eval::automaton::policy_plan_quiescence(timed, last, ctx)?
        .map_err(|error| ops.timed_read_stop(error.into()))
}

use fsl_eval::automaton::grow_policy_storage;
use fsl_eval::simulation::model::{NativeWeightedPlanHistory, NativeWeightedPlanScenario};

use super::timed_regions::Regions;

pub(super) fn history<'s>(
    ctx: &EvalContext<'_>,
    states: impl ExactSizeIterator<Item = &'s ModelSimState>,
) -> Result<Vec<&'s ModelSimState>, PlanRegionFailure> {
    let mut result = Vec::new();
    grow_policy_storage(&mut result, states.len(), ctx)?;
    result.extend(states);
    Ok(result)
}

pub(super) fn weighted_histories<'s>(
    support: &'s [NativeWeightedPlanScenario],
    ctx: &EvalContext<'_>,
) -> Result<Vec<Vec<&'s ModelSimState>>, PlanRegionFailure> {
    let mut histories = Vec::new();
    let mut identities = Vec::new();
    for native in support.iter().flatten() {
        let identity: *const NativeWeightedPlanHistory = native.as_ref();
        if identities.contains(&identity) {
            continue;
        }
        grow_policy_storage(&mut identities, 1, ctx)?;
        identities.push(identity);
        grow_policy_storage(&mut histories, 1, ctx)?;
        histories.push(history(ctx, native.states.iter().map(AsRef::as_ref))?);
    }
    Ok(histories)
}

pub(super) fn schedules<R, O: PlanOperations<R>>(
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    regions: Regions,
    histories: &[Vec<&ModelSimState>],
    state_limit: u64,
    minimize: bool,
) -> Result<Schedules, O::Stop> {
    let Regions { scale, cut, phases } = regions;
    let mut owner = PlanZones {
        exec: RouteParts::of(ctx),
        scale: &scale,
        cut,
    };
    let convert = |original| ops.timed_read_stop(original);
    let mut dense_cells = Vec::new();
    owner
        .reserve(&mut dense_cells, phases.len())
        .map_err(convert)?;
    for phase in phases {
        dense_cells.push(Matrix::from_schedule(&mut owner, &phase).map_err(convert)?);
    }
    let (admitted, rejected) = partition(
        &mut owner,
        ops,
        (&mut *rules, &mut *ctx),
        dense_cells,
        histories,
        state_limit,
        None,
    )?;
    let mut schedules = Vec::new();
    let mut evidence = Vec::new();
    for (cell, rejects) in rejected
        .into_iter()
        .map(|phase| (phase, true))
        .chain(admitted.into_iter().map(|phase| (phase, false)))
    {
        let row = owner.retain_dense_cell(&cell, rejects).map_err(convert)?;
        owner.reserve(&mut evidence, 1).map_err(convert)?;
        evidence.push(row);
        if !rejects {
            let witness = owner.witness_dense(cell, minimize).map_err(convert)?;
            owner.reserve(&mut schedules, 1).map_err(convert)?;
            schedules.push(witness);
        }
    }
    Ok((schedules, evidence))
}

pub(super) fn accepts_at<R, O: PlanOperations<R>>(
    ctx: &mut EvalContext<'_>,
    ops: &O,
    rules: &mut R,
    histories: &[Vec<&ModelSimState>],
    stamps: &[filament_exact::Rational],
    state_limit: u64,
) -> Result<bool, O::Stop> {
    let convert = |original| ops.timed_read_stop(original);
    let timed = ops
        .dense_timed_system(rules)
        .ok_or_else(|| O::Stop::from(PolicyStateError::Invalid))?;
    let scale = fsl_eval::automaton::plan_clock_scale(
        timed,
        stamps.iter().chain(ops.dense_policy_bounds(rules)),
        ctx,
    )?;
    let cut = stamps
        .len()
        .checked_sub(1)
        .ok_or_else(|| O::Stop::from(PolicyStateError::Invalid))?;
    let mut owner = PlanZones {
        exec: RouteParts::of(ctx),
        scale: &scale,
        cut,
    };
    let mut exact = Matrix::universe(&mut owner, cut + 1).map_err(convert)?;
    for (position, stamp) in stamps.iter().enumerate() {
        exact = owner
            .intersect_dense(&exact, position, 0, stamp, false, false)
            .map_err(convert)?
            .ok_or_else(|| O::Stop::from(PolicyStateError::Invalid))?;
        exact = owner
            .intersect_dense(&exact, position, 0, stamp, true, false)
            .map_err(convert)?
            .ok_or_else(|| O::Stop::from(PolicyStateError::Invalid))?;
    }
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1).map_err(convert)?;
    cells.push(exact);
    let (_, rejected) = partition(
        &mut owner,
        ops,
        (&mut *rules, &mut *ctx),
        cells,
        histories,
        state_limit,
        None,
    )?;
    Ok(rejected.is_empty())
}

pub(super) fn viable_prefix<R, O: PlanOperations<R>>(
    owner: &mut PlanZones<'_>,
    ops: &O,
    (rules, ctx): (&mut R, &mut EvalContext<'_>),
    phases: &[fsl_engine_kernel::zone_check::dbm::Dbm],
    histories: &[Vec<&ModelSimState>],
    state_limit: u64,
    policy: Option<usize>,
) -> Result<bool, O::Stop> {
    let mut cells = prefix_cells(owner, phases).map_err(|failure| ops.timed_read_stop(failure))?;
    for index in 0..ops.policy_count(rules) {
        if policy.is_some_and(|selected| selected != index) || !ops.is_dense_policy(rules, index) {
            continue;
        }
        (cells, _) = partition(
            owner,
            ops,
            (&mut *rules, &mut *ctx),
            cells,
            histories,
            state_limit,
            Some(index),
        )?;
        if cells.is_empty() {
            return Ok(false);
        }
    }
    Ok(!cells.is_empty())
}

pub(super) fn prefix_cells(
    owner: &mut PlanZones<'_>,
    phases: &[fsl_engine_kernel::zone_check::dbm::Dbm],
) -> Result<Vec<Matrix>, PlanRegionFailure> {
    let mut cells = Vec::new();
    owner.reserve(&mut cells, phases.len())?;
    for phase in phases {
        cells.push(Matrix::from_schedule(owner, phase)?);
    }
    Ok(cells)
}
