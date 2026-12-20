// SPDX-License-Identifier: AGPL-3.0-or-later
//! Coverage and complete support of the checker's common timestamp cells.

use filament_exact::{Integer, StorageBox};
use fsl_eval::context::EvalContext;
use fsl_eval::simulation::model::plan_zone::JointClockZone;
use fsl_eval::simulation::model::{
    native_weighted_draw_regions, Action, NativeWeightedPlanHistory, NativeWeightedPlanScenario,
    PlanRegionFailure, TimedState, TimedSystem,
};
use ix_trace_rs::implements;
use std::ops::Range;

use super::{broken, Cell, PlanZones, Zone};

struct Alternative {
    draw: usize,
    history: StorageBox<NativeWeightedPlanHistory>,
}

struct RequiredDraw {
    first_branch: usize,
    parts: Vec<(usize, Zone<Integer>)>,
}

struct Coverage {
    zone: Zone<Integer>,
    enabled: Vec<usize>,
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-18")]
pub(super) fn successors(
    timed: &TimedSystem<'_, '_>,
    initial: &TimedState,
    parent: &[NativeWeightedPlanScenario],
    actions: &[&Action],
    owner: &mut PlanZones<'_, '_, '_>,
    domain: Zone<Integer>,
    exec: &mut EvalContext<'_>,
) -> Result<Vec<Cell>, PlanRegionFailure> {
    let previous = owner.cut.checked_sub(1).ok_or_else(broken)?;
    let mut draws = Vec::new();
    let mut alternatives = Vec::new();
    let mut scenarios = Vec::new();
    let mut actions = actions.iter().copied();
    for (scenario, support) in parent.iter().enumerate() {
        let start = draws.len();
        for (history, prior) in support.iter().enumerate() {
            let action = actions.next().ok_or_else(broken)?;
            for draw in &action.draws {
                owner.visit()?;
                if draw.probability.is_zero() {
                    continue;
                }
                let first_branch = alternatives.len();
                let mut parts = Vec::new();
                native_weighted_draw_regions(
                    timed,
                    initial,
                    prior,
                    &action.identity,
                    draw,
                    previous,
                    (scenario, history),
                    owner,
                    &domain,
                    |owner, zone, ordinal, history, _| {
                        let branch = first_branch.checked_add(ordinal).ok_or_else(broken)?;
                        if branch == alternatives.len() {
                            owner.reserve(&mut alternatives, 1)?;
                            alternatives.push(Alternative {
                                draw: draws.len(),
                                history: StorageBox::clone(history),
                            });
                        }
                        owner.reserve(&mut parts, 1)?;
                        parts.push((branch, zone));
                        Ok(())
                    },
                    exec,
                )?;
                owner.reserve(&mut draws, 1)?;
                draws.push(RequiredDraw {
                    first_branch,
                    parts,
                });
            }
        }
        if start == draws.len() {
            return Ok(Vec::new());
        }
        owner.reserve(&mut scenarios, 1)?;
        scenarios.push(start..draws.len());
    }
    if actions.next().is_some() {
        return Err(broken().into());
    }

    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push(Coverage {
        zone: domain,
        enabled: Vec::new(),
    });
    for draw in draws {
        cells = cover_draw(owner, cells, draw)?;
    }

    let mut result = Vec::new();
    owner.reserve(&mut result, cells.len())?;
    for Coverage { zone, enabled } in cells {
        let support = supports(owner, &scenarios, &alternatives, &enabled)?;
        result.push(Cell { zone, support });
    }
    Ok(result)
}

#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-18")]
fn cover_draw(
    owner: &mut PlanZones<'_, '_, '_>,
    mut cells: Vec<Coverage>,
    draw: RequiredDraw,
) -> Result<Vec<Coverage>, PlanRegionFailure> {
    for (branch, part) in draw.parts {
        let mut next = Vec::new();
        for cell in cells {
            owner.visit()?;
            let mut already_enabled = false;
            for &enabled in cell
                .enabled
                .iter()
                .rev()
                .take_while(|&&id| id >= draw.first_branch)
            {
                owner.visit()?;
                if enabled == branch {
                    already_enabled = true;
                    break;
                }
            }
            if already_enabled {
                owner.reserve(&mut next, 1)?;
                next.push(cell);
            } else {
                cover_part(owner, cell, branch, &part, &mut next)?;
            }
        }
        cells = next;
    }
    // A later draw only restricts these cells further. It cannot supply a
    // branch for this draw where its entire native union is absent.
    cells.iter().try_for_each(|_| owner.visit())?;
    cells.retain(|cell| {
        cell.enabled
            .last()
            .is_some_and(|&branch| branch >= draw.first_branch)
    });
    Ok(cells)
}

#[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
fn cover_part(
    owner: &mut PlanZones<'_, '_, '_>,
    cell: Coverage,
    branch: usize,
    part: &Zone<Integer>,
    next: &mut Vec<Coverage>,
) -> Result<(), PlanRegionFailure> {
    let Coverage {
        mut zone,
        mut enabled,
    } = cell;
    // The first violated bound identifies each disjoint piece of the
    // complement. A strict upper bound has a closed lower complement.
    for left in 0..part.dim() {
        for right in 0..part.dim() {
            if left == right {
                continue;
            }
            let Some((boundary, strict)) = owner.membership_bound(part, left, right)? else {
                continue;
            };
            if let Some(outside) = owner.intersect(&zone, left, right, &boundary, true, !strict)? {
                let mut previous = Vec::new();
                owner.reserve(&mut previous, enabled.len())?;
                previous.extend_from_slice(&enabled);
                owner.reserve(next, 1)?;
                next.push(Coverage {
                    zone: outside,
                    enabled: previous,
                });
            }
            let Some(inside) = owner.intersect(&zone, left, right, &boundary, false, strict)?
            else {
                return Ok(());
            };
            zone = inside;
        }
    }
    owner.reserve(&mut enabled, 1)?;
    enabled.push(branch);
    owner.reserve(next, 1)?;
    next.push(Coverage { zone, enabled });
    Ok(())
}

#[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
fn supports(
    owner: &mut PlanZones<'_, '_, '_>,
    scenarios: &[Range<usize>],
    alternatives: &[Alternative],
    enabled: &[usize],
) -> Result<Vec<NativeWeightedPlanScenario>, PlanRegionFailure> {
    let mut result = Vec::new();
    let mut remaining = enabled;
    for scenario in scenarios {
        let mut choices = Vec::new();
        owner.reserve(&mut choices, scenario.len())?;
        for draw in scenario.clone() {
            let mut len = 0;
            for &branch in remaining {
                owner.visit()?;
                if alternatives.get(branch).ok_or_else(broken)?.draw != draw {
                    break;
                }
                len += 1;
            }
            let Some((available, rest)) = remaining.split_at_checked(len) else {
                return Err(broken().into());
            };
            if available.is_empty() {
                return Err(broken().into());
            }
            choices.push((available, 0_usize));
            remaining = rest;
        }
        // Enumerate the whole product with the last draw varying fastest.
        loop {
            let mut support = Vec::new();
            owner.reserve(&mut support, choices.len())?;
            for (available, cursor) in &choices {
                owner.visit()?;
                let branch = *available.get(*cursor).ok_or_else(broken)?;
                let alternative = alternatives.get(branch).ok_or_else(broken)?;
                support.push(StorageBox::clone(&alternative.history));
            }
            owner.reserve(&mut result, 1)?;
            result.push(support);
            if !next_combination(owner, &mut choices)? {
                break;
            }
        }
    }
    if !remaining.is_empty() {
        return Err(broken().into());
    }
    Ok(result)
}

#[implements("FSpec-FR-809-AC-2", "FR-1012-AC-18")]
fn next_combination(
    owner: &mut PlanZones<'_, '_, '_>,
    choices: &mut [(&[usize], usize)],
) -> Result<bool, PlanRegionFailure> {
    for (available, cursor) in choices.iter_mut().rev() {
        owner.visit()?;
        *cursor += 1;
        if *cursor < available.len() {
            return Ok(true);
        }
        *cursor = 0;
    }
    Ok(false)
}
