// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verify both inclusions of the two labelled schedule unions.

use filament_exact::Integer;
use fsl_eval::simulation::model::{plan_zone::JointClockZone, PlanRegionFailure};

use super::{broken, PlanZones};
use crate::{certificate::zone::Zone, plan_certificate_transport::TimedCertificateCell};

type Cell = Zone<Integer>;

fn intersection(
    owner: &mut PlanZones<'_, '_, '_>,
    left: &Cell,
    right: &Cell,
) -> Result<Cell, PlanRegionFailure> {
    let mut overlap = owner.copy_zone(left)?;
    for i in 0..right.dim() {
        for j in 0..right.dim() {
            owner.visit()?;
            if let Some((bound, strict)) = owner.bound(right, i, j)? {
                owner.constrain_dense(&mut overlap, i, j, &bound, strict)?;
            }
        }
    }
    Ok(overlap)
}

/// Split before discarding the intersection. The opposite of a strict upper
/// difference is a closed upper bound on the reverse difference.
pub(in crate::certificate::plan) fn subtract(
    owner: &mut PlanZones<'_, '_, '_>,
    mut current: Cell,
    removed: &Cell,
    remainder: &mut Vec<Cell>,
) -> Result<Cell, PlanRegionFailure> {
    if current.dim() != removed.dim() {
        return Err(broken());
    }
    for left in 0..removed.dim() {
        for right in 0..removed.dim() {
            owner.visit()?;
            if current.is_empty() {
                return Ok(current);
            }
            if let Some((bound, strict)) = owner.bound(removed, left, right)? {
                let mut outside = owner.copy_zone(&current)?;
                let complement = owner.subtract_dense(&Integer::zero(), &bound)?;
                owner.constrain_dense(&mut outside, right, left, &complement, !strict)?;
                if !outside.is_empty() {
                    owner.reserve(remainder, 1)?;
                    remainder.push(outside);
                }
                owner.constrain_dense(&mut current, left, right, &bound, strict)?;
            }
        }
    }
    Ok(current)
}

fn covered(
    owner: &mut PlanZones<'_, '_, '_>,
    cell: &Cell,
    rejects: bool,
    covering: &[(Cell, bool)],
) -> Result<bool, PlanRegionFailure> {
    let mut pending = Vec::new();
    owner.reserve(&mut pending, 1)?;
    pending.push(owner.copy_zone(cell)?);
    for (other, label) in covering {
        if *label != rejects {
            if !intersection(owner, cell, other)?.is_empty() {
                return Ok(false);
            }
            continue;
        }
        let mut next = Vec::new();
        for part in pending {
            let _ = subtract(owner, part, other, &mut next)?;
        }
        pending = next;
    }
    Ok(pending.is_empty())
}

pub(super) fn valid(
    owner: &mut PlanZones<'_, '_, '_>,
    derived: &[(Cell, bool)],
    claimed: &[TimedCertificateCell],
) -> Result<bool, PlanRegionFailure> {
    let Some(dim) = owner.cut.checked_add(1) else {
        return Err(broken());
    };
    let mut restored = Vec::new();
    owner.reserve(&mut restored, claimed.len())?;
    for (bounds, label) in claimed {
        if dim.checked_mul(dim) != Some(bounds.len()) {
            return Ok(false);
        }
        let mut zone = owner.universe()?;
        for (index, bound) in bounds.iter().enumerate() {
            owner.visit()?;
            if let Some((value, strict)) = bound {
                owner.constrain_dense(&mut zone, index / dim, index % dim, value, *strict)?;
            }
        }
        if zone.is_empty() {
            return Ok(false);
        }
        restored.push((zone, *label));
    }
    for (expected, label) in derived {
        if !covered(owner, expected, *label, &restored)? {
            return Ok(false);
        }
    }
    for (supplied, label) in &restored {
        if !covered(owner, supplied, *label, derived)? {
            return Ok(false);
        }
    }
    Ok(true)
}
