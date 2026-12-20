// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned Boolean operations on the native clock-guard storage.

use fsl_eval::simulation::model::{ClockAtom, Guard};

use super::funding::{self, Checked, Funding};
use crate::certificate::exact_ops;

pub(super) fn truth(funding: &dyn Funding) -> Checked<Guard> {
    funding::spend(funding, 1)?;
    Ok(Guard {
        alternatives: vec![Vec::new()],
    })
}

pub(super) fn falsity(funding: &dyn Funding) -> Checked<Guard> {
    funding::spend(funding, 1)?;
    Ok(Guard {
        alternatives: Vec::new(),
    })
}

pub(super) fn atoms(funding: &dyn Funding, atoms: Vec<ClockAtom>) -> Checked<Guard> {
    funding::spend(funding, atoms.len().saturating_add(1))?;
    Ok(Guard {
        alternatives: vec![atoms],
    })
}

fn copy_row(funding: &dyn Funding, source: &[ClockAtom]) -> Checked<Vec<ClockAtom>> {
    let mut result = Vec::new();
    funding::reserve(funding, &mut result, source.len())?;
    for atom in source {
        funding::spend(funding, 1)?;
        result.push(atom.clone());
    }
    Ok(result)
}

pub(super) fn and(funding: &dyn Funding, left: &Guard, right: &Guard) -> Checked<Guard> {
    let mut result = Vec::new();
    for a in left.alternatives() {
        funding::spend(funding, 1)?;
        for b in right.alternatives() {
            funding::spend(funding, 1)?;
            let mut row = copy_row(funding, a)?;
            for atom in b {
                funding::spend(funding, row.len().saturating_add(1))?;
                if !row.contains(atom) {
                    funding::reserve(funding, &mut row, 1)?;
                    row.push(atom.clone());
                }
            }
            funding::reserve(funding, &mut result, 1)?;
            result.push(row);
        }
    }
    Ok(Guard {
        alternatives: result,
    })
}

/// Extend an owned union, copying only the new rows. Existing rows keep their
/// original order and storage instead of being cloned for every extension.
pub(super) fn or_into(funding: &dyn Funding, left: &mut Guard, right: &Guard) -> Checked<()> {
    funding::spend(funding, 1)?;
    if left
        .alternatives
        .capacity()
        .saturating_sub(left.alternatives.len())
        < right.alternatives().len()
    {
        // A growth request may move every existing row header. Atom vectors
        // stay owned by those rows and are not copied during that movement.
        funding::spend(funding, left.alternatives.len())?;
    }
    funding::reserve(funding, &mut left.alternatives, right.alternatives().len())?;
    for row in right.alternatives() {
        funding::spend(funding, 1)?;
        left.alternatives.push(copy_row(funding, row)?);
    }
    Ok(())
}

/// Append disposable rows by ownership transfer; no atom vector is cloned.
pub(super) fn or_move(funding: &dyn Funding, left: &mut Guard, right: Guard) -> Checked<()> {
    funding::spend(funding, 1)?;
    let count = right.alternatives.len();
    if left
        .alternatives
        .capacity()
        .saturating_sub(left.alternatives.len())
        < count
    {
        funding::spend(funding, left.alternatives.len())?;
    }
    funding::reserve(funding, &mut left.alternatives, count)?;
    for row in right.alternatives {
        funding::spend(funding, 1)?;
        left.alternatives.push(row);
    }
    Ok(())
}

pub(super) fn not(funding: &dyn Funding, value: &Guard) -> Checked<Guard> {
    let mut result = truth(funding)?;
    for row in value.alternatives() {
        funding::spend(funding, 1)?;
        let mut choices = Vec::new();
        for atom in row {
            funding::reserve(funding, &mut choices, 1)?;
            choices.push(vec![ClockAtom {
                left: atom.right,
                right: atom.left,
                strict: !atom.strict,
                bound: exact_ops::boxed(
                    exact_ops::rational(
                        filament_exact::RationalArithmetic::Negate(&atom.bound),
                        funding.route(),
                    )?,
                    funding.route(),
                )?,
            }]);
        }
        result = and(
            funding,
            &result,
            &Guard {
                alternatives: choices,
            },
        )?;
    }
    Ok(result)
}
