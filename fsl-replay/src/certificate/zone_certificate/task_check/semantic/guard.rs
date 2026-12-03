// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned Boolean operations on the native clock-guard storage.

use fsl_eval::simulation::model::{ClockAtom, Guard};

use super::funding::{self, Checked, Funding};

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

pub(super) fn or(funding: &dyn Funding, left: &Guard, right: &Guard) -> Checked<Guard> {
    let mut result = Vec::new();
    for row in left.alternatives().iter().chain(right.alternatives()) {
        funding::reserve(funding, &mut result, 1)?;
        result.push(copy_row(funding, row)?);
    }
    Ok(Guard {
        alternatives: result,
    })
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
                bound: atom.bound.neg(),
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
