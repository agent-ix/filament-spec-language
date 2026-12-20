// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original model timestamp regions over the caller's geometry.

use filament_checked::model::task::ClockOp;
use filament_exact::{Cancel, Rational};
use ix_trace_rs::implements;

use crate::automaton::AutomatonError;

/// Operations supplied by the caller's timestamp matrix and original allowance.
pub trait JointClockZone {
    /// The caller's closed matrix for the same prefix timestamps.
    type Zone;
    /// The caller's original refusal or an invalid automaton clock index.
    type Stop: From<AutomatonError>;

    /// Fund storage for the next entries without changing the caller's bounds.
    fn reserve<T>(&mut self, entries: &mut Vec<T>, additional: usize) -> Result<(), Self::Stop>;

    /// Account for visiting a cell or guard on the same ledger.
    fn visit(&mut self) -> Result<(), Self::Stop>;

    /// The original operation's cancellation handle.
    fn cancel(&self) -> &Cancel;

    /// Copy the original closed matrix under the caller's admission.
    fn copy_zone(&mut self, zone: &Self::Zone) -> Result<Self::Zone, Self::Stop>;

    /// The nonempty intersection with one closed or strict difference bound.
    /// A reversed bound uses `T[start] - T[position]` and the negated value.
    fn intersect(
        &mut self,
        zone: &Self::Zone,
        position: usize,
        start: usize,
        bound: &Rational,
        reversed: bool,
        strict: bool,
    ) -> Result<Option<Self::Zone>, Self::Stop>;
}

/// Split a common timestamp domain by the membership of each original
/// native branch. Each input says which branch owns a convex part. Several
/// parts can name the same branch. The emitted active set is their union.
/// A branch absent at one delay remains available in the other cells.
///
/// # Errors
/// Original matrix funding and cancellation.
#[implements("FSpec-FR-809-AC-1", "FSpec-FR-809-AC-2", "FR-1012-AC-19")]
pub(super) fn partition_native_histories<Z: JointClockZone>(
    owner: &mut Z,
    domain: Z::Zone,
    parts: impl IntoIterator<Item = (usize, Z::Zone)>,
    dim: usize,
    mut bound: impl FnMut(&mut Z, &Z::Zone, usize, usize) -> Result<Option<(Rational, bool)>, Z::Stop>,
    mut emit: impl FnMut(&mut Z, Z::Zone, Vec<usize>) -> Result<(), Z::Stop>,
) -> Result<(), Z::Stop> {
    let mut cells = Vec::new();
    owner.reserve(&mut cells, 1)?;
    cells.push((domain, Vec::new()));
    for (branch, part) in parts {
        let mut refined = Vec::new();
        for (zone, mut enabled) in cells {
            owner.visit()?;
            if enabled.contains(&branch) {
                owner.reserve(&mut refined, 1)?;
                refined.push((zone, enabled));
                continue;
            }
            let mut inside = Some(zone);
            for left in 0..dim {
                for right in 0..dim {
                    let Some(cell) = inside.take() else {
                        break;
                    };
                    if left == right {
                        inside = Some(cell);
                        continue;
                    }
                    let Some((boundary, strict)) = bound(owner, &part, left, right)? else {
                        inside = Some(cell);
                        continue;
                    };
                    let op = if strict {
                        ClockOp::Less
                    } else {
                        ClockOp::LessOrEqual
                    };
                    let (matching, outside) = split(owner, &cell, left, right, op, &boundary)?;
                    for excluded in outside {
                        let mut retained = Vec::new();
                        owner.reserve(&mut retained, enabled.len())?;
                        retained.extend_from_slice(&enabled);
                        owner.reserve(&mut refined, 1)?;
                        refined.push((excluded, retained));
                    }
                    inside = matching;
                }
            }
            if let Some(inside) = inside {
                owner.reserve(&mut enabled, 1)?;
                enabled.push(branch);
                owner.reserve(&mut refined, 1)?;
                refined.push((inside, enabled));
            }
        }
        cells = refined;
    }
    for (zone, enabled) in cells {
        emit(owner, zone, enabled)?;
    }
    Ok(())
}

/// Restrict a cell by one original clock comparison.
///
/// # Errors
///
/// The caller's original matrix or admission failure.
pub fn restrict_clock<Z: JointClockZone>(
    owner: &mut Z,
    zone: &Z::Zone,
    position: usize,
    start: usize,
    op: ClockOp,
    bound: &Rational,
) -> Result<Option<Z::Zone>, Z::Stop> {
    match op {
        ClockOp::Less => owner.intersect(zone, position, start, bound, false, true),
        ClockOp::LessOrEqual => owner.intersect(zone, position, start, bound, false, false),
        ClockOp::Greater => owner.intersect(zone, position, start, bound, true, true),
        ClockOp::GreaterOrEqual => owner.intersect(zone, position, start, bound, true, false),
        ClockOp::Equal => match owner.intersect(zone, position, start, bound, false, false)? {
            Some(upper) => owner.intersect(&upper, position, start, bound, true, false),
            None => Ok(None),
        },
    }
}

/// A zone split: the part on the positive side, if any, and the parts outside.
type Split<Z> = Result<
    (
        Option<<Z as JointClockZone>::Zone>,
        Vec<<Z as JointClockZone>::Zone>,
    ),
    <Z as JointClockZone>::Stop,
>;

/// Exact disjoint partition by `T[position] - T[start] op bound`.
/// The positive side is convex. Equality has two negative sides.
fn split<Z: JointClockZone>(
    owner: &mut Z,
    zone: &Z::Zone,
    position: usize,
    start: usize,
    op: ClockOp,
    bound: &Rational,
) -> Split<Z> {
    let mut outside = Vec::new();
    if op == ClockOp::Equal {
        let kept = restrict_clock(owner, zone, position, start, op, bound)?;
        for reversed in [false, true] {
            if let Some(part) = owner.intersect(zone, position, start, bound, reversed, true)? {
                owner.reserve(&mut outside, 1)?;
                outside.push(part);
            }
        }
        return Ok((kept, outside));
    }
    let (reversed, strict) = match op {
        ClockOp::Less => (false, true),
        ClockOp::LessOrEqual => (false, false),
        ClockOp::Greater => (true, true),
        ClockOp::GreaterOrEqual => (true, false),
        ClockOp::Equal => unreachable!("equality has two complement cells"),
    };
    let kept = owner.intersect(zone, position, start, bound, reversed, strict)?;
    if let Some(part) = owner.intersect(zone, position, start, bound, !reversed, !strict)? {
        owner.reserve(&mut outside, 1)?;
        outside.push(part);
    }
    Ok((kept, outside))
}
