// SPDX-License-Identifier: AGPL-3.0-or-later
//! Causal rational specialization of an ORIGINAL lawful source DBM.
//! Intended child of law_cell; all closure/witness work stays in Zone.

use super::{zone_error, Budget, Error, LawCell};
use crate::certificate::zone::Zone;
use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;
use num_integer::Integer as _;

/// Replace the relative plan origin by a live absolute anchor A. Old source
/// coordinate M-age becomes M+reset_time, and proposal coordinate M+delay
/// becomes M+event_time. This keeps the existing nonnegative Zone owner and
/// makes simultaneous old-origin carries and integral resets nonexpansive.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn anchored(cell: &LawCell, budget: &mut Budget<'_>) -> Result<Zone, Error> {
    let old = cell.relation.dim();
    let dim = old.checked_add(1).ok_or(Error::KeySizeOverflow)?;
    budget.matrix(dim)?;
    let mut bounds = vec![None; dim.checked_mul(dim).ok_or(Error::KeySizeOverflow)?];
    for bound in bounds.iter_mut().take(dim) {
        *bound = Some((Integer::from(0_u64), false));
    }
    bounds[1] = Some((Integer::from(cell.shift).neg(), false));
    for left in 0..old {
        for right in 0..old {
            budget.work(1)?;
            if let Some((mut value, strict)) =
                cell.relation.bound(left, right).map_err(zone_error)?
            {
                if left == 0 && right != 0 {
                    value = value.add(&Integer::from(cell.shift));
                }
                if left != 0 && right == 0 {
                    value = value.sub(&Integer::from(cell.shift));
                }
                budget.integer(&value)?;
                bounds[(left + 1) * dim + right + 1] = Some((value, strict));
            }
        }
    }
    Zone::from_matrix(dim, bounds).map_err(zone_error)
}

/// Fix only source information already observed, then select the ENTIRE
/// current proposal assignment strictly inside the original relation. Future
/// argument draws and post alternatives are absent from these inputs.
///
/// `endpoint` is a checked closure point in the anchored source DBM. `known`
/// contains A and EVERY unsaturated original reset origin, in original order.
/// All are absolute scaled timestamps with the common M shift. The caller
/// retains the error bound over original all-zero history and chooses eta
/// only after its own finite covered controller's positive elapsed rate.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
pub(super) fn assignment(
    cell: &LawCell,
    endpoint: &[Rational],
    known: &[Rational],
    old_error: &Rational,
    eta: &Rational,
    budget: &mut Budget<'_>,
) -> Result<Option<Vec<Rational>>, Error> {
    let zero = Rational::from_integer(Integer::from(0_u64));
    if old_error < &zero || eta <= &zero {
        return Err(super::unavailable());
    }
    let original = anchored(cell, budget)?;
    let dim = original.dim();
    let first_proposal = cell.proposals.first().copied().unwrap_or(cell.winner);
    // known[0] is A; original old origin i becomes anchored index i+1.
    if endpoint.len() != dim || endpoint.first() != Some(&zero) || known.len() != first_proposal {
        return Err(super::unavailable());
    }
    for value in endpoint.iter().chain(known).chain([old_error, eta]) {
        crate::probability_certificate::document::check_scalar(value, budget.limits)?;
    }
    let radius = arithmetic(
        filament_exact::RationalArithmetic::Add(old_error, eta),
        budget,
    )?;
    // Authenticate the proposed closure endpoint against EVERY original
    // inequality. Strictness is relaxed here only for this endpoint check.
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            if let Some((bound, _)) = original.bound(left, right).map_err(zone_error)? {
                let value = arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&endpoint[left], &endpoint[right]),
                    budget,
                )?;
                if value > Rational::from_integer(bound) {
                    return Ok(None);
                }
            }
        }
    }
    let mut constraints = Vec::new();
    budget.retain(dim.saturating_mul(4).saturating_mul(std::mem::size_of::<(
        usize,
        usize,
        Rational,
        bool,
    )>()))?;
    for (index, value) in known.iter().enumerate() {
        let coordinate = index + 1;
        let difference = arithmetic(
            filament_exact::RationalArithmetic::Subtract(value, &endpoint[coordinate]),
            budget,
        )?;
        if difference > *old_error || difference.neg() > *old_error {
            return Ok(None);
        }
        constraints.push((coordinate, 0, value.clone(), false));
        constraints.push((0, coordinate, value.neg(), false));
    }
    for (index, point) in endpoint.iter().enumerate().skip(1) {
        let upper = arithmetic(
            filament_exact::RationalArithmetic::Add(point, &radius),
            budget,
        )?;
        let lower = arithmetic(
            filament_exact::RationalArithmetic::Subtract(point, &radius),
            budget,
        )?;
        constraints.push((index, 0, upper, false));
        constraints.push((0, index, lower.neg(), false));
    }
    let mut lcd = num_bigint::BigInt::from(1_u64);
    for (_, _, value, _) in &constraints {
        budget.work(1)?;
        lcd = lcd.lcm(value.denominator().as_big());
        budget.integer(&Integer::from_big(lcd.clone()))?;
    }
    let lcd = Integer::from_big(lcd);
    let denominator = Rational::from_integer(lcd.clone());
    budget.matrix(dim)?;
    let mut bounds = Vec::with_capacity(dim.saturating_mul(dim));
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            let bound = match original.bound(left, right).map_err(zone_error)? {
                Some((bound, strict)) => {
                    let value = bound.mul(&lcd);
                    budget.integer(&value)?;
                    Some((value, strict))
                }
                None => None,
            };
            bounds.push(bound);
        }
    }
    let mut fiber = Zone::from_matrix(dim, bounds).map_err(zone_error)?;
    for (left, right, value, strict) in constraints {
        let value = arithmetic(
            filament_exact::RationalArithmetic::Multiply(&value, &denominator),
            budget,
        )?;
        if value.denominator() != &Integer::from(1_u64) {
            return Err(super::unavailable());
        }
        budget.matrix(dim)?;
        fiber
            .constrain(left, right, value.numerator(), strict)
            .map_err(zone_error)?;
    }
    if fiber.is_empty() {
        return Ok(None);
    }
    budget.matrix(dim)?;
    budget.retain(dim.saturating_mul(std::mem::size_of::<Rational>()))?;
    let limits = budget.limits;
    let cancel = budget.cancel;
    let meter = &mut *budget.meter;
    let witness = fiber.strict_witness(
        |work| crate::probability_certificate::document::timed::charge_work(meter, cancel, work),
        |value| {
            if value.magnitude_bits() > limits.scalar_bits {
                Err(crate::probability_certificate::document::exceeded(
                    crate::probability_certificate::document::ProbabilityDocumentLimit::RationalBits,
                    limits.scalar_bits, value.magnitude_bits()))
            } else { Ok(()) }
        },
    )?;
    let Some(witness) = witness else {
        return Ok(None);
    };
    let mut result = Vec::with_capacity(dim);
    for value in witness {
        result.push(arithmetic(
            filament_exact::RationalArithmetic::Divide(&value, &denominator),
            budget,
        )?);
    }
    // Recheck the exact specialized point, including strict constraints, so
    // no synthesized proposal can change the original minimum tie or law.
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            if let Some((bound, strict)) = original.bound(left, right).map_err(zone_error)? {
                let value = arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&result[left], &result[right]),
                    budget,
                )?;
                let bound = Rational::from_integer(bound);
                if value > bound || strict && value == bound {
                    return Ok(None);
                }
            }
        }
    }
    for (index, value) in known.iter().enumerate() {
        if &result[index + 1] != value {
            return Ok(None);
        }
    }
    for (value, point) in result.iter().zip(endpoint) {
        let difference = arithmetic(
            filament_exact::RationalArithmetic::Subtract(value, point),
            budget,
        )?;
        if difference > radius || difference.neg() > radius {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_>,
) -> Result<Rational, Error> {
    let value = crate::probability_certificate::document::arithmetic(
        operation,
        budget.meter,
        budget.cancel,
    )?;
    crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
    Ok(value)
}
