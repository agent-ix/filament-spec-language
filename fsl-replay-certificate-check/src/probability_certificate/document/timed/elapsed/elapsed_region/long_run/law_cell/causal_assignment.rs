// SPDX-License-Identifier: AGPL-3.0-or-later
//! Causal rational specialization of an ORIGINAL lawful source DBM.
//! Intended child of law_cell; all closure/witness work stays in Zone.

use super::{Budget, Error, LawCell};
use crate::certificate::zone::Zone;
use filament_exact::{Integer, IntegerArithmetic, Rational, RationalArithmetic};
use ix_trace_rs::implements;

/// Replace the relative plan origin by a live absolute anchor A. Old source
/// coordinate M-age becomes M+reset_time, and proposal coordinate M+delay
/// becomes M+event_time. This keeps the existing nonnegative Zone owner and
/// makes simultaneous old-origin carries and integral resets nonexpansive.
#[implements("FR-921-AC-33", "FSpec-FR-725-AC-16", "FSpec-FR-725-AC-18")]
fn anchored(cell: &LawCell, budget: &mut Budget<'_, '_>) -> Result<Zone, Error> {
    let old = cell.relation.dim();
    let dim = old.checked_add(1).ok_or(Error::KeySizeOverflow)?;
    let mut relation = budget.universe(dim)?;
    let shift = crate::certificate::exact_ops::integer(
        IntegerArithmetic::Negate(&Integer::from(cell.shift)),
        budget.meter,
    )
    .map_err(|stop| budget.meter.stop_error(stop))?;
    budget.constrain(&mut relation, 0, 1, &shift, false)?;
    for left in 0..old {
        for right in 0..old {
            budget.work(1)?;
            if let Some((mut value, strict)) = budget.bound(&cell.relation, left, right)? {
                if left == 0 && right != 0 {
                    value = crate::certificate::exact_ops::integer(
                        IntegerArithmetic::Add(&value, &Integer::from(cell.shift)),
                        budget.meter,
                    )
                    .map_err(|stop| budget.meter.stop_error(stop))?;
                }
                if left != 0 && right == 0 {
                    value = crate::certificate::exact_ops::integer(
                        IntegerArithmetic::Subtract(&value, &Integer::from(cell.shift)),
                        budget.meter,
                    )
                    .map_err(|stop| budget.meter.stop_error(stop))?;
                }
                budget.integer(&value)?;
                budget.constrain(&mut relation, left + 1, right + 1, &value, strict)?;
            }
        }
    }
    Ok(relation)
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
    budget: &mut Budget<'_, '_>,
) -> Result<Option<Vec<Rational>>, Error> {
    let zero = budget.meter.integer(0)?;
    if crate::certificate::exact_ops::order(old_error, &zero, budget.meter)
        .map_err(|stop| budget.meter.stop_error(stop))?
        .is_lt()
        || !crate::certificate::exact_ops::order(eta, &zero, budget.meter)
            .map_err(|stop| budget.meter.stop_error(stop))?
            .is_gt()
    {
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
            if let Some((bound, _)) = budget.bound(&original, left, right)? {
                let value = arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&endpoint[left], &endpoint[right]),
                    budget,
                )?;
                let bound = budget.meter.from_integer(&bound)?;
                if crate::certificate::exact_ops::order(&value, &bound, budget.meter)
                    .map_err(|stop| budget.meter.stop_error(stop))?
                    .is_gt()
                {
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
        let negative = arithmetic(RationalArithmetic::Negate(&difference), budget)?;
        if crate::certificate::exact_ops::order(&difference, old_error, budget.meter)
            .map_err(|stop| budget.meter.stop_error(stop))?
            .is_gt()
            || crate::certificate::exact_ops::order(&negative, old_error, budget.meter)
                .map_err(|stop| budget.meter.stop_error(stop))?
                .is_gt()
        {
            return Ok(None);
        }
        constraints.push((coordinate, 0, budget.meter.copy(value)?, false));
        constraints.push((
            0,
            coordinate,
            arithmetic(RationalArithmetic::Negate(value), budget)?,
            false,
        ));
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
        constraints.push((
            0,
            index,
            arithmetic(RationalArithmetic::Negate(&lower), budget)?,
            false,
        ));
    }
    let mut lcd = Integer::one();
    for (_, _, value, _) in &constraints {
        budget.work(1)?;
        lcd = integer_lcm(&lcd, value.denominator(), budget)?;
    }
    let denominator = budget.meter.from_integer(&lcd)?;
    let mut fiber = budget.universe(dim)?;
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            if let Some((bound, strict)) = budget.bound(&original, left, right)? {
                let value = crate::certificate::exact_ops::integer(
                    IntegerArithmetic::Multiply(&bound, &lcd),
                    budget.meter,
                )
                .map_err(|stop| budget.meter.stop_error(stop))?;
                budget.integer(&value)?;
                budget.constrain(&mut fiber, left, right, &value, strict)?;
            }
        }
    }
    for (left, right, value, strict) in constraints {
        let value = arithmetic(
            filament_exact::RationalArithmetic::Multiply(&value, &denominator),
            budget,
        )?;
        if value.denominator() != &Integer::from(1_u64) {
            return Err(super::unavailable());
        }
        budget.constrain(&mut fiber, left, right, value.numerator(), strict)?;
    }
    if fiber.is_empty() {
        return Ok(None);
    }
    let witness = strict_witness(&fiber, dim, &lcd, budget)?;
    // The witness is already in the original units: `strict_witness` divides
    // by `lcd` as well as by its own strictness scale.
    let Some(result) = witness else {
        return Ok(None);
    };
    for value in &result {
        crate::probability_certificate::document::check_scalar(value, budget.limits)?;
    }
    // Recheck the exact specialized point, including strict constraints, so
    // no synthesized proposal can change the original minimum tie or law.
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            if let Some((bound, strict)) = budget.bound(&original, left, right)? {
                let value = arithmetic(
                    filament_exact::RationalArithmetic::Subtract(&result[left], &result[right]),
                    budget,
                )?;
                let bound = budget.meter.from_integer(&bound)?;
                let order = crate::certificate::exact_ops::order(&value, &bound, budget.meter)
                    .map_err(|stop| budget.meter.stop_error(stop))?;
                if order.is_gt() || strict && order.is_eq() {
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
        let negative = arithmetic(RationalArithmetic::Negate(&difference), budget)?;
        if crate::certificate::exact_ops::order(&difference, &radius, budget.meter)
            .map_err(|stop| budget.meter.stop_error(stop))?
            .is_gt()
            || crate::certificate::exact_ops::order(&negative, &radius, budget.meter)
                .map_err(|stop| budget.meter.stop_error(stop))?
                .is_gt()
        {
            return Ok(None);
        }
    }
    Ok(Some(result))
}

fn integer_lcm(
    left: &Integer,
    right: &Integer,
    budget: &mut Budget<'_, '_>,
) -> Result<Integer, Error> {
    let mut a = budget.meter.copy_integer(left)?;
    let mut b = budget.meter.copy_integer(right)?;
    while !b.is_zero() {
        budget.work(1)?;
        let (_, remainder) = crate::certificate::exact_ops::floor_div_mod(&a, &b, budget.meter)
            .map_err(|stop| budget.meter.stop_error(stop))?;
        a = b;
        b = remainder;
    }
    let (factor, remainder) = crate::certificate::exact_ops::floor_div_mod(left, &a, budget.meter)
        .map_err(|stop| budget.meter.stop_error(stop))?;
    if !remainder.is_zero() {
        return Err(super::unavailable());
    }
    crate::certificate::exact_ops::integer(
        IntegerArithmetic::Multiply(&factor, right),
        budget.meter,
    )
    .map_err(|stop| budget.meter.stop_error(stop))
}

/// Find a rational point satisfying every strict and non-strict DBM edge.
/// Scaling by `dim + 1` leaves one integer unit of slack for each strict edge;
/// no simple cycle can contain enough strict edges to consume a full unit.
fn strict_witness(
    zone: &Zone,
    dim: usize,
    denominator: &Integer,
    budget: &mut Budget<'_, '_>,
) -> Result<Option<Vec<Rational>>, Error> {
    let scale =
        Integer::from(u64::try_from(dim.saturating_add(1)).map_err(|_| Error::KeySizeOverflow)?);
    let mut distances = budget.vector(dim)?;
    for _ in 0..dim {
        distances.push(budget.meter.copy_integer(&Integer::zero())?);
    }
    for _ in 0..dim.saturating_sub(1) {
        let mut changed = false;
        for left in 0..dim {
            for right in 0..dim {
                budget.work(1)?;
                let Some((bound, strict)) = budget.bound(zone, left, right)? else {
                    continue;
                };
                let mut weight = crate::certificate::exact_ops::integer(
                    IntegerArithmetic::Multiply(&bound, &scale),
                    budget.meter,
                )
                .map_err(|stop| budget.meter.stop_error(stop))?;
                if strict {
                    weight = crate::certificate::exact_ops::integer(
                        IntegerArithmetic::Subtract(&weight, &Integer::one()),
                        budget.meter,
                    )
                    .map_err(|stop| budget.meter.stop_error(stop))?;
                }
                let candidate = crate::certificate::exact_ops::integer(
                    IntegerArithmetic::Add(&distances[right], &weight),
                    budget.meter,
                )
                .map_err(|stop| budget.meter.stop_error(stop))?;
                if candidate < distances[left] {
                    distances[left] = candidate;
                    changed = true;
                }
            }
        }
        if !changed {
            break;
        }
    }
    for left in 0..dim {
        for right in 0..dim {
            budget.work(1)?;
            let Some((bound, strict)) = budget.bound(zone, left, right)? else {
                continue;
            };
            let mut weight = crate::certificate::exact_ops::integer(
                IntegerArithmetic::Multiply(&bound, &scale),
                budget.meter,
            )
            .map_err(|stop| budget.meter.stop_error(stop))?;
            if strict {
                weight = crate::certificate::exact_ops::integer(
                    IntegerArithmetic::Subtract(&weight, &Integer::one()),
                    budget.meter,
                )
                .map_err(|stop| budget.meter.stop_error(stop))?;
            }
            let candidate = crate::certificate::exact_ops::integer(
                IntegerArithmetic::Add(&distances[right], &weight),
                budget.meter,
            )
            .map_err(|stop| budget.meter.stop_error(stop))?;
            if candidate < distances[left] {
                return Ok(None);
            }
        }
    }
    let origin = budget.meter.copy_integer(&distances[0])?;
    let denominator = crate::certificate::exact_ops::integer(
        IntegerArithmetic::Multiply(denominator, &scale),
        budget.meter,
    )
    .map_err(|stop| budget.meter.stop_error(stop))?;
    let mut values = budget.vector(dim)?;
    for distance in distances {
        let normalized = crate::certificate::exact_ops::integer(
            IntegerArithmetic::Subtract(&distance, &origin),
            budget.meter,
        )
        .map_err(|stop| budget.meter.stop_error(stop))?;
        values.push(budget.meter.ratio(&normalized, &denominator)?);
    }
    Ok(Some(values))
}

fn arithmetic(
    operation: filament_exact::RationalArithmetic<'_>,
    budget: &mut Budget<'_, '_>,
) -> Result<Rational, Error> {
    let value = crate::probability_certificate::document::arithmetic(
        operation,
        budget.meter,
        budget.cancel,
    )?;
    crate::probability_certificate::document::check_scalar(&value, budget.limits)?;
    Ok(value)
}
