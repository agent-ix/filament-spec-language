// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared arithmetic for the integer clock grids used by EN-1 and EN-5.

use filament_exact::{Bounds, Integer, Outcome, Rational, Stop, StorageBudget};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::One;

/// The least common scale for a sequence of rational clock constants.
///
/// `before_lcm` lets an admitted exact-probability caller charge the same
/// per-step work it charged before the grid arithmetic was shared.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub fn common_scale<E>(
    denominators: impl IntoIterator<Item = BigInt>,
    mut before_lcm: impl FnMut(&BigInt, &BigInt) -> Result<(), E>,
) -> Result<BigInt, E> {
    let mut scale = BigInt::one();
    for denominator in denominators {
        before_lcm(&scale, &denominator)?;
        scale = scale.lcm(&denominator);
    }
    Ok(scale)
}

/// One unit past a rational clock's largest compared constant, under the
/// caller's bounds.
///
/// # Errors
/// The kernel stop of the addition.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub fn rational_cap(
    largest: &Rational,
    unit: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Rational, Stop> {
    match filament_exact::evaluate_rational_arithmetic(
        filament_exact::RationalArithmetic::Add(largest, unit),
        None,
        bounds,
        storage,
    ) {
        Outcome::Completed(cap) => Ok(cap),
        Outcome::Stopped(stop) => Err(stop),
    }
}

/// Saturate one rational clock reading at its grid cap, under the caller's
/// bounds.
///
/// # Errors
/// The kernel stop of the comparison or the copy.
#[implements("FR-243-AC-4")]
pub fn cap_rational(
    value: &Rational,
    cap: &Rational,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Rational, Stop> {
    let below = match filament_exact::order_numbers(
        filament_exact::OrderingOperator::Less,
        filament_exact::OrderedOperands::Rationals(value, cap),
        bounds,
        storage,
    ) {
        Outcome::Completed(below) => below,
        Outcome::Stopped(stop) => return Err(stop),
    };
    if below { value } else { cap }.checked_copy(bounds, storage)
}

/// One unit past the largest scaled integer clock constant.
#[implements("FR-204-AC-1")]
pub fn integer_cap(largest: u64) -> Option<u64> {
    largest.checked_add(1)
}

/// Advance an integer-grid clock by one tick, saturating at its cap.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub fn tick(value: u64, cap: u64) -> u64 {
    advance(value, 1, cap)
}

/// Advance an integer-grid clock by a number of ticks, saturating at its cap.
#[implements("FR-204-AC-1")]
pub fn advance(value: u64, ticks: u64, cap: u64) -> u64 {
    value.saturating_add(ticks).min(cap)
}

/// Build the unit rational represented by a positive common scale, under the
/// caller's bounds; `None` for a scale that is not positive.
///
/// # Errors
/// The kernel stop admitting the scale.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub fn unit(
    scale: &BigInt,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Rational>, Stop> {
    if scale.sign() != num_bigint::Sign::Plus {
        return Ok(None);
    }
    // Admit the scale's width before spelling it, so the spelling is
    // bounded by the caller's integer limit.
    bounds.check(filament_exact::LimitKind::IntegerBits, scale.bits())?;
    let denominator = Integer::parse_canonical(&scale.to_str_radix(10), bounds, storage)?;
    Rational::from_parts(&Integer::one(), &denominator, bounds, storage).map(Some)
}

#[cfg(test)]
mod tests {
    use super::{advance, cap_rational, common_scale, integer_cap, rational_cap, tick, unit};
    use filament_exact::{
        Bounds, Cancel, Integer, Rational, StorageBudget, StorageClass, ValueLimits,
    };
    use ix_trace_rs::trace;
    use num_bigint::BigInt;

    fn fixture() -> (Bounds, StorageBudget) {
        (
            Bounds::new(
                ValueLimits {
                    integer_bits: 65_536,
                    decimal_digits: 65_536,
                    scale_expansion: 65_536,
                    text_input_bytes: 1_048_576,
                    text_scalars: 1_048_576,
                    normalized_scalars: 18_874_368,
                    unit_edges: 65_536,
                    value_occurrences: 1_000_000,
                },
                Cancel::new(),
            ),
            StorageBudget::new(StorageClass::Builder, 1 << 20),
        )
    }

    fn fraction(
        numerator: u64,
        denominator: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Rational {
        Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            bounds,
            storage,
        )
        .unwrap()
    }

    #[test]
    #[trace("FR-204-AC-1")]
    fn shared_grid_uses_one_scale_cap_and_saturating_tick_rule() {
        let (bounds, storage) = fixture();
        let scale =
            common_scale([BigInt::from(3), BigInt::from(4)], |_, _| Ok::<(), ()>(())).unwrap();
        assert_eq!(scale, BigInt::from(12));
        assert_eq!(unit(&BigInt::from(0), &bounds, &storage).unwrap(), None);
        let unit = unit(&scale, &bounds, &storage).unwrap().unwrap();
        assert_eq!(unit, fraction(1, 12, &bounds, &storage));
        let cap =
            rational_cap(&fraction(2, 1, &bounds, &storage), &unit, &bounds, &storage).unwrap();
        assert_eq!(cap, fraction(25, 12, &bounds, &storage));
        assert_eq!(
            cap_rational(&fraction(3, 1, &bounds, &storage), &cap, &bounds, &storage).unwrap(),
            cap
        );
        assert_eq!(integer_cap(4), Some(5));
        assert_eq!(tick(4, 5), 5);
        assert_eq!(advance(4, 3, 5), 5);
    }
}
