// SPDX-License-Identifier: AGPL-3.0-or-later
//! Shared arithmetic for the integer clock grids used by EN-1 and EN-5.

use filament_exact::{Integer, Rational};
use ix_trace_rs::implements;
use num_bigint::BigInt;
use num_integer::Integer as _;
use num_traits::One;

/// The least common scale for a sequence of rational clock constants.
///
/// `before_lcm` lets an admitted exact-probability caller charge the same
/// per-step work it charged before the grid arithmetic was shared.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub(crate) fn common_scale<E>(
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

/// One unit past a rational clock's largest compared constant.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub(crate) fn rational_cap(largest: &Rational, unit: &Rational) -> Rational {
    largest.add(unit)
}

/// Saturate one rational clock reading at its grid cap.
#[implements("FR-243-AC-4")]
pub(crate) fn cap_rational(value: &Rational, cap: &Rational) -> Rational {
    value.clone().min(cap.clone())
}

/// One unit past the largest scaled integer clock constant.
#[implements("FR-204-AC-1")]
pub(crate) fn integer_cap(largest: u64) -> Option<u64> {
    largest.checked_add(1)
}

/// Advance an integer-grid clock by one tick, saturating at its cap.
#[implements("FR-204-AC-1", "FR-243-AC-4")]
pub(crate) fn tick(value: u64, cap: u64) -> u64 {
    advance(value, 1, cap)
}

/// Advance an integer-grid clock by a number of ticks, saturating at its cap.
#[implements("FR-204-AC-1")]
pub(crate) fn advance(value: u64, ticks: u64, cap: u64) -> u64 {
    value.saturating_add(ticks).min(cap)
}

/// Build the unit rational represented by a positive common scale.
pub(crate) fn unit(scale: BigInt) -> Result<Rational, ()> {
    Rational::new(Integer::one(), Integer::from_big(scale)).map_err(|_| ())
}

#[cfg(test)]
mod tests {
    use super::{advance, cap_rational, common_scale, integer_cap, rational_cap, tick, unit};
    use filament_exact::{Integer, Rational};
    use ix_trace_rs::trace;
    use num_bigint::BigInt;

    #[test]
    #[trace("FR-204-AC-1")]
    fn shared_grid_uses_one_scale_cap_and_saturating_tick_rule() {
        let scale =
            common_scale([BigInt::from(3), BigInt::from(4)], |_, _| Ok::<(), ()>(())).unwrap();
        assert_eq!(scale, BigInt::from(12));
        let unit = unit(scale).unwrap();
        assert_eq!(
            unit,
            Rational::new(Integer::one(), Integer::from(12_u64)).unwrap()
        );
        assert_eq!(
            rational_cap(&Rational::from_integer(Integer::from(2_u64)), &unit),
            Rational::new(Integer::from(25_u64), Integer::from(12_u64)).unwrap()
        );
        assert_eq!(
            cap_rational(&Rational::from_integer(Integer::from(3_u64)), &unit),
            Rational::new(Integer::from(25_u64), Integer::from(12_u64)).unwrap()
        );
        assert_eq!(integer_cap(4), Some(5));
        assert_eq!(tick(4, 5), 5);
        assert_eq!(advance(4, 3, 5), 5);
    }
}
