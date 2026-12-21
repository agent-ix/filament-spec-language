// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-185 "Exact values": an `exact-value` measured as written, bounded by
//! the rational-bits ceiling, then reduced to an exact rational in lowest
//! terms.
//!
//! The measure is the largest bit length among the written integers, where a
//! `decimal(m, s)` and a decimal literal also count the bit length of their
//! denominator `10^s`, `⌊s · log₂ 10⌋ + 1`. That length is computed from `s`
//! in integer arithmetic, so a scale of any size is measured without
//! expanding `10^s`. Only a value within the ceiling is reduced.

use filament_exact::{Rational, Stop};
use fsl_forms::{ExactValueForm, ExactValueKind, IntegerLiteral};

use crate::check::exact_ops::Exact;

/// A lower bound of `log₂ 10`, as `LOG2_10_LOWER / 10^28`, truncated from
/// `3.32192809488736234787031942948…`.
const LOG2_10_LOWER: u128 = 33_219_280_948_873_623_478_703_194_294;

/// `10^28`, the denominator of [`LOG2_10_LOWER`].
const LOG2_10_SCALE: u128 = 10_000_000_000_000_000_000_000_000_000;

/// Why an exact value has no rational S3 admits.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) enum ExactFault {
    /// A `rational(n, 0)`.
    ZeroDenominator,
    /// The value as written is past the rational-bits ceiling
    /// (`s3.rational_bits`); `bits` is its
    /// measure (a lower bound when a written integer cannot fit the caller's
    /// bounds or a decimal scale is too large to measure exactly).
    AboveCeiling {
        /// The measure.
        bits: u64,
    },
    /// Building the value stopped under the stage's bounds and storage.
    Stopped(Stop),
}

impl From<Stop> for ExactFault {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

/// The bit length of `10^scale`: `⌊scale · log₂ 10⌋ + 1`, `None` for a
/// scale past `u64`.
///
/// Below `2^32` the truncated bound is exact: its error is under
/// `scale · 10^-28 < 5 · 10^-19`, and no `scale` below `2^32` puts
/// `scale · log₂ 10` within `4 · 10^-11` of an integer (the nearest is the
/// continued-fraction convergent denominator 579,001,193), so the floor of
/// the bound is the floor of the product. From `2^32` up, `3 · scale` is a
/// lower bound past the ceiling.
fn power_of_ten_bits(scale: Option<u64>) -> u64 {
    let Some(scale) = scale else {
        return u64::MAX;
    };
    match u32::try_from(scale) {
        Ok(scale) => {
            let product = u128::from(scale) * LOG2_10_LOWER / LOG2_10_SCALE;
            // `product` is below `2^32 · 4`, so it fits.
            u64::try_from(product).unwrap_or(u64::MAX).saturating_add(1)
        }
        Err(_) => scale.saturating_mul(3),
    }
}

/// The bit length of `|literal|`. A literal of `d` digits is at least
/// `10^(d-1)` when nonzero. Measure exactly under the caller's bounds
/// whenever the integer can fit them, even after the stage ceiling is
/// exceeded. If the digit count alone proves the integer cannot fit the
/// caller's bound and the stage ceiling is tighter, the lower bound suffices
/// for the stage refusal. Otherwise, build under the caller's bounds and
/// preserve any resulting stop.
fn literal_bits(literal: &IntegerLiteral, ceiling: u64, exact: Exact<'_>) -> Result<u64, Stop> {
    let digits = literal.as_str().trim_start_matches('-').len();
    let at_least = power_of_ten_bits(u64::try_from(digits.saturating_sub(1)).ok());
    let integer_bits = exact.bounds().limits().integer_bits;
    if digits > 1 && at_least > integer_bits && ceiling < integer_bits {
        exact.bounds().poll()?;
        return Ok(at_least);
    }
    Ok(literal
        .to_integer(exact.bounds(), exact.storage())?
        .magnitude_bits())
}

/// FR-185's measure of `value` as written, with a lower bound when the
/// written integer or scale is too large to measure exactly.
pub(crate) fn written_bits(
    value: &ExactValueForm,
    ceiling: u64,
    exact: Exact<'_>,
) -> Result<u64, Stop> {
    let first = literal_bits(&value.first, ceiling, exact)?;
    let second = match value.kind {
        ExactValueKind::Natural => 0,
        ExactValueKind::Rational => literal_bits(&value.second, ceiling, exact)?,
        ExactValueKind::Decimal | ExactValueKind::DecimalLiteral => {
            power_of_ten_bits(value.second.to_u64())
        }
    };
    Ok(first.max(second))
}

/// `value` reduced to lowest terms, once its measure is within `ceiling`
/// (the inclusive `s3.rational_bits` bound), built under the stage's bounds
/// and storage.
pub(crate) fn value(
    value: &ExactValueForm,
    ceiling: u64,
    exact: Exact<'_>,
) -> Result<Rational, ExactFault> {
    let bits = written_bits(value, ceiling, exact)?;
    if bits > ceiling {
        return Err(ExactFault::AboveCeiling { bits });
    }
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let first = value.first.to_integer(bounds, storage)?;
    match value.kind {
        ExactValueKind::Natural => Ok(exact.of_integer(&first)?),
        ExactValueKind::Rational => {
            let second = value.second.to_integer(bounds, storage)?;
            if second.is_zero() {
                return Err(ExactFault::ZeroDenominator);
            }
            Ok(exact.ratio(&first, &second)?)
        }
        ExactValueKind::Decimal | ExactValueKind::DecimalLiteral => {
            // Within the ceiling, the scale is below 19,729.
            let scale = value
                .second
                .to_u64()
                .ok_or(ExactFault::AboveCeiling { bits })?;
            Ok(exact
                .of_integer(&first)?
                .divided_by_power_of_ten(scale, bounds, storage)?)
        }
    }
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod tests {
    use super::*;
    use crate::check::stage_exec::StageExec;
    use filament_exact::Integer;

    /// FR-185 "Exact values": the computed bit length of `10^s` equals the
    /// bit length of the expanded power for every scale up to past the
    /// ceiling.
    #[test]
    fn the_power_of_ten_bit_length_matches_the_expanded_power() {
        let exec = StageExec::roomy();
        for scale in (0..=20_000_u64).chain([65_536, 100_000]) {
            let power = Integer::power_of_ten(scale, exec.bounds(), exec.storage())
                .expect("a roomy stage expands the power");
            assert_eq!(
                power_of_ten_bits(Some(scale)),
                power.magnitude_bits(),
                "10^{scale}"
            );
        }
        assert_eq!(power_of_ten_bits(Some(0)), 1);
        assert_eq!(power_of_ten_bits(Some(19_728)), 65_535);
        assert_eq!(power_of_ten_bits(Some(19_729)), 65_539);
        assert!(power_of_ten_bits(Some(4_294_967_295)) > 65_536);
        assert!(power_of_ten_bits(Some(u64::MAX)) > 65_536);
        assert_eq!(power_of_ten_bits(None), u64::MAX);
    }
}
