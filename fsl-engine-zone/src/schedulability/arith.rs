// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact rational helpers of the schedulability engine.

use filament_exact::Rational;

use super::Analysed;
use crate::numbers::Numbers;

/// `numerator / denominator`. A period is positive by the task set's
/// admission, so the quotient always exists.
pub(super) fn quotient(
    num: &Numbers<'_>,
    numerator: &Rational,
    denominator: &Rational,
) -> Analysed<Rational> {
    match num.div(numerator, denominator)? {
        Some(value) => Ok(value),
        None => Ok(num.zero()?),
    }
}

/// `ceil(numerator / denominator)`.
pub(super) fn ceil_quotient(
    num: &Numbers<'_>,
    numerator: &Rational,
    denominator: &Rational,
) -> Analysed<Rational> {
    Ok(num.ceiling(&quotient(num, numerator, denominator)?)?)
}
