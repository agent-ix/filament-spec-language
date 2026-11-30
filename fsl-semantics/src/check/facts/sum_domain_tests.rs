// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-046-AC-5: exact collection sum proofs cover variable rational
//! denominators and decimal scales, and keep out-of-domain prefixes refused.

use super::{decimal_sum_prefixes, rational_sum_prefixes, End, Interval};
use filament_exact::{DecimalType, Integer, IntegerInterval, RationalDomain, RoundingMode};
use ix_trace_rs::trace;

fn integer(value: i64) -> Integer {
    Integer::from(value)
}

fn size(minimum: i64, maximum: i64) -> Interval {
    Interval {
        lower: End::Finite(integer(minimum)),
        upper: End::Finite(integer(maximum)),
    }
}

fn rational(numerator: (i64, i64), denominator: (i64, i64)) -> RationalDomain {
    RationalDomain::new(
        IntegerInterval::new(integer(numerator.0), integer(numerator.1)).unwrap(),
        IntegerInterval::new(integer(denominator.0), integer(denominator.1)).unwrap(),
    )
    .unwrap()
}

#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_proves_denominators_above_two_and_refuses_prefix_overflow() {
    let summand = rational((-1, 1), (3, 3));
    assert!(
        rational_sum_prefixes(&summand, &rational((-108, 108), (1, 81)), &size(0, 4)).is_some()
    );
    assert!(rational_sum_prefixes(&summand, &rational((-10, 10), (1, 81)), &size(0, 4)).is_none());
}

#[trace("FR-046-AC-5")]
#[test]
fn decimal_sum_proves_variable_scales_and_refuses_prefix_overflow() {
    let summand = DecimalType::new(integer(-2), integer(2), 1, 3, RoundingMode::Exact).unwrap();
    let result =
        DecimalType::new(integer(-6000), integer(6000), 1, 3, RoundingMode::Exact).unwrap();
    assert!(decimal_sum_prefixes(&summand, &result, &size(0, 3)).is_some());

    let narrow_result =
        DecimalType::new(integer(-100), integer(100), 1, 3, RoundingMode::Exact).unwrap();
    assert!(decimal_sum_prefixes(&summand, &narrow_result, &size(0, 3)).is_none());
}
