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
    // Four summands of at most 1/3 reach 4/3, so a numerator bound of 10 holds
    // (the 3^4 product bound was only a loose sufficient condition) and 3 does not.
    assert!(rational_sum_prefixes(&summand, &rational((-10, 10), (1, 81)), &size(0, 4)).is_some());
    assert!(rational_sum_prefixes(&summand, &rational((-3, 3), (1, 81)), &size(0, 4)).is_none());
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

#[trace("FR-046-AC-5")]
#[test]
fn decimal_prefixes_keep_reachable_lower_bounds_and_bound_scale_alignment() {
    let summand = DecimalType::new(integer(2), integer(2), 1, 2, RoundingMode::Exact).unwrap();
    let result = DecimalType::new(integer(2), integer(40), 1, 2, RoundingMode::Exact).unwrap();
    assert!(decimal_sum_prefixes(&summand, &result, &size(2, 2)).is_some());

    let max_scale = u64::from(u32::MAX);
    let zero = DecimalType::new(integer(0), integer(0), 0, max_scale, RoundingMode::Exact).unwrap();
    assert!(decimal_sum_prefixes(&zero, &zero, &size(0, 2)).is_some());

    let nonzero =
        DecimalType::new(integer(1), integer(1), 0, max_scale, RoundingMode::Exact).unwrap();
    assert!(decimal_sum_prefixes(&nonzero, &nonzero, &size(2, 2)).is_none());
}

/// The catalog `sum-families` shape: four summands of `Rational[0, 10; 1, 2]`
/// total at most 40, a multiple of one half, inside `Rational[-80, 80; 1, 2]`.
#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_proves_prefixes_over_the_common_denominator_of_a_range() {
    let summand = rational((0, 10), (1, 2));
    assert!(rational_sum_prefixes(&summand, &rational((-80, 80), (1, 2)), &size(0, 4)).is_some());
    assert!(rational_sum_prefixes(&summand, &rational((-79, 79), (1, 2)), &size(0, 4)).is_none());
    assert!(rational_sum_prefixes(&summand, &rational((-80, 80), (1, 1)), &size(0, 4)).is_none());
}
