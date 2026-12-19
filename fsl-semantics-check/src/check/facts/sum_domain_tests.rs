// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-046-AC-5: exact collection sum proofs cover variable rational
//! denominators and decimal scales, and keep out-of-domain prefixes refused.

use super::{decimal_sum_prefixes, rational_sum_prefixes, End, Exact, Interval};
use crate::check::stage_exec::StageExec;
use filament_exact::{DecimalType, IllTyped, Integer, RationalDomain, RoundingMode};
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
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    let interval = |(lower, upper): (i64, i64)| {
        exact
            .interval(integer(lower), integer(upper))
            .expect("a non-empty fixture interval")
    };
    RationalDomain::construct(
        interval(numerator),
        interval(denominator),
        exec.bounds(),
        exec.storage(),
    )
    .expect("a fixture domain with positive denominators")
}

fn decimal_type(
    lower: Integer,
    upper: Integer,
    min_scale: u64,
    max_scale: u64,
    rounding: RoundingMode,
) -> Result<DecimalType, IllTyped> {
    let exec = StageExec::roomy();
    DecimalType::from_bounds(
        lower,
        upper,
        min_scale,
        max_scale,
        rounding,
        exec.bounds(),
        exec.storage(),
    )
    .expect("within the fixture limits")
}

fn rational_sums(
    summand: &RationalDomain,
    result: &RationalDomain,
    size: &Interval,
) -> Option<Interval> {
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    rational_sum_prefixes(summand, result, size, exact).expect("within the fixture limits")
}

fn decimal_sums(summand: &DecimalType, result: &DecimalType, size: &Interval) -> Option<Interval> {
    let exec = StageExec::roomy();
    let exact = Exact::new(exec.bounds(), exec.storage());
    decimal_sum_prefixes(summand, result, size, exact).expect("within the fixture limits")
}

#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_proves_denominators_above_two_and_refuses_prefix_overflow() {
    let summand = rational((-1, 1), (3, 3));
    assert!(
        rational_sums(&summand, &rational((-108, 108), (1, 81)), &size(0, 4)).is_some()
    );
    // Four summands of at most 1/3 reach 4/3, so a numerator bound of 10 holds
    // (the 3^4 product bound was only a loose sufficient condition) and 3 does not.
    assert!(rational_sums(&summand, &rational((-10, 10), (1, 81)), &size(0, 4)).is_some());
    assert!(rational_sums(&summand, &rational((-3, 3), (1, 81)), &size(0, 4)).is_none());
}

#[trace("FR-046-AC-5")]
#[test]
fn decimal_sum_proves_variable_scales_and_refuses_prefix_overflow() {
    let summand = decimal_type(integer(-2), integer(2), 1, 3, RoundingMode::Exact).unwrap();
    let result =
        decimal_type(integer(-6000), integer(6000), 1, 3, RoundingMode::Exact).unwrap();
    assert!(decimal_sums(&summand, &result, &size(0, 3)).is_some());

    let narrow_result =
        decimal_type(integer(-100), integer(100), 1, 3, RoundingMode::Exact).unwrap();
    assert!(decimal_sums(&summand, &narrow_result, &size(0, 3)).is_none());
}

#[trace("FR-046-AC-5")]
#[test]
fn decimal_prefixes_keep_reachable_lower_bounds_and_bound_scale_alignment() {
    let summand = decimal_type(integer(2), integer(2), 1, 2, RoundingMode::Exact).unwrap();
    let result = decimal_type(integer(2), integer(40), 1, 2, RoundingMode::Exact).unwrap();
    assert!(decimal_sums(&summand, &result, &size(2, 2)).is_some());

    let max_scale = u64::from(u32::MAX);
    let zero = decimal_type(integer(0), integer(0), 0, max_scale, RoundingMode::Exact).unwrap();
    assert!(decimal_sums(&zero, &zero, &size(0, 2)).is_some());

    let nonzero =
        decimal_type(integer(1), integer(1), 0, max_scale, RoundingMode::Exact).unwrap();
    assert!(decimal_sums(&nonzero, &nonzero, &size(2, 2)).is_none());
}

/// The catalog `sum-families` shape: four summands of `Rational[0, 10; 1, 2]`
/// total at most 40, a multiple of one half, inside `Rational[-80, 80; 1, 2]`.
#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_proves_prefixes_over_the_common_denominator_of_a_range() {
    let summand = rational((0, 10), (1, 2));
    assert!(rational_sums(&summand, &rational((-80, 80), (1, 2)), &size(0, 4)).is_some());
    // The largest reachable reduced numerator is 69 (three 10s and 9/2 make
    // 69/2), so 68 is a genuine overflow; the proof's own bound is 80.
    assert!(rational_sums(&summand, &rational((-68, 68), (1, 2)), &size(0, 4)).is_none());
    assert!(rational_sums(&summand, &rational((-80, 80), (1, 1)), &size(0, 4)).is_none());
}

/// Negative and mixed-sign summands take the same fallback: the numerator
/// bound is k * A * lcm / smallest denominator = 4 * 10 * 2 = 80 on both sides.
#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_fallback_handles_negative_and_mixed_sign_summands() {
    for numerator in [(-10, 10), (-10, 0)] {
        let summand = rational(numerator, (1, 2));
        assert!(
            rational_sums(&summand, &rational((-80, 80), (1, 2)), &size(0, 4)).is_some(),
            "{numerator:?}"
        );
        // 69/2 and -69/2 are reachable, so 68 is a genuine overflow.
        assert!(
            rational_sums(&summand, &rational((-68, 68), (1, 2)), &size(0, 4)).is_none(),
            "{numerator:?}"
        );
    }
}

/// Denominators in [2, 3]: lcm 6, summand numerators at most 6 over the
/// smallest denominator 2, so three summands are bounded by 3 * 6 * 6 / 2 = 54
/// over 6. A result denominator below 6 is a genuine refusal (1/2 + 1/3 = 5/6).
#[trace("FR-046-AC-5")]
#[test]
fn rational_sum_fallback_handles_a_denominator_range_above_one() {
    let summand = rational((0, 6), (2, 3));
    assert!(rational_sums(&summand, &rational((-54, 54), (1, 6)), &size(0, 3)).is_some());
    assert!(rational_sums(&summand, &rational((-53, 53), (1, 6)), &size(0, 3)).is_none());
    assert!(rational_sums(&summand, &rational((-54, 54), (1, 5)), &size(0, 3)).is_none());
}
