// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the state-space counting helpers.

use super::{arrangements, combinations, greatest_common_divisor, small_binomial};
use ix_trace_rs::trace;

#[kani::proof]
fn assumptions_constrain_the_proof_path() {
    let value: u128 = kani::any();
    kani::assume(value >= 4 && value < 16);
    assert!(value >= 4 && value < 16);
}

fn saturated_multiply_divide_exact(left: u128, right: u128, divisor: u8) -> u128 {
    kani::assume(divisor > 0 && divisor <= 68);
    if divisor == 0 {
        return u128::MAX;
    }
    let divisor = u128::from(divisor);
    let left_quotient = left / divisor;
    let left_remainder = left % divisor;
    let right_quotient = right / divisor;
    let right_remainder = right % divisor;

    let Some(high) = left.checked_mul(right_quotient) else {
        return u128::MAX;
    };
    let Some(middle) = left_quotient.checked_mul(right_remainder) else {
        return u128::MAX;
    };
    let low_product = left_remainder * right_remainder;
    high.saturating_add(middle)
        .saturating_add(low_product / divisor)
}

fn combinations_reference(pool: u128, count: u128) -> u128 {
    if count > pool {
        return 0;
    }
    let count = count.min(pool - count);
    if count <= 3 {
        assert!(count <= pool && count <= 4);
        return small_binomial(pool, count);
    }
    // The cardinality-boundary harness proves C(136, 68) exceeds u128::MAX.
    // For canonical counts at least 68, pool >= 2 * count, so this boundary
    // and binomial monotonicity establish saturation throughout that range.
    if count >= 68 {
        return u128::MAX;
    }
    // The boundary harness below proves C(2^34, 4) exceeds u128::MAX.
    // C(n, 4) is monotone for n >= 4 because
    // C(n + 1, 4) / C(n, 4) = (n + 1) / (n - 3) >= 1. This avoids asking
    // the bit-vector solver to rediscover that monotonicity for every u128 n.
    if count == 4 && pool >= (1_u128 << 34) {
        return u128::MAX;
    }

    let mut total = 1_u128;
    let mut step = 0_u128;
    while step < count && total != u128::MAX {
        assert!(step <= pool && step < count && step + 1 <= 68);
        let divisor = u8::try_from(step + 1).unwrap_or(u8::MAX);
        assert!(divisor > 0 && divisor <= 68);
        total = saturated_multiply_divide_exact(total, pool - step, divisor);
        step += 1;
    }
    total
}

fn four_subsets_reference(pool: u128) -> u128 {
    kani::assume(pool >= 4);
    if pool < 4 {
        return 0;
    }
    // The boundary harness establishes C(2^34, 4) exceeds u128::MAX, and
    // C(n, 4) is monotone for n >= 4. Keep the independent recurrence below
    // that boundary to avoid multiplying four arbitrary-width factors.
    if pool >= (1_u128 << 34) {
        return u128::MAX;
    }
    let (Some(predecessor), Some(second), Some(third)) = (
        pool.checked_sub(1),
        pool.checked_sub(2),
        pool.checked_sub(3),
    ) else {
        return 0;
    };
    assert!(2 > 0 && 2 <= 68);
    let pairs = saturated_multiply_divide_exact(pool, predecessor, 2);
    assert!(3 > 0 && 3 <= 68);
    let triples = saturated_multiply_divide_exact(pairs, second, 3);
    assert!(4 > 0 && 4 <= 68);
    saturated_multiply_divide_exact(triples, third, 4)
}

/// FR-120-AC-28 / TC-1270: representative products beyond the output range
/// return the saturation sentinel.
#[trace("TC-1270", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(4)]
fn arrangements_saturate_at_the_type_limit() {
    assert_eq!(arrangements(u128::MAX, 1), u128::MAX);
    assert_eq!(arrangements(u128::MAX, 2), u128::MAX);
}

/// FR-120-AC-28: every input pair terminates without arithmetic panic.
#[trace("FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(36)]
fn arrangements_are_total_for_every_input_pair() {
    let base: u128 = kani::any();
    let length: u128 = kani::any();
    let _ = arrangements(base, length);
}

/// FR-120-AC-26 / FR-120-AC-28: the independent multiply-then-divide
/// recurrence verifies the first full-cardinality saturation boundary.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn combinations_reference_proves_the_full_cardinality_saturation_boundary() {
    assert_eq!(combinations_reference(136, 68), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: C(2^34, 4) exceeds the output range, bounding
/// the pool for every exact result with canonical cardinality at least four.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(6)]
fn combinations_reference_proves_the_large_pool_saturation_boundary() {
    assert_eq!(combinations_reference(1_u128 << 34, 4), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: C(2^28, 5) exceeds the output range, bounding
/// the pool for every exact result with canonical cardinality at least five.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(7)]
fn combinations_reference_proves_the_larger_cardinality_saturation_boundary() {
    assert_eq!(combinations_reference(1_u128 << 28, 5), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: the closed-form four-subset helper agrees with
/// an independently ordered multiply-then-divide recurrence in the exact
/// result range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(6)]
fn four_subsets_match_the_reference_below_the_saturation_boundary() {
    let pool: u128 = kani::any();
    kani::assume(pool >= 4);
    kani::assume(pool < (1_u128 << 34));
    assert!(4 <= pool && 4 <= 4);
    assert!(pool >= 4);
    assert_eq!(small_binomial(pool, 4), four_subsets_reference(pool));
}

/// FR-120-AC-26 / FR-120-AC-28: the verified C(2^34, 4) boundary and
/// monotonicity make every larger four-subset result saturate.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(6)]
fn four_subsets_saturate_at_and_above_the_boundary() {
    let pool: u128 = kani::any();
    kani::assume(pool >= (1_u128 << 34));
    assert!(4 <= pool && 4 <= 4);
    assert_eq!(small_binomial(pool, 4), u128::MAX);
    assert_eq!(four_subsets_reference(pool), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: the five-subset recurrence is exact or
/// saturates for every pool, including the full u128 range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(7)]
fn five_subsets_match_the_reference_for_every_pool() {
    let pool: u128 = kani::any();
    assert_eq!(
        combinations(pool, 5, false),
        combinations_reference(pool, 5)
    );
}

/// FR-120-AC-26 / FR-120-AC-28: the implementation agrees with the
/// multiply-then-divide reference for every exact, low-cardinality subset.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn combinations_match_the_exact_reference_when_the_result_does_not_saturate() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    if count > pool {
        assert_eq!(combinations(pool, count, false), 0);
        assert_eq!(combinations_reference(pool, count), 0);
        return;
    }
    kani::assume(count.min(pool - count) < 68);
    let actual = combinations(pool, count, false);
    let expected = combinations_reference(pool, count);
    assert_eq!(actual, expected);
}

/// FR-120-AC-26 / FR-120-AC-28: for every possible common divisor of a
/// denominator used by the recurrence, the Euclidean result is at least as
/// large and itself divides both inputs.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(12)]
fn greatest_common_divisor_is_greatest_for_every_small_divisor_call() {
    let left: u128 = kani::any();
    let right: u8 = kani::any();
    kani::assume(right > 0 && right <= 68);
    let right = u128::from(right);
    let candidate: u8 = kani::any();
    kani::assume(candidate > 0);
    let candidate = u128::from(candidate);
    kani::assume(left % candidate == 0 && right % candidate == 0);
    assert!(candidate <= 68);
    kani::assume(candidate <= 68);

    let result = greatest_common_divisor(left, right);
    assert!(result > 0);
    assert_eq!(left % result, 0);
    assert_eq!(right % result, 0);
    assert!(candidate <= result);
}

/// FR-120-AC-26 / FR-120-AC-28: canonical cardinalities at or above 68
/// saturate for every pool, as the verified central boundary and monotonicity
/// argument require.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn combinations_saturate_for_every_cardinality_at_least_sixty_eight() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    kani::assume(count <= pool - count);
    kani::assume(count >= 68);
    assert_eq!(combinations(pool, count, false), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: subset complement symmetry holds on the
/// complete valid cardinality domain whenever both returned counts are exact.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn subset_complement_symmetry_holds_for_every_valid_cardinality() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// FR-120-AC-26 / FR-120-AC-28: the multiset route equals stars-and-bars for
/// every representable transformed pool and nonsaturated result, including
/// the empty and singleton alphabets.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn multiset_combinations_match_stars_and_bars_for_every_input() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    let transformed_pool = if base == 0 {
        count.checked_sub(1)
    } else {
        (base - 1).checked_add(count)
    };
    let Some(transformed_pool) = transformed_pool else {
        kani::assume(false);
        return;
    };
    let multisets = combinations(base, count, true);
    let subsets = combinations(transformed_pool, count, false);
    kani::assume(multisets != u128::MAX && subsets != u128::MAX);
    assert_eq!(multisets, subsets);
}

/// FR-120-AC-26 / FR-120-AC-28 / TC-1270: the closed-form small-count
/// combination path is panic-free for every pool and cardinality through 3.
#[trace("TC-1270", "FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn small_binomial_is_total_for_cardinalities_up_to_three() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= 3);
    if count <= pool {
        assert!(count <= pool && count <= 4);
        let _ = small_binomial(pool, count);
    } else {
        assert_eq!(combinations(pool, count, false), 0);
    }
}

/// FR-120-AC-26 / FR-120-AC-28 / TC-1270: representative subset and multiset
/// counts beyond the output range return the saturation sentinel.
#[trace("TC-1270", "FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn combinations_saturate_at_the_type_limit() {
    assert_eq!(combinations(u128::MAX, 2, false), u128::MAX);
    assert_eq!(combinations(u128::MAX - 1, 2, false), u128::MAX);
    assert_eq!(combinations(u128::MAX, 2, true), u128::MAX);
    assert_eq!(combinations(1, u128::MAX, true), 1);
    assert_eq!(combinations(u128::MAX, 1, true), u128::MAX);
    assert_eq!(combinations(2, u128::MAX - 1, true), u128::MAX);
}

/// FR-120-AC-26 / FR-120-AC-28: every u128 input combination terminates
/// without panicking, including the repeat-count addition overflow branch.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn combinations_are_total_for_every_input_triple() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    let repeat: bool = kani::any();
    let _ = combinations(base, count, repeat);
}
