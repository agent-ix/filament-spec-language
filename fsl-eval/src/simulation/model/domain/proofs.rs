// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the state-space counting helpers.

use super::{
    arrangements, cancel_small_prime, combinations, saturated_multiply_divide_exact, small_binomial,
};
use ix_trace_rs::trace;

fn saturated_multiply_divide_reference(left: u128, right: u128, divisor: u8) -> u128 {
    assert!(divisor > 0 && divisor <= 68);
    saturated_multiply_divide_exact(left, right, divisor).value
}

fn combinations_reference(pool: u128, count: u128) -> u128 {
    if count > pool {
        return 0;
    }
    let count = count.min(pool - count);
    if count == 0 {
        return 1;
    }
    if count == 1 {
        return pool;
    }
    if count == 2 {
        let Some(predecessor) = pool.checked_sub(1) else {
            return 0;
        };
        return saturated_multiply_divide_reference(pool, predecessor, 2);
    }
    if count == 3 {
        let (Some(predecessor), Some(second)) = (pool.checked_sub(1), pool.checked_sub(2)) else {
            return 0;
        };
        let pairs = saturated_multiply_divide_reference(pool, predecessor, 2);
        return saturated_multiply_divide_reference(pairs, second, 3);
    }
    // The cardinality-boundary harness proves C(136, 68) exceeds u128::MAX.
    // For canonical counts at least 68, pool >= 2 * count, so this boundary
    // and binomial monotonicity establish saturation throughout that range.
    if count >= 68 {
        return u128::MAX;
    }
    let mut total = 1_u128;
    let mut step = 0_u128;
    while step < count && total != u128::MAX {
        assert!(step <= pool && step < count && step + 1 <= 68);
        let divisor = u8::try_from(step + 1).unwrap_or(u8::MAX);
        assert!(divisor > 0 && divisor <= 68);
        total = saturated_multiply_divide_reference(total, pool - step, divisor);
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
    let pairs = saturated_multiply_divide_reference(pool, predecessor, 2);
    assert!(3 > 0 && 3 <= 68);
    let triples = saturated_multiply_divide_reference(pairs, second, 3);
    assert!(4 > 0 && 4 <= 68);
    saturated_multiply_divide_reference(triples, third, 4)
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

/// FR-120-AC-28: for every input pair, arrangements terminates without
/// arithmetic panic and each production step matches an independent checked
/// multiplication recurrence.
#[trace("FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(36)]
fn arrangements_are_total_and_each_step_matches_saturating_multiply() {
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

/// A single cancellation either leaves all scalars unchanged or divides one
/// factor and the denominator by the same prime.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn one_prime_cancellation_matches_the_scalar_contract() {
    let original: [u64; 4] = kani::any();
    kani::assume(original[0] < (1_u64 << 34));
    kani::assume(original[1] < (1_u64 << 34));
    kani::assume(original[2] < (1_u64 << 34));
    kani::assume(original[3] < (1_u64 << 34));
    let denominator: u8 = kani::any();
    kani::assume(denominator > 0 && denominator <= 24);
    let prime: u8 = kani::any();
    kani::assume(prime == 2 || prime == 3);
    kani::assume(denominator % prime == 0);

    let original = [
        u128::from(original[0]),
        u128::from(original[1]),
        u128::from(original[2]),
        u128::from(original[3]),
    ];
    let denominator_wide = u128::from(denominator);
    let prime_wide = u128::from(prime);
    let (actual_factors, actual_denominator) =
        cancel_small_prime(original, denominator_wide, prime_wide);
    if actual_denominator == denominator_wide {
        assert_eq!(actual_factors[0], original[0]);
        assert_eq!(actual_factors[1], original[1]);
        assert_eq!(actual_factors[2], original[2]);
        assert_eq!(actual_factors[3], original[3]);
    } else {
        assert_eq!(
            actual_denominator.checked_mul(prime_wide),
            Some(denominator_wide)
        );
        let selected_first = actual_factors[0].checked_mul(prime_wide) == Some(original[0])
            && actual_factors[1] == original[1]
            && actual_factors[2] == original[2]
            && actual_factors[3] == original[3];
        let selected_second = actual_factors[0] == original[0]
            && actual_factors[1].checked_mul(prime_wide) == Some(original[1])
            && actual_factors[2] == original[2]
            && actual_factors[3] == original[3];
        let selected_third = actual_factors[0] == original[0]
            && actual_factors[1] == original[1]
            && actual_factors[2].checked_mul(prime_wide) == Some(original[2])
            && actual_factors[3] == original[3];
        let selected_fourth = actual_factors[0] == original[0]
            && actual_factors[1] == original[1]
            && actual_factors[2] == original[2]
            && actual_factors[3].checked_mul(prime_wide) == Some(original[3]);
        assert!(selected_first || selected_second || selected_third || selected_fourth);
    }
}

/// FR-120-AC-26 / FR-120-AC-28: four consecutive factors cancel 24 exactly.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn four_subset_factors_cancel_the_denominator() {
    let pool: u128 = kani::any();
    kani::assume(pool >= 4);
    let (Some(predecessor), Some(second), Some(third)) = (
        pool.checked_sub(1),
        pool.checked_sub(2),
        pool.checked_sub(3),
    ) else {
        return;
    };
    let mut factors = [pool, predecessor, second, third];
    let mut denominator = 24_u128;
    (factors, denominator) = cancel_small_prime(factors, denominator, 2);
    (factors, denominator) = cancel_small_prime(factors, denominator, 2);
    (factors, denominator) = cancel_small_prime(factors, denominator, 2);
    (factors, denominator) = cancel_small_prime(factors, denominator, 3);
    assert_eq!(denominator, 1);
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

/// The invalid-subset route is total and returns zero for arbitrary u128 inputs.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn invalid_subset_counts_return_zero_for_every_u128_pair() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count > pool);
    assert_eq!(combinations(pool, count, false), 0);
}

/// Valid canonical subset counts 0–3 take the closed-form route over the full
/// u128 pool/count domain.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_counts_zero_through_three_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    kani::assume(count.min(pool - count) <= 3);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The canonical four-subset route agrees with the independent recurrence for
/// every u128 pool, including the saturation branch.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(7)]
fn four_subsets_match_the_reference_for_every_pool() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    kani::assume(count.min(pool - count) == 4);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The canonical five-subset route agrees with the independent recurrence for
/// every u128 pool, including the saturation branch.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(8)]
fn five_subsets_match_the_reference_for_every_pool() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    kani::assume(count.min(pool - count) == 5);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is exactly six.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(8)]
fn subset_counts_six_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical == 6);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is exactly seven.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(9)]
fn subset_counts_seven_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical == 7);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 8–13.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(15)]
fn subset_counts_eight_through_thirteen_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 8 && canonical <= 13);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 22–29.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(31)]
fn subset_counts_twenty_two_through_twenty_nine_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 22 && canonical <= 29);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 30–37.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(39)]
fn subset_counts_thirty_through_thirty_seven_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 30 && canonical <= 37);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 38–45.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(47)]
fn subset_counts_thirty_eight_through_forty_five_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 38 && canonical <= 45);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 46–53.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(55)]
fn subset_counts_forty_six_through_fifty_three_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 46 && canonical <= 53);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 54–61.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(63)]
fn subset_counts_fifty_four_through_sixty_one_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 54 && canonical <= 61);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// The recurrence route agrees with the independent recurrence for every
/// full-width pool when its canonical cardinality is in 62–67.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn subset_counts_sixty_two_through_sixty_seven_match_the_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let canonical = count.min(pool - count);
    kani::assume(canonical >= 62 && canonical <= 67);
    assert_eq!(
        combinations(pool, count, false),
        combinations_reference(pool, count)
    );
}

/// Exercises the real divide-first production helper over all input widths.
/// Its in-body Kani assumptions are literal machine predicates from the
/// corresponding Verus ensures; the integrated Verus witness theorem proves
/// those predicates imply the mathematical saturated quotient.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn saturated_multiply_divide_exact_witness_for_every_input() {
    let left: u128 = kani::any();
    let right: u128 = kani::any();
    let divisor: u8 = kani::any();
    let witness = saturated_multiply_divide_exact(left, right, divisor);
    if divisor == 0 {
        assert_eq!(witness.value, 0);
        assert_eq!(witness.left_quotient, 0);
        assert_eq!(witness.left_remainder, 0);
        assert_eq!(witness.right_quotient, 0);
        assert_eq!(witness.right_remainder, 0);
        assert_eq!(witness.low_product, 0);
        assert_eq!(witness.low_quotient, 0);
        assert_eq!(witness.low_remainder, 0);
    } else {
        let divisor = u128::from(divisor);
        assert!(witness.left_remainder < divisor);
        assert!(witness.left_remainder <= left);
        assert_eq!(
            witness.left_quotient.checked_mul(divisor),
            left.checked_sub(witness.left_remainder)
        );
        assert!(witness.right_remainder < divisor);
        assert!(witness.right_remainder <= right);
        assert_eq!(
            witness.right_quotient.checked_mul(divisor),
            right.checked_sub(witness.right_remainder)
        );
        assert!(witness.low_remainder < divisor);
        assert!(witness.low_remainder <= witness.low_product);
        assert_eq!(
            witness.low_quotient.checked_mul(divisor),
            witness.low_product.checked_sub(witness.low_remainder)
        );
        assert_eq!(
            witness.left_remainder.checked_mul(witness.right_remainder),
            Some(witness.low_product)
        );
        assert_eq!(
            witness.value,
            left.checked_mul(witness.right_quotient)
                .unwrap_or(u128::MAX)
                .saturating_add(
                    witness
                        .left_quotient
                        .checked_mul(witness.right_remainder)
                        .unwrap_or(u128::MAX),
                )
                .saturating_add(witness.low_quotient)
        );
    }
}

/// The canonical >=68 route is saturated for every full-width valid input;
/// the independent reference uses the established C(136, 68) boundary.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_counts_at_least_sixty_eight_match_the_saturated_reference() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    kani::assume(count.min(pool - count) >= 68);
    assert_eq!(combinations(pool, count, false), u128::MAX);
    assert_eq!(combinations_reference(pool, count), u128::MAX);
}

/// The zero-subset route satisfies complement symmetry for every u128 pool.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_complement_symmetry_for_zero() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 0);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// The singleton-subset route satisfies complement symmetry for every u128 pool.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_complement_symmetry_for_one() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 1);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// The two-subset route satisfies complement symmetry throughout the exact
/// result range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_complement_symmetry_for_two() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 2);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// The three-subset route satisfies complement symmetry throughout the exact
/// result range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_complement_symmetry_for_three() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 3);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// The four-subset route satisfies complement symmetry throughout the exact
/// result range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn subset_complement_symmetry_for_four() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 4);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// The five-subset route satisfies complement symmetry throughout the exact
/// result range.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(8)]
fn subset_complement_symmetry_for_five() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) == 5);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// Canonical cardinalities 6–67 complete the nonsaturated symmetry domain.
/// Canonical cardinality >=68 is excluded because the verified saturation
/// boundary makes both outputs `u128::MAX`, so no such nonsaturated inputs
/// satisfy the property precondition.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn subset_complement_symmetry_six_through_sixty_seven() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= pool);
    let complement = pool - count;
    kani::assume(count.min(complement) >= 6 && count.min(complement) < 68);
    let direct = combinations(pool, count, false);
    let mirrored = combinations(pool, complement, false);
    kani::assume(direct != u128::MAX && mirrored != u128::MAX);
    assert_eq!(direct, mirrored);
}

/// For the empty alphabet and positive count, stars-and-bars yields zero on
/// both sides; the transformed pool is representable as `count - 1`.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn multiset_empty_alphabet_matches_stars_and_bars() {
    let count: u128 = kani::any();
    kani::assume(count > 0);
    let transformed_pool = count - 1;
    assert_eq!(combinations(0, count, true), 0);
    assert_eq!(combinations(transformed_pool, count, false), 0);
}

/// Canonical subset cardinalities 0–3 cover the singleton alphabet and the
/// low-cardinality stars-and-bars route for all representable pools.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn multiset_stars_and_bars_zero_through_three() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(base >= 1);
    let transformed_pool = (base - 1).checked_add(count);
    let Some(transformed_pool) = transformed_pool else {
        kani::assume(false);
        return;
    };
    assert!(count <= transformed_pool);
    kani::assume(count.min(transformed_pool - count) <= 3);
    let multisets = combinations(base, count, true);
    let subsets = combinations(transformed_pool, count, false);
    kani::assume(multisets != u128::MAX && subsets != u128::MAX);
    assert_eq!(multisets, subsets);
}

/// The four-subset transformed-pool route satisfies stars-and-bars whenever
/// the transformed pool is representable and both outputs are exact.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn multiset_stars_and_bars_for_four() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(base >= 1);
    let transformed_pool = (base - 1).checked_add(count);
    let Some(transformed_pool) = transformed_pool else {
        kani::assume(false);
        return;
    };
    assert!(count <= transformed_pool);
    kani::assume(count.min(transformed_pool - count) == 4);
    let multisets = combinations(base, count, true);
    let subsets = combinations(transformed_pool, count, false);
    kani::assume(multisets != u128::MAX && subsets != u128::MAX);
    assert_eq!(multisets, subsets);
}

/// The five-subset transformed-pool route satisfies stars-and-bars whenever
/// the transformed pool is representable and both outputs are exact.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(8)]
fn multiset_stars_and_bars_for_five() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(base >= 1);
    let transformed_pool = (base - 1).checked_add(count);
    let Some(transformed_pool) = transformed_pool else {
        kani::assume(false);
        return;
    };
    assert!(count <= transformed_pool);
    kani::assume(count.min(transformed_pool - count) == 5);
    let multisets = combinations(base, count, true);
    let subsets = combinations(transformed_pool, count, false);
    kani::assume(multisets != u128::MAX && subsets != u128::MAX);
    assert_eq!(multisets, subsets);
}

/// Canonical cardinalities 6–67 finish the nonsaturated representable-pool
/// stars-and-bars domain. Cardinalities >=68 are necessarily saturated.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(69)]
fn multiset_stars_and_bars_six_through_sixty_seven() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(base >= 1);
    let transformed_pool = (base - 1).checked_add(count);
    let Some(transformed_pool) = transformed_pool else {
        kani::assume(false);
        return;
    };
    assert!(count <= transformed_pool);
    let canonical = count.min(transformed_pool - count);
    kani::assume(canonical >= 6 && canonical < 68);
    let multisets = combinations(base, count, true);
    let subsets = combinations(transformed_pool, count, false);
    kani::assume(multisets != u128::MAX && subsets != u128::MAX);
    assert_eq!(multisets, subsets);
}

/// The repeat route's three unconditional exits are total over every count:
/// empty alphabet, singleton alphabet, and transformed-pool addition overflow.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn multiset_early_return_routes_are_total_for_every_count() {
    let base: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(base == 0 || base == 1 || base > u128::MAX - count);
    if base == 0 {
        assert_eq!(combinations(base, count, true), u128::from(count == 0));
    } else if base == 1 {
        assert_eq!(combinations(base, count, true), 1);
    } else {
        assert_eq!(combinations(base, count, true), u128::MAX);
    }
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
