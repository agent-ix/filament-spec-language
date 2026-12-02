// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! Shared combinations implementation with Verus loop invariants.

#[cfg(not(verus_keep_ghost))]
use super::gcd_step_impl;
#[cfg(not(verus_keep_ghost))]
use super::exact_division_impl;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[path = "exact_division.rs"]
mod exact_division_impl;
#[cfg(verus_keep_ghost)]
#[path = "verus_proofs.rs"]
mod arrangements_verus;
#[cfg(verus_keep_ghost)]
#[path = "combinations_verus.rs"]
mod combinations_verus;
#[cfg(verus_keep_ghost)]
#[path = "gcd_step.rs"]
mod gcd_step_impl;
#[cfg(not(verus_keep_ghost))]
use ix_trace_rs::implements;

/// The number of `count`-element subsets of `base` values, or of
/// `count`-element multisets when `repeat`, saturating at `u128::MAX`.
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-26", "FR-120-AC-28"))]
#[inline(always)]
pub(crate) fn combinations(base: u128, count: u128, repeat: bool) -> u128 {
    let pool = if repeat {
        if base == 0 {
            return u128::from(count == 0);
        }
        if base == 1 {
            return 1;
        }
        if base > u128::MAX - count {
            return u128::MAX;
        }
        let total = base + count;
        if total == 0 {
            return u128::from(count == 0);
        }
        total - 1
    } else {
        base
    };
    if count > pool {
        return 0;
    }
    let count = count.min(pool - count);
    if count <= 3 {
        return small_binomial(pool, count);
    }
    let mut total = 1u128;
    let mut step = 0_u128;
    let mut remaining = count;
    #[cfg_attr(kani, kani::loop_invariant(step <= count))]
    #[cfg_attr(kani, kani::loop_invariant(remaining == count - step))]
    #[cfg_attr(kani, kani::loop_decreases(remaining))]
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                step <= count,
                remaining == count - step,
                total as int == combinations_verus::saturate_u128(
                    combinations_verus::binomial_count(pool as int, step as int),
                ),
            decreases remaining,
        )
    )]
    while remaining != 0 {
        let numerator = pool - step;
        let initial_denominator = step + 1;
        let (reduced_numerator, residual_denominator, first_common) =
            gcd_step_impl::divide_gcd_factors(numerator, initial_denominator);
        if first_common == 0 {
            return u128::MAX;
        }

        #[cfg(verus_keep_ghost)]
        proof! {
            if total < u128::MAX {
                let mathematical_total =
                    combinations_verus::binomial_count(pool as int, step as int);
                combinations_verus::binomial_nonnegative(pool as int, step as int);
                assert(mathematical_total <= u128::MAX as int) by {
                    if mathematical_total > u128::MAX as int {
                        assert(combinations_verus::saturate_u128(mathematical_total)
                            == u128::MAX as int);
                        assert(total as int == u128::MAX as int);
                        assert(false);
                    }
                }
                assert(total as int == mathematical_total);
                assert(reduced_numerator as int * first_common as int
                    == numerator as int);
                assert(residual_denominator as int * first_common as int
                    == initial_denominator as int);
                combinations_verus::residual_binomial_denominator_divides_total(
                    pool,
                    step,
                    total,
                    reduced_numerator,
                    residual_denominator,
                    first_common,
                );
            }
        }

        let (reduced_total, final_denominator, second_common) =
            gcd_step_impl::divide_gcd_factors(total, residual_denominator);

        #[cfg(verus_keep_ghost)]
        proof! {
            if total < u128::MAX {
                gcd_step_impl::gcd_verus::euclidean_gcd_int_multiple_equals_divisor(
                    total as int,
                    residual_denominator as int,
                );
                assert(second_common as int
                    == gcd_step_impl::gcd_verus::euclidean_gcd_int(
                        total as int,
                        residual_denominator as int,
                    ));
                assert(second_common as int == residual_denominator as int);
                assert(second_common == residual_denominator);
                assert(final_denominator * second_common == residual_denominator);
                assert(final_denominator == 1) by (nonlinear_arith)
                    requires
                        second_common == residual_denominator,
                        residual_denominator > 0,
                        final_denominator * second_common == residual_denominator,
                ;
            }
        }
        total = reduced_total;
        if second_common == 0 {
            return u128::MAX;
        }
        if final_denominator != 1 {
            return u128::MAX;
        }
        total = match total.checked_mul(reduced_numerator) {
            Some(product) => product,
            None => return u128::MAX,
        };
        step += 1;
        remaining -= 1;
    }
    total
}

#[inline(always)]
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-26", "FR-120-AC-28"))]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result =>
        requires count <= 3 && count <= pool,
        ensures result as int
            == combinations_verus::saturate_u128(
                combinations_verus::binomial_count(pool as int, count as int),
            ),
    )
)]
pub(crate) fn small_binomial(pool: u128, count: u128) -> u128 {
    if count > pool {
        return 0;
    }
    match count {
        0 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(combinations_verus::binomial_count(pool as int, 0) == 1);
                assert(combinations_verus::saturate_u128(1) == 1);
            }
            1
        }
        1 => {
            #[cfg(verus_keep_ghost)]
            proof! {
                combinations_verus::binomial_one(pool as int);
                assert(combinations_verus::binomial_count(pool as int, 1) == pool as int);
                assert(combinations_verus::saturate_u128(pool as int) == pool as int);
            }
            pool
        }
        2 => {
            let predecessor = pool - 1;
            if pool % 2 == 0 {
                #[cfg(kani)]
                assert!(2_u128 > 0 && pool % 2 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(2_u128 > 0);
                    assert(pool % 2 == 0);
                }
                let half = exact_division_impl::divide_exact_u128(pool, 2);
                let result = half.saturating_mul(predecessor);
                #[cfg(verus_keep_ghost)]
                proof! {
                    combinations_verus::small_binomial_two_saturates(
                        pool,
                        half,
                        predecessor,
                        half,
                        predecessor,
                        result,
                    );
                }
                result
            } else {
                #[cfg(kani)]
                assert!(2_u128 > 0 && predecessor % 2 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(2_u128 > 0);
                    assert(predecessor % 2 == 0);
                }
                let half = exact_division_impl::divide_exact_u128(predecessor, 2);
                let result = pool.saturating_mul(half);
                #[cfg(verus_keep_ghost)]
                proof! {
                    combinations_verus::small_binomial_two_saturates(
                        pool,
                        half,
                        pool,
                        pool,
                        half,
                        result,
                    );
                }
                result
            }
        }
        3 => {
            let factors = [pool, pool - 1, pool - 2];
            let (a, b, c) = if factors[0] % 2 == 0 {
                #[cfg(kani)]
                assert!(2_u128 > 0 && factors[0] % 2 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(2_u128 > 0);
                    assert(factors[0] % 2 == 0);
                }
                (exact_division_impl::divide_exact_u128(factors[0], 2), factors[1], factors[2])
            } else if factors[1] % 2 == 0 {
                #[cfg(kani)]
                assert!(2_u128 > 0 && factors[1] % 2 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(2_u128 > 0);
                    assert(factors[1] % 2 == 0);
                }
                (factors[0], exact_division_impl::divide_exact_u128(factors[1], 2), factors[2])
            } else {
                #[cfg(kani)]
                assert!(2_u128 > 0 && factors[2] % 2 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(2_u128 > 0);
                    assert(factors[2] % 2 == 0);
                }
                (factors[0], factors[1], exact_division_impl::divide_exact_u128(factors[2], 2))
            };
            #[cfg(verus_keep_ghost)]
            let (half_a, half_b, half_c) = (a, b, c);
            let (a, b, c) = if a % 3 == 0 {
                #[cfg(kani)]
                assert!(3_u128 > 0 && a % 3 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(3_u128 > 0);
                    assert(a % 3 == 0);
                }
                (exact_division_impl::divide_exact_u128(a, 3), b, c)
            } else if b % 3 == 0 {
                #[cfg(kani)]
                assert!(3_u128 > 0 && b % 3 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(3_u128 > 0);
                    assert(b % 3 == 0);
                }
                (a, exact_division_impl::divide_exact_u128(b, 3), c)
            } else {
                #[cfg(kani)]
                assert!(3_u128 > 0 && c % 3 == 0);
                #[cfg(verus_keep_ghost)]
                proof! {
                    assert(3_u128 > 0);
                    assert(c % 3 == 0);
                }
                (a, b, exact_division_impl::divide_exact_u128(c, 3))
            };
            let ab = a.saturating_mul(b);
            let result = ab.saturating_mul(c);
            #[cfg(verus_keep_ghost)]
            proof! {
                combinations_verus::small_binomial_three_factor_relation(
                    pool,
                    half_a,
                    half_b,
                    half_c,
                    a,
                    b,
                    c,
                );
                combinations_verus::small_binomial_three_saturates(
                    pool,
                    a,
                    b,
                    c,
                    ab,
                    result,
                );
            }
            result
        }
        _ => {
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(false);
            }
            u128::MAX
        }
    }
}

#[cfg(verus_keep_ghost)]
fn main() {}
