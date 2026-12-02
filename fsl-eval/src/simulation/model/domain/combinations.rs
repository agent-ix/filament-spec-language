// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! Shared combinations implementation with Verus loop invariants.

#[cfg(not(verus_keep_ghost))]
use super::gcd_step_impl;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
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
        let mut numerator = pool - step;
        let mut denominator = step + 1;
        let (reduced_numerator, reduced_denominator, common) =
            gcd_step_impl::divide_gcd_factors(numerator, denominator);
        numerator = reduced_numerator;
        denominator = reduced_denominator;
        if common == 0 {
            return u128::MAX;
        }

        let (reduced_total, reduced_denominator, common) =
            gcd_step_impl::divide_gcd_factors(total, denominator);
        total = reduced_total;
        denominator = reduced_denominator;
        if common == 0 {
            return u128::MAX;
        }
        if denominator != 1 {
            return u128::MAX;
        }
        total = match total.checked_mul(numerator) {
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
pub(crate) fn small_binomial(pool: u128, count: u128) -> u128 {
    if count > pool {
        return 0;
    }
    match count {
        0 => 1,
        1 => pool,
        2 => {
            let predecessor = pool - 1;
            if pool.is_multiple_of(2) {
                (pool / 2).saturating_mul(predecessor)
            } else {
                pool.saturating_mul(predecessor / 2)
            }
        }
        3 => {
            let factors = [pool, pool - 1, pool - 2];
            let (a, b, c) = if factors[0].is_multiple_of(2) {
                (factors[0] / 2, factors[1], factors[2])
            } else if factors[1].is_multiple_of(2) {
                (factors[0], factors[1] / 2, factors[2])
            } else {
                (factors[0], factors[1], factors[2] / 2)
            };
            let (a, b, c) = if a.is_multiple_of(3) {
                (a / 3, b, c)
            } else if b.is_multiple_of(3) {
                (a, b / 3, c)
            } else {
                (a, b, c / 3)
            };
            a.saturating_mul(b).saturating_mul(c)
        }
        _ => u128::MAX,
    }
}

#[cfg(verus_keep_ghost)]
fn main() {}
