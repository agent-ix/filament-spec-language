// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(verus_keep_ghost)]
//! Ghost mathematical binomial count and its exact transition identity.

use super::arrangements_verus;
use super::gcd_step_impl::gcd_verus;
use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_mod_division_less_than_divisor, lemma_mod_multiples_basic,
    lemma_mod_pos_bound,
};
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
};
use vstd::calc;
use vstd::prelude::*;

verus! {

/// Pascal's mathematical binomial coefficient, independent of the Rust fold.
pub open spec fn binomial_count(n: int, k: int) -> int
    decreases n,
{
    if n < 0 || k < 0 || k > n {
        0
    } else if k == 0 || k == n {
        1
    } else {
        binomial_count(n - 1, k - 1) + binomial_count(n - 1, k)
    }
}

pub open spec fn combinations_count(base: int, count: int, repeat: bool) -> int {
    if !repeat {
        if count > base {
            0
        } else {
            arrangements_verus::saturate_u128(binomial_count(base, count))
        }
    } else if base == 0 {
        if count == 0 { 1 } else { 0 }
    } else if base == 1 {
        1
    } else if base + count > u128::MAX as int {
        u128::MAX as int
    } else {
        arrangements_verus::saturate_u128(binomial_count(base + count - 1, count))
    }
}

pub proof fn combinations_count_matches_pool(
    base: int,
    count: int,
    repeat: bool,
    pool: int,
)
    requires
        base >= 0,
        count >= 0,
        count <= pool,
        (!repeat && pool == base)
            || (repeat && base >= 2 && base + count <= u128::MAX as int
                && pool == base + count - 1),
    ensures
        combinations_count(base, count, repeat)
            == arrangements_verus::saturate_u128(binomial_count(pool, count)),
{
    if repeat {
        assert(base != 0 && base != 1);
        assert(base + count <= u128::MAX as int);
        assert(pool == base + count - 1);
        assert(combinations_count(base, count, repeat)
            == arrangements_verus::saturate_u128(binomial_count(base + count - 1, count)));
        assert(combinations_count(base, count, repeat)
            == arrangements_verus::saturate_u128(binomial_count(pool, count)));
    } else {
        assert(pool == base);
        assert(count <= base);
        assert(combinations_count(base, count, repeat)
            == arrangements_verus::saturate_u128(binomial_count(base, count)));
        assert(combinations_count(base, count, repeat)
            == arrangements_verus::saturate_u128(binomial_count(pool, count)));
    }
}

pub proof fn binomial_nonnegative(n: int, k: int)
    requires 0 <= k <= n,
    ensures binomial_count(n, k) >= 0,
    decreases n,
{
    if k != 0 && k != n {
        binomial_nonnegative(n - 1, k - 1);
        binomial_nonnegative(n - 1, k);
        assert(binomial_count(n, k)
            == binomial_count(n - 1, k - 1) + binomial_count(n - 1, k));
        assert(binomial_count(n, k) >= 0) by (nonlinear_arith)
            requires
                binomial_count(n - 1, k - 1) >= 0,
                binomial_count(n - 1, k) >= 0,
                binomial_count(n, k)
                    == binomial_count(n - 1, k - 1) + binomial_count(n - 1, k),
        ;
    }
}

pub proof fn binomial_one(n: int)
    requires n > 0,
    ensures binomial_count(n, 1) == n,
    decreases n,
{
    if n > 1 {
        binomial_one(n - 1);
        assert(binomial_count(n, 1)
            == binomial_count(n - 1, 0) + binomial_count(n - 1, 1));
        assert(binomial_count(n - 1, 0) == 1);
        assert(binomial_count(n - 1, 1) == n - 1);
        assert(binomial_count(n, 1) == n) by (nonlinear_arith)
            requires
                binomial_count(n, 1)
                    == binomial_count(n - 1, 0) + binomial_count(n - 1, 1),
                binomial_count(n - 1, 0) == 1,
                binomial_count(n - 1, 1) == n - 1,
                n == (n - 1) + 1,
        ;
    }
}

pub proof fn binomial_two_closed_form(n: int)
    requires n >= 2,
    ensures binomial_count(n, 2) == n * (n - 1) / 2,
    decreases n,
{
    if n > 2 {
        binomial_one(n - 1);
        binomial_two_closed_form(n - 1);
        assert(binomial_count(n, 2)
            == binomial_count(n - 1, 1) + binomial_count(n - 1, 2));
        assert(binomial_count(n - 1, 1) == n - 1);
        assert(binomial_count(n - 1, 2) == (n - 1) * (n - 2) / 2);
        assert(n == 2 + (n - 2)) by (nonlinear_arith);
        lemma_mul_is_distributive_add(n - 1, 2, n - 2);
        lemma_mul_is_commutative(n - 1, 2);
        lemma_mul_is_commutative(n, n - 1);
        calc! {
            (==)
            n * (n - 1); {
                lemma_mul_is_commutative(n, n - 1);
            }
            (n - 1) * n; {}
            (n - 1) * (2 + (n - 2)); {
                lemma_mul_is_distributive_add(n - 1, 2, n - 2);
            }
            (n - 1) * 2 + (n - 1) * (n - 2); {
                lemma_mul_is_commutative(n - 1, 2);
            }
            2 * (n - 1) + (n - 1) * (n - 2);
        }
        assert(binomial_count(n, 2) == n * (n - 1) / 2)
            by (nonlinear_arith)
            requires
                binomial_count(n, 2)
                    == binomial_count(n - 1, 1) + binomial_count(n - 1, 2),
                binomial_count(n - 1, 1) == n - 1,
                binomial_count(n - 1, 2) == (n - 1) * (n - 2) / 2,
                n * (n - 1) == 2 * (n - 1) + (n - 1) * (n - 2),
        ;
    }
}

pub proof fn binomial_three_closed_form(n: int)
    requires n >= 3,
    ensures binomial_count(n, 3) == n * (n - 1) * (n - 2) / 6,
    decreases n,
{
    if n > 3 {
        binomial_two_closed_form(n - 1);
        binomial_three_closed_form(n - 1);
        assert(binomial_count(n, 3)
            == binomial_count(n - 1, 2) + binomial_count(n - 1, 3));
        assert(binomial_count(n - 1, 2) == (n - 1) * (n - 2) / 2);
        assert(binomial_count(n - 1, 3)
            == (n - 1) * (n - 2) * (n - 3) / 6);
        let a = (n - 1) * (n - 2);
        assert(n == 3 + (n - 3)) by (nonlinear_arith);
        lemma_mul_is_associative(n, n - 1, n - 2);
        lemma_mul_is_commutative(n, a);
        lemma_mul_is_distributive_add(a, 3, n - 3);
        lemma_mul_is_commutative(a, 3);
        lemma_mul_is_associative(n - 1, n - 2, n - 3);
        calc! {
            (==)
            n * (n - 1) * (n - 2); {
                lemma_mul_is_associative(n, n - 1, n - 2);
            }
            n * a; {
                lemma_mul_is_commutative(n, a);
            }
            a * n; {}
            a * (3 + (n - 3)); {
                lemma_mul_is_distributive_add(a, 3, n - 3);
            }
            a * 3 + a * (n - 3); {
                lemma_mul_is_commutative(a, 3);
            }
            3 * a + a * (n - 3); {
                lemma_mul_is_associative(n - 1, n - 2, n - 3);
            }
            3 * a + (n - 1) * (n - 2) * (n - 3);
        }
        let t = a * (n - 3);
        let q2 = a / 2;
        let q3 = t / 6;
        let total = n * a;
        let target = q2 + q3;
        consecutive_product_mod_six(n);
        lemma_fundamental_div_mod(a, 2);
        assert(a == 2 * q2) by (nonlinear_arith)
            requires
                a == 2 * (a / 2) + a % 2,
                a % 2 == 0,
                q2 == a / 2,
        ;
        lemma_fundamental_div_mod(t, 6);
        assert(t == 6 * q3) by (nonlinear_arith)
            requires
                t == 6 * (t / 6) + t % 6,
                t % 6 == 0,
                q3 == t / 6,
        ;
        assert(t == (n - 1) * (n - 2) * (n - 3));
        assert(binomial_count(n, 3) == q2 + q3) by (nonlinear_arith)
            requires
                binomial_count(n, 3)
                    == binomial_count(n - 1, 2) + binomial_count(n - 1, 3),
                binomial_count(n - 1, 2) == (n - 1) * (n - 2) / 2,
                binomial_count(n - 1, 3)
                    == (n - 1) * (n - 2) * (n - 3) / 6,
                q2 == a / 2,
                q3 == t / 6,
                a == (n - 1) * (n - 2),
                t == (n - 1) * (n - 2) * (n - 3),
        ;
        lemma_mul_is_associative(3, 2, q2);
        lemma_mul_is_distributive_add(6, q2, q3);
        calc! {
            (==)
            total; {
                assert(total == n * a);
                assert(n * a == 3 * a + t);
            }
            3 * a + t; {
                assert(a == 2 * q2);
                assert(t == 6 * q3);
            }
            3 * (2 * q2) + 6 * q3; {
                lemma_mul_is_associative(3, 2, q2);
            }
            (3 * 2) * q2 + 6 * q3; {}
            6 * q2 + 6 * q3; {
                lemma_mul_is_distributive_add(6, q2, q3);
            }
            6 * target;
        }
        lemma_mod_multiples_basic(target, 6);
        assert(total % 6 == 0) by (nonlinear_arith)
            requires total == 6 * target, (target * 6) % 6 == 0;
        lemma_fundamental_div_mod(total, 6);
        lemma_mod_pos_bound(total, 6);
        lemma_mod_division_less_than_divisor(total, 6);
        assert(total == 6 * (total / 6) + total % 6);
        assert(total / 6 == target) by (nonlinear_arith)
            requires
                total == 6 * (total / 6) + total % 6,
                total % 6 == 0,
                total == 6 * target,
        ;
        assert(total == n * (n - 1) * (n - 2));
        assert(binomial_count(n, 3) == total / 6);
        assert(binomial_count(n, 3) == n * (n - 1) * (n - 2) / 6);
    } else {
        assert(n == 3) by (nonlinear_arith)
            requires n >= 3, n <= 3;
        assert(binomial_count(n, 3) == 1);
        assert(n * (n - 1) * (n - 2) / 6 == 1) by (nonlinear_arith)
            requires n == 3;
        assert(binomial_count(n, 3) == n * (n - 1) * (n - 2) / 6);
    }
}

pub proof fn binomial_count_non_decreasing(n: int, k: int)
    requires 0 <= k, 2 * (k + 1) <= n,
    ensures binomial_count(n, k + 1) >= binomial_count(n, k),
{
    binomial_nonnegative(n, k);
    binomial_transition(n, k);
    assert(n - k >= k + 1) by (nonlinear_arith)
        requires 2 * (k + 1) <= n;
    assert(binomial_count(n, k + 1) >= binomial_count(n, k))
        by (nonlinear_arith)
        requires
            binomial_count(n, k) >= 0,
            n - k >= k + 1,
            k + 1 > 0,
            binomial_count(n, k) * (n - k)
                == binomial_count(n, k + 1) * (k + 1),
    ;
}

pub proof fn saturated_binomial_prefix_step(
    pool: u128,
    step: u128,
    count: u128,
    total: u128,
)
    requires
        step < count,
        count <= pool - count,
        total == u128::MAX,
        total as int == arrangements_verus::saturate_u128(binomial_count(pool as int, step as int)),
    ensures
        arrangements_verus::saturate_u128(binomial_count(pool as int, step as int + 1))
            == u128::MAX as int,
{
    let current = binomial_count(pool as int, step as int);
    let next = binomial_count(pool as int, step as int + 1);
    assert(2 * (step as int + 1) <= pool as int) by (nonlinear_arith)
        requires step < count, count <= pool - count;
    binomial_count_non_decreasing(pool as int, step as int);
    assert(next >= current);
    assert(current >= u128::MAX as int) by {
        if current < u128::MAX as int {
            assert(arrangements_verus::saturate_u128(current) == current);
            assert(total as int == current);
            assert(false);
        }
    }
    assert(next >= u128::MAX as int);
    assert(arrangements_verus::saturate_u128(next) == u128::MAX as int);
}

pub proof fn saturated_binomial_tail(pool: int, step: int, count: int)
    requires
        0 <= step <= count,
        0 <= pool <= u128::MAX as int,
        count <= pool - count,
        arrangements_verus::saturate_u128(binomial_count(pool, step)) == u128::MAX as int,
    ensures arrangements_verus::saturate_u128(binomial_count(pool, count)) == u128::MAX as int,
    decreases count - step,
{
    if step < count {
        assert(arrangements_verus::saturate_u128(binomial_count(pool, step)) == u128::MAX as int);
        saturated_binomial_prefix_step(
            pool as u128,
            step as u128,
            count as u128,
            u128::MAX,
        );
        saturated_binomial_tail(pool, step + 1, count);
    }
}

pub proof fn saturation_respects_binomial_equality(
    pool: int,
    left_count: int,
    right_count: int,
)
    requires
        binomial_count(pool, left_count) == binomial_count(pool, right_count),
        arrangements_verus::saturate_u128(binomial_count(pool, left_count)) == u128::MAX as int,
    ensures
        arrangements_verus::saturate_u128(binomial_count(pool, right_count)) == u128::MAX as int,
{
    assert(arrangements_verus::saturate_u128(binomial_count(pool, right_count)) == u128::MAX as int);
}

pub proof fn binomial_exact_step_product(
    pool: int,
    step: int,
    current: int,
    reduced_numerator: int,
    residual_denominator: int,
    first_common: int,
    reduced_total: int,
)
    requires
        0 <= step < pool,
        current == binomial_count(pool, step),
        first_common > 0,
        residual_denominator > 0,
        reduced_numerator * first_common == pool - step,
        residual_denominator * first_common == step + 1,
        reduced_total * residual_denominator == current,
    ensures
        reduced_total * reduced_numerator
            == binomial_count(pool, step + 1),
{
    binomial_transition(pool, step);
    let next = binomial_count(pool, step + 1);
    assert(current * reduced_numerator == next * residual_denominator)
        by (nonlinear_arith)
        requires
            current * (pool - step) == next * (step + 1),
            reduced_numerator * first_common == pool - step,
            residual_denominator * first_common == step + 1,
            first_common > 0,
    ;
    assert(reduced_total * reduced_numerator == next) by (nonlinear_arith)
        requires
            current * reduced_numerator == next * residual_denominator,
            reduced_total * residual_denominator == current,
            residual_denominator > 0,
    ;
}

pub proof fn small_binomial_two_saturates(
    pool: u128,
    half: u128,
    other: u128,
    left: u128,
    right: u128,
    result: u128,
)
    requires
        pool >= 2,
        (
            (half as int) * 2 == pool as int
                && other as int == pool as int - 1
        ) || (
            (half as int) * 2 == pool as int - 1
                && other as int == pool as int
        ),
        (left == half && right == other) || (left == other && right == half),
        result == left.saturating_mul(right),
    ensures
        result as int
            == arrangements_verus::saturate_u128(binomial_count(pool as int, 2)),
{
    let pool_int = pool as int;
    let half_int = half as int;
    let other_int = other as int;
    let numerator = pool_int * (pool_int - 1);
    let raw_product = half_int * other_int;
    let operation_product = (left as int) * (right as int);
    binomial_two_closed_form(pool_int);
    assert(numerator == 2 * raw_product) by (nonlinear_arith)
        requires
            pool >= 2,
            (
                half_int * 2 == pool_int
                    && other_int == pool_int - 1
            ) || (
                half_int * 2 == pool_int - 1
                    && other_int == pool_int
            ),
            numerator == pool_int * (pool_int - 1),
            raw_product == half_int * other_int,
    ;
    lemma_mul_is_commutative(2, raw_product);
    lemma_mod_multiples_basic(raw_product, 2);
    assert(numerator % 2 == 0) by (nonlinear_arith)
        requires
            numerator == 2 * raw_product,
            2 * raw_product == raw_product * 2,
            (raw_product * 2) % 2 == 0,
    ;
    lemma_fundamental_div_mod(numerator, 2);
    assert(numerator == 2 * (numerator / 2) + numerator % 2);
    assert(numerator / 2 == raw_product) by (nonlinear_arith)
        requires
            numerator == 2 * (numerator / 2) + numerator % 2,
            numerator % 2 == 0,
            numerator == 2 * raw_product,
    ;
    assert(binomial_count(pool_int, 2) == raw_product);
    if left == half {
        assert(right == other);
        assert(left as int == half_int);
        assert(right as int == other_int);
        assert(operation_product == raw_product) by (nonlinear_arith)
            requires
                operation_product == (left as int) * (right as int),
                left as int == half_int,
                right as int == other_int,
                raw_product == half_int * other_int,
        ;
    } else {
        assert(left == other);
        assert(right == half);
        assert(left as int == other_int);
        assert(right as int == half_int);
        assert(operation_product == raw_product) by (nonlinear_arith)
            requires
                operation_product == (left as int) * (right as int),
                left as int == other_int,
                right as int == half_int,
                raw_product == half_int * other_int,
        ;
    }
    arrangements_verus::lemma_saturated_u128_product(left, right);
    assert(result as int
        == arrangements_verus::saturate_u128(operation_product));
    assert(arrangements_verus::saturate_u128(operation_product)
        == arrangements_verus::saturate_u128(raw_product));
    assert(arrangements_verus::saturate_u128(binomial_count(pool_int, 2))
        == arrangements_verus::saturate_u128(raw_product));
}

pub proof fn small_binomial_three_factor_relation(
    pool: u128,
    half_a: u128,
    half_b: u128,
    half_c: u128,
    a: u128,
    b: u128,
    c: u128,
)
    requires
        pool >= 3,
        (
            (half_a as int) * 2 == pool as int
                && half_b as int == pool as int - 1
                && half_c as int == pool as int - 2
        ) || (
            half_a as int == pool as int
                && (half_b as int) * 2 == pool as int - 1
                && half_c as int == pool as int - 2
        ) || (
            half_a as int == pool as int
                && half_b as int == pool as int - 1
                && (half_c as int) * 2 == pool as int - 2
        ),
        (
            (a as int) * 3 == half_a as int
                && b == half_b
                && c == half_c
        ) || (
            a == half_a
                && (b as int) * 3 == half_b as int
                && c == half_c
        ) || (
            a == half_a
                && b == half_b
                && (c as int) * 3 == half_c as int
        ),
    ensures
        ((a as int) * (b as int) * (c as int)) * 6
            == (pool as int) * (pool as int - 1) * (pool as int - 2),
{
    let pool_int = pool as int;
    let half_a_int = half_a as int;
    let half_b_int = half_b as int;
    let half_c_int = half_c as int;
    let a_int = a as int;
    let b_int = b as int;
    let c_int = c as int;
    let half_product = half_a_int * half_b_int * half_c_int;
    let raw_product = a_int * b_int * c_int;
    let original_product = pool_int * (pool_int - 1) * (pool_int - 2);

    if half_a_int * 2 == pool_int {
        assert(half_b_int == pool_int - 1);
        assert(half_c_int == pool_int - 2);
        assert(half_product * 2 == original_product) by (nonlinear_arith)
            requires
                half_a_int * 2 == pool_int,
                half_b_int == pool_int - 1,
                half_c_int == pool_int - 2,
                half_product == half_a_int * half_b_int * half_c_int,
                original_product == pool_int * (pool_int - 1) * (pool_int - 2),
        ;
    } else if half_b_int * 2 == pool_int - 1 {
        assert(half_a_int == pool_int);
        assert(half_c_int == pool_int - 2);
        assert(half_product * 2 == original_product) by (nonlinear_arith)
            requires
                half_b_int * 2 == pool_int - 1,
                half_a_int == pool_int,
                half_c_int == pool_int - 2,
                half_product == half_a_int * half_b_int * half_c_int,
                original_product == pool_int * (pool_int - 1) * (pool_int - 2),
        ;
    } else {
        assert(half_c_int * 2 == pool_int - 2);
        assert(half_a_int == pool_int);
        assert(half_b_int == pool_int - 1);
        assert(half_product * 2 == original_product) by (nonlinear_arith)
            requires
                half_c_int * 2 == pool_int - 2,
                half_a_int == pool_int,
                half_b_int == pool_int - 1,
                half_product == half_a_int * half_b_int * half_c_int,
                original_product == pool_int * (pool_int - 1) * (pool_int - 2),
        ;
    }

    if a_int * 3 == half_a_int {
        assert(b_int == half_b_int);
        assert(c_int == half_c_int);
        assert(raw_product * 3 == half_product) by (nonlinear_arith)
            requires
                a_int * 3 == half_a_int,
                b_int == half_b_int,
                c_int == half_c_int,
                raw_product == a_int * b_int * c_int,
                half_product == half_a_int * half_b_int * half_c_int,
        ;
    } else if b_int * 3 == half_b_int {
        assert(a_int == half_a_int);
        assert(c_int == half_c_int);
        assert(raw_product * 3 == half_product) by (nonlinear_arith)
            requires
                b_int * 3 == half_b_int,
                a_int == half_a_int,
                c_int == half_c_int,
                raw_product == a_int * b_int * c_int,
                half_product == half_a_int * half_b_int * half_c_int,
        ;
    } else {
        assert(c_int * 3 == half_c_int);
        assert(a_int == half_a_int);
        assert(b_int == half_b_int);
        assert(raw_product * 3 == half_product) by (nonlinear_arith)
            requires
                c_int * 3 == half_c_int,
                a_int == half_a_int,
                b_int == half_b_int,
                raw_product == a_int * b_int * c_int,
                half_product == half_a_int * half_b_int * half_c_int,
        ;
    }

    lemma_mul_is_associative(raw_product, 3, 2);
    calc! {
        (==)
        raw_product * 6; {}
        raw_product * (3 * 2); {
            lemma_mul_is_associative(raw_product, 3, 2);
        }
        (raw_product * 3) * 2; {}
        half_product * 2; {}
        original_product;
    }
}

pub proof fn small_binomial_three_saturates(
    pool: u128,
    a: u128,
    b: u128,
    c: u128,
    ab: u128,
    result: u128,
)
    requires
        pool >= 3,
        ((a as int) * (b as int) * (c as int)) * 6
            == (pool as int) * (pool as int - 1) * (pool as int - 2),
        ab == a.saturating_mul(b),
        result == ab.saturating_mul(c),
    ensures
        result as int
            == arrangements_verus::saturate_u128(binomial_count(pool as int, 3)),
{
    let pool_int = pool as int;
    let a_int = a as int;
    let b_int = b as int;
    let c_int = c as int;
    let raw_product = a_int * b_int * c_int;
    let numerator = pool_int * (pool_int - 1) * (pool_int - 2);
    binomial_three_closed_form(pool_int);
    lemma_mul_is_commutative(raw_product, 6);
    lemma_mod_multiples_basic(raw_product, 6);
    assert(numerator == 6 * raw_product);
    assert(numerator % 6 == 0) by (nonlinear_arith)
        requires
            numerator == 6 * raw_product,
            6 * raw_product == raw_product * 6,
            (raw_product * 6) % 6 == 0,
    ;
    lemma_fundamental_div_mod(numerator, 6);
    assert(numerator == 6 * (numerator / 6) + numerator % 6);
    assert(numerator / 6 == raw_product) by (nonlinear_arith)
        requires
            numerator == 6 * (numerator / 6) + numerator % 6,
            numerator % 6 == 0,
            numerator == 6 * raw_product,
    ;
    assert(binomial_count(pool_int, 3) == raw_product);

    arrangements_verus::lemma_saturated_u128_product(a, b);
    arrangements_verus::lemma_saturated_u128_product(ab, c);
    arrangements_verus::lemma_saturated_product_composition(a_int * b_int, c_int);
    assert(result as int
        == arrangements_verus::saturate_u128(
            arrangements_verus::saturate_u128(a_int * b_int) * c_int,
        ));
    assert(result as int
        == arrangements_verus::saturate_u128(raw_product));
    assert(arrangements_verus::saturate_u128(binomial_count(pool_int, 3))
        == arrangements_verus::saturate_u128(raw_product));
}

pub proof fn product_three_two_factors(a: int, b: int)
    ensures (3 * a) * (2 * b) == 6 * (a * b),
{
    lemma_mul_is_associative(3, a, 2 * b);
    lemma_mul_is_associative(a, 2, b);
    lemma_mul_is_commutative(a, 2);
    lemma_mul_is_associative(3, 2 * a, b);
    lemma_mul_is_associative(3, 2, a);
    lemma_mul_is_associative(6, a, b);
    calc! {
        (==)
        (3 * a) * (2 * b); {
            lemma_mul_is_associative(3, a, 2 * b);
        }
        3 * (a * (2 * b)); {
            lemma_mul_is_associative(a, 2, b);
        }
        3 * ((a * 2) * b); {
            lemma_mul_is_commutative(a, 2);
        }
        3 * ((2 * a) * b); {
            lemma_mul_is_associative(3, 2 * a, b);
        }
        (3 * (2 * a)) * b; {
            lemma_mul_is_associative(3, 2, a);
        }
        ((3 * 2) * a) * b; {}
        (6 * a) * b; {
            lemma_mul_is_associative(6, a, b);
        }
        6 * (a * b);
    }
}

pub proof fn product_two_three_factors(a: int, b: int)
    ensures (2 * a) * (3 * b) == 6 * (a * b),
{
    lemma_mul_is_associative(2, a, 3 * b);
    lemma_mul_is_associative(a, 3, b);
    lemma_mul_is_commutative(a, 3);
    lemma_mul_is_associative(2, 3 * a, b);
    lemma_mul_is_associative(2, 3, a);
    lemma_mul_is_associative(6, a, b);
    calc! {
        (==)
        (2 * a) * (3 * b); {
            lemma_mul_is_associative(2, a, 3 * b);
        }
        2 * (a * (3 * b)); {
            lemma_mul_is_associative(a, 3, b);
        }
        2 * ((a * 3) * b); {
            lemma_mul_is_commutative(a, 3);
        }
        2 * ((3 * a) * b); {
            lemma_mul_is_associative(2, 3 * a, b);
        }
        (2 * (3 * a)) * b; {
            lemma_mul_is_associative(2, 3, a);
        }
        ((2 * 3) * a) * b; {}
        (6 * a) * b; {
            lemma_mul_is_associative(6, a, b);
        }
        6 * (a * b);
    }
}

pub proof fn product_even_left(a: int, b: int)
    ensures (2 * a) * b == (a * b) * 2,
{
    lemma_mul_is_associative(2, a, b);
    lemma_mul_is_commutative(2, a * b);
    calc! {
        (==)
        (2 * a) * b; {
            lemma_mul_is_associative(2, a, b);
        }
        2 * (a * b); {
            lemma_mul_is_commutative(2, a * b);
        }
        (a * b) * 2;
    }
}

pub proof fn product_even_right(a: int, b: int)
    ensures a * (2 * b) == (a * b) * 2,
{
    lemma_mul_is_associative(a, 2, b);
    lemma_mul_is_commutative(a, 2);
    lemma_mul_is_associative(2, a, b);
    lemma_mul_is_commutative(2, a * b);
    calc! {
        (==)
        a * (2 * b); {
            lemma_mul_is_associative(a, 2, b);
        }
        (a * 2) * b; {
            lemma_mul_is_commutative(a, 2);
        }
        (2 * a) * b; {
            lemma_mul_is_associative(2, a, b);
        }
        2 * (a * b); {
            lemma_mul_is_commutative(2, a * b);
        }
        (a * b) * 2;
    }
}

/// Three consecutive factors contain one factor of 2 and one factor of 3.
pub proof fn consecutive_product_mod_six(n: int)
    requires n >= 4,
    ensures
        ((n - 1) * (n - 2) * (n - 3)) % 6 == 0,
        ((n - 1) * (n - 2)) % 2 == 0,
{
    let x = n - 1;
    let q = x / 6;
    let r = x % 6;
    assert(x == n - 1);
    lemma_fundamental_div_mod(x, 6);
    lemma_mul_is_commutative(6, q);
    lemma_mod_division_less_than_divisor(x, 6);
    assert(x == 6 * q + r);
    assert(0 <= r < 6);

    let product = (n - 1) * (n - 2) * (n - 3);
    if r == 0 {
        let multiple = q * (n - 2) * (n - 3);
        let even_multiple = (3 * q) * (n - 2);
        assert(n - 1 == 6 * q) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 0;
        assert(n - 1 == 2 * (3 * q)) by (nonlinear_arith)
            requires n - 1 == 6 * q;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 1 == 2 * (3 * q));
            }
            (2 * (3 * q)) * (n - 2); {
                product_even_left(3 * q, n - 2);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        lemma_mul_is_associative(6, q, n - 2);
        lemma_mul_is_associative(6, q * (n - 2), n - 3);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; { assert(n - 1 == 6 * q); }
            ((6 * q) * (n - 2)) * (n - 3); {
                lemma_mul_is_associative(6, q, n - 2);
            }
            (6 * (q * (n - 2))) * (n - 3); {
                lemma_mul_is_associative(6, q * (n - 2), n - 3);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    } else if r == 1 {
        let multiple = (n - 1) * q * (n - 3);
        let even_multiple = (n - 1) * (3 * q);
        assert(n - 2 == 6 * q) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 1;
        assert(n - 2 == 2 * (3 * q)) by (nonlinear_arith)
            requires n - 2 == 6 * q;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 2 == 2 * (3 * q));
            }
            (n - 1) * (2 * (3 * q)); {
                product_even_right(n - 1, 3 * q);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        lemma_mul_is_associative(n - 1, 6, q);
        lemma_mul_is_commutative(n - 1, 6);
        lemma_mul_is_associative(6, n - 1, q);
        lemma_mul_is_associative(6, (n - 1) * q, n - 3);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; { assert(n - 2 == 6 * q); }
            ((n - 1) * (6 * q)) * (n - 3); {
                lemma_mul_is_associative(n - 1, 6, q);
            }
            (((n - 1) * 6) * q) * (n - 3); {
                lemma_mul_is_commutative(n - 1, 6);
            }
            ((6 * (n - 1)) * q) * (n - 3); {
                lemma_mul_is_associative(6, n - 1, q);
            }
            (6 * ((n - 1) * q)) * (n - 3); {
                lemma_mul_is_associative(6, (n - 1) * q, n - 3);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    } else if r == 2 {
        let multiple = (n - 1) * (n - 2) * q;
        let even_multiple = (3 * q + 1) * (n - 2);
        assert(n - 3 == 6 * q) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 2;
        assert(n - 1 == 2 * (3 * q + 1)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 2;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 1 == 2 * (3 * q + 1));
            }
            (2 * (3 * q + 1)) * (n - 2); {
                product_even_left(3 * q + 1, n - 2);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        lemma_mul_is_associative((n - 1) * (n - 2), 6, q);
        lemma_mul_is_commutative((n - 1) * (n - 2), 6);
        lemma_mul_is_associative(6, (n - 1) * (n - 2), q);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; { assert(n - 3 == 6 * q); }
            ((n - 1) * (n - 2)) * (6 * q); {
                lemma_mul_is_associative((n - 1) * (n - 2), 6, q);
            }
            (((n - 1) * (n - 2)) * 6) * q; {
                lemma_mul_is_commutative((n - 1) * (n - 2), 6);
            }
            (6 * ((n - 1) * (n - 2))) * q; {
                lemma_mul_is_associative(6, (n - 1) * (n - 2), q);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    } else if r == 3 {
        let multiple = (2 * q + 1) * (3 * q + 1) * (n - 3);
        let even_multiple = (n - 1) * (3 * q + 1);
        assert(n - 1 == 3 * (2 * q + 1)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 3;
        assert(n - 2 == 2 * (3 * q + 1)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 3;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 2 == 2 * (3 * q + 1));
            }
            (n - 1) * (2 * (3 * q + 1)); {
                product_even_right(n - 1, 3 * q + 1);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        product_three_two_factors(2 * q + 1, 3 * q + 1);
        lemma_mul_is_associative(6, (2 * q + 1) * (3 * q + 1), n - 3);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; {
                assert(n - 1 == 3 * (2 * q + 1));
                assert(n - 2 == 2 * (3 * q + 1));
            }
            ((3 * (2 * q + 1)) * (2 * (3 * q + 1))) * (n - 3); {
                product_three_two_factors(2 * q + 1, 3 * q + 1);
            }
            (6 * ((2 * q + 1) * (3 * q + 1))) * (n - 3); {
                lemma_mul_is_associative(6, (2 * q + 1) * (3 * q + 1), n - 3);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    } else if r == 4 {
        let multiple = (3 * q + 2) * (2 * q + 1) * (n - 3);
        let even_multiple = (3 * q + 2) * (n - 2);
        assert(n - 1 == 2 * (3 * q + 2)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 4;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 1 == 2 * (3 * q + 2));
            }
            (2 * (3 * q + 2)) * (n - 2); {
                product_even_left(3 * q + 2, n - 2);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        assert(n - 2 == 3 * (2 * q + 1)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 4;
        product_two_three_factors(3 * q + 2, 2 * q + 1);
        lemma_mul_is_associative(6, (3 * q + 2) * (2 * q + 1), n - 3);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; {
                assert(n - 1 == 2 * (3 * q + 2));
                assert(n - 2 == 3 * (2 * q + 1));
            }
            ((2 * (3 * q + 2)) * (3 * (2 * q + 1))) * (n - 3); {
                product_two_three_factors(3 * q + 2, 2 * q + 1);
            }
            (6 * ((3 * q + 2) * (2 * q + 1))) * (n - 3); {
                lemma_mul_is_associative(6, (3 * q + 2) * (2 * q + 1), n - 3);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    } else {
        let multiple = (n - 1) * (3 * q + 2) * (2 * q + 1);
        let even_multiple = (n - 1) * (3 * q + 2);
        assert(r == 5);
        assert(n - 2 == 2 * (3 * q + 2)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 5;
        calc! {
            (==)
            (n - 1) * (n - 2); {
                assert(n - 2 == 2 * (3 * q + 2));
            }
            (n - 1) * (2 * (3 * q + 2)); {
                product_even_right(n - 1, 3 * q + 2);
            }
            even_multiple * 2;
        }
        lemma_mod_multiples_basic(even_multiple, 2);
        assert(((n - 1) * (n - 2)) % 2 == 0);
        assert(n - 3 == 3 * (2 * q + 1)) by (nonlinear_arith)
            requires x == 6 * q + r, x == n - 1, r == 5;
        product_two_three_factors(3 * q + 2, 2 * q + 1);
        lemma_mul_is_associative(
            n - 1,
            2 * (3 * q + 2),
            3 * (2 * q + 1),
        );
        lemma_mul_is_associative(n - 1, 6, (3 * q + 2) * (2 * q + 1));
        lemma_mul_is_commutative(6, (n - 1) * ((3 * q + 2) * (2 * q + 1)));
        lemma_mul_is_associative((n - 1), (3 * q + 2) * (2 * q + 1), 6);
        lemma_mul_is_associative(n - 1, 3 * q + 2, 2 * q + 1);
        lemma_mul_is_commutative(6, multiple);
        calc! {
            (==)
            product; {
                assert(n - 2 == 2 * (3 * q + 2));
                assert(n - 3 == 3 * (2 * q + 1));
            }
            (n - 1) * ((2 * (3 * q + 2)) * (3 * (2 * q + 1))); {
                product_two_three_factors(3 * q + 2, 2 * q + 1);
            }
            (n - 1) * (6 * ((3 * q + 2) * (2 * q + 1))); {
                lemma_mul_is_associative(n - 1, 6, (3 * q + 2) * (2 * q + 1));
            }
            ((n - 1) * 6) * ((3 * q + 2) * (2 * q + 1)); {
                lemma_mul_is_commutative(n - 1, 6);
            }
            (6 * (n - 1)) * ((3 * q + 2) * (2 * q + 1)); {
                lemma_mul_is_associative(6, n - 1, (3 * q + 2) * (2 * q + 1));
            }
            6 * ((n - 1) * ((3 * q + 2) * (2 * q + 1))); {
                lemma_mul_is_associative(n - 1, 3 * q + 2, 2 * q + 1);
            }
            6 * multiple; {
                lemma_mul_is_commutative(6, multiple);
            }
            multiple * 6;
        }
        lemma_mod_multiples_basic(multiple, 6);
        assert(product % 6 == 0);
    }
}

pub proof fn binomial_adjacent(n: int)
    requires n > 0,
    ensures binomial_count(n, n - 1) == n,
    decreases n,
{
    if n > 1 {
        binomial_adjacent(n - 1);
        assert(binomial_count(n, n - 1)
            == binomial_count(n - 1, n - 2) + binomial_count(n - 1, n - 1));
        assert(binomial_count(n - 1, n - 1) == 1);
        assert(binomial_count(n - 1, n - 2) == n - 1);
        assert(binomial_count(n, n - 1) == n) by (nonlinear_arith)
            requires
                binomial_count(n, n - 1)
                    == binomial_count(n - 1, n - 2)
                        + binomial_count(n - 1, n - 1),
                binomial_count(n - 1, n - 1) == 1,
                binomial_count(n - 1, n - 2) == n - 1,
                n == (n - 1) + 1,
        ;
    }
}

pub proof fn binomial_transition(n: int, k: int)
    requires 0 <= k < n,
    ensures
        binomial_count(n, k) * (n - k)
            == binomial_count(n, k + 1) * (k + 1),
    decreases n,
{
    if k == 0 {
        binomial_one(n);
        assert(binomial_count(n, 0) == 1);
        assert(binomial_count(n, 1) == n);
        assert(binomial_count(n, 0) * (n - k)
            == binomial_count(n, k + 1) * (k + 1)) by (nonlinear_arith)
            requires
                k == 0,
                binomial_count(n, 0) == 1,
                binomial_count(n, 1) == n,
                n - k == n,
                k + 1 == 1,
                n == (n - k) + k,
                1 * n == n * 1,
        ;
    } else if k + 1 == n {
        binomial_adjacent(n);
        assert(binomial_count(n, k) == n);
        assert(binomial_count(n, k + 1) == 1);
        assert(n - k == 1);
        assert(binomial_count(n, k) * (n - k)
            == binomial_count(n, k + 1) * (k + 1)) by (nonlinear_arith)
            requires
                k + 1 == n,
                n == k + 1,
                binomial_count(n, k) == n,
                binomial_count(n, k + 1) == 1,
                n - k == 1,
        ;
    } else {
        binomial_transition(n - 1, k - 1);
        binomial_transition(n - 1, k);

        let left = binomial_count(n - 1, k - 1);
        let middle = binomial_count(n - 1, k);
        let right = binomial_count(n - 1, k + 1);
        assert(binomial_count(n, k) == left + middle);
        assert(binomial_count(n, k + 1) == middle + right);
        assert(left * (n - k) == middle * k);
        assert(middle * (n - 1 - k) == right * (k + 1));
        assert(k + (n - k) == n) by (nonlinear_arith);
        assert((k + 1) + (n - 1 - k) == n) by (nonlinear_arith);

        lemma_mul_is_commutative(left + middle, n - k);
        lemma_mul_is_distributive_add(n - k, left, middle);
        lemma_mul_is_commutative(n - k, left);
        lemma_mul_is_commutative(n - k, middle);
        lemma_mul_is_distributive_add(middle, k, n - k);
        assert(binomial_count(n, k) * (n - k) == middle * n) by {
            calc! {
                (==)
                binomial_count(n, k) * (n - k); {}
                (left + middle) * (n - k); {}
                (n - k) * (left + middle); {}
                (n - k) * left + (n - k) * middle; {}
                left * (n - k) + middle * (n - k); {}
                middle * k + middle * (n - k); {}
                middle * (k + (n - k)); {}
                middle * n;
            }
        }

        lemma_mul_is_commutative(middle + right, k + 1);
        lemma_mul_is_distributive_add(k + 1, middle, right);
        lemma_mul_is_commutative(k + 1, middle);
        lemma_mul_is_commutative(k + 1, right);
        lemma_mul_is_distributive_add(middle, k + 1, n - 1 - k);
        assert(binomial_count(n, k + 1) * (k + 1) == middle * n) by {
            calc! {
                (==)
                binomial_count(n, k + 1) * (k + 1); {}
                (middle + right) * (k + 1); {}
                (k + 1) * (middle + right); {}
                (k + 1) * middle + (k + 1) * right; {}
                middle * (k + 1) + right * (k + 1); {}
                middle * (k + 1) + middle * (n - 1 - k); {}
                middle * ((k + 1) + (n - 1 - k)); {}
                middle * n;
            }
        }
        calc! {
            (==)
            binomial_count(n, k) * (n - k); {}
            middle * n; {}
            binomial_count(n, k + 1) * (k + 1);
        }
    }
}

pub proof fn residual_binomial_denominator_divides_total(
    pool: u128,
    step: u128,
    total: u128,
    reduced_numerator: u128,
    reduced_denominator: u128,
    common: u128,
)
    requires
        step < pool,
        total as int == binomial_count(pool as int, step as int),
        common > 0,
        reduced_numerator as int * common as int
            == pool as int - step as int,
        reduced_denominator as int * common as int
            == step as int + 1,
        gcd_verus::euclidean_gcd_int(
            reduced_numerator as int,
            reduced_denominator as int,
        ) == 1,
    ensures
        gcd_verus::int_divides(reduced_denominator as int, total as int),
{
    let current_count = binomial_count(pool as int, step as int);
    let next_count = binomial_count(pool as int, step as int + 1);
    let numerator_factor = reduced_numerator as int;
    let denominator_factor = reduced_denominator as int;
    let common_factor = common as int;
    binomial_transition(pool as int, step as int);
    assert(current_count * (pool as int - step as int)
        == next_count * (step as int + 1));
    assert(total as int == current_count);
    assert(total as int * numerator_factor
        == next_count * denominator_factor) by (nonlinear_arith)
        requires
            current_count * (pool as int - step as int)
                == next_count * (step as int + 1),
            total as int == current_count,
            reduced_numerator as int * common as int
                == pool as int - step as int,
            reduced_denominator as int * common as int
                == step as int + 1,
            common_factor > 0,
            numerator_factor == reduced_numerator as int,
            denominator_factor == reduced_denominator as int,
    ;
    assert(gcd_verus::int_divides(denominator_factor, total as int * numerator_factor)) by {
        assert(total as int * numerator_factor
            == denominator_factor * next_count) by (nonlinear_arith)
            requires
                total as int * numerator_factor
                    == next_count * denominator_factor,
        ;
    }
    gcd_verus::coprime_cancels_divisibility(
        total as int,
        numerator_factor,
        denominator_factor,
    );
}

pub proof fn binomial_complement_symmetry(n: int, k: int)
    requires 0 <= k <= n,
    ensures binomial_count(n, k) == binomial_count(n, n - k),
    decreases n,
{
    if k != 0 && k != n {
        binomial_complement_symmetry(n - 1, k - 1);
        binomial_complement_symmetry(n - 1, k);
        assert(0 < k < n);
        assert(0 < n - k < n);
        assert(n - 1 - (k - 1) == n - k) by (nonlinear_arith);
        assert(n - 1 - k == n - k - 1) by (nonlinear_arith);
        assert(binomial_count(n, k)
            == binomial_count(n - 1, k - 1) + binomial_count(n - 1, k));
        assert(binomial_count(n, n - k)
            == binomial_count(n - 1, n - k - 1)
                + binomial_count(n - 1, n - k));
        assert(binomial_count(n - 1, k - 1)
            == binomial_count(n - 1, n - k));
        assert(binomial_count(n - 1, k)
            == binomial_count(n - 1, n - k - 1));
        assert(binomial_count(n, k) == binomial_count(n, n - k))
            by (nonlinear_arith)
            requires
                binomial_count(n, k)
                    == binomial_count(n - 1, k - 1)
                        + binomial_count(n - 1, k),
                binomial_count(n, n - k)
                    == binomial_count(n - 1, n - k - 1)
                        + binomial_count(n - 1, n - k),
                binomial_count(n - 1, k - 1)
                    == binomial_count(n - 1, n - k),
                binomial_count(n - 1, k)
                    == binomial_count(n - 1, n - k - 1),
        ;
    }
}

pub proof fn binomial_count_at_least_n(n: int, k: int)
    requires n >= 2, 1 <= k < n,
    ensures binomial_count(n, k) >= n,
    decreases n,
{
    if k == 1 {
        binomial_one(n);
        assert(binomial_count(n, k) == n);
    } else if k == n - 1 {
        binomial_complement_symmetry(n, k);
        binomial_one(n);
        assert(n - k == 1) by (nonlinear_arith)
            requires k == n - 1;
        assert(binomial_count(n, k) == n);
    } else {
        assert(n >= 4) by (nonlinear_arith)
            requires n >= 2, 1 < k < n - 1;
        binomial_count_at_least_n(n - 1, k - 1);
        binomial_count_at_least_n(n - 1, k);
        assert(binomial_count(n, k)
            == binomial_count(n - 1, k - 1) + binomial_count(n - 1, k));
        assert(binomial_count(n, k) >= n) by (nonlinear_arith)
            requires
                binomial_count(n - 1, k - 1) >= n - 1,
                binomial_count(n - 1, k) >= n - 1,
                binomial_count(n, k)
                    == binomial_count(n - 1, k - 1) + binomial_count(n - 1, k),
                n >= 2,
        ;
    }
}

pub proof fn combinations_subset_complement_nonsaturated(base: int, count: int)
    requires
        base >= 0,
        0 <= count <= base,
        combinations_count(base, count, false) < u128::MAX as int,
    ensures
        binomial_count(base, count) == binomial_count(base, base - count),
        combinations_count(base, count, false)
            == combinations_count(base, base - count, false),
        combinations_count(base, base - count, false) < u128::MAX as int,
{
    binomial_complement_symmetry(base, count);
    assert(combinations_count(base, count, false)
        == arrangements_verus::saturate_u128(binomial_count(base, count)));
    assert(combinations_count(base, base - count, false)
        == arrangements_verus::saturate_u128(binomial_count(base, base - count)));
}

pub proof fn combinations_stars_and_bars_representable_nonsaturated(
    base: int,
    count: int,
)
    requires
        base >= 0,
        count >= 0,
        0 < base + count <= u128::MAX as int,
        combinations_count(base, count, true) < u128::MAX as int,
    ensures
        combinations_count(base, count, true)
            == combinations_count(base + count - 1, count, false),
{
    let transformed_pool = base + count - 1;
    if base == 0 {
        assert(count > 0) by (nonlinear_arith)
            requires 0 < base + count, base == 0;
        assert(transformed_pool == count - 1);
        assert(count > transformed_pool);
        assert(combinations_count(base, count, true) == 0);
        assert(combinations_count(transformed_pool, count, false) == 0);
    } else if base == 1 {
        assert(transformed_pool == count);
        assert(binomial_count(transformed_pool, count) == 1);
        assert(combinations_count(base, count, true) == 1);
        assert(combinations_count(transformed_pool, count, false) == 1);
    } else {
        assert(base >= 2);
        assert(count <= transformed_pool) by (nonlinear_arith)
            requires transformed_pool == base + count - 1, base >= 1;
        combinations_count_matches_pool(
            base,
            count,
            true,
            transformed_pool,
        );
        combinations_count_matches_pool(
            transformed_pool,
            count,
            false,
            transformed_pool,
        );
        assert(combinations_count(base, count, true)
            == combinations_count(transformed_pool, count, false));
    }
}

}

fn main() {}
