// SPDX-License-Identifier: AGPL-3.0-or-later
//! Ghost mathematical binomial count and its exact transition identity.

use vstd::prelude::*;
use vstd::calc;
use vstd::arithmetic::mul::{lemma_mul_is_commutative, lemma_mul_is_distributive_add};

verus! {

pub open spec fn saturate_u128(value: int) -> int {
    if value > u128::MAX as int { u128::MAX as int } else { value }
}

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

}

fn main() {}
