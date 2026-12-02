// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(verus_keep_ghost)]
//! Verus contract for the real arrangements multiplication step.
//!
//! The ensures clause matches the Kani assumption at
//! `arrangements_multiply_step` exactly.

use vstd::prelude::*;

verus! {

pub open spec fn saturate_u128(value: int) -> int {
    if value > u128::MAX as int { u128::MAX as int } else { value }
}

pub open spec fn arrangements_factor(base: nat, position: nat) -> int {
    base as int - position as int
}

pub open spec fn arrangements_product(base: nat, length: nat) -> int
    decreases length,
{
    if length == 0 {
        1
    } else if length > base {
        0
    } else {
        arrangements_product(base, ((length as int) - 1) as nat)
            * arrangements_factor(base, ((length as int) - 1) as nat)
    }
}

pub proof fn lemma_saturated_product_composition(product: int, factor: int)
    requires product >= 0, factor >= 0,
    ensures
        saturate_u128(saturate_u128(product) * factor)
            == saturate_u128(product * factor),
{
    let max = u128::MAX as int;
    if product <= max {
        assert(saturate_u128(product) == product);
    } else if factor == 0 {
        assert(product * factor == 0) by (nonlinear_arith)
            requires product >= 0, factor == 0;
        assert(saturate_u128(saturate_u128(product) * factor) == 0);
        assert(saturate_u128(product * factor) == 0);
    } else {
        assert(factor >= 1);
        assert(product * factor >= product) by (nonlinear_arith)
            requires product > 0, factor >= 1;
        assert(product * factor > max) by (nonlinear_arith)
            requires product * factor >= product, product > max;
        assert(saturate_u128(product) == max);
        assert(saturate_u128(max * factor) == max);
        assert(saturate_u128(product * factor) == max);
    }
}

proof fn lemma_arrangements_product_nonnegative(base: nat, length: nat)
    ensures arrangements_product(base, length) >= 0,
    decreases length,
{
    if length == 0 || length > base {
    } else {
        let prefix = ((length as int) - 1) as nat;
        lemma_arrangements_product_nonnegative(base, prefix);
        assert(arrangements_factor(base, prefix) > 0);
        assert(arrangements_product(base, length)
            == arrangements_product(base, prefix) * arrangements_factor(base, prefix));
        assert(arrangements_product(base, length) >= 0) by (nonlinear_arith)
            requires
                arrangements_product(base, length)
                    == arrangements_product(base, prefix) * arrangements_factor(base, prefix),
                arrangements_product(base, prefix) >= 0,
                arrangements_factor(base, prefix) > 0,
        ;
    }
}

pub(crate) proof fn lemma_saturated_u128_product(left: u128, right: u128)
    ensures
        left.saturating_mul(right) as int
            == saturate_u128((left as int) * (right as int)),
{
    assert(left.saturating_mul(right) as int
        == saturate_u128((left as int) * (right as int)));
}

pub proof fn lemma_arrangements_prefix_step(
    base: u128,
    step: u128,
    previous_total: u128,
    next_total: u128,
)
    requires
        step < base,
        previous_total as int
            == saturate_u128(arrangements_product(base as nat, step as nat)),
        next_total == previous_total.saturating_mul((base - step) as u128),
    ensures
        next_total as int
            == saturate_u128(arrangements_product(base as nat, (step + 1) as nat)),
{
    let exact_prefix = arrangements_product(base as nat, step as nat);
    let factor = (base - step) as int;
    lemma_arrangements_product_nonnegative(base as nat, step as nat);
    assert(exact_prefix >= 0);
    assert(factor >= 1);
    lemma_saturated_u128_product(previous_total, (base - step) as u128);
    lemma_saturated_product_composition(exact_prefix, factor);
    assert(arrangements_product(base as nat, (step + 1) as nat)
        == exact_prefix * factor);
}

pub proof fn lemma_saturated_arrangements_suffix(
    base: nat,
    length: nat,
    prefix: nat,
)
    requires
        prefix <= length,
        length <= base,
        saturate_u128(arrangements_product(base, prefix)) == u128::MAX as int,
    ensures
        saturate_u128(arrangements_product(base, length)) == u128::MAX as int,
    decreases length - prefix,
{
    if prefix < length {
        let next = prefix + 1;
        let factor = arrangements_factor(base, prefix);
        assert(factor >= 1);
        assert(arrangements_product(base, next)
            == arrangements_product(base, prefix) * factor);
        lemma_saturated_product_composition(arrangements_product(base, prefix), factor);
        assert(saturate_u128(arrangements_product(base, next)) == u128::MAX as int);
        lemma_saturated_arrangements_suffix(base, length, next);
    }
}

pub proof fn arrangements_multiply_step_contract(current: u128, factor: u128)
    -> (product: u128)
    ensures
        product == current.saturating_mul(factor)
            && match current.checked_mul(factor) {
                Some(exact) => product == exact,
                None => product == u128::MAX,
            },
{
    current.saturating_mul(factor)
}

}
