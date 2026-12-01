// SPDX-License-Identifier: AGPL-3.0-or-later
//! Standalone Verus lemmas for full-width unsigned division and Euclid steps.
//!
//! Verified with Verus 0.2026.11.02.8bf68ee / Rust 1.99.1 using
//! `verus --num-threads 1 --time fsl-eval/src/simulation/model/domain/verus_proofs.rs`
//! under ix-build. The Kani-side pair abstraction is checked with Kani 0.68.0
//! and CBMC 6.11.0; it assumes only the quotient/remainder premises proved
//! below, and production Rust continues to use native division/remainder.

use vstd::arithmetic::div_mod::*;
use vstd::arithmetic::mul::*;
use vstd::prelude::*;

verus! {

/// A positive natural `d` divides `n` when the remainder is zero.
pub open spec fn divides(d: nat, n: nat) -> bool {
    d != 0 && n % d == 0
}

/// `d` divides both values.
pub open spec fn common(d: nat, a: nat, b: nat) -> bool {
    divides(d, a) && divides(d, b)
}

/// Two pairs have exactly the same common divisors.
pub open spec fn same_common(a: nat, b: nat, c: nat, e: nat) -> bool {
    forall|d: nat| #![trigger common(d, a, b)] #![trigger common(d, c, e)]
        common(d, a, b) <==> common(d, c, e)
}

/// The mathematical gcd defined by Euclid's algorithm.
pub open spec fn gcd(a: nat, b: nat) -> nat
    decreases b,
{
    if b == 0 {
        a
    } else {
        gcd(b, a % b)
    }
}

/// Integer divisibility, used to state the Kani bridge without changing the
/// mathematical u128 values into a narrower machine type.
pub open spec fn divides_int(divisor: int, value: int) -> bool {
    divisor > 0 && value % divisor == 0
}

pub open spec fn common_int(divisor: int, a: int, b: int) -> bool {
    divides_int(divisor, a) && divides_int(divisor, b)
}

pub open spec fn same_common_int(a: int, b: int, c: int, d: int) -> bool {
    forall|candidate: int| #![trigger common_int(candidate, a, b)]
        #![trigger common_int(candidate, c, d)]
        common_int(candidate, a, b) <==> common_int(candidate, c, d)
}

/// Saturation of a nonnegative mathematical value into u128.
pub open spec fn saturate_u128(value: int) -> int {
    if value > u128::MAX as int {
        u128::MAX as int
    } else {
        value
    }
}

/// Saturating addition expressed over mathematical integers.
pub open spec fn saturating_add_int(left: int, right: int) -> int {
    saturate_u128(left + right)
}

/// Total mathematical contract for `u128::saturating_mul` as used by the
/// production divide-first helper. Its result is `saturate_u128(left*right)`.
pub proof fn lemma_saturated_u128_product_contract(left: u128, right: u128) -> (product: int)
    ensures
        product == saturate_u128((left as int) * (right as int)),
{
    saturate_u128((left as int) * (right as int))
}

/// Saturating a product after each positive recurrence factor is equivalent
/// to saturating the exact product once at the end. This is the induction step
/// needed to lift a per-step multiply contract to arrangements over the full
/// u128 input domain.
pub proof fn lemma_saturated_product_composition(product: int, factor: int)
    requires
        product >= 0,
        factor >= 0,
    ensures
        saturate_u128(saturate_u128(product) * factor)
            == saturate_u128(product * factor),
{
    let max = u128::MAX as int;
    if product <= max {
        assert(saturate_u128(product) == product);
    } else if factor == 0 {
        assert(product * factor == 0) by (nonlinear_arith)
            requires
                product >= 0,
                factor == 0,
        ;
        assert(saturate_u128(saturate_u128(product) * factor) == 0);
        assert(saturate_u128(product * factor) == 0);
    } else {
        assert(factor >= 1);
        assert(product * factor >= product) by (nonlinear_arith)
            requires
                product > 0,
                factor >= 1,
        ;
        assert(product * factor > max) by (nonlinear_arith)
            requires
                product * factor >= product,
                product > max,
        ;
        assert(saturate_u128(product) == max);
        assert(saturate_u128(max * factor) == max);
        assert(saturate_u128(product * factor) == max);
    }
}

/// Factor at zero-based position `position` in the production arrangements
/// loop, which starts at `base` and decrements after each multiplication.
pub open spec fn arrangements_factor(base: nat, position: nat) -> int {
    (base as int) - (position as int)
}

/// Exact mathematical arrangements product `P(base, length)` in the same
/// left-fold order as the production loop: each step appends the next factor
/// `base - (length - 1)`. The out-of-domain case is zero. The result is an
/// `int`, so the reference keeps the exact value beyond u128 saturation.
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

/// Saturated left fold in production order: start at one, multiply by `base`,
/// then by each decreasing factor. The complete domain is retained.
pub open spec fn saturated_arrangements_production_fold(base: nat, length: nat) -> int
    decreases length,
{
    if length == 0 {
        1
    } else if length > base {
        0
    } else {
        saturate_u128(
            saturated_arrangements_production_fold(base, ((length as int) - 1) as nat)
                * arrangements_factor(base, ((length as int) - 1) as nat),
        )
    }
}

proof fn lemma_arrangements_product_nonnegative(base: nat, length: nat)
    ensures
        arrangements_product(base, length) >= 0,
    decreases length,
{
    if length == 0 || length > base {
    } else {
        assert(length > 0);
        assert((length as int) - 1 >= 0);
        lemma_arrangements_product_nonnegative(
            base,
            ((length as int) - 1) as nat,
        );
        assert(arrangements_factor(base, ((length as int) - 1) as nat) > 0);
        assert(arrangements_product(base, length)
            == arrangements_product(
                base,
                ((length as int) - 1) as nat,
            ) * arrangements_factor(base, ((length as int) - 1) as nat));
        assert(arrangements_product(base, length) >= 0) by (nonlinear_arith)
            requires
                arrangements_product(
                    base,
                    ((length as int) - 1) as nat,
                ) >= 0,
                arrangements_factor(base, ((length as int) - 1) as nat) > 0,
        ;
    }
}

/// The production-order saturated fold equals saturation of the exact
/// arrangements product for every natural pair, including all u128 inputs.
/// This covers length zero, base zero/one, `length > base`, and overflow
/// without restricting either input.
pub proof fn lemma_arrangements_fold_matches_product(base: nat, length: nat)
    ensures
        saturated_arrangements_production_fold(base, length)
            == saturate_u128(arrangements_product(base, length)),
    decreases length,
{
    if length == 0 {
        assert(arrangements_product(base, length) == 1);
        assert(saturated_arrangements_production_fold(base, length) == 1);
        assert(saturate_u128(1) == 1);
    } else if length > base {
        assert(arrangements_product(base, length) == 0);
        assert(saturated_arrangements_production_fold(base, length) == 0);
        assert(saturate_u128(0) == 0);
    } else {
        assert(length > 0);
        assert((length as int) - 1 >= 0);
        lemma_arrangements_product_nonnegative(
            base,
            ((length as int) - 1) as nat,
        );
        lemma_arrangements_fold_matches_product(
            base,
            ((length as int) - 1) as nat,
        );
        assert(arrangements_factor(base, ((length as int) - 1) as nat) > 0);
        lemma_saturated_product_composition(
            arrangements_product(
                base,
                ((length as int) - 1) as nat,
            ),
            arrangements_factor(base, ((length as int) - 1) as nat),
        );
        assert(arrangements_product(base, length)
            == arrangements_product(
                base,
                ((length as int) - 1) as nat,
            ) * arrangements_factor(base, ((length as int) - 1) as nat));
        assert(saturated_arrangements_production_fold(base, length)
            == saturate_u128(
                saturated_arrangements_production_fold(
                    base,
                    ((length as int) - 1) as nat,
                ) * arrangements_factor(base, ((length as int) - 1) as nat),
            ));
    }
}

/// Instantiating the natural-number recurrence at any u128 pair preserves its
/// exact inputs and proves the full required machine-input domain.
pub proof fn lemma_u128_arrangements_fold_matches_product(base: u128, length: u128)
    ensures
        saturated_arrangements_production_fold(base as nat, length as nat)
            == saturate_u128(arrangements_product(base as nat, length as nat)),
{
    lemma_arrangements_fold_matches_product(base as nat, length as nat);
}

/// If the exact arrangements product exceeds u128, the full-domain fold
/// returns the saturation value. This records the overflow boundary directly.
pub proof fn lemma_arrangements_overflow_saturates(base: nat, length: nat)
    requires
        arrangements_product(base, length) > u128::MAX as int,
    ensures
        saturated_arrangements_production_fold(base, length) == u128::MAX as int,
{
    lemma_arrangements_fold_matches_product(base, length);
    assert(saturate_u128(arrangements_product(base, length)) == u128::MAX as int);
}

/// The Kani contract for the real Rust multiply helper, with its result also
/// related to the mathematical saturation used by the counting proof.
pub proof fn lemma_saturating_multiply_u128_contract(left: u128, right: u128)
    -> (product: u128)
    ensures
        product == left.saturating_mul(right),
{
    left.saturating_mul(right)
}

/// For every nonzero u8 divisor, both remainders are below 255, so their
/// product is less than 255*255 and fits in u128.
pub proof fn lemma_small_remainder_product_contract(
    left_remainder: u128,
    right_remainder: u128,
    divisor: u8,
) -> (product: u128)
    requires
        divisor > 0,
        divisor <= 255,
        (left_remainder as int) < divisor as int,
        (right_remainder as int) < divisor as int,
    ensures
        left_remainder.checked_mul(right_remainder) == Some(product),
        (product as int)
            == (left_remainder as int) * (right_remainder as int),
{
    lemma_saturated_u128_product_contract(left_remainder, right_remainder);
    assert((left_remainder as int) < 255);
    assert((right_remainder as int) < 255);
    assert(
        (left_remainder as int) * (right_remainder as int) < 65025
    ) by (nonlinear_arith)
        requires
            (left_remainder as int) < 255,
            (right_remainder as int) < 255,
            (left_remainder as int) >= 0,
            (right_remainder as int) >= 0,
    ;
    assert(
        (left_remainder as int) * (right_remainder as int) <= u128::MAX as int
    ) by (nonlinear_arith)
        requires
            (left_remainder as int) < 255,
            (right_remainder as int) < 255,
            (left_remainder as int) >= 0,
            (right_remainder as int) >= 0,
    ;
    assert(
        saturate_u128((left_remainder as int) * (right_remainder as int))
            == (left_remainder as int) * (right_remainder as int)
    );
    let product = left_remainder.checked_mul(right_remainder).unwrap();
    product
}

/// Nested saturated additions agree with saturating the exact nonnegative sum.
proof fn lemma_saturating_sum3(left: int, middle: int, right: int)
    requires
        left >= 0,
        middle >= 0,
        right >= 0,
    ensures
        saturating_add_int(
            saturating_add_int(saturate_u128(left), saturate_u128(middle)),
            saturate_u128(right),
        ) == saturate_u128(left + middle + right),
{
    let max = u128::MAX as int;
    if left > max {
        assert(saturate_u128(left) == max);
        assert(saturating_add_int(max, saturate_u128(middle)) == max);
        assert(saturating_add_int(max, saturate_u128(right)) == max);
        assert(saturate_u128(left + middle + right) == max);
    } else if middle > max {
        assert(saturate_u128(middle) == max);
        assert(saturating_add_int(saturate_u128(left), max) == max);
        assert(saturating_add_int(max, saturate_u128(right)) == max);
        assert(saturate_u128(left + middle + right) == max);
    } else if right > max {
        assert(saturate_u128(right) == max);
        if left + middle > max {
            assert(saturating_add_int(saturate_u128(left), saturate_u128(middle)) == max);
        } else {
            assert(saturating_add_int(saturate_u128(left), saturate_u128(middle)) == left + middle);
        }
        assert(saturating_add_int(
            saturating_add_int(saturate_u128(left), saturate_u128(middle)),
            max,
        ) == max);
        assert(saturate_u128(left + middle + right) == max);
    } else if left + middle > max {
        assert(saturating_add_int(left, middle) == max);
        assert(saturating_add_int(max, right) == max);
        assert(saturate_u128(left + middle + right) == max);
    } else if left + middle + right > max {
        assert(saturating_add_int(left, middle) == left + middle);
        assert(saturating_add_int(left + middle, right) == max);
        assert(saturate_u128(left + middle + right) == max);
    } else {
        assert(saturating_add_int(left, middle) == left + middle);
        assert(saturating_add_int(left + middle, right) == left + middle + right);
        assert(saturate_u128(left + middle + right) == left + middle + right);
    }
}

/// Ring identity used to expand one divide-first multiplication step.
proof fn lemma_multiply_divide_expansion(
    left: int,
    right: int,
    divisor: int,
    left_quotient: int,
    left_remainder: int,
    right_quotient: int,
    right_remainder: int,
    low_quotient: int,
    low_remainder: int,
)
    requires
        left == left_quotient * divisor + left_remainder,
        right == right_quotient * divisor + right_remainder,
        left_remainder * right_remainder == low_quotient * divisor + low_remainder,
    ensures
        left * right
            == divisor
                * (left * right_quotient + left_quotient * right_remainder + low_quotient)
                + low_remainder,
{
    lemma_mul_is_distributive_add(left, right_quotient * divisor, right_remainder);
    lemma_mul_is_distributive_add_other_way(
        left_quotient * divisor,
        left_remainder,
        right_quotient,
    );
    lemma_mul_is_distributive_add_other_way(
        left_quotient * divisor,
        left_remainder,
        right_remainder,
    );
    lemma_mul_is_associative(left, right_quotient, divisor);
    lemma_mul_is_associative(left_quotient, divisor, right_quotient);
    lemma_mul_is_associative(left_quotient, divisor, right_remainder);

    assert(left * right == left * (right_quotient * divisor + right_remainder))
        by (nonlinear_arith)
        requires
            right == right_quotient * divisor + right_remainder,
    ;
    assert(
        left * (right_quotient * divisor + right_remainder)
            == left * right_quotient * divisor + left * right_remainder
    );
    assert(
        left * right_quotient * divisor
            == (left_quotient * divisor + left_remainder) * right_quotient * divisor
    ) by (nonlinear_arith)
        requires
            left == left_quotient * divisor + left_remainder,
    ;
    assert(
        left * right_remainder
            == left_quotient * divisor * right_remainder
                + left_remainder * right_remainder
    ) by (nonlinear_arith)
        requires
            left == left_quotient * divisor + left_remainder,
    ;
    assert(
        (left_quotient * divisor + left_remainder) * right_quotient
            == left_quotient * divisor * right_quotient + left_remainder * right_quotient
    ) by (nonlinear_arith);
    assert(
        left_remainder * right_remainder
            == low_quotient * divisor + low_remainder
    );
    assert(
        left * right
            == divisor
                * (left * right_quotient + left_quotient * right_remainder + low_quotient)
                + low_remainder
    ) by (nonlinear_arith)
        requires
            left == left_quotient * divisor + left_remainder,
            right == right_quotient * divisor + right_remainder,
            left_remainder * right_remainder
                == low_quotient * divisor + low_remainder,
    ;
}

/// The exact mathematical predicate on the output of Rust's real
/// `saturated_recombine` helper. In its Kani contract, `checked_mul(...)
/// .unwrap_or(u128::MAX)` maps to `saturate_u128` and machine
/// `saturating_add` maps to `saturating_add_int` here. Kani proves the helper
/// body against this same predicate before the divide-first helper can stub it.
pub proof fn lemma_saturated_recombine_contract(
    left: u128,
    right_quotient: u128,
    left_quotient: u128,
    right_remainder: u128,
    low_quotient: u128,
) -> (value: int)
    ensures
        value
            == saturating_add_int(
                saturating_add_int(
                    saturate_u128((left as int) * (right_quotient as int)),
                    saturate_u128((left_quotient as int) * (right_remainder as int)),
                ),
                low_quotient as int,
            ),
{
    saturating_add_int(
        saturating_add_int(
            saturate_u128((left as int) * (right_quotient as int)),
            saturate_u128((left_quotient as int) * (right_remainder as int)),
        ),
        low_quotient as int,
    )
}

/// A checked multiply with a `u128::MAX` fallback is the mathematical
/// saturated product used by the Kani recombination postcondition.
pub proof fn lemma_checked_mul_or_max_is_saturated(left: u128, right: u128)
    ensures
        (left.checked_mul(right).unwrap_or(u128::MAX) as int)
            == saturate_u128((left as int) * (right as int)),
{
    match left.checked_mul(right) {
        Some(product) => {
            assert((product as int) == (left as int) * (right as int));
            assert((product as int) <= u128::MAX as int);
        }
        None => {
            assert((left as int) * (right as int) > u128::MAX as int);
        }
    }
}

/// Translate the exact Kani postcondition of `saturated_recombine` into the
/// mathematical sum predicate used by the full-width division theorem.
pub proof fn lemma_saturated_recombine_machine_contract(
    left: u128,
    right_quotient: u128,
    left_quotient: u128,
    right_remainder: u128,
    low_quotient: u128,
    value: u128,
)
    requires
        value
            == left
                .checked_mul(right_quotient)
                .unwrap_or(u128::MAX)
                .saturating_add(
                    left_quotient
                        .checked_mul(right_remainder)
                        .unwrap_or(u128::MAX),
                )
                .saturating_add(low_quotient),
    ensures
        (value as int)
            == saturating_add_int(
                saturating_add_int(
                    saturate_u128((left as int) * (right_quotient as int)),
                    saturate_u128((left_quotient as int) * (right_remainder as int)),
                ),
                low_quotient as int,
            ),
{
    lemma_checked_mul_or_max_is_saturated(left, right_quotient);
    lemma_checked_mul_or_max_is_saturated(left_quotient, right_remainder);
    lemma_saturating_sum3(
        (left as int) * (right_quotient as int),
        (left_quotient as int) * (right_remainder as int),
        low_quotient as int,
    );
}

/// Exact machine postcondition of the real Rust `saturated_recombine` helper.
/// The Kani assumption in that helper uses this clause verbatim; this theorem
/// supplies its full-width proof boundary before the mathematical translation
/// above is used by the multiply/divide composition.
pub proof fn lemma_saturated_recombine_machine_predicate(
    left: u128,
    right_quotient: u128,
    left_quotient: u128,
    right_remainder: u128,
    low_quotient: u128,
) -> (value: u128)
    ensures
        value
            == left
                .checked_mul(right_quotient)
                .unwrap_or(u128::MAX)
                .saturating_add(
                    left_quotient
                        .checked_mul(right_remainder)
                        .unwrap_or(u128::MAX),
                )
                .saturating_add(low_quotient),
{
    let high = left.checked_mul(right_quotient).unwrap_or(u128::MAX);
    let middle = left_quotient
        .checked_mul(right_remainder)
        .unwrap_or(u128::MAX);
    high.saturating_add(middle).saturating_add(low_quotient)
}

/// Construct the mathematical witness predicate ensured by the real Rust
/// helper from the three quotient/remainder pairs returned by division.
pub proof fn lemma_saturated_multiply_divide_contract(
    left: u128,
    right: u128,
    divisor: u8,
    left_quotient: u128,
    left_remainder: u128,
    right_quotient: u128,
    right_remainder: u128,
    low_product: u128,
    low_quotient: u128,
    low_remainder: u128,
) -> (value: int)
    requires
        divisor > 0,
        divisor <= 255,
        (left as int)
            == (left_quotient as int) * (divisor as int) + (left_remainder as int),
        (left_remainder as int) < divisor as int,
        (right as int)
            == (right_quotient as int) * (divisor as int) + (right_remainder as int),
        (right_remainder as int) < divisor as int,
        (low_product as int)
            == (left_remainder as int) * (right_remainder as int),
        (left_remainder as int) * (right_remainder as int)
            == (low_quotient as int) * (divisor as int) + (low_remainder as int),
        (low_remainder as int) < divisor as int,
    ensures
        (left as int)
            == (left_quotient as int) * (divisor as int) + (left_remainder as int),
        (left_remainder as int) < divisor as int,
        (right as int)
            == (right_quotient as int) * (divisor as int) + (right_remainder as int),
        (right_remainder as int) < divisor as int,
        (low_product as int)
            == (left_remainder as int) * (right_remainder as int),
        (left_remainder as int) * (right_remainder as int)
            == (low_quotient as int) * (divisor as int) + (low_remainder as int),
        (low_remainder as int) < divisor as int,
        value
            == saturating_add_int(
                saturating_add_int(
                    saturate_u128((left as int) * (right_quotient as int)),
                    saturate_u128((left_quotient as int) * (right_remainder as int)),
                ),
                low_quotient as int,
            ),
{
    saturating_add_int(
        saturating_add_int(
            saturate_u128((left as int) * (right_quotient as int)),
            saturate_u128((left_quotient as int) * (right_remainder as int)),
        ),
        low_quotient as int,
    )
}

/// The exact witness predicate ensured by the Rust helper implies saturated
/// `left * right / divisor`, including products wider than u128.
pub proof fn lemma_saturated_multiply_divide_witness_implies_value(
    left: u128,
    right: u128,
    divisor: u8,
    left_quotient: u128,
    left_remainder: u128,
    right_quotient: u128,
    right_remainder: u128,
    low_product: u128,
    low_quotient: u128,
    low_remainder: u128,
    value: u128,
)
    requires
        divisor > 0,
        divisor <= 255,
        (left as int)
            == (left_quotient as int) * (divisor as int) + (left_remainder as int),
        (left_remainder as int) < divisor as int,
        (right as int)
            == (right_quotient as int) * (divisor as int) + (right_remainder as int),
        (right_remainder as int) < divisor as int,
        (low_product as int)
            == (left_remainder as int) * (right_remainder as int),
        (left_remainder as int) * (right_remainder as int)
            == (low_quotient as int) * (divisor as int) + (low_remainder as int),
        (low_remainder as int) < divisor as int,
        (value as int)
            == saturating_add_int(
                saturating_add_int(
                    saturate_u128((left as int) * (right_quotient as int)),
                    saturate_u128((left_quotient as int) * (right_remainder as int)),
                ),
                low_quotient as int,
            ),
    ensures
        (value as int)
            == saturate_u128(((left as int) * (right as int)) / (divisor as int)),
{
    let d = divisor as int;
    let l = left as int;
    let r = right as int;
    let lq = left_quotient as int;
    let lr = left_remainder as int;
    let rq = right_quotient as int;
    let rr = right_remainder as int;
    let lowq = low_quotient as int;
    let lowr = low_remainder as int;
    let quotient = l * rq + lq * rr + lowq;
    assert(d > 0);
    lemma_multiply_divide_expansion(l, r, d, lq, lr, rq, rr, lowq, lowr);
    assert(l * r == d * quotient + lowr);

    lemma_fundamental_div_mod(l * r, d);
    lemma_mod_bound(l * r, d);
    lemma_division_pair_unique(l * r, d, quotient, lowr, (l * r) / d, (l * r) % d);
    assert(quotient == (l * r) / d);
    lemma_saturating_sum3(l * rq, lq * rr, lowq);
    assert(
        saturating_add_int(
            saturating_add_int(
                saturate_u128(l * rq),
                saturate_u128(lq * rr),
            ),
            lowq,
        ) == saturate_u128(quotient)
    );
}

/// Compose the nonzero Kani postconditions of the real Rust helper into the
/// full-width mathematical multiply/divide result. The quotient/remainder
/// clauses deliberately use the same native-pair predicates as
/// `lemma_u128_div_rem_pair_predicate`; the low-product clause is exactly the
/// checked-product ensures of `lemma_small_remainder_product_contract`; and
/// the value clause is the mathematical translation of the recombination
/// contract proved by `lemma_saturated_recombine_machine_contract`.
pub proof fn lemma_saturated_multiply_divide_kani_witness_implies_value(
    left: u128,
    right: u128,
    divisor: u8,
    left_quotient: u128,
    left_remainder: u128,
    right_quotient: u128,
    right_remainder: u128,
    low_product: u128,
    low_quotient: u128,
    low_remainder: u128,
    value: u128,
)
    requires
        divisor > 0,
        divisor <= 255,
        left_remainder < (divisor as u128),
        left_remainder <= left
            && left_quotient.checked_mul(divisor as u128)
                == left.checked_sub(left_remainder),
        right_remainder < (divisor as u128),
        right_remainder <= right
            && right_quotient.checked_mul(divisor as u128)
                == right.checked_sub(right_remainder),
        left_remainder.checked_mul(right_remainder) == Some(low_product),
        low_remainder < (divisor as u128),
        low_remainder <= low_product
            && low_quotient.checked_mul(divisor as u128)
                == low_product.checked_sub(low_remainder),
        value
            == left
                .checked_mul(right_quotient)
                .unwrap_or(u128::MAX)
                .saturating_add(
                    left_quotient
                        .checked_mul(right_remainder)
                        .unwrap_or(u128::MAX),
                )
                .saturating_add(low_quotient),
    ensures
        (value as int)
            == saturate_u128(((left as int) * (right as int)) / (divisor as int)),
{
    let d = divisor as u128;
    lemma_u128_machine_pair_is_division(left, d, left_quotient, left_remainder);
    lemma_u128_machine_pair_is_division(right, d, right_quotient, right_remainder);
    lemma_u128_machine_pair_is_division(
        low_product,
        d,
        low_quotient,
        low_remainder,
    );
    assert(left_quotient == left / d);
    assert(left_remainder == left % d);
    assert(right_quotient == right / d);
    assert(right_remainder == right % d);
    assert(low_quotient == low_product / d);
    assert(low_remainder == low_product % d);
    lemma_u128_div_rem_nonzero_divisor(left, d);
    lemma_u128_div_rem_nonzero_divisor(right, d);
    lemma_u128_div_rem_nonzero_divisor(low_product, d);
    assert(
        (left as int)
            == (left_quotient as int) * (divisor as int) + (left_remainder as int)
    );
    assert((left_remainder as int) < divisor as int);
    assert(
        (right as int)
            == (right_quotient as int) * (divisor as int) + (right_remainder as int)
    );
    assert((right_remainder as int) < divisor as int);
    assert((low_remainder as int) < divisor as int);

    let checked_product = lemma_small_remainder_product_contract(
        left_remainder,
        right_remainder,
        divisor,
    );
    assert(checked_product == low_product);
    assert(
        (low_product as int)
            == (left_remainder as int) * (right_remainder as int)
    );

    lemma_saturated_recombine_machine_contract(
        left,
        right_quotient,
        left_quotient,
        right_remainder,
        low_quotient,
        value,
    );
    lemma_saturated_multiply_divide_witness_implies_value(
        left,
        right,
        divisor,
        left_quotient,
        left_remainder,
        right_quotient,
        right_remainder,
        low_product,
        low_quotient,
        low_remainder,
        value,
    );
}

proof fn lemma_divides_mul_int(divisor: int, value: int, factor: int)
    requires
        divides_int(divisor, value),
    ensures
        divides_int(divisor, value * factor),
        divides_int(divisor, factor * value),
{
    lemma_fundamental_div_mod(value, divisor);
    assert(value == divisor * (value / divisor)) by (nonlinear_arith)
        requires
            value == divisor * (value / divisor) + value % divisor,
            value % divisor == 0,
    ;
    let quotient = value / divisor;
    let quotient_product = quotient * factor;
    lemma_mul_is_associative(divisor, quotient, factor);
    assert(value * factor == divisor * quotient_product);
    lemma_mul_is_commutative(factor, value);
    assert(factor * value == divisor * quotient_product);
    lemma_mod_multiples_basic(quotient_product, divisor);
    assert((value * factor) % divisor == (divisor * quotient_product) % divisor);
    assert((factor * value) % divisor == (divisor * quotient_product) % divisor);
}

proof fn lemma_divides_add_int(divisor: int, left: int, right: int)
    requires
        divides_int(divisor, left),
        divides_int(divisor, right),
    ensures
        divides_int(divisor, left + right),
{
    lemma_add_mod_noop(left, right, divisor);
    assert(0int % divisor == 0) by (compute);
}

proof fn lemma_divides_sub_int(divisor: int, left: int, right: int)
    requires
        divides_int(divisor, left),
        divides_int(divisor, right),
        left >= right,
    ensures
        divides_int(divisor, left - right),
{
    lemma_sub_mod_noop(left, right, divisor);
    assert(0int % divisor == 0) by (compute);
}

/// Uniqueness of a Euclidean quotient/remainder pair for mathematical ints.
pub proof fn lemma_division_pair_unique(
    value: int,
    divisor: int,
    q1: int,
    r1: int,
    q2: int,
    r2: int,
)
    requires
        divisor > 0,
        value == q1 * divisor + r1,
        0 <= r1 < divisor,
        value == q2 * divisor + r2,
        0 <= r2 < divisor,
    ensures
        q1 == q2,
        r1 == r2,
{
    assert(q1 == q2) by (nonlinear_arith)
        requires
            divisor > 0,
            value == q1 * divisor + r1,
            0 <= r1 < divisor,
            value == q2 * divisor + r2,
            0 <= r2 < divisor,
    ;
    assert(r1 == r2) by (nonlinear_arith)
        requires
            value == q1 * divisor + r1,
            value == q2 * divisor + r2,
            q1 == q2,
    ;
}

/// The exact Euclid common-divisor equivalence from a quotient/remainder pair.
pub proof fn lemma_euclid_pair_preserves_common_int(
    value: int,
    divisor: int,
    quotient: int,
    remainder: int,
)
    requires
        value >= 0,
        divisor > 0,
        value == quotient * divisor + remainder,
        0 <= remainder < divisor,
    ensures
        same_common_int(value, divisor, divisor, remainder),
{
    assert forall|candidate: int|
        #![trigger common_int(candidate, value, divisor)]
        #![trigger common_int(candidate, divisor, remainder)]
        common_int(candidate, value, divisor) <==> common_int(candidate, divisor, remainder)
    by
    {
        if common_int(candidate, value, divisor) {
            lemma_divides_mul_int(candidate, divisor, quotient);
            lemma_divides_sub_int(candidate, value, quotient * divisor);
        }
        if common_int(candidate, divisor, remainder) {
            lemma_divides_mul_int(candidate, divisor, quotient);
            lemma_divides_add_int(candidate, quotient * divisor, remainder);
        }
    }
}

/// Any machine-width pair satisfying Euclidean bounds is the unique native
/// u128 quotient/remainder pair for every nonzero u128 divisor.
/// `lemma_u128_div_rem_nonzero_divisor` supplies existence for the native pair;
/// `lemma_division_pair_unique` proves this arbitrary-pair characterization.
pub proof fn lemma_u128_division_pair_unique(
    value: u128,
    divisor: u128,
    quotient: u128,
    remainder: u128,
)
    requires
        divisor > 0,
        (remainder as int) < divisor as int,
        (value as int) == (quotient as int) * (divisor as int) + (remainder as int),
    ensures
        quotient == value / divisor,
        remainder == value % divisor,
{
    lemma_u128_div_rem_nonzero_divisor(value, divisor);
    lemma_division_pair_unique(
        value as int,
        divisor as int,
        quotient as int,
        remainder as int,
        (value / divisor) as int,
        (value % divisor) as int,
    );
}

/// Construct the native quotient/remainder pair. The Kani abstraction assumes
/// the two ensures clauses below for its arbitrary pair; the Verus theorem
/// establishes that those values are exactly the native operators.
pub proof fn lemma_u128_div_rem_pair_predicate(value: u128, divisor: u128)
    -> (pair: (u128, u128))
    requires
        divisor > 0,
    ensures
        pair.0 == value / divisor,
        pair.1 == value % divisor,
{
    lemma_u128_div_rem_nonzero_divisor(value, divisor);
    let quotient = value / divisor;
    let remainder = value % divisor;
    (quotient, remainder)
}

/// The real Kani division abstraction uses the machine reconstruction and
/// remainder bound below, avoiding native full-width division in CBMC. This
/// Verus theorem constructs the same pair over the full u128 domain; pair
/// uniqueness above connects it to native quotient/remainder.
pub proof fn lemma_u128_div_rem_machine_pair(value: u128, divisor: u128)
    -> (pair: (u128, u128))
    requires
        divisor > 0,
    ensures
        pair.1 < divisor,
        pair.1 <= value
            && pair.0.checked_mul(divisor) == value.checked_sub(pair.1),
{
    lemma_u128_div_rem_nonzero_divisor(value, divisor);
    let quotient = value / divisor;
    let remainder = value % divisor;
    assert(remainder < divisor);
    assert(remainder <= value);
    let product = quotient.checked_mul(divisor).unwrap();
    assert((product as int) == (quotient as int) * (divisor as int));
    assert(product == value.checked_sub(remainder).unwrap());
    assert((value as int) == (product as int) + (remainder as int));
    (quotient, remainder)
}

/// The machine reconstruction and range premises identify the native u128
/// quotient/remainder pair without putting `/` or `%` into Kani's bit-level
/// proof obligations.
pub proof fn lemma_u128_machine_pair_is_division(
    value: u128,
    divisor: u128,
    quotient: u128,
    remainder: u128,
)
    requires
        divisor > 0,
        remainder < divisor,
        remainder <= value,
        quotient.checked_mul(divisor) == value.checked_sub(remainder),
    ensures
        quotient == value / divisor,
        remainder == value % divisor,
{
    let product = quotient.checked_mul(divisor).unwrap();
    assert((product as int) == (quotient as int) * (divisor as int));
    assert(product == value.checked_sub(remainder).unwrap());
    assert((value as int) == (product as int) + (remainder as int));
    lemma_u128_division_pair_unique(value, divisor, quotient, remainder);
}

/// A valid quotient/remainder pair preserves every common divisor across a
/// Euclid step, without appealing to machine division in the theorem.
pub proof fn lemma_u128_euclid_pair_preserves_common(
    value: u128,
    divisor: u128,
    quotient: u128,
    remainder: u128,
)
    requires
        divisor > 0,
        (remainder as int) < divisor as int,
        (value as int) == (quotient as int) * (divisor as int) + (remainder as int),
    ensures
        same_common_int(
            value as int,
            divisor as int,
            divisor as int,
            remainder as int,
        ),
{
    lemma_u128_division_pair_unique(value, divisor, quotient, remainder);
    lemma_euclid_pair_preserves_common_int(
        value as int,
        divisor as int,
        quotient as int,
        remainder as int,
    );
}

proof fn lemma_divides_witness(d: nat, n: nat)
    requires
        divides(d, n),
    ensures
        n == d * (n / d),
{
    lemma_fundamental_div_mod(n as int, d as int);
}

proof fn lemma_divides_intro(d: nat, k: nat)
    requires
        d != 0,
    ensures
        divides(d, d * k),
{
    lemma_mod_multiples_basic(k as int, d as int);
    lemma_mul_is_commutative(d as int, k as int);
}

proof fn lemma_divides_add(d: nat, x: nat, y: nat)
    requires
        divides(d, x),
        divides(d, y),
    ensures
        divides(d, x + y),
{
    lemma_add_mod_noop(x as int, y as int, d as int);
    lemma_small_mod(0, d);
}

proof fn lemma_divides_sub(d: nat, x: nat, y: nat)
    requires
        divides(d, x),
        divides(d, y),
        x >= y,
    ensures
        divides(d, (x - y) as nat),
{
    lemma_sub_mod_noop(x as int, y as int, d as int);
    lemma_small_mod(0, d);
}

proof fn lemma_divides_le(d: nat, n: nat)
    requires
        divides(d, n),
        n != 0,
    ensures
        d <= n,
{
    lemma_mod_is_zero(n, d);
}

proof fn lemma_divides_mul(d: nat, x: nat, k: nat)
    requires
        divides(d, x),
    ensures
        divides(d, x * k),
        divides(d, k * x),
{
    lemma_divides_witness(d, x);
    let q = x / d;
    assert(x * k == d * (q * k)) by (nonlinear_arith)
        requires
            x == d * q,
    ;
    lemma_divides_intro(d, q * k);
    lemma_mul_is_commutative(x as int, k as int);
}

proof fn lemma_divides_antisym(a: nat, b: nat)
    requires
        divides(a, b),
        divides(b, a),
    ensures
        a == b,
{
    lemma_divides_le(a, b);
    lemma_divides_le(b, a);
}

/// A common divisor of `(a, b)` is exactly a common divisor of `(b, a % b)`.
pub proof fn lemma_euclid_preserves_common_divisors(a: nat, b: nat)
    requires
        b > 0,
    ensures
        same_common(a, b, b, a % b),
{
    assert forall|d: nat| #![trigger common(d, a, b)] #![trigger common(d, b, a % b)]
        common(d, a, b) <==> common(d, b, a % b) by
    {
        if common(d, a, b) {
            lemma_fundamental_div_mod(a as int, b as int);
            lemma_mod_bound(a as int, b as int);
            lemma_divides_mul(d, b, a / b);
            assert(a >= (a / b) * b) by (nonlinear_arith)
                requires
                    a == (a / b) * b + a % b,
                    a % b >= 0,
            ;
            lemma_divides_sub(d, a, (a / b) * b);
        }

        if common(d, b, a % b) {
            lemma_fundamental_div_mod(a as int, b as int);
            lemma_divides_mul(d, b, a / b);
            lemma_divides_add(d, (a / b) * b, a % b);
        }
    }
}

/// The gcd is common to its inputs.
pub proof fn lemma_gcd_common(a: nat, b: nat)
    requires
        a != 0 || b != 0,
    ensures
        common(gcd(a, b), a, b),
    decreases b,
{
    if b == 0 {
        lemma_mod_self_0(a as int);
        lemma_small_mod(0, a);
    } else {
        lemma_gcd_common(b, a % b);
        let g = gcd(b, a % b);
        lemma_fundamental_div_mod(a as int, b as int);
        lemma_divides_mul(g, b, a / b);
        lemma_divides_add(g, b * (a / b), a % b);
    }
}

/// Every common divisor divides the gcd.
pub proof fn lemma_gcd_greatest(a: nat, b: nat, d: nat)
    requires
        common(d, a, b),
    ensures
        divides(d, gcd(a, b)),
    decreases b,
{
    if b != 0 {
        lemma_fundamental_div_mod(a as int, b as int);
        lemma_divides_mul(d, b, a / b);
        lemma_divides_sub(d, a, b * (a / b));
        lemma_gcd_greatest(b, a % b, d);
    }
}

proof fn lemma_gcd_unique(a: nat, b: nat, g: nat)
    requires
        a != 0 || b != 0,
        common(g, a, b),
        forall|d: nat| #![trigger common(d, a, b)] common(d, a, b) ==> divides(d, g),
    ensures
        g == gcd(a, b),
{
    lemma_gcd_common(a, b);
    lemma_gcd_greatest(a, b, g);
    lemma_divides_antisym(g, gcd(a, b));
}

/// A common-divisor-preserving Euclid step preserves the gcd value.
pub proof fn lemma_gcd_preserved_by_euclid(a: nat, b: nat)
    requires
        b > 0,
    ensures
        gcd(a, b) == gcd(b, a % b),
{
    lemma_euclid_preserves_common_divisors(a, b);
    lemma_gcd_common(a, b);
    lemma_gcd_common(b, a % b);
    let g = gcd(a, b);
    assert(common(g, b, a % b));
    assert forall|d: nat| #![trigger common(d, b, a % b)] common(d, b, a % b)
        implies divides(d, g) by
    {
        assert(common(d, a, b));
        lemma_gcd_greatest(a, b, d);
    }
    lemma_gcd_unique(b, a % b, g);
}

/// Rust's full-width unsigned quotient and remainder match mathematical
/// Euclidean division for every u128 dividend and every nonzero u128 divisor.
pub proof fn lemma_u128_div_rem_nonzero_divisor(value: u128, divisor: u128)
    requires
        divisor > 0,
    ensures
        (value as int)
            == ((value / divisor) as int) * (divisor as int) + ((value % divisor) as int),
        0 <= ((value % divisor) as int) < (divisor as int),
        ((value / divisor) as nat) == (value as nat) / (divisor as nat),
        ((value % divisor) as nat) == (value as nat) % (divisor as nat),
{
    lemma_fundamental_div_mod(value as int, divisor as int);
    lemma_mod_bound(value as int, divisor as int);
    assert((value / divisor) as int == (value as int) / (divisor as int));
    assert((value % divisor) as int == (value as int) % (divisor as int));
    lemma_mul_is_commutative(divisor as int, (value as int) / (divisor as int));
    assert((value as int)
        == ((value as int) / (divisor as int)) * (divisor as int)
            + ((value as int) % (divisor as int)));
    assert((value as int)
        == ((value / divisor) as int) * (divisor as int) + ((value % divisor) as int))
        by (nonlinear_arith)
        requires
            (value as int)
                == ((value as int) / (divisor as int)) * (divisor as int)
                    + ((value as int) % (divisor as int)),
            (value / divisor) as int == (value as int) / (divisor as int),
            (value % divisor) as int == (value as int) % (divisor as int),
    ;
}

/// The machine u128 Euclid step preserves the mathematical gcd, even when
/// the dividend and nonzero divisor span the full u128 range.
pub proof fn lemma_u128_gcd_preserved_by_euclid(value: u128, divisor: u128)
    requires
        divisor > 0,
    ensures
        gcd(value as nat, divisor as nat)
            == gcd(divisor as nat, (value % divisor) as nat),
{
    lemma_u128_div_rem_nonzero_divisor(value, divisor);
    lemma_gcd_preserved_by_euclid(value as nat, divisor as nat);
    assert((value % divisor) as nat == (value as nat) % (divisor as nat));
}

} // verus!

fn main() {}
