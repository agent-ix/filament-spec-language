// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(verus_keep_ghost)]
//! Mathematical Euclid-step preservation lemma for the real GCD helper.

use vstd::arithmetic::div_mod::{
    lemma_fundamental_div_mod, lemma_mod_multiples_basic, lemma_mod_pos_bound,
};
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
    lemma_mul_is_distributive_sub, lemma_mul_is_distributive_sub_other_way,
};
use vstd::calc;
use vstd::prelude::*;

verus! {

pub open spec fn euclidean_gcd(left: nat, right: nat) -> nat
    decreases right,
{
    if right == 0 {
        left
    } else {
        euclidean_gcd(right, left % right)
    }
}

pub open spec fn euclidean_gcd_int(left: int, right: int) -> int
    decreases right,
{
    if right <= 0 {
        left
    } else {
        euclidean_gcd_int(right, left % right)
    }
}

pub open spec fn euclidean_gcd_int_bezout(left: int, right: int, x: int, y: int) -> bool {
    euclidean_gcd_int(left, right) == x * left + y * right
}

pub open spec fn int_divides(divisor: int, value: int) -> bool {
    exists|quotient: int| value == #[trigger] (divisor * quotient)
}

pub proof fn euclidean_gcd_int_has_bezout(left: int, right: int)
    requires left >= 0, right >= 0,
    ensures exists|x: int, y: int|
        #[trigger] euclidean_gcd_int_bezout(left, right, x, y),
    decreases right,
{
    if right == 0 {
        assert(euclidean_gcd_int_bezout(left, right, 1, 0));
    } else {
        let remainder = left % right;
        lemma_mod_pos_bound(left, right);
        euclidean_gcd_int_has_bezout(right, remainder);
        let (x, y) = choose|x: int, y: int|
            #[trigger] euclidean_gcd_int_bezout(right, remainder, x, y);
        let quotient = left / right;
        lemma_fundamental_div_mod(left, right);
        assert(euclidean_gcd_int(left, right)
            == euclidean_gcd_int(right, remainder));
        assert(euclidean_gcd_int(left, right) == x * right + y * remainder);
        assert(remainder == left - quotient * right);
        lemma_mul_is_distributive_sub(y, left, quotient * right);
        lemma_mul_is_associative(y, quotient, right);
        lemma_mul_is_distributive_sub_other_way(right, x, y * quotient);
        calc! {
            (==)
            euclidean_gcd_int(left, right); {
                assert(euclidean_gcd_int(left, right) == x * right + y * remainder);
            }
            x * right + y * remainder; {
                assert(remainder == left - quotient * right);
            }
            x * right + y * (left - quotient * right); {
                lemma_mul_is_distributive_sub(y, left, quotient * right);
            }
            x * right + (y * left - y * (quotient * right)); {
                lemma_mul_is_associative(y, quotient, right);
            }
            x * right + (y * left - (y * quotient) * right); {}
            y * left + (x * right - (y * quotient) * right); {
                lemma_mul_is_distributive_sub_other_way(right, x, y * quotient);
            }
            y * left + (x - y * quotient) * right;
        }
        assert(euclidean_gcd_int_bezout(left, right, y, x - y * quotient));
    }
}

pub proof fn euclidean_gcd_int_divides_inputs(left: int, right: int)
    requires left >= 0, right >= 0,
    ensures
        int_divides(euclidean_gcd_int(left, right), left),
        int_divides(euclidean_gcd_int(left, right), right),
    decreases right,
{
    let divisor = euclidean_gcd_int(left, right);
    if right == 0 {
        assert(divisor == left);
        assert(int_divides(divisor, left)) by {
            assert(left == divisor * 1);
        }
        assert(int_divides(divisor, right)) by {
            assert(right == divisor * 0);
        }
    } else {
        let remainder = left % right;
        lemma_mod_pos_bound(left, right);
        euclidean_gcd_int_divides_inputs(right, remainder);
        assert(divisor == euclidean_gcd_int(right, remainder));
        let right_quotient = choose|q: int|
            right == #[trigger] (divisor * q);
        let remainder_quotient = choose|q: int|
            remainder == #[trigger] (divisor * q);
        let quotient = left / right;
        lemma_fundamental_div_mod(left, right);
        lemma_mul_is_commutative(quotient, right);
        assert(left == quotient * right + remainder);
        let left_quotient = quotient * right_quotient + remainder_quotient;
        assert(int_divides(divisor, right)) by {
            assert(right == divisor * right_quotient);
        }
        assert(int_divides(divisor, remainder)) by {
            assert(remainder == divisor * remainder_quotient);
        }
        assert(int_divides(divisor, left)) by {
            assert(left == divisor * left_quotient) by (nonlinear_arith)
                requires
                    left == quotient * right + remainder,
                    right == divisor * right_quotient,
                    remainder == divisor * remainder_quotient,
                    left_quotient == quotient * right_quotient + remainder_quotient,
            ;
        }
    }
}

pub proof fn euclidean_gcd_int_positive_if_input_positive(left: int, right: int)
    requires left >= 0, right >= 0, left > 0 || right > 0,
    ensures euclidean_gcd_int(left, right) > 0,
    decreases right,
{
    if right == 0 {
        assert(left > 0);
        assert(euclidean_gcd_int(left, right) == left);
    } else {
        let remainder = left % right;
        lemma_mod_pos_bound(left, right);
        euclidean_gcd_int_positive_if_input_positive(right, remainder);
        assert(euclidean_gcd_int(left, right) == euclidean_gcd_int(right, remainder));
    }
}

pub proof fn normalized_factors_are_coprime(
    value: u128,
    other: u128,
    reduced_value: u128,
    reduced_other: u128,
    common: u128,
)
    requires
        common > 0,
        common as int == euclidean_gcd_int(value as int, other as int),
        value as int == (reduced_value as int) * (common as int),
        other as int == (reduced_other as int) * (common as int),
    ensures
        euclidean_gcd_int(reduced_value as int, reduced_other as int) == 1,
{
    let value_int = value as int;
    let other_int = other as int;
    let reduced_value_int = reduced_value as int;
    let reduced_other_int = reduced_other as int;
    let common_int = common as int;
    euclidean_gcd_int_has_bezout(value_int, other_int);
    let (x, y) = choose|x: int, y: int|
        #[trigger] euclidean_gcd_int_bezout(value_int, other_int, x, y);
    assert(common_int == x * value_int + y * other_int);
    let bezout_factor = x * reduced_value_int + y * reduced_other_int;
    assert(common_int == bezout_factor * common_int) by (nonlinear_arith)
        requires
            common_int == x * value_int + y * other_int,
            value_int == reduced_value_int * common_int,
            other_int == reduced_other_int * common_int,
            bezout_factor == x * reduced_value_int + y * reduced_other_int,
    ;
    assert(bezout_factor == 1) by (nonlinear_arith)
        requires common_int > 0, common_int == bezout_factor * common_int;

    let normalized_gcd = euclidean_gcd_int(reduced_value_int, reduced_other_int);
    assert(reduced_value_int > 0 || reduced_other_int > 0) by {
        if reduced_value_int == 0 && reduced_other_int == 0 {
            assert(value_int == 0);
            assert(other_int == 0);
            assert(euclidean_gcd_int(value_int, other_int) == 0);
            assert(common_int == 0);
            assert(false);
        }
    }
    euclidean_gcd_int_positive_if_input_positive(
        reduced_value_int,
        reduced_other_int,
    );
    euclidean_gcd_int_divides_inputs(reduced_value_int, reduced_other_int);
    let value_quotient = choose|q: int|
        reduced_value_int == #[trigger] (normalized_gcd * q);
    let other_quotient = choose|q: int|
        reduced_other_int == #[trigger] (normalized_gcd * q);
    let unit_quotient = x * value_quotient + y * other_quotient;
    assert(int_divides(normalized_gcd, 1)) by {
        assert(1 == normalized_gcd * unit_quotient) by (nonlinear_arith)
            requires
                bezout_factor == 1,
                bezout_factor == x * reduced_value_int + y * reduced_other_int,
                reduced_value_int == normalized_gcd * value_quotient,
                reduced_other_int == normalized_gcd * other_quotient,
                unit_quotient == x * value_quotient + y * other_quotient,
        ;
    }
    let unit_witness = choose|q: int|
        1 == #[trigger] (normalized_gcd * q);
    assert(unit_witness > 0) by (nonlinear_arith)
        requires normalized_gcd > 0, 1 == normalized_gcd * unit_witness;
    assert(normalized_gcd == 1) by (nonlinear_arith)
        requires
            normalized_gcd > 0,
            unit_witness > 0,
            1 == normalized_gcd * unit_witness,
    ;
}

pub proof fn coprime_cancels_divisibility(total: int, factor: int, divisor: int)
    requires
        total >= 0,
        factor >= 0,
        divisor > 0,
        euclidean_gcd_int(factor, divisor) == 1,
        int_divides(divisor, total * factor),
    ensures int_divides(divisor, total),
{
    euclidean_gcd_int_has_bezout(factor, divisor);
    let (factor_coefficient, divisor_coefficient) = choose|x: int, y: int|
        #[trigger] euclidean_gcd_int_bezout(factor, divisor, x, y);
    assert(1 == factor_coefficient * factor + divisor_coefficient * divisor);
    let product_quotient = choose|q: int|
        total * factor == #[trigger] (divisor * q);
    let total_quotient = factor_coefficient * product_quotient
        + divisor_coefficient * total;
    assert(int_divides(divisor, total)) by {
        assert(total == divisor * total_quotient) by (nonlinear_arith)
            requires
                1 == factor_coefficient * factor + divisor_coefficient * divisor,
                total * factor == divisor * product_quotient,
                total_quotient
                    == factor_coefficient * product_quotient
                        + divisor_coefficient * total,
        ;
    }
}

pub proof fn euclidean_gcd_int_multiple_equals_divisor(total: int, divisor: int)
    requires
        total >= 0,
        divisor > 0,
        int_divides(divisor, total),
    ensures euclidean_gcd_int(total, divisor) == divisor,
{
    let quotient = choose|q: int| total == #[trigger] (divisor * q);
    lemma_mul_is_commutative(divisor, quotient);
    lemma_mod_multiples_basic(quotient, divisor);
    assert(total % divisor == 0) by (nonlinear_arith)
        requires
            total == divisor * quotient,
            divisor * quotient == quotient * divisor,
            (quotient * divisor) % divisor == 0,
    ;
    assert(euclidean_gcd_int(total, divisor)
        == euclidean_gcd_int(divisor, total % divisor));
    assert(euclidean_gcd_int(divisor, total % divisor)
        == euclidean_gcd_int(divisor, 0));
    assert(euclidean_gcd_int(divisor, 0) == divisor);
}

pub proof fn u128_remainder_cast(left: u128, right: u128)
    requires right > 0,
    ensures (left % right) as int == (left as int) % (right as int),
{
}

pub proof fn u128_division_cast(left: u128, right: u128)
    requires right > 0,
    ensures (left / right) as int == (left as int) / (right as int),
{
    u128_remainder_cast(left, right);
    let quotient = left / right;
    let remainder = left % right;
    lemma_fundamental_div_mod(left as int, right as int);
    assert(left as int
        == (quotient as int) * (right as int) + (remainder as int));
}

pub proof fn euclidean_gcd_int_step_preserves_gcd(
    left: u128,
    right: u128,
    next_left: u128,
    next_right: u128,
)
    requires
        right > 0,
        next_left == right,
        next_right == left % right,
    ensures
        euclidean_gcd_int(left as int, right as int)
            == euclidean_gcd_int(next_left as int, next_right as int),
{
    u128_remainder_cast(left, right);
    assert(euclidean_gcd_int(left as int, right as int)
        == euclidean_gcd_int(right as int, (left as int) % (right as int)));
    assert(next_left as int == right as int);
    assert(next_right as int == (left as int) % (right as int));
}

pub open spec fn divides(divisor: nat, value: nat) -> bool {
    exists|quotient: nat| value == #[trigger] (divisor * quotient)
}

pub proof fn euclidean_gcd_divides_inputs(left: nat, right: nat)
    ensures
        divides(euclidean_gcd(left, right), left),
        divides(euclidean_gcd(left, right), right),
    decreases right,
{
    if right == 0 {
        assert(euclidean_gcd(left, right) == left);
        assert(divides(left, left)) by {
            assert(left == left * 1) by (nonlinear_arith);
        }
        assert(divides(left, 0)) by {
            assert(0 == left * 0) by (nonlinear_arith);
        }
    } else {
        let remainder = left % right;
        euclidean_gcd_divides_inputs(right, remainder);
        let divisor = euclidean_gcd(left, right);
        assert(divisor == euclidean_gcd(right, remainder));
        let right_quotient = choose|quotient: nat|
            right == #[trigger] (euclidean_gcd(right, remainder) * quotient);
        let remainder_quotient = choose|quotient: nat|
            remainder == #[trigger] (euclidean_gcd(right, remainder) * quotient);
        assert(right == divisor * right_quotient);
        assert(remainder == divisor * remainder_quotient);
        assert(right > 0);
        lemma_fundamental_div_mod(left as int, right as int);
        assert(left == (left / right) * right + remainder);
        let quotient = left / right;
        let left_factor = quotient * right_quotient;
        let left_quotient = left_factor + remainder_quotient;
        assert((left_factor as int)
            == (quotient as int) * (right_quotient as int));
        assert((right as int)
            == (divisor as int) * (right_quotient as int));
        calc! {
            (==)
            (divisor as int) * (left_factor as int); {}
            (divisor as int) * ((quotient as int) * (right_quotient as int)); {
                lemma_mul_is_associative(
                    divisor as int,
                    quotient as int,
                    right_quotient as int,
                );
            }
            ((divisor as int) * (quotient as int)) * (right_quotient as int); {
                lemma_mul_is_commutative(divisor as int, quotient as int);
            }
            ((quotient as int) * (divisor as int)) * (right_quotient as int); {
                lemma_mul_is_associative(
                    quotient as int,
                    divisor as int,
                    right_quotient as int,
                );
            }
            (quotient as int) * ((divisor as int) * (right_quotient as int)); {}
            (quotient as int) * (right as int);
        }
        assert(divisor * remainder_quotient == remainder);
        lemma_mul_is_distributive_add(
            divisor as int,
            left_factor as int,
            remainder_quotient as int,
        );
        assert((divisor as int) * (left_quotient as int)
            == (divisor as int) * (left_factor as int)
                + (divisor as int) * (remainder_quotient as int));
        assert(divisor * left_quotient == left);
    }
}

pub proof fn euclidean_gcd_positive_if_input_positive(left: nat, right: nat)
    requires left > 0 || right > 0,
    ensures euclidean_gcd(left, right) > 0,
    decreases right,
{
    if right == 0 {
        assert(left > 0);
        assert(euclidean_gcd(left, right) == left);
    } else {
        euclidean_gcd_positive_if_input_positive(right, left % right);
        assert(euclidean_gcd(left, right) == euclidean_gcd(right, left % right));
    }
}

pub proof fn gcd_remainder_step_preserves_gcd(
    left: u128,
    right: u128,
    next_left: u128,
    next_right: u128,
)
    requires
        right > 0,
        next_left == right,
        next_right == left % right,
    ensures
        euclidean_gcd(left as nat, right as nat)
            == euclidean_gcd(next_left as nat, next_right as nat),
{
    assert(euclidean_gcd(left as nat, right as nat)
        == euclidean_gcd(right as nat, (left as nat) % (right as nat)));
    assert(next_left as nat == right as nat);
    assert(next_right as nat == (left as nat) % (right as nat));
}

}
