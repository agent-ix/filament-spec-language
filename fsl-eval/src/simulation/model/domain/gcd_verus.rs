// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mathematical Euclid-step preservation lemma for the real GCD helper.

use vstd::prelude::*;
use vstd::calc;
use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_pos_bound};
use vstd::arithmetic::mul::{
    lemma_mul_is_associative, lemma_mul_is_commutative, lemma_mul_is_distributive_add,
    lemma_mul_is_distributive_sub, lemma_mul_is_distributive_sub_other_way,
};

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
