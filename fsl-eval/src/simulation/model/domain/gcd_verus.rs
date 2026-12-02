// SPDX-License-Identifier: AGPL-3.0-or-later
//! Mathematical Euclid-step preservation lemma for the real GCD helper.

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
