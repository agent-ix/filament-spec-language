// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! One verified Euclid remainder transition shared by GCD and Kani.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use ix_trace_rs::implements;
#[cfg(verus_keep_ghost)]
#[path = "gcd_verus.rs"]
mod gcd_verus;

#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-26", "FR-120-AC-28"))]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(next =>
        requires right > 0,
        ensures next.0 == right && next.1 == left % right,
    )
)]
#[cfg_attr(kani, inline(never))]
pub(crate) fn greatest_common_divisor_step(left: u128, right: u128) -> (u128, u128) {
    let next = (right, left % right);
    #[cfg(kani)]
    {
        kani::assume(next.0 == right && next.1 == left % right);
    }
    next
}

/// The greatest common divisor, computed by the Euclidean remainder loop.
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-26", "FR-120-AC-28"))]
#[inline(always)]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result => ensures
        gcd_verus::euclidean_gcd(initial_left as nat, initial_right as nat)
            == result as nat,
    )
)]
pub(crate) fn greatest_common_divisor(initial_left: u128, initial_right: u128) -> u128 {
    let mut left = initial_left;
    let mut right = initial_right;
    #[cfg_attr(kani, kani::loop_invariant(left > 0 || right > 0))]
    #[cfg_attr(kani, kani::loop_decreases(right))]
    #[cfg_attr(
        verus_keep_ghost,
        verus_spec(
            invariant
                gcd_verus::euclidean_gcd(left as nat, right as nat)
                    == gcd_verus::euclidean_gcd(initial_left as nat, initial_right as nat),
            decreases right,
        )
    )]
    while right != 0 {
        assert!(right > 0);
        #[cfg(verus_keep_ghost)]
        let previous_left = left;
        #[cfg(verus_keep_ghost)]
        let previous_right = right;
        let next = greatest_common_divisor_step(left, right);
        left = next.0;
        right = next.1;
        #[cfg(verus_keep_ghost)]
        proof! {
            gcd_verus::gcd_remainder_step_preserves_gcd(
                previous_left,
                previous_right,
                next.0,
                next.1,
            );
            gcd_verus::euclidean_gcd_int_step_preserves_gcd(
                previous_left,
                previous_right,
                next.0,
                next.1,
            );
            assert(right < previous_right);
        }
    }
    left
}

#[cfg(verus_keep_ghost)]
fn main() {}
