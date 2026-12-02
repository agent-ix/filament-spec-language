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

#[cfg(verus_keep_ghost)]
fn main() {}
