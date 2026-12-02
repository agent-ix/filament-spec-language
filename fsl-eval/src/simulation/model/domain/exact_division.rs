// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! Shared exact u128 division helper and its full-width contract.

#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(not(verus_keep_ghost))]
use ix_trace_rs::implements;
#[cfg(verus_keep_ghost)]
#[path = "gcd_verus.rs"]
mod gcd_cast_proofs;
#[cfg(verus_keep_ghost)]
#[path = "exact_division_verus.rs"]
mod exact_division_verus;

#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-28"))]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(quotient =>
        requires divisor > 0 && value % divisor == 0,
        ensures quotient * divisor == value
            && quotient <= u128::MAX / divisor,
    )
)]
pub(crate) fn divide_exact_u128(value: u128, divisor: u128) -> u128 {
    let quotient = value / divisor;
    #[cfg(kani)]
    {
        kani::assume(
            quotient * divisor == value
                && quotient <= u128::MAX / divisor,
        );
    }
    #[cfg(verus_keep_ghost)]
    proof! {
        exact_division_verus::divide_exact_u128_contract(value, divisor, quotient);
    }
    quotient
}

#[cfg(verus_keep_ghost)]
fn main() {}
