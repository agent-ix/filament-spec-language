// SPDX-License-Identifier: AGPL-3.0-or-later
//! Verus contract for the real arrangements multiplication step.
//!
//! The ensures clause matches the Kani assumption at
//! `arrangements_multiply_step` exactly.

use vstd::prelude::*;

verus! {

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

fn main() {}
