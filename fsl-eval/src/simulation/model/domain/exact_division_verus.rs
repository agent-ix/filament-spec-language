// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg(verus_keep_ghost)]
//! Full-width proof for the exact-division helper's contract.

use vstd::arithmetic::div_mod::{lemma_fundamental_div_mod, lemma_mod_pos_bound};
use vstd::prelude::*;

verus! {

pub proof fn divide_exact_u128_contract(value: u128, divisor: u128, quotient: u128)
    requires
        divisor > 0,
        value % divisor == 0,
        quotient == value / divisor,
    ensures
        quotient * divisor == value
            && quotient <= u128::MAX / divisor,
{
    super::gcd_cast_proofs::u128_division_cast(value, divisor);
    super::gcd_cast_proofs::u128_remainder_cast(value, divisor);

    let value_int = value as int;
    let divisor_int = divisor as int;
    let quotient_int = quotient as int;
    let remainder_int = (value % divisor) as int;
    assert(remainder_int == 0);
    lemma_fundamental_div_mod(value_int, divisor_int);
    assert(value_int == quotient_int * divisor_int + remainder_int);
    assert(quotient_int * divisor_int == value_int);

    let max_int = u128::MAX as int;
    let max_quotient_int = (u128::MAX / divisor) as int;
    let max_remainder_int = (u128::MAX % divisor) as int;
    lemma_fundamental_div_mod(max_int, divisor_int);
    lemma_mod_pos_bound(max_int, divisor_int);
    assert(max_int == max_quotient_int * divisor_int + max_remainder_int);
    assert(quotient_int <= max_quotient_int) by (nonlinear_arith)
        requires
            quotient_int >= 0,
            divisor_int > 0,
            value_int <= max_int,
            quotient_int * divisor_int == value_int,
            max_remainder_int >= 0,
            max_remainder_int < divisor_int,
            max_int == max_quotient_int * divisor_int + max_remainder_int,
    ;
    assert(quotient <= u128::MAX / divisor);
    assert(quotient * divisor == value);
}

}
