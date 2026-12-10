// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! One verified Euclid remainder transition shared by GCD and Kani.

include!("work.rs");
include!("call.rs");

// Keep the shared Verus token tree stable under repeated rustfmt passes.
#[rustfmt::skip]
macro_rules! divide_gcd_factors_body {
    ($mode:ident, $before:ident, $value:ident, $other:ident) => {{
        domain_result!($mode, {
            domain_work!($mode, $before);
            let common = domain_call!(
                $mode,
                $before,
                greatest_common_divisor,
                greatest_common_divisor_with_work,
                [$value, $other]
            );
            if common == 0 {
                return domain_result!($mode, ($value, $other, common));
            }
            #[cfg(verus_keep_ghost)]
            proof! {
                assert($value > 0 || $other > 0) by {
                    if $value == 0 && $other == 0 {
                        assert(gcd_verus::euclidean_gcd($value as nat, $other as nat) == 0);
                        assert(common as nat == 0);
                    }
                }
                gcd_verus::euclidean_gcd_positive_if_input_positive($value as nat, $other as nat);
                gcd_verus::euclidean_gcd_divides_inputs($value as nat, $other as nat);
                assert(common as nat == gcd_verus::euclidean_gcd($value as nat, $other as nat));
                let value_quotient = choose|quotient: nat|
                    $value as nat == #[trigger] (common as nat * quotient);
                let other_quotient = choose|quotient: nat|
                    $other as nat == #[trigger] (common as nat * quotient);
                assert($value as nat == common as nat * value_quotient);
                assert($other as nat == common as nat * other_quotient);
                assert($value as int == (common as int) * (value_quotient as int));
                assert($other as int == (common as int) * (other_quotient as int));
                gcd_verus::u128_remainder_cast($value, common);
                lemma_mod_multiples_basic(value_quotient as int, common as int);
                lemma_mul_is_commutative(common as int, value_quotient as int);
                assert(($value as int) % (common as int) == 0);
                assert(($value % common) as int == 0);
                gcd_verus::u128_remainder_cast($other, common);
                lemma_mod_multiples_basic(other_quotient as int, common as int);
                lemma_mul_is_commutative(common as int, other_quotient as int);
                assert(($other as int) % (common as int) == 0);
                assert(($other % common) as int == 0);
            }
            #[cfg(any(kani, verus_keep_ghost))]
            assert!(common > 0 && $value % common == 0);
            let reduced_value = domain_call!(
                $mode,
                $before,
                exact_division_impl::divide_exact_u128,
                exact_division_impl::divide_exact_u128_with_work,
                [$value, common]
            );
            #[cfg(any(kani, verus_keep_ghost))]
            assert!(common > 0 && $other % common == 0);
            let reduced_other = domain_call!(
                $mode,
                $before,
                exact_division_impl::divide_exact_u128,
                exact_division_impl::divide_exact_u128_with_work,
                [$other, common]
            );
            #[cfg(verus_keep_ghost)]
            proof! {
                assert(reduced_value as int * common as int == $value as int);
                assert(reduced_other as int * common as int == $other as int);
                gcd_verus::normalized_factors_are_coprime(
                    $value,
                    $other,
                    reduced_value,
                    reduced_other,
                    common,
                );
            }
            (reduced_value, reduced_other, common)
        })
    }};
}

// Keep the shared Verus token tree stable under repeated rustfmt passes.
#[rustfmt::skip]
macro_rules! greatest_common_divisor_body {
    ($mode:ident, $before:ident, $initial_left:ident, $initial_right:ident) => {{
        domain_result!($mode, {
                domain_work!($mode, $before);
            let mut left = $initial_left;
            let mut right = $initial_right;
            #[cfg_attr(kani, kani::loop_invariant(left > 0 || right > 0))]
            #[cfg_attr(kani, kani::loop_decreases(right))]
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        gcd_verus::euclidean_gcd(left as nat, right as nat)
                            == gcd_verus::euclidean_gcd($initial_left as nat, $initial_right as nat),
                        gcd_verus::euclidean_gcd_int(left as int, right as int)
                            == gcd_verus::euclidean_gcd_int($initial_left as int, $initial_right as int),
                    decreases right,
                )
            )]
            while right != 0 {
                domain_work!($mode, $before);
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
        })
    }};
}

#[cfg(not(verus_keep_ghost))]
use super::exact_division_impl;
#[cfg(not(verus_keep_ghost))]
use ix_trace_rs::implements;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_mod_multiples_basic;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::mul::lemma_mul_is_commutative;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;
#[cfg(verus_keep_ghost)]
#[path = "exact_division.rs"]
mod exact_division_impl;
#[cfg(verus_keep_ghost)]
#[path = "gcd_verus.rs"]
pub(super) mod gcd_verus;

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
            == result as nat
            && gcd_verus::euclidean_gcd_int(initial_left as int, initial_right as int)
                == result as int,
    )
)]
pub(crate) fn greatest_common_divisor(initial_left: u128, initial_right: u128) -> u128 {
    greatest_common_divisor_body!(plain, no_admission, initial_left, initial_right)
}

#[cfg(not(verus_keep_ghost))]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn greatest_common_divisor_with_work<E>(
    initial_left: u128,
    initial_right: u128,
    before: &mut impl FnMut() -> Result<(), E>,
) -> Result<u128, E> {
    greatest_common_divisor_body!(funded, before, initial_left, initial_right)
}

/// Reduce one numerator by the GCD of the numerator and its recurrence divisor.
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-28"))]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result => ensures
        result.2 as nat == gcd_verus::euclidean_gcd(value as nat, other as nat)
            && result.2 as int == gcd_verus::euclidean_gcd_int(value as int, other as int)
            && (result.2 == 0 ==> result.0 == value && result.1 == other)
            && (result.2 > 0 ==> result.0 * result.2 == value
                && result.0 <= u128::MAX / result.2
                && result.1 * result.2 == other
                && result.1 <= u128::MAX / result.2
                && gcd_verus::euclidean_gcd_int(result.0 as int, result.1 as int) == 1),
    )
)]
pub(crate) fn divide_gcd_factors(value: u128, other: u128) -> (u128, u128, u128) {
    divide_gcd_factors_body!(plain, no_admission, value, other)
}

#[cfg(not(verus_keep_ghost))]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn divide_gcd_factors_with_work<E>(
    value: u128,
    other: u128,
    before: &mut impl FnMut() -> Result<(), E>,
) -> Result<(u128, u128, u128), E> {
    divide_gcd_factors_body!(funded, before, value, other)
}

#[cfg(verus_keep_ghost)]
fn main() {}
