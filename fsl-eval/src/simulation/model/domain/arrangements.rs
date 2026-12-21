// SPDX-License-Identifier: AGPL-3.0-or-later
#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! Shared arrangements implementation with Verus-only loop invariants.

include!("work.rs");

// Keep the shared Verus token tree stable under repeated rustfmt passes.
#[rustfmt::skip]
macro_rules! arrangements_body {
    ($mode:ident, $before:ident, $base:ident, $length:ident) => {{
        domain_result!($mode, {
                domain_work!($mode, $before);
            if $length > $base {
                return domain_result!($mode, 0);
            }
            let mut total = 1_u128;
            let mut step = 0_u128;
            let mut remaining = $length;
            #[cfg_attr(
                verus_keep_ghost,
                verus_spec(
                    invariant
                        step <= $length,
                        remaining == $length - step,
                        $length <= $base,
                        total as int
                        == verus_proofs::saturate_u128(
                            verus_proofs::arrangements_product($base as nat, step as nat),
                        ),
                    decreases remaining,
                )
            )]
            while remaining != 0 {
                domain_work!($mode, $before);
                let factor = $base - step;
                let previous_total = total;
                total = arrangements_multiply_step(previous_total, factor);
                #[cfg(verus_keep_ghost)]
                proof! {
                    verus_proofs::lemma_arrangements_prefix_step($base, step, previous_total, total);
                }
                if total == u128::MAX {
                    #[cfg(verus_keep_ghost)]
                    proof! {
                        verus_proofs::lemma_saturated_arrangements_suffix(
                            $base as nat,
                            $length as nat,
                            (step + 1) as nat,
                        );
                    }
                    return domain_result!($mode, total);
                }
                step += 1;
                remaining -= 1;
            }
            total
        })
    }};
}

#[cfg(not(verus_keep_ghost))]
use ix_trace_rs::implements;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

#[cfg(verus_keep_ghost)]
#[path = "verus_proofs.rs"]
mod verus_proofs;

/// The number of `length`-element sequences of distinct values drawn from
/// `base` values, P(`base`, `length`), saturating at `u128::MAX`; 0 when
/// `length` exceeds `base`.
///
/// The reference the funded [`arrangements_with_work`] is proved and tested
/// against.
#[cfg(any(test, kani, verus_keep_ghost))]
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-28"))]
#[inline(always)]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(result => ensures
        result as int
            == verus_proofs::saturate_u128(
                verus_proofs::arrangements_product(base as nat, length as nat),
            )
    )
)]
pub(crate) fn arrangements(base: u128, length: u128) -> u128 {
    arrangements_body!(plain, no_admission, base, length)
}

#[cfg(not(verus_keep_ghost))]
#[implements("FR-226-AC-13", "FR-226-AC-16")]
pub(crate) fn arrangements_with_work<E>(
    base: u128,
    length: u128,
    before: &mut impl FnMut() -> Result<(), E>,
) -> Result<u128, E> {
    arrangements_body!(funded, before, base, length)
}

/// One full-width saturating product in the arrangements recurrence.
#[cfg_attr(not(verus_keep_ghost), implements("FR-120-AC-28"))]
#[cfg_attr(kani, inline(never))]
#[cfg_attr(
    verus_keep_ghost,
    verus_spec(product => ensures
        product == current.saturating_mul(factor)
            && match current.checked_mul(factor) {
                Some(exact) => product == exact,
                None => product == u128::MAX,
            }
    )
)]
pub(crate) fn arrangements_multiply_step(current: u128, factor: u128) -> u128 {
    let product = current.saturating_mul(factor);
    #[cfg(kani)]
    {
        assert!(
            product == current.saturating_mul(factor)
                && match current.checked_mul(factor) {
                    Some(exact) => product == exact,
                    None => product == u128::MAX,
                }
        );
        kani::assume(
            product == current.saturating_mul(factor)
                && match current.checked_mul(factor) {
                    Some(exact) => product == exact,
                    None => product == u128::MAX,
                },
        );
    }
    product
}

#[cfg(verus_keep_ghost)]
fn main() {}
