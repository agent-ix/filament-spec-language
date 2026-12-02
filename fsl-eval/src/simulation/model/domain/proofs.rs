// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the state-space counting helpers.

use super::{
    arrangements, arrangements_multiply_step, combinations, greatest_common_divisor_step,
    small_binomial,
};
use ix_trace_rs::trace;

/// FR-120-AC-28 / TC-1270: representative products beyond the output range
/// return the saturation sentinel.
#[trace("TC-1270", "FR-120-AC-28")]
#[kani::proof]
#[kani::unwind(4)]
fn arrangements_saturate_at_the_type_limit() {
    assert_eq!(arrangements(u128::MAX, 1), u128::MAX);
    assert_eq!(arrangements(u128::MAX, 2), u128::MAX);
}

/// FR-120-AC-28: the real arrangements step uses the full-width saturating
/// multiplication contract for arbitrary operands, including overflow.
#[trace("FR-120-AC-28")]
#[kani::proof]
fn arrangements_multiply_step_matches_saturating_multiply() {
    let current: u128 = kani::any();
    let factor: u128 = kani::any();
    assert_eq!(
        arrangements_multiply_step(current, factor),
        current.saturating_mul(factor)
    );
}

/// FR-120-AC-26 / FR-120-AC-28: the real GCD remainder helper is safe when
/// called with its nonzero-divisor precondition. Verus proves the exact tuple
/// postcondition and the separate mathematical GCD-preservation lemma.
#[trace("FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn greatest_common_divisor_step_is_safe_for_nonzero_right() {
    let left: u128 = kani::any();
    let right: u128 = kani::any();
    if right == 0 {
        return;
    }
    assert!(right > 0);
    let _ = greatest_common_divisor_step(left, right);
}

/// FR-120-AC-26 / FR-120-AC-28 / TC-1270: the closed-form small-count
/// combination path is panic-free for every pool and cardinality through 3.
#[trace("TC-1270", "FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn small_binomial_is_total_for_cardinalities_up_to_three() {
    let pool: u128 = kani::any();
    let count: u128 = kani::any();
    kani::assume(count <= 3);
    let _ = small_binomial(pool, count);
}

/// FR-120-AC-26 / FR-120-AC-28 / TC-1270: representative subset and multiset
/// counts beyond the output range return the saturation sentinel.
#[trace("TC-1270", "FR-120-AC-26", "FR-120-AC-28")]
#[kani::proof]
fn combinations_saturate_at_the_type_limit() {
    assert_eq!(combinations(u128::MAX, 2, false), u128::MAX);
    assert_eq!(combinations(u128::MAX - 1, 2, false), u128::MAX);
    assert_eq!(combinations(u128::MAX, 2, true), u128::MAX);
    assert_eq!(combinations(1, u128::MAX, true), 1);
}
