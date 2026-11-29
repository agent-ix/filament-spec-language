// SPDX-License-Identifier: AGPL-3.0-or-later
//! Kani proofs for the state-space counting helpers.

use super::{arrangements, combinations, small_binomial};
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
