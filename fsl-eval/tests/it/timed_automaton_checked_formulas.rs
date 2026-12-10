// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checked-formula automaton differential tests, run from the integration
//! boundary through the feature-gated internal test support.

use fsl_eval::automaton::{timed_claim_test_support, timed_window_test_support};
use ix_trace_rs::trace;

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn window_walks_match_the_recursive_bodies() {
    timed_window_test_support::window_walks_match_the_recursive_bodies();
}

#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn lowering_walks_match_the_recursive_bodies() {
    timed_claim_test_support::lowering_walks_match_the_recursive_bodies();
}
