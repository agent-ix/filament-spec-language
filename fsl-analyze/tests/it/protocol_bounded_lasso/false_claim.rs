// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-51 (protocol trace): a lasso forged for a true
//! protocol claim is not reproduced by replay.

use ix_trace_rs::trace;

use super::{is_zero, CellV};

/// R-51 (protocol trace): the `P` protocol whose loop is only `fork` and
/// `join` counts no step, and `k.v` stays 0.
///
/// Hand derivation: `eventually[1,1] holds(k.v = 1)` is false, since no
/// position lies one counted step away and `v = 1` holds at none; EN-1
/// returns the zero-counted `fork`/`join` lasso as its refutation. The lasso
/// is a genuine fair run of the protocol. Forged for the true claim
/// `eventually[0,1] holds(k.v = 0)` (`v = 0` holds at position 0, distance 0,
/// so the interval is met), replay re-executes the lasso, evaluates the true
/// claim on it as true and does not reproduce a violation: `Inconclusive`
/// with the disagreement `Verdicts` whose replayed verdict is success.
#[trace("FR-1051-AC-16")]
#[test]
fn r51_a_lasso_forged_for_a_true_protocol_claim_is_not_reproduced_verdicts() {
    let (_, payload) = super::zero_counted_lasso();
    let true_claim = super::fork_join("eventually[0,1] holds(k.v = 0)");
    super::assert_clause_holds(super::replay(&true_claim, &CellV(is_zero), &payload));
}
