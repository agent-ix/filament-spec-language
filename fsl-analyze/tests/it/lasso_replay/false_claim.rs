// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-49 (model trace replay, source route): a lasso
//! forged for a true claim is not reproduced.

use fsl_replay::{DisagreementCause, ModelCheckOutcome, ModelTraceSettlement};
use ix_trace_rs::trace;

use super::{found, is_three, replay_with, FORMULA};
use crate::liveness_support::{counter, is_zero};

/// R-49: over the `Counter` the one behaviour reaches 3 and stays there, so
/// `always eventually holds(c.value = 3)` is true.
///
/// Hand derivation: from some position on `value = 3` at every position, so
/// `value = 3` recurs. Read with the atom `value = 0` instead the same
/// formula is false (after position 0 the value is never 0 again), and EN-1
/// returns a lasso for it that loops at 3. That lasso is forged for the true
/// claim: replayed with the claim's own atom it is not reproduced, because
/// the formula holds on it, so the replay settles `Inconclusive` with the
/// disagreement `Verdicts`. Analysis of the true claim holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r49_a_lasso_forged_for_a_true_claim_is_not_reproduced_verdicts() {
    let fixture = counter(crate::counter::document(false), "", FORMULA);
    assert!(
        matches!(
            fixture.decide(is_three).expect("decided"),
            ModelCheckOutcome::Holds { .. }
        ),
        "the claim is true"
    );
    let forged = found(&fixture, is_zero);
    let settlement = replay_with(&fixture, forged, is_three)
        .expect("replays")
        .settlement;
    let ModelTraceSettlement::Inconclusive(cause) = settlement else {
        panic!("the forged lasso is not reproduced: {settlement:?}");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}
