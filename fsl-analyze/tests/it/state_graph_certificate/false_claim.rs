// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-32 (explicit state graph): a certificate forged
//! for a false `always possible` claim.

use fsl_replay::{CertificateRule, ModelCheckLimits, StateGraphOutcome};
use ix_trace_rs::trace;

use super::{check, copy_bound_reference, ranks_of, rejected, state_where, with_ranks};
use crate::graph_world::{game_world, CAN_STILL_WIN};
use crate::state_graph::{no_samples, run};

/// R-32: over the game `Start -(play)-> Mid -(win)-> Won` and
/// `Mid -(lose)-> Lost` (no `restart`), the claim
/// `always possible CanStillWin { x.phase = 3 }` is false.
///
/// Hand derivation: `Lost` (phase 2) has no outgoing step, so from it no
/// state with phase 3 is reachable; `always possible` needs every reachable
/// state to reach phase 3. The true neighbour `Guarded` (the same claim
/// `from (x.phase != 2)`) holds with ranks `Won` 0, `Mid` 1, `Start` 2. The
/// forged certificate is its closure of all four states with those ranks and
/// a rank of 1 for `Lost`, which is self-consistent on every state but
/// `Lost`: a rank of 1 needs a successor of rank 0, and `Lost` has none, so
/// the check rejects it `RankBroken` at `Lost`. The engine never proves the
/// claim.
#[trace("FR-1051-AC-16")]
#[test]
fn r32_a_rank_certificate_forged_for_a_state_that_cannot_win_is_rejected_rank_broken() {
    let graph_output_limits = fsl_analyze::analyze::AnalyzeLimits::published(
        fsl_analyze::analyze::DeadlineSupply::Unbounded,
    );
    let mut graph_output_owner =
        crate::analyze_cli_support::output_admission_for_limits(&graph_output_limits);

    let claims = format!(
        "{}{}",
        crate::state_graph_certificate::GUARDED,
        CAN_STILL_WIN
    );
    let game = game_world(false, false, &claims);
    let phase = |value| {
        state_where(&game, &["g"], |state| {
            game.value(state, "g", "phase") == value
        })
    };
    let analysed = run(
        game.request(
            &["g"],
            vec![game.item("Guarded"), game.item("CanStillWin")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    let StateGraphOutcome::Holds { certificate } = &analysed.items[0][0].outcome else {
        panic!(
            "the true neighbour holds: {:?}",
            analysed.items[0][0].outcome
        );
    };
    let false_claim = &analysed.items[1][0];
    assert!(
        !matches!(false_claim.outcome, StateGraphOutcome::Holds { .. }),
        "analysis never proves the false claim: {:?}",
        false_claim.outcome
    );
    let mut ranks = ranks_of(certificate);
    ranks.insert(phase(2), 1);
    let forged = with_ranks(certificate.closure.clone(), &ranks);
    crate::state_graph::assert_certificate_fields(
        &(check(
            &game,
            &["g"],
            "CanStillWin",
            copy_bound_reference(&false_claim.over),
            &forged,
            &ModelCheckLimits::default(),
        )),
        &(rejected(CertificateRule::RankBroken, phase(2))),
        &mut graph_output_owner,
    );
}
