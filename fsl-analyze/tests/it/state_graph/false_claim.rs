// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-54 (state-graph evidence and trap replay): a trap
//! forged for a true `always possible` claim is not reproduced.

use fsl_eval::model_subject::ModelInstance;
use fsl_replay::{
    DisagreementCause, GraphEvidence, GraphReplaySettlement, ReplayLimits, StateGraphOutcome,
    TrapClosure,
};
use ix_trace_rs::trace;

use super::{no_samples, run, UNLIMITED};
use crate::graph_world::{game_world, CAN_STILL_WIN};

/// R-54: over the game `Start -(play)-> Mid -(win)-> Won` and
/// `Mid -(lose)-> Lost` (no `restart`), `Guarded` (the claim
/// `always possible { x.phase = 3 }` from the states with `x.phase != 2`)
/// is true.
///
/// Hand derivation: `Lost` (phase 2) is the only state from which phase 3 is
/// unreachable, and `from (x.phase != 2)` excludes it; `Start` and `Mid`
/// reach `Won` (phase 3), so every state in scope can still win. The false
/// neighbour `CanStillWin` (the same claim with no `from`) is trapped at
/// `Lost` by the stem `play, lose`. That trap is the honest evidence for
/// `CanStillWin`; offered as the evidence of `Guarded`, replay recomputes
/// the closure from the stem's end, finds the trap state outside `Guarded`'s
/// `from` scope (and the target reachable from the states in it), and does
/// not reproduce it: the settlement is `Inconclusive` with the disagreement
/// `Verdicts`. Analysis of `Guarded` holds, never a refutation.
#[trace("FR-1051-AC-16")]
#[test]
fn r54_a_trap_forged_for_a_true_always_possible_claim_is_not_reproduced() {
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
    let world = game_world(false, false, &claims);
    let mut result = run(
        world.request(
            &["g"],
            vec![world.item("Guarded"), world.item("CanStillWin")],
            no_samples(),
        ),
        &mut graph_output_owner,
    );
    assert!(
        matches!(result.items[0][0].outcome, StateGraphOutcome::Holds { .. }),
        "analysis holds the true claim: {:?}",
        result.items[0][0].outcome
    );
    let StateGraphOutcome::Trapped { stem } = &result.items[1][0].outcome else {
        panic!("the false neighbour is trapped");
    };
    let over = ModelInstance {
        population: world.subject(&["g"], UNLIMITED).simulation.universes[0]
            .population
            .clone(),
        key: "g".to_owned(),
    };
    let replay = world
        .replay_evidence(
            world.claim("Guarded"),
            GraphEvidence::Trap {
                stem: stem.clone(),
                closure: TrapClosure::StateGraph,
                over: vec![over],
            },
            &["g"],
            ReplayLimits::default(),
            &mut graph_output_owner,
        )
        .expect("the trap's stem is a real path of the game");
    assert!(
        matches!(
            replay.settlement,
            GraphReplaySettlement::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{:?}",
        replay.settlement
    );
}
