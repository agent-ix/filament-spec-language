// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, routes R-59 and R-60 (timed refinement trace, free-delay
//! refinement trace): a counterexample forged for a true timed refinement is
//! not reproduced by replay.

use fsl_analyze::zone_check::TimedSafetyOutcome;
use fsl_eval::simulation::Limits;
use fsl_replay::{
    open_systems, replay_free_delay_refinement_trace, DisagreementCause, RefinementFailure,
    RefinementTraceSettlement, TemporalCounterexample,
};
use ix_trace_rs::trace;

use super::{
    document, free_delay_world, refinement, refining, renamed_package, replay, safety,
    the_refinement, Refining, DENSE,
};

/// A timed concrete `M` (clock `x`, `send` enabled at `x >= 0`) refining a
/// timed abstract `A` whose `send` is guarded by `abstract_guard`.
fn guarded(abstract_guard: &str) -> Refining {
    let concrete = document(&["x"], &[("send", &["inflight"])]);
    let abstract_model = renamed_package(
        &document(&["y"], &[("send", &["inflight"])]),
        "test/abstract",
    );
    refining(
        &abstract_model,
        &concrete,
        &format!(
            "{DENSE}time A dense unit ms;\n\
             post ASend using v on A::Call::send {{ self.inflight }}\n\
             pre ASendable using v on A::Call::send {{ {abstract_guard} }}\n\
             pre MSend using v on M::Call::send {{ self.x >= 0 ms }}\n\
             post MSent using v on M::Call::send {{ self.inflight }}\n{}",
            refinement("self.inflight")
        ),
    )
    .unwrap_or_else(|refusals| panic!("{refusals:?}"))
}

/// The counterexample of the violated half of `world`, which must record an
/// abstract clock guard failure.
fn guard_counterexample(outcome: TimedSafetyOutcome<&'static str>) -> TemporalCounterexample {
    let TimedSafetyOutcome::Violated { counterexample, .. } = outcome else {
        panic!("the abstract clock guard refutes the refinement");
    };
    assert!(matches!(
        counterexample.refinement.as_ref(),
        Some(RefinementFailure::AbstractClockGuard { .. })
    ));
    *counterexample
}

/// R-59: the refinement with the abstract guard `y >= 0 ms` is true: the
/// concrete `send` is enabled at every time `x >= 0` and the abstract `send`
/// at every time `y >= 0`, so no concrete step is refused abstractly.
///
/// Hand derivation: with the guard `y >= 1 ms` the first concrete `send` at a
/// delay below 1 ms violates it, and EN-6 records that delay in the
/// counterexample (`AbstractClockGuard`). That counterexample is honest for
/// the guard `y >= 1`; forged for the guard `y >= 0` it names a clock guard
/// that is true at that delay. Replay re-executes the genuine prefix at its
/// exact delay, finds the guard `y >= 0` satisfied and does not reproduce the
/// failure: `Inconclusive` with the disagreement `Verdicts`. Analysis of the
/// true refinement holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r59_an_abstract_guard_failure_forged_for_a_true_timed_refinement_is_not_reproduced() {
    let forged = guard_counterexample(safety(&guarded("self.y >= 1 ms")));
    let true_world = guarded("self.y >= 0 ms");
    assert!(
        matches!(safety(&true_world), TimedSafetyOutcome::Holds { .. }),
        "the neighbour refinement holds"
    );
    let RefinementTraceSettlement::Inconclusive(cause) = replay(&true_world, &forged) else {
        panic!("the forged failure is not reproduced");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}

/// R-60: the free-delay refinement with the abstract guard `y >= 0 ms` is
/// true: an untimed concrete `send` is enabled whatever the delay, and the
/// abstract guard `y >= 0` holds at every delay.
///
/// Hand derivation: with the guard `y >= 1 ms` the zero-delay concrete `send`
/// violates it, and EN-6 records the failing free delay (below 1 ms) in the
/// counterexample. Forged for the guard `y >= 0` the same prefix is replayed
/// by the free-delay rules: the delay is admitted, the guard holds, and the
/// failure is not reproduced: `Inconclusive` with the disagreement
/// `Verdicts`. Analysis of the true refinement holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r60_a_guard_failure_forged_for_a_true_free_delay_refinement_is_not_reproduced() {
    let violated = free_delay_world("self.y >= 1 ms");
    let forged = guard_counterexample(safety_free(&violated));
    let true_world = free_delay_world("self.y >= 0 ms");
    assert!(
        matches!(safety_free(&true_world), TimedSafetyOutcome::Holds { .. }),
        "the neighbour refinement holds"
    );
    let refinement = the_refinement(&true_world);
    let systems = open_systems(
        refinement,
        &true_world.concrete_request(),
        &true_world.package,
        vec![true_world.abstract_initial.clone()],
    )
    .expect("the subjects open");
    let RefinementTraceSettlement::Inconclusive(cause) =
        replay_free_delay_refinement_trace(refinement, &systems, &forged, &Limits::default())
            .expect("the trace replays")
    else {
        panic!("the forged failure is not reproduced");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}

/// EN-6's free-delay safety half of `world`'s one refinement.
fn safety_free(world: &Refining) -> TimedSafetyOutcome<&'static str> {
    fsl_analyze::zone_check::check_free_delay_refinement(
        super::safety_request(world),
        &filament_exact::Cancel::new(),
    )
    .expect("the free-delay refinement is admitted")
    .safety
}
