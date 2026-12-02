// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-58 (refinement trace): a counterexample forged for
//! a true refinement is not reproduced by replay.

use fsl_eval::simulation::model::operation_identity_text;
use fsl_replay::{DisagreementCause, RefinementFailure, RefinementTraceSettlement};
use ix_trace_rs::trace;

use super::{cas, handmade, replay, walk};
use crate::refinement_fixture::{cas_refines_counter, key, World, CAS, UNLIMITED};

/// R-58: `CasRefinesCounter` is true: every `begin` and `retry` step of the
/// CAS counter stutters, and every `commit` of the abstract counter is one
/// `inc`.
///
/// Hand derivation: the walk is the honest first step of the concrete model,
/// `beginA` from the initial state (`value 0`, `busyA` false), which sets
/// `busyA` and `tmpA = value = 0` and leaves `value` at 0. The row maps
/// `Spec::Counter::value` from `self.value`, so the mapped abstract state is
/// 0 before and 0 after the step: a `stutter` step does not change it. The
/// forged counterexample records `StutterChanged { position: 1 }` for that
/// step. Replay re-executes the prefix (it is genuine), recomputes the mapped
/// values 0 and 0, finds the stutter unchanged and so does not reproduce the
/// failure: the settlement is `Inconclusive` with the disagreement
/// `Verdicts`, never a reproduction. Analysis of the true refinement holds.
#[trace("FR-1051-AC-16")]
#[test]
fn r58_a_stutter_failure_forged_for_a_true_refinement_is_not_reproduced() {
    let world = World::new(&cas_refines_counter());
    let subject = cas(&world);
    let system = world.concrete_system(UNLIMITED);
    let steps = walk(
        &system,
        &[operation_identity_text(&key(CAS, "Counter/beginA")).expect("a text")],
    );
    let mut forged = handmade(
        steps,
        0,
        false,
        RefinementFailure::StutterChanged { position: 1 },
    );
    forged.lasso = None;
    let RefinementTraceSettlement::Inconclusive(cause) =
        replay(&subject, &forged).expect("the trace replays")
    else {
        panic!("the forged failure is not reproduced");
    };
    assert!(
        matches!(cause, DisagreementCause::Verdicts { .. }),
        "{cause:?}"
    );
}
