// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-41 (hyper match witness): a match witness forged
//! for traces that are not matched is refused by the match rule.

use ix_trace_rs::trace;

use filament_exact::Cancel;
use fsl_eval::simulation::model::ModelSystem;
use fsl_eval::simulation::TransitionSystem;
use fsl_replay::{
    DisagreementCause, HyperOutcome, HyperStep, ModelCheckLimits, ModelTraceObservation,
};
use fsl_replay_base::test_support::{fixture_bounds, fixture_storage};

use super::{
    checked_witness, non_interference, refuted, take, witness_refusal, witness_trace, MatchWitness,
    MatchWitnessCheck, ModelTraceRefusal, Vault, World, EQUAL_INPUTS, STARTS,
};

/// R-41: over the secure vault, `NonInterference` at `v` matches two traces
/// when their inputs are equal at every joint step.
///
/// Hand derivation: `a` takes `step(0)` then `step(0)`; a witness whose `b`
/// takes `step(1)` then `step(0)` claims the pair matched, but at joint step
/// 1 the inputs are 0 and 1, which `EQUAL_INPUTS` does not equate. The true
/// matched pair (`b` taking 0 then 0) is accepted. The check refuses the
/// forged witness by the match rule, `HyperUnmatched` at joint 1, and does
/// not accept it.
#[trace("FR-1051-AC-16")]
#[test]
fn r41_a_match_witness_forged_for_unequal_inputs_is_refused_hyper_unmatched() {
    let world = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    let witness = |traces| MatchWitness {
        instance: vec![("v".to_owned(), "v".to_owned())],
        traces,
        loop_entry: 0,
    };
    let a = witness_trace(&world, "a", [0, 0]);
    assert!(matches!(
        checked_witness(
            &world,
            "v",
            &witness(vec![
                a.copy_within(fixture_bounds(), fixture_storage())
                    .expect("the fixture trace copies within storage"),
                witness_trace(&world, "b", [0, 0]),
            ])
        ),
        MatchWitnessCheck::Accepted
    ));
    let forged = witness(vec![a, witness_trace(&world, "b", [1, 0])]);
    let refused = witness_refusal(checked_witness(&world, "v", &forged));
    assert!(
        matches!(refused, ModelTraceRefusal::HyperUnmatched { joint: 1 }),
        "{refused:?}"
    );
}

/// R-55 (hyper trace tuple): over the secure vault, `NonInterference` at `v`
/// holds, and analysis proves it.
///
/// Hand derivation: the secure vault's output `l` does not depend on the
/// secret (R-41's matched pair, equal inputs at every joint step, is accepted
/// as matched), so two traces that take the same inputs keep equal `l` at
/// every position: the body is true at every joint position. The leaky vault's honest counterexample (lockstep
/// pair, loop entry 1) is the refutation of the false neighbour. Forged for
/// the secure vault, its two traces are replaced by the genuine secure traces
/// from `(0, 0)` taking `step(0)` then `step(0)` for both variables, in the
/// same lasso shape: every step re-executes and the loop closes, but the body
/// reads true, so replay does not reproduce a violation and settles
/// `Inconclusive` with the disagreement `Verdicts`, never `Reproduced`.
#[trace("FR-1051-AC-16")]
#[test]
fn r55_a_lockstep_tuple_forged_for_a_secure_vault_is_not_reproduced_verdicts() {
    let secure = World::new(
        Vault::Secure,
        false,
        &STARTS,
        &non_interference(EQUAL_INPUTS),
    );
    assert!(
        matches!(
            secure
                .run(ModelCheckLimits::default(), &Cancel::new())
                .expect("the run is not refused"),
            HyperOutcome::Holds { .. } | HyperOutcome::HoldsReduced { .. }
        ),
        "analysis proves the secure vault"
    );
    let mut forged = refuted(&super::leaky());
    let root = crate::route::TestRoot::new();
    let mut exec = root.exec();
    let system =
        ModelSystem::new(secure.subject().simulation, &mut exec).expect("the subject admits");
    let start = system
        .try_initial(&mut exec)
        .expect("the fixture native initial domain constructs")
        .into_iter()
        .next()
        .expect("the authored initial state");
    let (first, middle) = take(&secure, &start, 0);
    let (second, _) = take(&secure, &middle, 0);
    for trace in &mut forged.traces {
        trace.initial = 0;
        trace.steps = vec![
            HyperStep::Model(
                first
                    .copy_within(fixture_bounds(), fixture_storage())
                    .expect("the first step copies within storage"),
            ),
            HyperStep::Model(
                second
                    .copy_within(fixture_bounds(), fixture_storage())
                    .expect("the second step copies within storage"),
            ),
        ];
    }
    let settled = secure.replay(&forged).expect("the replay settles");
    assert!(
        matches!(
            settled.observation(),
            ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
        ),
        "{settled:?}"
    );
}

/// The same declaration name and genuine model steps do not authorize the
/// other checked owner's body: its equality of each trace with itself holds.
#[trace("FR-1051-AC-16")]
#[test]
fn a_same_named_foreign_body_does_not_refute_the_native_hyper_claim() {
    let foreign = super::leaky();
    let counterexample = refuted(&foreign);
    assert!(matches!(
        foreign
            .replay(&counterexample)
            .expect("the honest false claim replays")
            .observation(),
        ModelTraceObservation::Reproduced { .. }
    ));
    let body = non_interference(EQUAL_INPUTS).replace("v.l @ a = v.l @ b", "v.l @ a = v.l @ a");
    let native = World::new(Vault::Leaky, false, &STARTS, &body);
    assert!(matches!(
        native
            .run(ModelCheckLimits::default(), &Cancel::new())
            .expect("the native claim admits"),
        HyperOutcome::Holds { .. } | HyperOutcome::HoldsReduced { .. }
    ));
    assert!(matches!(
        native
            .replay(&counterexample)
            .expect("the same genuine model steps replay")
            .observation(),
        ModelTraceObservation::Inconclusive(DisagreementCause::Verdicts { .. })
    ));
}
