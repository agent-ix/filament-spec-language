// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-1051-AC-16, route R-41 (hyper match witness): a match witness forged
//! for traces that are not matched is refused by the match rule.

use ix_trace_rs::trace;

use super::{
    checked_witness, non_interference, witness_refusal, witness_trace, MatchWitness,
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
            &witness(vec![a.clone(), witness_trace(&world, "b", [0, 0])])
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
