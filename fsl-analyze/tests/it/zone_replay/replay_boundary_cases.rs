// SPDX-License-Identifier: AGPL-3.0-or-later
//! Timed replay preserves exact delays and locates malformed evidence.

use super::*;

fn returned(world: &World) -> TemporalCounterexample {
    violated(claim(world, ZoneCheckLimits::default(), &Cancel::new()))
}

#[test]
fn a_timed_witness_requires_a_delay_on_each_transition() {
    let world = rpc(3);
    let witness = returned(&world);
    assert_eq!(operations(&witness), ["send", "timeout", "reply"]);
    for index in 0..witness.prefix.len() {
        let mut changed = witness.clone();
        changed.prefix[index].delay = None;
        let (refusal, code) = super::refusal(replay(&world, &changed));
        assert_eq!(
            refusal,
            ModelTraceRefusal::MissingDelay { step: Some(index) }
        );
        assert_eq!(code, Code::InvalidRuntimeInput);
    }
}

#[test]
fn a_legal_fractional_trace_without_a_violation_does_not_reproduce_the_claim() {
    let world = rpc(3);
    let mut witness = returned(&world);
    witness.prefix = walk(&world, &[("send", whole(0)), ("reply", exact(3, 2))]);
    assert_eq!(operations(&witness), ["send", "reply"]);
    assert_eq!(delays(&witness), [whole(0), exact(3, 2)]);
    let settlement = replay(&world, &witness).expect("the fractional trace is executable");
    assert!(
        matches!(
            settlement.observation(),
            ModelTraceObservation::Inconclusive(_)
        ),
        "reply before timeout leaves late false, so this is not a refutation: {settlement:?}"
    );
}

/// The timed reader derives the formula from each native claim; executable
/// delays and state keys alone do not turn a true formula into a refutation.
#[trace("FR-1051-AC-16")]
#[test]
fn timed_replay_rederives_the_native_claim_over_a_genuine_late_reply() {
    for (formula, refuted) in [
        ("always holds(not c.late)", true),
        ("eventually holds(c.late or not c.late)", false),
    ] {
        let world = crate::zone_search::rpc_claim(
            3, crate::zone_search::INFINITE,
            &format!("temporal P using inf over (c: M::Call) clock \"model-steps\" on origin {{ {formula} }}"),
        );
        let witness = payload(
            &world,
            walk(
                &world,
                &[
                    ("send", whole(0)),
                    ("timeout", whole(3)),
                    ("reply", whole(0)),
                ],
            ),
            CounterexampleKind::Formula,
            None,
        );
        assert_eq!(operations(&witness), ["send", "timeout", "reply"]);
        let replayed = replay(&world, &witness).expect("the native timed witness executes");
        if refuted {
            assert!(
                matches!(
                    replayed.observation(),
                    ModelTraceObservation::Reproduced {
                        value: ModelTraceValue::Truth(false),
                        ..
                    }
                ),
                "{replayed:?}"
            );
        } else {
            assert!(
                matches!(
                    replayed.observation(),
                    ModelTraceObservation::Inconclusive(
                        fsl_replay::DisagreementCause::Verdicts { .. }
                    )
                ),
                "{replayed:?}"
            );
        }
    }
}

#[trace("FR-237-AC-2")]
#[test]
fn rational_delays_on_opposite_sides_of_the_guard_name_distinct_refusals() {
    let world = rpc(3);
    let witness = returned(&world);
    let mut before = witness.clone();
    before.prefix[1].delay = Some(exact(2_999_999, 1_000_000));
    let (refusal, code) = super::refusal(replay(&world, &before));
    assert!(
        matches!(refusal, ModelTraceRefusal::GuardFails { step: 1, ref guards, .. } if guards == &["Timeout"]),
        "{refusal:?}"
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
    let mut after = witness;
    after.prefix[1].delay = Some(exact(3_000_001, 1_000_000));
    let (refusal, code) = super::refusal(replay(&world, &after));
    assert_eq!(
        refusal,
        ModelTraceRefusal::DelayNotAdmissible {
            step: Some(1),
            delay: exact(3_000_001, 1_000_000),
            bar: DelayBar::TimeInvariant("ServerDeadline".to_owned()),
        }
    );
    assert_eq!(code, Code::InvalidRuntimeInput);
}

#[test]
fn a_formula_witness_cannot_gain_a_final_delay_even_when_it_is_zero() {
    let world = rpc(3);
    let witness = returned(&world);
    assert_eq!(witness.kind, CounterexampleKind::Formula);
    assert!(witness.final_delay.is_none());
    for delay in [whole(0), exact(1, 2)] {
        let mut changed = witness.clone();
        changed.final_delay = Some(delay);
        let (refusal, code) = super::refusal(replay(&world, &changed));
        assert_eq!(refusal, ModelTraceRefusal::StrayFinalDelay);
        assert_eq!(code, Code::InvalidRuntimeInput);
    }
}
