// SPDX-License-Identifier: AGPL-3.0-or-later
//! Original Ready shares through one observed native due episode.

use super::*;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use ix_trace_rs::{implements, trace};

pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "dynamic_native_due_episode_keeps_original_denominators_and_b_last_one_sixth" => {
            dynamic_native_due_episode_keeps_original_denominators_and_b_last_one_sixth(scenario)
        }
        "dynamic_native_due_episode_rechecks_disable_reenable_before_each_positive_choice" => {
            dynamic_native_due_episode_rechecks_disable_reenable_before_each_positive_choice(
                scenario,
            )
        }
        _ => return false,
    }
    true
}

fn fraction(numerator: u64, denominator: u64) -> Rational {
    Rational::new(numerator.into(), denominator.into()).unwrap()
}

#[implements("FR-204-AC-20", "FR-196-AC-13")]
fn episode<'model, S: Scenario<'model>>(index: usize, scenario: &mut S) -> Vec<Planned> {
    let (request, claim, _) = scenario.fixture(index);
    let system = ModelSystem::new(request).expect("the system admits");
    let timed = TimedSystem::for_subject(&system, &claim.subject()).unwrap();
    let initial = timed
        .initial()
        .expect("the fixture initial domain constructs")
        .remove(0);
    let fire = timed.delay(&initial, &one()).unwrap().unwrap();
    let cancel = Cancel::new();
    let mut builder = configured(
        &system,
        timed,
        claim,
        &ExactProbLimits::default(),
        &cancel,
        Some(false),
        scenario.operations(),
    )
    .unwrap();
    let mut state = DState {
        model: initial.discrete().clone(),
        clocks: builder
            .digital(initial.clocks())
            .unwrap_or_else(|_| panic!("initial clocks")),
        activation: None,
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let truths = match builder
        .truths_at(&mut state, 0, &[])
        .unwrap_or_else(|_| panic!("initial read"))
    {
        Ok(truths) => truths,
        Err(_) => panic!("the original constant P is defined"),
    };
    let key = builder
        .key_of(&state, 0, None, None)
        .unwrap_or_else(|_| panic!("initial native key"));
    let at = builder
        .intern(
            Target {
                key,
                state,
                truths,
                resolution: None,
                trace_step: None,
            },
            None,
            None,
            0,
        )
        .unwrap_or_else(|_| panic!("original root"));
    let start = DState {
        model: fire.discrete().clone(),
        clocks: builder
            .digital(fire.clocks())
            .unwrap_or_else(|_| panic!("actual Fire clocks")),
        activation: None,
        corner: None,
        deadline: None,
        tail: Tail::Running,
        tied: Vec::new(),
        residual: None,
        window: None,
    };
    let local = builder
        .local(&start.model)
        .unwrap_or_else(|_| panic!("original Fire local"));
    let enabled = builder
        .enabled(&local, &start.model, &start.clocks)
        .unwrap_or_else(|_| panic!("complete native Fire"));
    let original: Vec<_> = enabled
        .iter()
        .map(|choice| choice.identity.clone())
        .collect();
    let due: Vec<_> = original
        .iter()
        .filter(|identity| !identity.operation.contains("Call/later"))
        .cloned()
        .collect();
    let representative = due.first().unwrap();
    let elapsed = builder.scale;
    let mut planned = Vec::new();
    builder
        .chain_edges(
            DueSource::new(at, &start, &original),
            TieOrder {
                identities: &due,
                factors: &[],
            },
            &one(),
            (one(), false, elapsed, representative),
            None,
            &mut planned,
        )
        .unwrap_or_else(|_| panic!("one original due episode"));
    planned
}

#[trace("FR-204-AC-20", "FR-196-AC-13", "FR-202-AC-25")]
fn dynamic_native_due_episode_keeps_original_denominators_and_b_last_one_sixth<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for outside in 0..2 {
        let mut distributions = Vec::new();
        for claim_index in 0..2 {
            let planned = episode(outside * 2 + claim_index, scenario);
            assert_eq!(
                planned.len(),
                5,
                "B first, each A then B, and both A orders before B"
            );
            assert_eq!(
                planned
                    .iter()
                    .fold(zero(), |mass, edge| mass.add(&edge.probability)),
                one()
            );
            let mut b_last = zero();
            let mut distribution = Vec::new();
            for edge in &planned {
                let taken = edge.step.as_ref().expect("actual complete native history");
                assert!(edge.target.state.tied.is_empty());
                assert!(
                    taken.choice_source.is_none(),
                    "Given workload choice is automatic"
                );
                let product = taken
                    .chain
                    .iter()
                    .fold(one(), |mass, hop| mass.mul(&hop.probability));
                assert_eq!(product, edge.probability);
                assert_eq!(taken.chain[0].elapsed_ticks, 1);
                assert!(taken.chain[1..].iter().all(|hop| hop.elapsed_ticks == 0));
                if taken.chain.len() == 1 {
                    assert!(taken.chain[0].action.operation.contains("Call/b"));
                    assert_eq!(edge.probability, fraction(1, 2));
                } else {
                    assert!(taken.chain[0].action.operation.contains("Call/a"));
                    assert_eq!(taken.chain[0].probability, fraction(1, 4));
                    assert_eq!(
                        taken.chain[1].probability,
                        if taken.chain.len() == 3 {
                            fraction(1, 3)
                        } else {
                            fraction(2, 3)
                        }
                    );
                    if taken.chain.len() == 3 {
                        assert!(taken.chain[1].action.operation.contains("Call/a"));
                        assert!(taken.chain[2].action.operation.contains("Call/b"));
                        assert_eq!(taken.chain[2].probability, one());
                        assert_eq!(edge.probability, fraction(1, 12));
                        b_last = b_last.add(&edge.probability);
                    } else {
                        assert!(taken.chain[1].action.operation.contains("Call/b"));
                        assert_eq!(edge.probability, fraction(1, 6));
                    }
                }
                distribution.push((taken.chain.len(), edge.probability.clone()));
            }
            assert_eq!(b_last, fraction(1, 6));
            distribution.sort();
            distributions.push(distribution);
        }
        assert_eq!(
            distributions[0], distributions[1],
            "zero-as-one and unit weights use the same original Ready counts"
        );
    }
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FR-196-AC-13")]
fn dynamic_native_due_episode_rechecks_disable_reenable_before_each_positive_choice<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let planned = episode(0, scenario);
    assert_eq!(
        planned.len(),
        3,
        "B first or C, then either original A, then re-enabled B"
    );
    assert_eq!(
        planned
            .iter()
            .fold(zero(), |mass, edge| mass.add(&edge.probability)),
        one()
    );
    let mut c_first = 0;
    let mut native_a = Vec::new();
    for edge in &planned {
        let taken = edge.step.as_ref().unwrap();
        assert_eq!(taken.probability, edge.probability);
        assert_eq!(
            taken
                .chain
                .iter()
                .fold(one(), |mass, hop| mass.mul(&hop.probability)),
            edge.probability,
            "one retained native history carries exactly its own mass"
        );
        if taken.chain[0].action.operation.contains("Call/b") {
            assert_eq!(taken.chain.len(), 1);
            assert_eq!(edge.probability, fraction(1, 2));
        } else {
            c_first += 1;
            native_a.push(&taken.chain[1].action);
            assert_eq!(taken.chain.len(), 3);
            assert!(taken.chain[0].action.operation.contains("Call/c"));
            assert!(taken.chain[1].action.operation.contains("Call/a"));
            assert!(taken.chain[2].action.operation.contains("Call/b"));
            assert_eq!(taken.chain[0].probability, fraction(1, 2));
            assert_eq!(taken.chain[1].probability, fraction(1, 2));
            assert_eq!(taken.chain[2].probability, one());
            assert_eq!(edge.probability, fraction(1, 4));
        }
    }
    assert_eq!(c_first, 2);
    assert_ne!(
        native_a[0], native_a[1],
        "both original A identities survive"
    );
}
