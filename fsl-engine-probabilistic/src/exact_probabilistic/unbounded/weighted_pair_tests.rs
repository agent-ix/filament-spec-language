// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::item::fixture::item;
use crate::exact_probabilistic::ProbKey;
use ix_trace_rs::trace;

fn ratio(numerator: i64, denominator: i64) -> Q {
    item()
        .small(numerator, denominator)
        .expect("nonzero denominator")
}

fn one() -> Q {
    item().one().expect("one")
}

fn zero() -> Q {
    item().zero().expect("zero")
}

fn key(id: u8) -> ProbKey {
    ProbKey {
        binding: None,
        activation_binding: None,
        model: vec![id],
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    }
}

fn step(from: usize, to: usize, action: u8, weight: i64) -> ProbEdge {
    ProbEdge {
        from: ProbStateId(from),
        choice: ProductAction::PostState(Box::new(key(action))),
        action: None,
        draw: None,
        to: ProbStateId(to),
        probability: one(),
        elapsed: zero(),
        rewards: item()
            .boxed(vec![(
                crate::exact_probabilistic::item::fixture::identifier(&item(), "R"),
                Value::Integer(Integer::from(weight)),
            )])
            .expect("rewards"),
    }
}

fn branch(from: usize, to: usize, action: u8, weight: i64) -> ProbEdge {
    let mut edge = step(from, to, action, weight);
    edge.probability = ratio(1, 2);
    edge
}

fn product(edges: Vec<ProbEdge>) -> ProbProduct {
    let count = edges
        .iter()
        .map(|edge| edge.from.index().max(edge.to.index()) + 1)
        .max()
        .expect("nonempty finite graph");
    ProbProduct {
        states: (0..count)
            .map(|id| key(u8::try_from(id).expect("small state id")))
            .collect(),
        kind: ProductKind::Mdp,
        edges,
        initial: vec![(0, None, ProbStateId(0))],
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    }
}

fn solve(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
) -> LongRunResult {
    decide_long_run_mdp(
        product,
        predicate,
        Some("R"),
        objective,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("finite weighted component has exact pairs")
}

/// Check the emitted primary pair against the original true-weight actions.
/// In these fixtures the sole MEC contains every state.
fn assert_primary(
    product: &ProbProduct,
    predicate: &[bool],
    objective: UnboundedObjective,
    result: &LongRunResult,
    positive_ratio: Q,
    combined_ratio: Q,
) {
    let evaluator = item();
    let count = product.states.len();
    assert_eq!(result.components.len(), 1);
    assert_eq!(result.gain_bias.len(), 1);
    assert_eq!(result.gain_bias[0].gain, positive_ratio);
    assert_eq!(result.components[0].rho, combined_ratio);
    assert_eq!(
        result.values,
        vec![ExtRational::Finite(combined_ratio); count]
    );
    let bias = &result.gain_bias[0].bias;
    assert_eq!(
        bias.iter().map(|(state, _)| *state).collect::<Vec<_>>(),
        (0..count).map(ProbStateId).collect::<Vec<_>>()
    );
    let policy = result
        .component_policy
        .as_ref()
        .expect("primary proof policy");
    let graph = Graph::new(product, &evaluator).expect("normalized actions");
    let mut reachable = vec![vec![false; count]; count];
    for state in 0..count {
        reachable[state][state] = true;
        let selected = policy[state].expect("every parent state has a proof action");
        let indicator = if predicate[state] { one() } else { zero() };
        let rate = evaluator.sub(&indicator, &positive_ratio).expect("rate");
        for (action, choice) in graph.choices[state].iter().enumerate() {
            let mut right = zero();
            for edge in &choice.edges {
                let weight = reward_value(edge, "R", &evaluator).expect("integer weight");
                let reward = evaluator.mul(&rate, &weight).expect("reward");
                let shifted = evaluator
                    .add(&reward, &bias[edge.to.index()].1)
                    .expect("shifted bias");
                let term = evaluator.mul(&edge.probability, &shifted).expect("term");
                right = evaluator.add(&right, &term).expect("right side");
                if action == selected {
                    reachable[state][edge.to.index()] = true;
                }
            }
            match objective {
                UnboundedObjective::Min => {
                    assert!(evaluator.le(&bias[state].1, &right).expect("compare"));
                }
                UnboundedObjective::Max => {
                    assert!(evaluator.ge(&bias[state].1, &right).expect("compare"));
                }
            }
            if action == selected {
                assert_eq!(
                    bias[state].1, right,
                    "primary policy must conserve at state {state}"
                );
            }
        }
    }
    for via in 0..count {
        for from in 0..count {
            for to in 0..count {
                let through = reachable[from][via] && reachable[via][to];
                reachable[from][to] |= through;
            }
        }
    }
    let positive_recurrent = (0..count).any(|state| {
        // A state belongs to a bottom class iff all states reachable from it
        // can return. A positive transient action cannot satisfy this check.
        (0..count).all(|next| !reachable[state][next] || reachable[next][state])
            && graph.choices[state][policy[state].expect("selected action")]
                .edges
                .iter()
                .any(|edge| {
                    !reward_value(edge, "R", &evaluator)
                        .expect("weight")
                        .is_zero()
                })
    });
    assert!(
        positive_recurrent,
        "primary policy needs recurrent positive weight"
    );
}

fn assert_zero(result: &LongRunResult, rho: Q, states: &[usize], witness: &[usize]) {
    assert_eq!(result.zero_weight.len(), 1);
    let pair = &result.zero_weight[0];
    assert_eq!(pair.component, result.components[0].states);
    assert_eq!(pair.gain_bias.gain, rho);
    assert_eq!(
        pair.gain_bias
            .bias
            .iter()
            .map(|(state, _)| state.index())
            .collect::<Vec<_>>(),
        states
    );
    assert_eq!(
        pair.policy
            .iter()
            .map(|(state, _)| state.index())
            .collect::<Vec<_>>(),
        witness
    );
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-33")]
#[test]
fn weighted_pair_two_loop_keeps_positive_attainment_and_separate_zero_extrema() {
    let product = product(vec![
        step(0, 0, 0, 0),
        step(0, 1, 1, 1),
        step(1, 1, 0, 0),
        step(1, 0, 1, 1),
    ]);
    for (objective, combined, witness) in [
        (UnboundedObjective::Min, zero(), 0),
        (UnboundedObjective::Max, one(), 1),
    ] {
        let result = solve(&product, &[false, true], objective);
        assert_primary(
            &product,
            &[false, true],
            objective,
            &result,
            ratio(1, 2),
            combined.clone(),
        );
        assert_zero(&result, combined, &[0, 1], &[witness]);
        assert_eq!(result.component_policy.as_ref().expect("proof")[0], Some(1));
        assert_eq!(result.component_policy.as_ref().expect("proof")[1], Some(1));
        assert_eq!(
            result.policy.as_ref().expect("attaining scheduler")[witness],
            Some(0)
        );
    }
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-46")]
#[test]
fn weighted_pair_split_zero_uses_the_subcomponent_stationary_fraction() {
    let product = product(vec![
        branch(0, 0, 0, 0),
        branch(0, 1, 0, 0),
        step(1, 0, 0, 0),
        step(1, 2, 1, 1),
        step(2, 2, 0, 0),
        step(2, 0, 1, 1),
    ]);
    for (objective, combined, witness) in [
        (UnboundedObjective::Min, ratio(1, 3), vec![0, 1]),
        (UnboundedObjective::Max, one(), vec![2]),
    ] {
        let result = solve(&product, &[false, true, true], objective);
        assert_primary(
            &product,
            &[false, true, true],
            objective,
            &result,
            one(),
            combined.clone(),
        );
        assert_zero(&result, combined, &[0, 1, 2], &witness);
    }
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-47")]
#[test]
fn weighted_pair_positive_cycle_separates_one_third_from_zero_cycle_half() {
    let product = product(vec![
        step(0, 1, 0, 1),
        step(0, 2, 1, 0),
        step(1, 0, 0, 2),
        step(2, 0, 0, 0),
    ]);
    for (objective, combined) in [
        (UnboundedObjective::Min, ratio(1, 3)),
        (UnboundedObjective::Max, ratio(1, 2)),
    ] {
        let result = solve(&product, &[true, false, false], objective);
        assert_primary(
            &product,
            &[true, false, false],
            objective,
            &result,
            ratio(1, 3),
            combined,
        );
        assert_zero(&result, ratio(1, 2), &[0, 2], &[0, 2]);
        assert_eq!(
            result.component_policy.as_ref().expect("positive proof")[0],
            Some(0)
        );
        assert_eq!(
            result.zero_weight[0].policy,
            vec![(ProbStateId(0), 1), (ProbStateId(2), 0)]
        );
    }
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-47")]
#[test]
fn weighted_pair_via_c_covers_only_zero_subcomponents_in_the_auxiliary_pair() {
    let product = product(vec![
        step(0, 0, 0, 0),
        step(0, 2, 1, 1),
        step(1, 1, 0, 0),
        step(1, 2, 1, 1),
        step(2, 0, 0, 1),
        step(2, 1, 1, 1),
    ]);
    for (objective, positive, combined, witness) in [
        (UnboundedObjective::Min, zero(), zero(), 0),
        (UnboundedObjective::Max, ratio(1, 2), one(), 1),
    ] {
        let result = solve(&product, &[false, true, false], objective);
        assert_primary(
            &product,
            &[false, true, false],
            objective,
            &result,
            positive,
            combined.clone(),
        );
        assert_zero(&result, combined, &[0, 1], &[witness]);
    }
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-47")]
#[test]
fn weighted_pair_zero_exit_excludes_a_zero_only_transient_source() {
    let product = product(vec![
        step(0, 1, 0, 0),
        step(1, 2, 0, 1),
        step(2, 0, 0, 1),
        step(2, 2, 1, 0),
    ]);
    for (objective, combined) in [
        (UnboundedObjective::Min, ratio(1, 2)),
        (UnboundedObjective::Max, one()),
    ] {
        let result = solve(&product, &[false, false, true], objective);
        assert_primary(
            &product,
            &[false, false, true],
            objective,
            &result,
            ratio(1, 2),
            combined,
        );
        assert_zero(&result, one(), &[2], &[2]);
    }
}

#[trace("FR-199-AC-6", "FSpec-FR-412-AC-47")]
#[test]
fn weighted_pair_optimal_positive_class_keeps_transient_policy_actions_tight() {
    // The first positive unichain can use B's costly weight-2 route to A.
    // At rho=0 its ratio is optimal, but that route is slack for a Bellman
    // bias with h(B)=1. Reusing that policy with such a bias is invalid.
    let product = product(vec![
        step(0, 0, 0, 1),
        step(0, 1, 1, 1),
        step(1, 0, 0, 2),
        step(1, 0, 1, 1),
        step(1, 1, 2, 0),
    ]);
    let result = solve(&product, &[false, true], UnboundedObjective::Min);
    assert_primary(
        &product,
        &[false, true],
        UnboundedObjective::Min,
        &result,
        zero(),
        zero(),
    );
    assert_zero(&result, one(), &[1], &[1]);
    assert_eq!(
        result.component_policy.as_ref().expect("positive proof")[0],
        Some(0)
    );
}

#[trace("FR-199-AC-3", "FR-199-AC-4")]
#[test]
fn weighted_pair_all_zero_uses_unweighted_value_without_an_auxiliary_pair() {
    let product = product(vec![step(0, 1, 0, 0), step(1, 0, 0, 0)]);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = solve(&product, &[false, true], objective);
        assert_eq!(result.components.len(), 1);
        assert_eq!(result.components[0].rho, ratio(1, 2));
        assert_eq!(result.gain_bias[0].gain, ratio(1, 2));
        assert_eq!(result.values, vec![ExtRational::Finite(ratio(1, 2)); 2]);
        assert!(result.zero_weight.is_empty());
    }
}

#[trace("FR-199-AC-6")]
#[test]
fn weighted_pair_positive_only_has_no_auxiliary_zero_pair() {
    let product = product(vec![step(0, 1, 0, 1), step(1, 0, 0, 2)]);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = solve(&product, &[true, false], objective);
        assert_primary(
            &product,
            &[true, false],
            objective,
            &result,
            ratio(1, 3),
            ratio(1, 3),
        );
        assert!(result.zero_weight.is_empty());
    }
}
