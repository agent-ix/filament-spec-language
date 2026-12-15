// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact qualitative avoidance on unrestricted finite MDP products.

use filament_exact::{Cancel, Identifier, Integer, Rational, Value};
use fsl_analyze::exact_probabilistic::{
    build_product, decide_expected_reward, decide_long_run_mdp, decide_reachability,
    decide_reachability_threshold, ExactProbLimits, ExtRational, LongRunResult, MonitorVerdict,
    ProbBuild, ProbEdge, ProbKey, ProbProduct, ProductAction, ProductKind, UnboundedError,
    UnboundedObjective, UnboundedOutcome,
};
use ix_trace_rs::trace;

fn ratio(n: i64, d: i64) -> Rational {
    Rational::new(Integer::from(n), Integer::from(d)).expect("nonzero denominator")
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

fn edge(from: usize, to: usize, n: i64, d: i64, action: u8) -> (usize, usize, i64, i64, u8) {
    (from, to, n, d, action)
}

fn product(mut edges: Vec<(usize, usize, i64, i64, u8)>) -> ProbProduct {
    edges.sort_by_key(|edge| edge.0);
    let state_count = edges
        .iter()
        .map(|edge| edge.0.max(edge.1) + 1)
        .max()
        .expect("edges")
        .max(3);
    let mut product = ProbProduct {
        states: (0..state_count)
            .map(|id| key(u8::try_from(id).expect("small fixture")))
            .collect(),
        kind: ProductKind::Mdp,
        edges: Vec::new(),
        initial: Vec::new(),
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    };
    let ids = product.ids().collect::<Vec<_>>();
    product.initial.push((0, None, ids[0]));
    product.decided.push((ids[2], MonitorVerdict::Reject));
    product.edges = edges
        .into_iter()
        .map(|(from, to, n, d, action)| ProbEdge {
            from: ids[from],
            choice: ProductAction::PostState(Box::new(key(action))),
            action: None,
            draw: None,
            to: ids[to],
            probability: ratio(n, d),
            elapsed: ratio(0, 1),
            rewards: vec![(
                Identifier::new("cost").expect("identifier"),
                Value::Integer(Integer::zero()),
            )],
        })
        .collect();
    product
}

fn two_actions() -> ProbProduct {
    product(vec![
        edge(0, 0, 1, 3, 10),
        edge(0, 1, 1, 3, 10),
        edge(0, 2, 1, 3, 10),
        edge(0, 0, 1, 4, 11),
        edge(0, 1, 1, 2, 11),
        edge(0, 2, 1, 4, 11),
        edge(1, 1, 1, 1, 12),
    ])
}

fn value(product: &ProbProduct, objective: UnboundedObjective) -> ExtRational {
    decide_reachability(
        product,
        &[false, true, false],
        objective,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("normalized finite MDP")
    .values[0]
        .clone()
}

#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn two_actions_with_cyclic_positive_failure_keep_fractional_extrema() {
    let product = two_actions();
    let (ProductAction::PostState(first), ProductAction::PostState(second)) =
        (&product.edges[0].choice, &product.edges[3].choice)
    else {
        panic!("distinct action keys")
    };
    assert_ne!(first, second);
    assert_eq!(
        value(&product, UnboundedObjective::Min),
        ExtRational::Finite(ratio(1, 2))
    );
    assert_eq!(
        value(&product, UnboundedObjective::Max),
        ExtRational::Finite(ratio(2, 3))
    );
    let limits = ExactProbLimits {
        max_iterations: 3,
        ..ExactProbLimits::default()
    };
    let outcome = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Min,
        &ratio(1, 2),
        &limits,
        &Cancel::new(),
    )
    .expect("equality falls back to exact policy iteration");
    let UnboundedOutcome::Exact(result) = outcome else {
        panic!("expected exact equality: {outcome:?}")
    };
    assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
}

#[trace("TC-633", "FR-198-AC-4")]
#[test]
fn fractional_minimum_observes_policy_and_arithmetic_budgets() {
    let product = two_actions();
    let limits = ExactProbLimits {
        max_iterations: 3,
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    assert_eq!(
        decide_reachability_threshold(
            &product,
            &[false, true, false],
            UnboundedObjective::Min,
            &ratio(1, 2),
            &limits,
            &Cancel::new()
        ),
        Ok(UnboundedOutcome::Stopped(
            fsl_replay::ExactProbLimit::MaxPolicyIterations
        ))
    );
    let limits = ExactProbLimits {
        max_rational_bits: 0,
        ..ExactProbLimits::default()
    };
    assert_eq!(
        decide_reachability(
            &product,
            &[false, true, false],
            UnboundedObjective::Min,
            &limits,
            &Cancel::new()
        ),
        Err(UnboundedError::MaxRationalBits)
    );
}

#[trace("TC-633", "FR-198-AC-1")]
#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn avoidance_controls_preserve_target_absorption_and_scheduler_choices() {
    let cases = [
        // Failure is reachable only after visiting the target.
        (
            vec![edge(0, 1, 1, 1, 10), edge(1, 2, 1, 1, 11)],
            ratio(1, 1),
            ratio(1, 1),
        ),
        // A target leak without a positive failure edge reaches almost surely.
        (
            vec![
                edge(0, 0, 1, 2, 10),
                edge(0, 1, 1, 2, 10),
                edge(0, 2, 0, 1, 10),
                edge(1, 1, 1, 1, 11),
            ],
            ratio(1, 1),
            ratio(1, 1),
        ),
        // Safe looping and reaching the target are distinct scheduler actions.
        (
            vec![
                edge(0, 0, 1, 1, 10),
                edge(0, 1, 1, 1, 11),
                edge(1, 1, 1, 1, 12),
            ],
            ratio(0, 1),
            ratio(1, 1),
        ),
    ];
    for (edges, minimum, maximum) in cases {
        let product = product(edges);
        assert_eq!(
            value(&product, UnboundedObjective::Min),
            ExtRational::Finite(minimum)
        );
        assert_eq!(
            value(&product, UnboundedObjective::Max),
            ExtRational::Finite(maximum)
        );
    }
}

#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn acyclic_failure_sibling_does_not_require_other_successors_to_be_targets() {
    let product = product(vec![
        edge(0, 2, 1, 3, 10),
        edge(0, 3, 2, 3, 10),
        edge(3, 1, 1, 1, 11),
        edge(1, 1, 1, 1, 12),
    ]);
    let result = decide_reachability(
        &product,
        &[false, true, false, false],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("finite acyclic prefix");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(2, 3)));
}

#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn positive_nonreach_has_infinite_expected_until_even_with_zero_costs() {
    let mut product = two_actions();
    let qualitative_limits = ExactProbLimits {
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_expected_reward(
            &product,
            &[false, true, false],
            "cost",
            objective,
            &qualitative_limits,
            &Cancel::new(),
        )
        .expect("nonreach is decided qualitatively");
        assert_eq!(result.values[0], ExtRational::PlusInfinity);
        assert_eq!(result.values[1], ExtRational::Finite(ratio(0, 1)));
    }
    let mut proper = product.edges[1].clone();
    proper.probability = ratio(1, 1);
    proper.choice = ProductAction::PostState(Box::new(key(13)));
    product.edges.push(proper);
    product.edges.sort_by_key(|edge| edge.from);
    let result = decide_expected_reward(
        &product,
        &[false, true, false],
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("a proper zero-cost policy exists");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(0, 1)));
    let result = decide_expected_reward(
        &product,
        &[false, true, false],
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("the avoiding policy remains available");
    assert_eq!(result.values[0], ExtRational::PlusInfinity);
}

#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn target_leak_without_failure_keeps_expected_reward_finite() {
    let mut product = product(vec![
        edge(0, 0, 1, 2, 10),
        edge(0, 1, 1, 2, 10),
        edge(1, 1, 1, 1, 11),
    ]);
    for edge in product
        .edges
        .iter_mut()
        .filter(|edge| edge.from.index() == 0)
    {
        edge.rewards[0].1 = Value::Integer(Integer::one());
    }
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_expected_reward(
            &product,
            &[false, true, false],
            "cost",
            objective,
            &ExactProbLimits::default(),
            &Cancel::new(),
        )
        .expect("the target is reached almost surely with geometric mean time two");
        assert_eq!(result.values[0], ExtRational::Finite(ratio(2, 1)));
    }
}

#[trace("TC-631", "FR-196-AC-4")]
#[trace("TC-633", "FR-198-AC-1")]
#[test]
fn pending_post_state_resolutions_remain_scheduler_choices_after_the_draw() {
    let world = crate::prob_world::World::new(&crate::prob_world::health(
        "self.healthy = (pre(self.healthy) and not fault)",
        "true: 1, false: 1",
        true,
        "probabilistic Anyhow using ev on M over (n: M::Node) under every scheduler \
         on origin { probability >= 0.99 [ always[0,2] holds(n.healthy) ] }",
    ));
    let ProbBuild::Built(product) = build_product(
        world.request("Anyhow", fsl_replay::ModelCheckLimits::default()),
        &Cancel::new(),
        crate::prob_world::native_operations::NativeProbabilityOperations,
    )
    .expect("checked finite product") else {
        panic!("expected complete product")
    };
    let pending = product
        .ids()
        .find(|state| product.states[state.index()].pending.is_some())
        .expect("draw with unresolved post-state alternatives");
    let [first, second] = product.outgoing(pending) else {
        panic!("two post-state choices")
    };
    assert!(matches!(first.choice, ProductAction::PostState(_)));
    assert!(matches!(second.choice, ProductAction::PostState(_)));
    let (ProductAction::PostState(first_key), ProductAction::PostState(second_key)) =
        (&first.choice, &second.choice)
    else {
        panic!("post-state action keys")
    };
    assert_ne!(first_key, second_key);
    assert_eq!(first.probability, ratio(1, 1));
    assert_eq!(second.probability, ratio(1, 1));
    let mut target = vec![false; product.states.len()];
    target[first.to.index()] = true;
    for (objective, expected) in [
        (UnboundedObjective::Min, ratio(0, 1)),
        (UnboundedObjective::Max, ratio(1, 1)),
    ] {
        let result = decide_reachability(
            &product,
            &target,
            objective,
            &ExactProbLimits::default(),
            &Cancel::new(),
        )
        .expect("post-draw alternatives are independent scheduler actions");
        assert_eq!(
            result.values[pending.index()],
            ExtRational::Finite(expected)
        );
    }
}

// Domain-specific oracle for the three-state cycle below. Each row has the
// fast, slow-next, slow-self and duplicate-fast edges in that order.
fn cycle_result_matches(
    product: &ProbProduct,
    predicate: &[bool; 3],
    objective: UnboundedObjective,
    expected: &Rational,
    result: &LongRunResult,
) -> bool {
    let [component] = result.components.as_slice() else {
        return false;
    };
    let mut members = component
        .states
        .iter()
        .map(|id| id.index())
        .collect::<Vec<_>>();
    members.sort_unstable();
    if members != [0, 1, 2]
        || component.rho != *expected
        || result.values != vec![ExtRational::Finite(expected.clone()); 3]
        || !result.zero_weight.is_empty()
    {
        return false;
    }
    for policy in [&result.policy, &result.component_policy] {
        let Some(policy) = policy else { return false };
        if policy.len() != 3 {
            return false;
        }
        for (state, choice) in policy.iter().enumerate() {
            let slow = match objective {
                UnboundedObjective::Min => !predicate[state],
                UnboundedObjective::Max => predicate[state],
            };
            if if slow {
                *choice != Some(1)
            } else {
                !matches!(choice, Some(0 | 2))
            } {
                return false;
            }
        }
    }
    let [pair] = result.gain_bias.as_slice() else {
        return false;
    };
    if pair.gain != *expected || pair.bias.len() != 3 {
        return false;
    }
    let mut bias = [None; 3];
    for (id, value) in &pair.bias {
        let Some(slot) = bias.get_mut(id.index()) else {
            return false;
        };
        if slot.replace(value).is_some() {
            return false;
        }
    }
    let [Some(first), Some(second), Some(third)] = bias else {
        return false;
    };
    let bias = [first, second, third];
    let Some(policy) = &result.component_policy else {
        return false;
    };
    for state in 0..3 {
        let row = &product.edges[state * 4..state * 4 + 4];
        let centered = ratio(i64::from(predicate[state]), 1).sub(expected);
        for (choice, edges) in [&row[..1], &row[1..3], &row[3..]].into_iter().enumerate() {
            let right = edges.iter().fold(ratio(0, 1), |sum, edge| {
                sum.add(&edge.probability.mul(&centered.add(bias[edge.to.index()])))
            });
            let violates_bound = match objective {
                UnboundedObjective::Min => *bias[state] > right,
                UnboundedObjective::Max => *bias[state] < right,
            };
            if violates_bound || (policy[state] == Some(choice) && *bias[state] != right) {
                return false;
            }
        }
    }
    true
}

/// One MEC with tied fast actions, traversed in opposite member orders.
/// Mean residence is one for fast actions and two for slow actions, so
/// summing true residence over total residence gives the exact extrema.
// Partial FR-199 kernel characterization, not the Avail2 acceptance fixture
// or an FR-196 product-construction criterion. Ties and bias origins are free.
#[test]
fn long_run_results_do_not_depend_on_the_component_member_order() {
    let cycle = |forward: bool| {
        let mut product = ProbProduct {
            states: (0..3).map(key).collect(),
            kind: ProductKind::Mdp,
            edges: Vec::new(),
            initial: Vec::new(),
            decided: Vec::new(),
            labels: Vec::new(),
            fairness_operations: Vec::new(),
            fairness: Vec::new(),
        };
        let ids = product.ids().collect::<Vec<_>>();
        for state in 0..3_usize {
            let next = if forward {
                (state + 1) % 3
            } else {
                (state + 2) % 3
            };
            for (to, n, d, action) in [
                (next, 1, 1, 1_u8),
                (next, 1, 2, 2),
                (state, 1, 2, 2),
                (next, 1, 1, 3),
            ] {
                product.edges.push(ProbEdge {
                    from: ids[state],
                    choice: ProductAction::PostState(Box::new(key(action))),
                    action: None,
                    draw: None,
                    to: ids[to],
                    probability: ratio(n, d),
                    elapsed: ratio(0, 1),
                    rewards: Vec::new(),
                });
            }
        }
        product
    };
    let mut forward_values = Vec::new();
    for forward in [true, false] {
        let product = cycle(forward);
        let mut case = 0;
        for (predicate, extrema) in [
            ([true, false, false], [ratio(1, 5), ratio(1, 2)]),
            ([false, true, true], [ratio(1, 2), ratio(4, 5)]),
        ] {
            for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
                let expected = &extrema[usize::from(objective == UnboundedObjective::Max)];
                let result = decide_long_run_mdp(
                    &product,
                    &predicate,
                    None,
                    objective,
                    &ExactProbLimits::default(),
                    &Cancel::new(),
                )
                .expect("the cycle is one maximal end component");
                assert!(
                    cycle_result_matches(&product, &predicate, objective, expected, &result),
                    "{forward:?} {predicate:?} {objective:?}: {result:?}"
                );
                if forward {
                    forward_values.push(result.values.clone());
                } else {
                    for (state, original) in [0, 2, 1].into_iter().enumerate() {
                        assert_eq!(result.values[state], forward_values[case][original]);
                    }
                }
                let mut changed = result.clone();
                changed.values[0] = ExtRational::Finite(expected.add(&ratio(1, 1)));
                assert!(!cycle_result_matches(
                    &product, &predicate, objective, expected, &changed
                ));
                case += 1;
            }
        }
        // Change a probability operand, preserving normalization and the MEC.
        // Slow residence at state zero is now three, not two.
        let mut changed = product;
        changed.edges[1].probability = ratio(1, 3);
        changed.edges[2].probability = ratio(2, 3);
        for (predicate, objective, expected) in [
            ([true, false, false], UnboundedObjective::Max, ratio(3, 5)),
            ([false, true, true], UnboundedObjective::Min, ratio(2, 5)),
        ] {
            let result = decide_long_run_mdp(
                &changed,
                &predicate,
                None,
                objective,
                &ExactProbLimits::default(),
                &Cancel::new(),
            )
            .expect("the altered cycle remains one maximal end component");
            assert!(
                cycle_result_matches(&changed, &predicate, objective, &expected, &result),
                "altered {forward:?} {predicate:?} {objective:?}: {result:?}"
            );
            assert!(!cycle_result_matches(
                &changed,
                &predicate,
                objective,
                &ratio(1, 2),
                &result
            ));
        }
    }
}
