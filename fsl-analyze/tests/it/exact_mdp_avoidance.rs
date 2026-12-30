// SPDX-License-Identifier: AGPL-3.0-or-later
//! Exact qualitative avoidance on unrestricted finite MDP products.

use crate::route::TestRoot;
use filament_exact::{Integer, StorageBox, Value};
use fsl_analyze::exact_probabilistic::{
    build_product, decide_expected_reward, decide_long_run_mdp, decide_reachability,
    decide_reachability_threshold, ExactProbLimits, ExtRational, ItemExec, LongRunResult, MonitorVerdict,
    ProbBuild, ProbEdge, ProbKey, ProbProduct, ProductAction, ProductKind, UnboundedError,
    UnboundedObjective, UnboundedOutcome, Q, Rewards,
};
use fsl_replay_base::test_support::prelude::*;
use fsl_replay_base::test_support::{
    fixture_bounds, fixture_identifier, fixture_storage,
};
use ix_trace_rs::trace;

fn ratio(n: u64, d: u64) -> Q {
    crate::prob_world::item_exec(&ExactProbLimits::default())
        .ratio(&Integer::from(n), &Integer::from(d))
        .expect("fixture probability")
}

fn rewards(cost: Option<i64>) -> Rewards {
    let values = cost.into_iter()
        .map(|cost| {
            (
                fixture_identifier("cost"),
                Value::Integer(fixture_integer_value(i128::from(cost))),
            )
        })
        .collect();
    StorageBox::admitted(values, fixture_bounds(), fixture_storage())
        .expect("the fixture reward row is admitted")
}

fn item<'a>(root: &'a TestRoot, limits: &ExactProbLimits) -> ItemExec<'a> {
    ItemExec::new(root.exec(), limits.max_state_edge_visits)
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

fn edge(from: usize, to: usize, n: u64, d: u64, action: u8) -> (usize, usize, u64, u64, u8) {
    (from, to, n, d, action)
}

fn product(mut edges: Vec<(usize, usize, u64, u64, u8)>) -> ProbProduct {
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
            rewards: rewards(Some(0)),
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
    let limits = ExactProbLimits::default();
    decide_reachability(
        product,
        &[false, true, false],
        objective,
        &limits,
        &item(&TestRoot::new(), &limits),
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
        &item(&TestRoot::new(), &limits),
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
            &item(&TestRoot::new(), &limits)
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
            &item(&TestRoot::new(), &limits)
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
    let limits = ExactProbLimits::default();
    let result = decide_reachability(
        &product,
        &[false, true, false, false],
        UnboundedObjective::Min,
        &limits,
        &item(&TestRoot::new(), &limits),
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
            &item(&TestRoot::new(), &qualitative_limits),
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
    let limits = ExactProbLimits::default();
    let result = decide_expected_reward(
        &product,
        &[false, true, false],
        "cost",
        UnboundedObjective::Min,
        &limits,
        &item(&TestRoot::new(), &limits),
    )
    .expect("a proper zero-cost policy exists");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(0, 1)));
    let result = decide_expected_reward(
        &product,
        &[false, true, false],
        "cost",
        UnboundedObjective::Max,
        &limits,
        &item(&TestRoot::new(), &limits),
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
        edge.rewards = rewards(Some(1));
    }
    let limits = ExactProbLimits::default();
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_expected_reward(
            &product,
            &[false, true, false],
            "cost",
            objective,
            &limits,
            &item(&TestRoot::new(), &limits),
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
    let request = world.request("Anyhow", fsl_replay::ModelCheckLimits::default());
    let limits = request.limits;
    let root = TestRoot::new();
    let ProbBuild::Built(product) = build_product(
        request,
        &item(&root, &limits),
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
            &limits,
            &item(&TestRoot::new(), &limits),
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
    expected: &Q,
    result: &LongRunResult,
) -> bool {
    let [component] = result.components.as_slice() else {
        return false;
    };
    if component.states.iter().map(|id| id.index()).ne(0..3)
        || component.rho != *expected
        || result.values != vec![ExtRational::Finite(expected.clone()); 3]
        || !result.zero_weight.is_empty()
    {
        return false;
    }
    for policy in [&result.policy, &result.component_policy] {
        let Some(policy) = policy else { return false };
        let choices_match =
            policy
                .iter()
                .zip(predicate)
                .all(|(choice, holds)| match (objective, holds) {
                    (UnboundedObjective::Min, false) | (UnboundedObjective::Max, true) => {
                        *choice == Some(1)
                    }
                    _ => matches!(choice, Some(0 | 2)),
                });
        if policy.len() != 3 || !choices_match {
            return false;
        }
    }
    let [pair] = result.gain_bias.as_slice() else {
        return false;
    };
    if pair.gain != *expected || pair.bias.len() != 3 {
        return false;
    }
    let bias = &pair.bias;
    if bias.iter().map(|(id, _)| id.index()).ne(0..3) {
        return false;
    }
    let Some(policy) = &result.component_policy else {
        return false;
    };
    for state in 0..3 {
        let row = &product.edges[state * 4..state * 4 + 4];
        let centered = fixture_sub(&ratio(u64::from(predicate[state]), 1), expected);
        for (choice, edges) in [&row[..1], &row[1..3], &row[3..]].into_iter().enumerate() {
            let right = edges.iter().fold(fixture_rational(0, 1), |sum, edge| {
                let continuation = fixture_add(&centered, &bias[edge.to.index()].1);
                fixture_add(&sum, &fixture_mul(&edge.probability, &continuation))
            });
            let violates_bound = match objective {
                UnboundedObjective::Min => fixture_less(&right, &bias[state].1),
                UnboundedObjective::Max => fixture_less(&bias[state].1, &right),
            };
            if violates_bound || (policy[state] == Some(choice) && *bias[state].1 != right) {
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
    let solve = |product: &ProbProduct, predicate: &[bool], objective| {
        let limits = ExactProbLimits::default();
        decide_long_run_mdp(
            product,
            predicate,
            None,
            objective,
            &limits,
            &item(&TestRoot::new(), &limits),
        )
        .expect("the cycle is one maximal end component")
    };
    let cycle = |forward: bool| {
        let mut cycle = product(
            (0..3)
                .flat_map(|state| {
                    let next = (state + if forward { 1 } else { 2 }) % 3;
                    [
                        edge(state, next, 1, 1, 1),
                        edge(state, next, 1, 2, 2),
                        edge(state, state, 1, 2, 2),
                        edge(state, next, 1, 1, 3),
                    ]
                })
                .collect(),
        );
        // This closed kernel fixture has no entry, terminal or reward rows.
        cycle.initial.clear();
        cycle.decided.clear();
        for edge in &mut cycle.edges {
            edge.rewards = rewards(None);
        }
        cycle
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
                let result = solve(&product, &predicate, objective);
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
                let mut changed = [result.clone(), result.clone(), result.clone()];
                let altered = fixture_add(expected, &ratio(1, 1));
                changed[0].values[0] = ExtRational::Finite(
                    crate::prob_world::item_exec(&ExactProbLimits::default())
                        .q(altered)
                        .expect("altered exact value fits"),
                );
                changed[1].components[0].states.swap(0, 1);
                changed[2].gain_bias[0].bias.swap(0, 1);
                for changed in &changed {
                    assert!(!cycle_result_matches(
                        &product, &predicate, objective, expected, changed
                    ));
                }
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
            let result = solve(&changed, &predicate, objective);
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
