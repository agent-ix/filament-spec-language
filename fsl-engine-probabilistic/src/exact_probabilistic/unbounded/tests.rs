// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::item::fixture::item;
use crate::exact_probabilistic::ProbKey;
use filament_exact::{Cancel, CancelCause};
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

/// A reward list holding only `name` carrying `value`.
fn rewards_of(name: &str, value: Value) -> crate::exact_probabilistic::Rewards {
    item()
        .boxed(vec![(
            crate::exact_probabilistic::item::fixture::identifier(&item(), name),
            value,
        )])
        .expect("retain the rewards")
}

/// The reward list of one edge: `name` carrying `value`, after the rewards
/// the edge already holds.
fn push_reward(edge: &mut ProbEdge, name: &str, value: Value) {
    let evaluator = item();
    let mut rewards = Vec::new();
    for (held_name, held) in edge.rewards.iter() {
        rewards.push((
            held_name.clone(),
            evaluator
                .kernel(held.checked_copy(evaluator.bounds()))
                .expect("copy a reward"),
        ));
    }
    rewards.push((
        crate::exact_probabilistic::item::fixture::identifier(&item(), name),
        value,
    ));
    edge.rewards = evaluator.boxed(rewards).expect("retain the rewards");
}

/// The exact rational a dyadic endpoint denotes. `Rational` has no order
/// outside the kernel, so the helpers below compare through the item.
fn rat(value: &super::super::Dyadic) -> Q {
    value.rational(&item()).expect("a dyadic endpoint")
}

fn lt(left: &Q, right: &Q) -> bool {
    item().lt(left, right).expect("compare")
}

fn le(left: &Q, right: &Q) -> bool {
    item().le(left, right).expect("compare")
}

fn ge(left: &Q, right: &Q) -> bool {
    item().ge(left, right).expect("compare")
}

fn gt(left: &Q, right: &Q) -> bool {
    item().gt(left, right).expect("compare")
}

fn add(left: &Q, right: &Q) -> Q {
    item().add(left, right).expect("sum")
}

fn graph(kind: ProductKind, edges: Vec<ProbEdge>) -> ProbProduct {
    let state_count = edges
        .iter()
        .map(|edge| edge.from.index().max(edge.to.index()) + 1)
        .max()
        .unwrap_or(0);
    ProbProduct {
        states: (0..state_count)
            .map(|state| ProbKey {
                binding: None,
                activation_binding: None,
                model: vec![u8::try_from(state).expect("small state id")],
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            })
            .collect(),
        kind,
        edges,
        initial: Vec::new(),
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    }
}

fn long_deterministic_chain(states: usize) -> ProbProduct {
    let mut edges = (0..states.saturating_sub(1))
        .map(|state| edge(state, state + 1, one()))
        .collect::<Vec<_>>();
    if states > 0 {
        edges.push(edge(states - 1, states - 1, one()));
    }
    ProbProduct {
        states: (0..states)
            .map(|state| ProbKey {
                binding: None,
                activation_binding: None,
                model: state.to_le_bytes().to_vec(),
                monitor: None,
                accumulator: None,
                pending: None,
                certificate_state: None,
            })
            .collect(),
        kind: ProductKind::Dtmc,
        edges,
        initial: Vec::new(),
        decided: Vec::new(),
        labels: Vec::new(),
        fairness_operations: Vec::new(),
        fairness: Vec::new(),
    }
}

fn edge(from: usize, to: usize, probability: Q) -> ProbEdge {
    ProbEdge {
        from: ProbStateId(from),
        choice: ProductAction::TerminalStutter,
        action: None,
        draw: None,
        to: ProbStateId(to),
        probability,
        elapsed: zero(),
        rewards: item().boxed(Vec::new()).expect("no rewards"),
    }
}

fn choice_edge(from: usize, to: usize, probability: Q, action: u8) -> ProbEdge {
    let mut edge = edge(from, to, probability);
    edge.choice = ProductAction::PostState(Box::new(ProbKey {
        binding: None,
        activation_binding: None,
        model: vec![action],
        monitor: None,
        accumulator: None,
        pending: None,
        certificate_state: None,
    }));
    edge
}

#[trace("FR-204-AC-44", "FR-924-AC-10")]
#[test]
fn general_proven_zero_time_lock_is_absorbing_only_in_the_numerical_view() {
    let mut product = graph(
        ProductKind::Mdp,
        vec![choice_edge(0, 1, one(), 0), choice_edge(1, 1, one(), 1)],
    );
    product
        .decided
        .push((ProbStateId(1), super::super::MonitorVerdict::Reject));
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_general_delay_long_run_mdp(
            &product,
            &[true, true],
            &[],
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .expect("independently proven zero-time source lock is a terminal outcome");
        assert_eq!(result.values, vec![ExtRational::Finite(zero()); 2]);
        assert!(result.components.is_empty());
        assert_eq!(result.policy.as_ref().unwrap()[0], Some(0));
        assert_eq!(result.policy.as_ref().unwrap()[1], None);
    }
    assert_eq!(
        product.outgoing(ProbStateId(1)).len(),
        1,
        "the original complete source law is retained for independent reconstruction"
    );
    assert_eq!(Graph::new(&product, &item()).unwrap().choices[1].len(), 1);
}

#[trace("FR-196-AC-16")]
#[test]
fn proper_terminal_optimum_excludes_a_forever_stay_policy() {
    let mut stay = edge(0, 0, one());
    stay.choice = ProductAction::TerminalStutter;
    let mut low = edge(0, 1, one());
    low.choice = ProductAction::UnitDelay;
    let mut high = edge(0, 2, one());
    high.choice = ProductAction::EnterIdleDelay;
    let product = graph(ProductKind::Mdp, vec![stay, low, high]);
    let terminal = vec![None, Some(ratio(1, 2)), Some(one())];
    let minimum = decide_proper_terminal(
        &product,
        &terminal,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the reset process has proper policies");
    let maximum = decide_proper_terminal(
        &product,
        &terminal,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the reset process has proper policies");
    assert_eq!(minimum.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_eq!(maximum.values[0], ExtRational::Finite(one()));
}

#[trace("FR-196-AC-16", "FR-198-AC-2", "FR-203-AC-29")]
#[test]
fn proper_terminal_chain_fits_linear_working_storage() {
    let states = 128;
    let product = long_deterministic_chain(states);
    let mut terminal = vec![None; states];
    terminal[states - 1] = Some(ratio(1, 3));
    let mut limits = ExactProbLimits::default();
    limits.document.storage_bytes = 64 * 1024;
    let solved = decide_proper_terminal(
        &product,
        &terminal,
        UnboundedObjective::Min,
        &limits,
        &item(),
    )
    .expect("the acyclic prefix fits the working storage limit");
    assert_eq!(
        solved.values,
        vec![ExtRational::Finite(ratio(1, 3)); states]
    );
}

#[trace("FR-924-AC-10")]
#[test]
fn general_elapsed_nonobserving_parent_is_exit_only() {
    let mut wait = choice_edge(0, 0, one(), 0);
    wait.elapsed = one();
    let mut observed = choice_edge(1, 1, one(), 2);
    observed.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![wait, choice_edge(0, 1, one(), 1), observed],
    );
    let result = decide_general_delay_long_run_mdp(
        &product,
        &[true, false],
        &[vec![1]],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the unobserving positive wait must eventually leave");
    assert_eq!(result.values, vec![ExtRational::Finite(zero()); 2]);
    assert_eq!(result.components.len(), 1);
    assert_eq!(result.components[0].states, vec![ProbStateId(1)]);
    assert_eq!(result.policy.unwrap()[0], Some(1));
}

#[trace("FR-924-AC-10", "FR-199-AC-9")]
#[test]
fn general_elapsed_covered_component_can_have_a_nonobserving_optimal_core() {
    let mut wait = choice_edge(0, 0, one(), 0);
    wait.elapsed = one();
    let mut return_after_false_unit = choice_edge(1, 0, one(), 2);
    return_after_false_unit.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![wait, choice_edge(0, 1, one(), 1), return_after_false_unit],
    );
    let result = decide_general_delay_long_run_mdp(
        &product,
        &[true, false],
        &[vec![0, 1]],
        UnboundedObjective::Max,
        &ExactProbLimits {
            // The first positive policy reaches the absolute upper
            // bound; transparent alternative policies need no search.
            max_policy_iterations: 1,
            ..ExactProbLimits::default()
        },
        &item(),
    )
    .expect("the accepting cover, rather than its gain core, observes");
    assert_eq!(result.values, vec![ExtRational::Finite(one()); 2]);
    assert_eq!(result.components[0].rho, one());
    assert_eq!(result.component_policy.unwrap()[0], Some(0));
}

#[trace("FR-924-AC-10", "FR-204-AC-45")]
#[test]
fn general_elapsed_parent_routes_to_the_extreme_accepting_child() {
    let mut left = choice_edge(0, 0, one(), 0);
    left.elapsed = one();
    let mut right = choice_edge(1, 1, one(), 3);
    right.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![
            left,
            choice_edge(0, 1, one(), 1),
            choice_edge(1, 0, one(), 2),
            right,
        ],
    );
    for (objective, expected, policy) in [
        (UnboundedObjective::Min, zero(), vec![Some(0), Some(0)]),
        (UnboundedObjective::Max, one(), vec![Some(1), Some(1)]),
    ] {
        let result = decide_general_delay_long_run_mdp(
            &product,
            &[false, true],
            &[vec![0], vec![1]],
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .expect("disjoint source MEC routing retains both accepting children");
        assert_eq!(result.values, vec![ExtRational::Finite(expected); 2]);
        assert_eq!(result.components.len(), 2);
        assert_eq!(result.policy.unwrap(), policy);
    }
}

#[trace("FR-924-AC-10")]
#[test]
fn general_elapsed_no_covered_continuation_has_no_invented_value() {
    let mut wait = choice_edge(0, 0, one(), 0);
    wait.elapsed = one();
    let product = graph(ProductKind::Mdp, vec![wait]);
    assert_eq!(
        decide_general_delay_long_run_mdp(
            &product,
            &[true],
            &[],
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &item(),
        ),
        Err(UnboundedError::InvalidState),
    );
}

#[trace("FR-199-AC-9", "FR-924-AC-9")]
#[test]
fn elapsed_long_run_requires_a_positive_tight_policy_at_a_later_bias() {
    // t is first: its zero return exposes the feasible but improper
    // h(t)=h(s) face before the sharp h(s)-h(t)=1 face.
    let mut stay_false = choice_edge(0, 0, one(), 1);
    stay_false.elapsed = one();
    let mut leave_true = choice_edge(1, 0, one(), 3);
    leave_true.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 1, one(), 0),
            stay_false,
            choice_edge(1, 1, one(), 2),
            leave_true,
        ],
    );
    for (predicate, objective, expected, policy) in [
        (
            [false, true],
            UnboundedObjective::Min,
            zero(),
            vec![Some(1), Some(1)],
        ),
        (
            [true, false],
            UnboundedObjective::Max,
            one(),
            vec![Some(1), Some(1)],
        ),
        (
            [false, true],
            UnboundedObjective::Max,
            one(),
            vec![Some(0), Some(1)],
        ),
    ] {
        let result = decide_delay_long_run_mdp(
            &product,
            &predicate,
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .expect("a zero-time policy does not remove the positive-progress optimum");
        assert_eq!(result.values, vec![ExtRational::Finite(expected); 2]);
        assert_eq!(result.component_policy.as_ref().unwrap(), &policy);
    }
}

#[trace("FR-199-AC-9", "FR-924-AC-9")]
#[test]
fn elapsed_long_run_selects_progress_among_tight_zero_loops() {
    let mut progress = choice_edge(0, 0, one(), 1);
    progress.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![choice_edge(0, 0, one(), 0), progress],
    );
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_delay_long_run_mdp(
            &product,
            &[true],
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .expect("the later tight action advances time");
        assert_eq!(result.values, vec![ExtRational::Finite(one())]);
        assert_eq!(result.component_policy, Some(vec![Some(1)]));
    }
}

#[trace("FR-199-AC-10", "FR-924-AC-9")]
#[test]
fn elapsed_long_run_routes_zero_mecs_only_through_exits() {
    let mut product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 0),
            choice_edge(0, 0, ratio(1, 2), 1),
            choice_edge(0, 1, ratio(1, 4), 1),
            choice_edge(0, 2, ratio(1, 4), 1),
        ],
    );
    product.decided = vec![
        (ProbStateId(1), super::super::MonitorVerdict::Reject),
        (ProbStateId(2), super::super::MonitorVerdict::Accept),
    ];
    for (objective, iterations) in [
        (UnboundedObjective::Min, 0),
        (UnboundedObjective::Min, 1_000),
        (UnboundedObjective::Max, 1_000),
    ] {
        let limits = ExactProbLimits {
            max_policy_iterations: iterations,
            ..ExactProbLimits::default()
        };
        let result =
            decide_delay_long_run_mdp(&product, &[false, false, true], objective, &limits, &item())
                .expect("the stochastic exit is the only elapsed-admissible choice");
        assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
        assert!(result.components.is_empty());
        assert_eq!(result.policy.as_ref().unwrap()[0], Some(1));
    }
    let positional = decide_long_run_mdp(
        &product,
        &[false, false, true],
        None,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .unwrap();
    assert_eq!(positional.values[0], ExtRational::Finite(zero()));
    let closed = graph(ProductKind::Mdp, vec![choice_edge(0, 0, one(), 0)]);
    assert!(matches!(
        decide_delay_long_run_mdp(
            &closed,
            &[true],
            UnboundedObjective::Min,
            &ExactProbLimits::default(),
            &item(),
        ),
        Err(UnboundedError::ZeroWeightComponent)
    ));
}

#[trace("FR-204-AC-41")]
#[test]
fn elapsed_long_run_uses_total_waits_and_not_the_expansion_stage_count() {
    let mut low = choice_edge(0, 1, one(), 1);
    low.elapsed = one();
    let mut high = choice_edge(0, 6, one(), 6);
    high.elapsed = ratio(3, 1);
    let mut back = edge(3, 4, one());
    back.elapsed = one();
    let product = graph(
        ProductKind::Mdp,
        vec![
            low,
            high,
            edge(1, 2, one()),
            edge(2, 3, one()),
            back,
            edge(4, 5, one()),
            edge(5, 0, one()),
            edge(6, 7, one()),
            edge(7, 3, one()),
        ],
    );
    let labels = [true, true, true, false, false, false, true, true];
    let limits = ExactProbLimits::default();
    let meter = item();
    for (objective, expected) in [
        (UnboundedObjective::Min, ratio(1, 2)),
        (UnboundedObjective::Max, ratio(3, 4)),
    ] {
        let result = decide_delay_long_run_mdp(&product, &labels, objective, &limits, &meter)
            .expect("each physical cycle has positive elapsed weight");
        assert_eq!(result.values[0], ExtRational::Finite(expected.clone()));
        assert_eq!(result.gain_bias[0].gain, expected);
        let positions = decide_long_run_mdp(&product, &labels, None, objective, &limits, &item())
            .expect("the six recurrent observation/control stages balance equally");
        assert_eq!(positions.values[0], ExtRational::Finite(ratio(1, 2)));
    }
}

#[trace("FR-199-AC-8")]
#[test]
fn elapsed_long_run_averages_component_ratios_without_pooling_durations() {
    let mut edges = vec![edge(0, 1, ratio(1, 2)), edge(0, 3, ratio(1, 2))];
    for (from, to, duration) in [(1, 2, 1), (2, 1, 3), (3, 4, 6), (4, 3, 2)] {
        let mut timed = edge(from, to, one());
        timed.elapsed = ratio(duration, 1);
        edges.push(timed);
    }
    let product = graph(ProductKind::Mdp, edges);
    let meter = item();
    let result = decide_delay_long_run_mdp(
        &product,
        &[false, true, false, true, false],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &meter,
    )
    .expect("the initial draw chooses two positive-duration components");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_ne!(result.values[0], ExtRational::Finite(ratio(7, 12)));
    assert_eq!(result.components.len(), 2);
    assert_eq!(result.components[0].rho, ratio(1, 4));
    assert_eq!(result.components[1].rho, ratio(3, 4));
}

#[trace("FR-204-AC-44")]
#[test]
fn elapsed_long_run_keeps_decided_terminal_payoffs_out_of_components() {
    let mut product = graph(
        ProductKind::Mdp,
        vec![edge(0, 1, ratio(1, 2)), edge(0, 2, ratio(1, 2))],
    );
    product.decided = vec![
        (ProbStateId(1), super::super::MonitorVerdict::Reject),
        (ProbStateId(2), super::super::MonitorVerdict::Accept),
    ];
    let meter = item();
    let result = decide_delay_long_run_mdp(
        &product,
        &[true, true, true],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &meter,
    )
    .expect("a lock and a terminal idle tail are fixed payoffs");
    assert!(result.components.is_empty());
    assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_eq!(result.values[1], ExtRational::Finite(zero()));
    assert_eq!(result.values[2], ExtRational::Finite(one()));
}

/// Both two-state cycles have ratio 1/2. Two transient routes from the
/// second cycle have different centered costs. A gain-optimal policy
/// choosing the longer route still has rho=1/2, but its arbitrary bias
/// violates the shorter-route inequality. Check every action directly.
#[trace("FR-199-AC-2", "FR-199-AC-6")]
#[test]
fn fraction_bias_checks_unselected_routes_with_equal_recurrent_ratios() {
    let mut edges = vec![
        choice_edge(0, 1, one(), 1),
        choice_edge(0, 4, one(), 4),
        choice_edge(1, 0, one(), 0),
        choice_edge(2, 3, one(), 3),
        choice_edge(2, 5, one(), 5),
        choice_edge(2, 7, one(), 7),
        choice_edge(3, 2, one(), 2),
        choice_edge(4, 6, one(), 6),
        choice_edge(5, 7, one(), 7),
        choice_edge(6, 2, one(), 2),
        choice_edge(7, 8, one(), 8),
        choice_edge(8, 0, one(), 0),
    ];
    for edge in &mut edges {
        edge.elapsed = one();
        push_reward(edge, "duration", Value::Integer(Integer::one()));
    }
    let product = graph(ProductKind::Mdp, edges);
    let labels = [true, false, true, false, false, false, false, false, false];
    let limits = ExactProbLimits::default();
    for mode in 0..4 {
        let mut product = product.clone();
        if mode == 3 {
            for edge in &mut product.edges {
                if edge.from.index() == 4 {
                    edge.rewards = rewards_of("duration", Value::Integer(Integer::zero()));
                }
            }
        }
        let result = match mode {
            0 => decide_long_run_mdp(
                &product,
                &labels,
                None,
                UnboundedObjective::Max,
                &limits,
                &item(),
            ),
            1 | 3 => decide_long_run_mdp(
                &product,
                &labels,
                Some("duration"),
                UnboundedObjective::Max,
                &limits,
                &item(),
            ),
            _ => decide_delay_long_run_mdp(
                &product,
                &labels,
                UnboundedObjective::Max,
                &limits,
                &item(),
            ),
        }
        .expect("a bounded exact bias search finds a sharp potential");
        assert_eq!(result.components.len(), 1);
        assert_eq!(result.components[0].rho, ratio(1, 2));
        let bias = result.gain_bias[0]
            .bias
            .iter()
            .map(|(state, value)| (state.index(), value))
            .collect::<std::collections::BTreeMap<_, _>>();
        for edge in &product.edges {
            let centered = if mode == 3 && edge.from.index() == 4 {
                zero()
            } else if labels[edge.from.index()] {
                ratio(1, 2)
            } else {
                ratio(-1, 2)
            };
            assert!(
                ge(
                    bias[&edge.from.index()],
                    &add(&centered, bias[&edge.to.index()])
                ),
                "mode {mode}: unselected action {} -> {} violates the known-rho bound",
                edge.from.index(),
                edge.to.index()
            );
        }
        let selected = result
            .component_policy
            .as_ref()
            .expect("sharp component policy");
        for state in product.ids() {
            let edge = &product.outgoing(state)[selected[state.index()].expect("total policy")];
            let centered = if mode == 3 && state.index() == 4 {
                zero()
            } else if labels[state.index()] {
                ratio(1, 2)
            } else {
                ratio(-1, 2)
            };
            assert_eq!(
                bias[&state.index()].clone(),
                add(&centered, bias[&edge.to.index()]),
                "mode {mode}: selected action must attain the bias bound"
            );
        }
    }
}

/// Trace: FR-1041-AC-6. End-component refinement visits before processing a
/// candidate: a zero visit bound stops it with a search limit, and a bound
/// that is not reached does not.
#[trace("TC-3150", "FR-1041-AC-6")]
#[test]
fn fair_end_component_refinement_stops_at_its_visit_bound() {
    use fsl_foundation::stop_record::StopCause;

    let product = graph(ProductKind::Mdp, vec![edge(0, 0, ratio(1, 1))]);
    let graph = Graph::new(&product, &item()).expect("valid one-state graph");
    let none = crate::exact_probabilistic::item::fixture::item_with(Cancel::new(), 0);

    assert!(matches!(
        maximal_end_components_from(&graph, [0].into_iter().collect(), &none),
        Err(UnboundedError::Stopped(stop)) if stop.0.cause == StopCause::SearchLimit
    ));
    let ample = item();
    assert!(maximal_end_components_from(&graph, [0].into_iter().collect(), &ample).is_ok());
}

/// Trace: FR-1041-AC-6. A cancelled handle stops the walk; the stop is
/// never a verdict.
#[trace("TC-3150", "FR-1041-AC-6")]
#[test]
fn fair_end_component_refinement_polls_cancellation_during_walk() {
    use fsl_foundation::stop_record::StopCause;

    let product = graph(ProductKind::Mdp, vec![edge(0, 0, ratio(1, 1))]);
    let graph = Graph::new(&product, &item()).expect("valid one-state graph");
    for (cause, expected) in [
        (CancelCause::Requested, StopCause::Cancelled),
        (CancelCause::Deadline, StopCause::Deadline),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let item = crate::exact_probabilistic::item::fixture::item_with(cancel.clone(), u64::MAX);
        assert!(matches!(
            maximal_end_components_from(&graph, [0].into_iter().collect(), &item),
            Err(UnboundedError::Stopped(stop)) if stop.0.cause == expected
        ));
    }
}

/// A dense bound of `max_rational_bits` and no working-storage ceiling.
fn dense_bits(max_rational_bits: u64) -> Dense {
    Dense {
        max_bytes: u64::MAX,
        max_rational_bits,
    }
}

/// The dense solve yields the exact solution under the item's bounds.
#[trace("FR-203-AC-29", "FR-204-AC-45")]
#[test]
fn accounted_dense_solve_returns_the_exact_solution() {
    let matrix = vec![
        vec![ratio(2, 1), one(), ratio(5, 1)],
        vec![one(), ratio(3, 1), ratio(7, 1)],
    ];
    assert_eq!(
        solve_linear(matrix, dense_bits(128), &item()).unwrap(),
        vec![ratio(8, 5), ratio(9, 5)]
    );
}

/// A cancel or deadline stops the dense solve; it is never a verdict.
#[trace("FR-203-AC-41", "FR-204-AC-45")]
#[test]
fn accounted_dense_solve_stops_on_cancel_or_deadline() {
    use fsl_foundation::stop_record::StopCause;

    for (cause, expected) in [
        (CancelCause::Requested, StopCause::Cancelled),
        (CancelCause::Deadline, StopCause::Deadline),
    ] {
        let cancel = Cancel::new();
        cancel.cancel(cause);
        let item = crate::exact_probabilistic::item::fixture::item_with(cancel.clone(), u64::MAX);
        let matrix = vec![
            vec![ratio(2, 1), one(), ratio(5, 1)],
            vec![one(), ratio(3, 1), ratio(7, 1)],
        ];
        let result = solve_linear(matrix, dense_bits(128), &item);
        assert!(
            matches!(&result, Err(UnboundedError::Stopped(stop)) if stop.0.cause == expected),
            "{result:?}"
        );
    }
}

/// Every normalized rational operation and the final solution fit in three
/// bits. Operand-size estimates may be larger, but FR-203 V1 bounds each
/// operand and result value rather than rejecting the predicted scratch size.
#[trace("FR-203-AC-29", "FR-204-AC-45")]
#[test]
fn dense_solve_admits_normalized_intermediates_within_the_value_bound() {
    let matrix = || {
        vec![
            vec![ratio(3, 1), ratio(2, 1), ratio(3, 1)],
            vec![ratio(2, 1), ratio(3, 1), ratio(2, 1)],
        ]
    };
    let item = item();
    assert_eq!(
        solve_linear(matrix(), dense_bits(3), &item).unwrap(),
        vec![one(), zero()]
    );
    assert_eq!(
        solve_linear(matrix(), dense_bits(128), &item).unwrap(),
        vec![one(), zero()]
    );

    // The factor 2/3 multiplied by 2 produces 4/3 (three numerator bits),
    // even though the next normalized coefficient and final solution fit
    // within two bits.
    let oversized_intermediate = vec![
        vec![ratio(3, 1), ratio(2, 1), ratio(3, 1)],
        vec![ratio(2, 1), ratio(1, 1), ratio(2, 1)],
    ];
    assert_eq!(
        solve_linear(oversized_intermediate, dense_bits(2), &item),
        Err(UnboundedError::MaxRationalBits)
    );
}

/// The production fraction-bias entry solves under the item and returns the
/// bias; a zero visit bound stops it before any bias is issued.
#[trace("FR-203-AC-29", "FR-204-AC-45", "FR-199-AC-2", "FR-199-AC-6")]
#[test]
fn fraction_bias_stops_at_the_item_visit_bound() {
    use fsl_foundation::stop_record::StopCause;

    let mut there = edge(0, 1, one());
    there.elapsed = ratio(2, 1);
    let mut back = edge(1, 0, one());
    back.elapsed = one();
    let product = graph(ProductKind::Mdp, vec![there, back]);
    let graph = Graph::new(&product, &item()).unwrap();
    let run = |item: &crate::exact_probabilistic::item::ItemExec<'_>| {
        fraction_bias(
            &graph,
            &[0, 1],
            &[true, false],
            &[vec![0], vec![0]],
            &ratio(2, 3),
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            item,
            0,
            FractionWeight::Elapsed,
        )
    };
    let (policy, bias, _) = run(&item()).unwrap();
    assert_eq!(policy, vec![Some(0), Some(0)]);
    assert_eq!(bias, vec![zero(), ratio(-2, 3)]);
    let none = crate::exact_probabilistic::item::fixture::item_with(Cancel::new(), 0);
    assert!(matches!(
        run(&none),
        Err(UnboundedError::Stopped(stop)) if stop.0.cause == StopCause::SearchLimit
    ));
}

/// Trace: FR-203-AC-28. The dense system is refused against the working-
/// storage ceiling before any row exists: a request for 2^40 rows would abort
/// the process if it were allocated, and the bound is exact to the byte.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn dense_system_is_refused_before_its_rows_are_allocated() {
    let at = |max_bytes| Dense {
        max_bytes,
        max_rational_bits: u64::MAX,
    };
    let evaluator = item();
    let default_bound = ExactProbLimits::default().document.storage_bytes;
    assert!(matches!(
        dense_system(1 << 40, at(default_bound), &evaluator),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        dense_system(usize::MAX, at(u64::MAX), &evaluator),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    let rows = 5_usize;
    let exact = u64::try_from(rows * (rows + 1) * DENSE_CELL_BYTES).expect("small matrix");
    let Ok(matrix) = dense_system(rows, at(exact), &evaluator) else {
        panic!("a matrix of exactly the bound fits");
    };
    assert_eq!(matrix.len(), rows);
    assert!(matrix.iter().all(|row| row.len() == rows + 1));
    assert!(matches!(
        dense_system(rows, at(exact - 1), &evaluator),
        Err(UnboundedError::MaxWorkingBytes)
    ));
}

/// Trace: FR-203-AC-28. A handle cancelled while the elimination runs stops
/// it: the four-row system is built live, the handle is then cancelled, and
/// the elimination stops with the recorded cancellation instead of finishing.
// PORT-JUDGEMENT: the original tripped the handle from a poll observer
// (`Cancel::observing`, five polls in) and asserted the poll count. That
// constructor is `cfg(test)` and `pub(crate)` in filament-exact, so this
// crate cannot observe polls. The handle is cancelled after the matrix is
// built; the stop and `tripped()` assertions are kept, the poll count is not.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn a_cancelled_handle_stops_the_elimination() {
    let cancel = Cancel::new();
    let item = crate::exact_probabilistic::item::fixture::item_with(cancel.clone(), u64::MAX);
    let dense = Dense::unlimited();
    let mut matrix = dense_system(4, dense, &item).expect("a four-row system fits");
    for (row_index, row) in matrix.iter_mut().enumerate() {
        row[row_index] = one();
        row[4] = one();
    }
    cancel.cancel(CancelCause::Requested);
    assert!(matches!(
        solve_linear(matrix, dense, &item),
        Err(UnboundedError::Stopped(stop))
            if stop.0.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
}

/// Trace: FR-203-AC-28. A solve whose policy evaluation needs a matrix
/// larger than `document.storage_bytes` stops with `MaxWorkingBytes`; the
/// default bound decides the same product.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn policy_evaluation_stops_at_the_working_storage_limit() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, one()),
            edge(1, 2, ratio(1, 2)),
            edge(1, 3, ratio(1, 2)),
            edge(2, 2, one()),
            edge(3, 3, one()),
        ],
    );
    let target = [false, false, true, false];
    let one_row = u64::try_from(std::mem::size_of::<Q>()).expect("small");
    let mut limits = ExactProbLimits::default();
    limits.document.storage_bytes = one_row;
    assert!(matches!(
        decide_reachability(&product, &target, UnboundedObjective::Max, &limits, &item(),),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    let decided = decide_reachability(
        &product,
        &target,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    );
    assert!(decided.is_ok(), "{:?}", decided.err());
}

/// The qualitative pass settles the long deterministic chain. The stochastic
/// cycle needs sparse elimination and exercises fill-in.
#[trace("FR-198-AC-3", "FR-203-AC-28")]
#[test]
fn policy_evaluation_uses_sparse_exact_storage_for_stochastic_and_long_rows() {
    let states = 10_001;
    let product = long_deterministic_chain(states);
    let mut target = vec![false; states];
    target[states - 1] = true;
    let mut limits = ExactProbLimits::default();
    limits.document.storage_bytes = 1_u64 << 30;
    assert!(matches!(
        dense_system(
            states - 1,
            Dense {
                max_bytes: limits.document.storage_bytes,
                max_rational_bits: limits.max_rational_bits,
            },
            &item(),
        ),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    #[cfg(feature = "test-support")]
    let exec = crate::exact_probabilistic::item::fixture::item_with(
        Cancel::observing(|| {
            assert!(
                !solving_exact_equations(),
                "the deterministic chain entered numeric policy evaluation"
            );
        }),
        u64::MAX,
    );
    #[cfg(not(feature = "test-support"))]
    let exec = item();
    let result = decide_reachability(&product, &target, UnboundedObjective::Max, &limits, &exec)
        .expect("the deterministic chain is exact from graph reachability");
    assert_eq!(result.values.len(), states);
    assert!(result
        .values
        .iter()
        .all(|value| *value == ExtRational::Finite(one())));

    let stochastic_cycle = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, ratio(1, 2)),
            edge(0, 3, ratio(1, 2)),
            edge(1, 2, ratio(1, 2)),
            edge(1, 3, ratio(1, 2)),
            edge(2, 0, ratio(1, 2)),
            edge(2, 3, ratio(1, 2)),
            edge(3, 3, one()),
        ],
    );
    let result = decide_reachability(
        &stochastic_cycle,
        &[false, false, false, true],
        UnboundedObjective::Max,
        &limits,
        &item(),
    )
    .expect("stochastic selected-policy rows solve with exact sparse fill-in");
    assert_eq!(
        result.values,
        vec![
            ExtRational::Finite(one()),
            ExtRational::Finite(one()),
            ExtRational::Finite(one()),
            ExtRational::Finite(one()),
        ]
    );

    let size = 3_usize;
    let base_bytes =
        size * (2 * std::mem::size_of::<Vec<(usize, Q)>>() + 2 * std::mem::size_of::<Q>());
    let dense = |max_bytes| Dense {
        max_bytes,
        max_rational_bits: u64::MAX,
    };
    assert!(matches!(
        SparseSystem::new(size, dense(base_bytes as u64 - 1), &item()),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(SparseSystem::new(size, dense(base_bytes as u64), &item()).is_ok());
}

#[trace("FR-198-AC-7")]
#[test]
fn policy_evaluation_checks_the_assembled_rational() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, ratio(1, 14)),
            edge(0, 2, ratio(1, 18)),
            edge(0, 3, ratio(3, 7)),
            edge(0, 4, ratio(4, 9)),
            edge(1, 1, one()),
            edge(2, 2, one()),
            edge(3, 3, one()),
            edge(4, 4, one()),
        ],
    );
    let limits = ExactProbLimits {
        max_rational_bits: 5,
        ..ExactProbLimits::default()
    };
    let result = decide_reachability(
        &product,
        &[false, true, true, true, true],
        UnboundedObjective::Max,
        &limits,
        &item(),
    )
    .expect("the assembled right-hand side is one");
    assert_eq!(result.values[0], ExtRational::Finite(one()));
}

#[cfg(feature = "test-support")]
#[trace("FR-203-AC-28")]
#[test]
fn policy_evaluation_preserves_cancellation() {
    use std::sync::{Arc, OnceLock};

    let handle = Arc::new(OnceLock::<Cancel>::new());
    let observer = Arc::downgrade(&handle);
    let cancel = Cancel::observing(move || {
        if solving_exact_equations() {
            if let Some(handle) = observer.upgrade().and_then(|slot| slot.get().cloned()) {
                handle.cancel(CancelCause::Requested);
            }
        }
    });
    assert!(handle.set(cancel.clone()).is_ok());
    let exec = crate::exact_probabilistic::item::fixture::item_with(cancel, u64::MAX);
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, ratio(1, 2)),
            edge(0, 2, ratio(1, 2)),
            edge(1, 0, ratio(1, 2)),
            edge(1, 2, ratio(1, 2)),
            edge(2, 2, one()),
        ],
    );
    assert!(matches!(
        decide_reachability(
            &product,
            &[false, false, true],
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &exec,
        ),
        Err(UnboundedError::Stopped(stop))
            if stop.0.cause == fsl_foundation::stop_record::StopCause::Cancelled
    ));
}

/// Trace: FR-203-AC-28. Each of the four dense-system call sites (policy,
/// reward policy, stationary distribution, bias) refuses against a zero
/// ceiling before building its matrix.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn every_dense_call_site_checks_the_ceiling() {
    let product = graph(
        ProductKind::Dtmc,
        vec![edge(0, 1, one()), edge(1, 0, one())],
    );
    let sink_product = graph(
        ProductKind::Dtmc,
        vec![edge(0, 1, one()), edge(1, 1, one())],
    );
    let evaluator = item();
    let graph = Graph::new(&product, &evaluator).expect("a two-state chain");
    let dense = Dense {
        max_bytes: 0,
        max_rational_bits: u64::MAX,
    };
    let policy = vec![Some(0), Some(0)];
    let none = vec![None, None];
    let flags = [false, false];
    let zeros = vec![zero(), zero()];
    assert!(matches!(
        evaluate_policy(&graph, &none, &policy, dense, &evaluator),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        evaluate_reward_policy(
            &Graph::new(&sink_product, &evaluator).expect("a chain into a target"),
            &[None, Some(zero())],
            &[false, true],
            &flags,
            "r",
            &policy,
            dense,
            &evaluator
        ),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        stationary_distribution_with_policy(&graph, &[0, 1], &policy, dense, &evaluator),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        component_bias(
            &graph,
            &[0, 1],
            &zeros,
            &zeros,
            &zero(),
            &policy,
            0,
            dense,
            &evaluator
        ),
        Err(UnboundedError::MaxWorkingBytes)
    ));
}

/// Trace: FR-198-AC-3.
#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn unbounded_reachability_solves_a_self_looping_markov_chain_exactly() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let result = decide_reachability(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("a finite DTMC reachability problem");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_eq!(result.values[1], ExtRational::Finite(one()));
    assert_eq!(result.values[2], ExtRational::Finite(zero()));
}

#[trace("TC-636", "FR-201-AC-23", "FR-198-AC-3")]
#[test]
fn nominal_mdp_with_one_action_uses_exact_chain_boundaries_for_both_extrema() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_reachability(
            &product,
            &[false, true, false],
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .unwrap();
        assert_eq!(
            result.values,
            vec![
                ExtRational::Finite(ratio(1, 2)),
                ExtRational::Finite(one()),
                ExtRational::Finite(zero())
            ]
        );
    }
    assert_eq!(product.kind, ProductKind::Mdp);
}

/// Trace: the requirement's unbounded temporal forms.
#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn until_stops_when_the_left_predicate_fails() {
    let product = graph(
        ProductKind::Dtmc,
        vec![edge(0, 1, one()), edge(1, 2, one()), edge(2, 2, one())],
    );
    let result = decide_until(
        &product,
        &[true, false, true],
        &[false, false, true],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("until treats a failed left predicate as a terminal failure");
    assert_eq!(result.values[0], ExtRational::Finite(zero()));
    assert_eq!(result.values[1], ExtRational::Finite(zero()));
    assert_eq!(result.values[2], ExtRational::Finite(one()));
}

#[test]
fn until_reports_invalid_source_state_instead_of_panicking() {
    let mut product = graph(ProductKind::Dtmc, vec![edge(0, 0, one())]);
    product.edges[0].from = ProbStateId(1);
    assert_eq!(
        decide_until(
            &product,
            &[true],
            &[false],
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &item(),
        ),
        Err(UnboundedError::InvalidState)
    );
}

/// Trace: the requirement's unbounded temporal forms.
#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn always_is_the_complement_of_eventually_not() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, ratio(1, 2)),
            edge(0, 2, ratio(1, 2)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let result = decide_always(
        &product,
        &[true, false, true],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("always complements eventual failure");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_eq!(result.values[1], ExtRational::Finite(zero()));
    assert_eq!(result.values[2], ExtRational::Finite(one()));
}

/// Trace: FR-198-AC-3.
#[trace("TC-633", "FR-198-AC-3")]
#[test]
fn interval_bounds_round_outward_and_separate_a_threshold() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let result = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(2, 5),
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("intervals separate the threshold");
    let UnboundedOutcome::Bounds {
        lower,
        upper,
        sweeps,
        ..
    } = result
    else {
        panic!("the interval should decide: {result:?}");
    };
    assert_eq!(sweeps, 2);
    assert!(gt(&rat(&lower[0]), &ratio(2, 5)));
    assert!(lt(&rat(&lower[0]), &ratio(1, 2)));
    assert!(gt(&rat(&upper[0]), &ratio(1, 2)));
    assert!(lt(&rat(&upper[0]), &ratio(3, 5)));
}

/// FR-198-AC-5's rule on a component that also holds the target: `s` (state
/// 0) has the self-loop `wait` first and `go` to the target second, and the
/// target returns to `s`. By hand the maximum is 1 and only `go` attains it,
/// although both reach the same iterate value.
#[trace("TC-633", "FR-198-AC-5")]
#[test]
fn interval_witness_leaves_an_end_component_beside_the_target() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 0),
            choice_edge(0, 1, one(), 1),
            edge(1, 0, one()),
        ],
    );
    let result = decide_reachability_threshold(
        &product,
        &[false, true],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("intervals separate the threshold");
    let UnboundedOutcome::Bounds { lower, policy, .. } = result else {
        panic!("the interval should decide: {result:?}");
    };
    assert_eq!(rat(&lower[0]), one());
    assert_eq!(policy[0], Some(1), "`wait` never reaches the target");
}

/// Trace: FR-198-AC-1.
#[trace("TC-633", "FR-198-AC-1")]
#[test]
fn scheduler_minimum_and_maximum_apply_qualitative_sets() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 4),
            choice_edge(0, 1, one(), 5),
            edge(1, 1, one()),
        ],
    );
    let minimum = decide_reachability(
        &product,
        &[false, true],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("wait is a zero-probability scheduler");
    let maximum = decide_reachability(
        &product,
        &[false, true],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("take reaches the target");
    assert_eq!(minimum.values[0], ExtRational::Finite(zero()));
    assert_eq!(maximum.values[0], ExtRational::Finite(one()));
    assert_eq!(minimum.policy[0], Some(0));
    assert_eq!(maximum.policy[0], Some(1));

    let link = graph(
        ProductKind::Mdp,
        vec![
            edge(0, 1, ratio(24, 25)),
            edge(0, 2, ratio(1, 25)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let delivery = decide_reachability(
        &link,
        &[false, true, false],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the Link delivery probability is exact");
    assert_eq!(delivery.values[0], ExtRational::Finite(ratio(24, 25)));
}

/// Trace: FR-198-AC-4.
#[trace("TC-633", "FR-198-AC-4")]
#[test]
fn equal_threshold_falls_back_to_policy_iteration_and_observes_its_budget() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let limits = ExactProbLimits {
        max_iterations: 3,
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    let stopped = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &limits,
        &item(),
    )
    .expect("budget is a typed solver result");
    assert_eq!(
        stopped,
        UnboundedOutcome::Stopped(
            fsl_replay_base::limits::model_check_limits::ExactProbLimit::MaxPolicyIterations
        )
    );
    let solved_limits = ExactProbLimits {
        max_iterations: 3,
        max_policy_iterations: 10,
        ..ExactProbLimits::default()
    };
    let first = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &solved_limits,
        &item(),
    )
    .expect("policy iteration decides at equality");
    let second = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &solved_limits,
        &item(),
    )
    .expect("the exact result is deterministic");
    assert_eq!(first, second);
    let UnboundedOutcome::Exact(exact) = first else {
        panic!("equality is settled exactly: {first:?}");
    };
    assert_eq!(exact.values[0], ExtRational::Finite(ratio(1, 2)));
}

/// Trace: FR-198-AC-4.
#[trace("TC-633", "FR-198-AC-4")]
#[test]
fn shared_budget_enforces_policy_iteration_bound() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let limits = ExactProbLimits {
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    let error = decide_reachability(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &limits,
        &item(),
    )
    .expect_err("the policy-iteration allowance is exhausted");
    assert_eq!(error, UnboundedError::MaxPolicyIterations);
}

/// `Loop`: the live state steps to itself, to the goal and to failure.
fn loop_product() -> ProbProduct {
    graph(
        ProductKind::Mdp,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    )
}

/// The budget bounds the numerator and the denominator separately: `1/2`
/// takes one bit and two.
#[trace("TC-633", "FR-198-AC-7")]
#[test]
fn a_value_whose_parts_fit_the_rational_budget_is_exact() {
    let outcome = decide_reachability_threshold(
        &loop_product(),
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &ExactProbLimits {
            max_iterations: 3,
            max_rational_bits: 2,
            ..ExactProbLimits::default()
        },
        &item(),
    )
    .expect("policy iteration solves within the budget");
    let UnboundedOutcome::Exact(exact) = outcome else {
        panic!("both parts of 1/2 fit two bits: {outcome:?}");
    };
    assert_eq!(exact.values[0], ExtRational::Finite(ratio(1, 2)));
}

/// A value the graph alone decides still takes bits: `0` and `1` have a
/// one-bit denominator, so no solve keeps them under a budget of zero.
#[trace("TC-633", "FR-198-AC-8")]
#[test]
fn a_graph_only_solve_past_the_rational_budget_keeps_no_value() {
    // A target and a state that never reaches it: nothing is left to solve.
    let product = graph(
        ProductKind::Dtmc,
        vec![edge(0, 0, one()), edge(1, 1, one())],
    );
    let solve = |max_rational_bits| {
        decide_reachability(
            &product,
            &[true, false],
            UnboundedObjective::Max,
            &ExactProbLimits {
                max_rational_bits,
                ..ExactProbLimits::default()
            },
            &item(),
        )
    };
    assert_eq!(solve(0), Err(UnboundedError::MaxRationalBits));
    assert_eq!(
        solve(1).expect("one bit holds 0 and 1").values,
        [one(), zero()].map(ExtRational::Finite)
    );
}

/// The target's reward `0` still takes a one-bit denominator when the
/// graph alone decides every state.
#[trace("TC-633", "FR-198-AC-8")]
#[test]
fn a_graph_only_expected_reward_past_the_rational_budget_keeps_no_value() {
    // A target and a state that never reaches it, whose reward is infinite.
    let product = graph(
        ProductKind::Dtmc,
        vec![edge(0, 0, one()), edge(1, 1, one())],
    );
    let solve = |max_rational_bits| {
        decide_expected_reward(
            &product,
            &[true, false],
            "cost",
            UnboundedObjective::Max,
            &ExactProbLimits {
                max_rational_bits,
                ..ExactProbLimits::default()
            },
            &item(),
        )
    };
    assert_eq!(solve(0), Err(UnboundedError::MaxRationalBits));
    assert_eq!(
        solve(1).expect("one bit holds 0").values,
        [ExtRational::Finite(zero()), ExtRational::PlusInfinity]
    );
}

/// A solve past the budget keeps no value: interval iteration reruns at
/// doubled precision, and its sweeps are counted over every precision.
#[trace("TC-633", "FR-198-AC-8")]
#[test]
fn a_solve_past_the_rational_budget_decides_from_interval_iteration_only() {
    let threshold = ratio(12, 25);
    let decide = |max_precision_bits| {
        decide_reachability_threshold(
            &loop_product(),
            &[false, true, false],
            UnboundedObjective::Min,
            &threshold,
            &ExactProbLimits {
                max_iterations: 100,
                max_rational_bits: 1,
                precision_bits: 4,
                max_precision_bits,
                ..ExactProbLimits::default()
            },
            &item(),
        )
        .expect("a solve past the budget is not an error")
    };
    let raised = decide(16);
    let UnboundedOutcome::Bounds {
        lower,
        upper,
        precision_bits,
        sweeps,
        ..
    } = raised
    else {
        panic!("precision 8 separates the threshold: {raised:?}");
    };
    assert_eq!((precision_bits, sweeps), (8, 103));
    assert!(lt(&threshold, &rat(&lower[0])));
    assert!(le(&rat(&lower[0]), &ratio(1, 2)));
    assert!(le(&ratio(1, 2), &rat(&upper[0])));
    assert!(lt(&rat(&lower[0]), &rat(&upper[0])));
    let capped = decide(4);
    let UnboundedOutcome::PrecisionBudget { lower, upper } = capped else {
        panic!("precision 4 cannot separate the threshold: {capped:?}");
    };
    assert!(le(&rat(&lower[0]), &threshold) && le(&threshold, &rat(&upper[0])));
}

/// The exhausted rational budget retains its final outward interval.
#[trace("TC-633", "FR-198-AC-8")]
#[test]
fn rational_budget_returns_the_final_sound_interval() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(1, 3)),
            edge(0, 1, ratio(1, 3)),
            edge(0, 2, ratio(1, 3)),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let limits = ExactProbLimits {
        max_iterations: 3,
        max_rational_bits: 0,
        ..ExactProbLimits::default()
    };
    let result = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &limits,
        &item(),
    )
    .expect("the rational ceiling returns sound bounds");
    let UnboundedOutcome::PrecisionBudget { lower, upper } = result else {
        panic!("the rational ceiling is explicit: {result:?}");
    };
    assert!(le(&rat(&lower[0]), &ratio(1, 2)));
    assert!(ge(&rat(&upper[0]), &ratio(1, 2)));
}

/// Trace: FR-198-AC-5.
#[trace("TC-633", "FR-198-AC-5")]
#[test]
fn max_reachability_expands_a_collapsed_mec_through_its_exit_action() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 4),
            choice_edge(0, 1, ratio(1, 2), 5),
            choice_edge(0, 2, ratio(1, 2), 5),
            edge(1, 1, one()),
            edge(2, 2, one()),
        ],
    );
    let result = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 4),
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("MEC collapse decides the threshold");
    let UnboundedOutcome::Bounds {
        lower,
        upper,
        policy,
        ..
    } = result
    else {
        panic!("the one-sweep interval decides: {result:?}");
    };
    assert_eq!(rat(&lower[0]), ratio(1, 2));
    assert_eq!(rat(&upper[0]), ratio(1, 2));
    assert_eq!(policy[0], Some(1));
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn expected_reward_is_infinite_when_the_target_cannot_be_reached() {
    let mut loop_edge = edge(0, 0, one());
    push_reward(&mut loop_edge, "cost", Value::Integer(Integer::one()));
    let product = graph(ProductKind::Dtmc, vec![loop_edge, edge(1, 1, one())]);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_expected_reward(
            &product,
            &[false, true],
            "cost",
            objective,
            &ExactProbLimits::default(),
            &item(),
        )
        .expect("unbounded reward is decided by graph structure");
        assert_eq!(result.values[0], ExtRational::PlusInfinity);
    }
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn expected_reward_is_solved_exactly_when_the_target_is_almost_sure() {
    let mut loop_edge = edge(0, 0, ratio(1, 2));
    push_reward(&mut loop_edge, "cost", Value::Integer(Integer::one()));
    let mut target_edge = edge(0, 1, ratio(1, 2));
    push_reward(&mut target_edge, "cost", Value::Integer(Integer::one()));
    let product = graph(
        ProductKind::Dtmc,
        vec![loop_edge, target_edge, edge(1, 1, one())],
    );
    let result = decide_expected_reward(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the target is reached almost surely");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(2, 1)));
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn shared_budget_enforces_expected_reward_iteration_bound() {
    let action_a = 7;
    let mut a_loop = choice_edge(0, 0, ratio(1, 11), action_a);
    push_reward(&mut a_loop, "cost", Value::Integer(Integer::one()));
    let mut a_goal = choice_edge(0, 1, ratio(10, 11), action_a);
    push_reward(&mut a_goal, "cost", Value::Integer(Integer::one()));
    let product = graph(ProductKind::Mdp, vec![a_loop, a_goal, edge(1, 1, one())]);
    let limits = ExactProbLimits {
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    let error = decide_expected_reward(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Min,
        &limits,
        &item(),
    )
    .expect_err("the policy-iteration allowance is exhausted");
    assert_eq!(error, UnboundedError::MaxPolicyIterations);
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn expected_reward_minimum_and_maximum_choose_exact_policies() {
    let action_a = 7;
    let action_b = 8;
    let mut a_loop = choice_edge(0, 0, ratio(1, 11), action_a);
    push_reward(&mut a_loop, "cost", Value::Integer(Integer::one()));
    let mut a_goal = choice_edge(0, 1, ratio(10, 11), action_a);
    push_reward(&mut a_goal, "cost", Value::Integer(Integer::one()));
    let mut b_loop = choice_edge(0, 0, ratio(1, 6), action_b);
    push_reward(&mut b_loop, "cost", Value::Integer(Integer::one()));
    let mut b_goal = choice_edge(0, 1, ratio(5, 6), action_b);
    push_reward(&mut b_goal, "cost", Value::Integer(Integer::one()));
    let product = graph(
        ProductKind::Mdp,
        vec![a_loop, a_goal, b_loop, b_goal, edge(1, 1, one())],
    );
    let minimum = decide_expected_reward(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("both actions reach the target almost surely");
    let maximum = decide_expected_reward(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("both actions reach the target almost surely");
    assert_eq!(minimum.values[0], ExtRational::Finite(ratio(11, 10)));
    assert_eq!(maximum.values[0], ExtRational::Finite(ratio(6, 5)));
    assert_eq!(minimum.policy[0], Some(0));
    assert_eq!(maximum.policy[0], Some(1));
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn minimum_expected_reward_rejects_an_action_into_an_infinite_child() {
    let mut good = choice_edge(0, 1, one(), 1);
    push_reward(&mut good, "cost", Value::Integer(Integer::from(10_i64)));
    let mut bad_target = choice_edge(0, 1, ratio(1, 2), 2);
    push_reward(&mut bad_target, "cost", Value::Integer(Integer::zero()));
    let mut bad_recurrent = choice_edge(0, 2, ratio(1, 2), 2);
    push_reward(&mut bad_recurrent, "cost", Value::Integer(Integer::zero()));
    let mut recurrent = choice_edge(2, 2, one(), 3);
    push_reward(&mut recurrent, "cost", Value::Integer(Integer::one()));
    let product = graph(
        ProductKind::Mdp,
        vec![
            good,
            bad_target,
            bad_recurrent,
            edge(1, 1, one()),
            recurrent,
        ],
    );
    let result = decide_expected_reward(
        &product,
        &[false, true, false],
        "cost",
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the good action is the finite minimum");
    assert_eq!(result.values[0], ExtRational::Finite(ratio(10, 1)));
    assert_eq!(result.values[2], ExtRational::PlusInfinity);
    assert_eq!(result.policy[0], Some(0));
}

/// Trace: FR-199-AC-1.
#[trace("TC-634", "FR-199-AC-1")]
#[test]
fn workload_long_run_fraction_uses_an_exact_stationary_distribution() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(3, 4)),
            edge(0, 1, ratio(1, 4)),
            edge(1, 0, one()),
        ],
    );
    let result = decide_long_run_workload(
        &product,
        &[true, false],
        None,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the finite DTMC has a BSCC");
    assert_eq!(result.components.len(), 1);
    assert_eq!(result.components[0].rho, ratio(4, 5));
    assert_eq!(result.gain_bias[0].gain, ratio(4, 5));
    assert_eq!(
        result.gain_bias[0].bias,
        vec![(ProbStateId(0), zero()), (ProbStateId(1), ratio(-4, 5)),]
    );

    let authored = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(1999, 2000)),
            edge(0, 1, ratio(1, 2000)),
            edge(1, 0, ratio(9, 10)),
            edge(1, 1, ratio(1, 10)),
        ],
    );
    let authored_result = decide_long_run_workload(
        &authored,
        &[true, false],
        None,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the authored workload BSCC is irreducible");
    assert_eq!(authored_result.components[0].rho, ratio(1800, 1801));
    assert_eq!(authored_result.gain_bias[0].gain, ratio(1800, 1801));
    assert_eq!(
        authored_result.gain_bias[0].bias,
        vec![
            (ProbStateId(0), zero()),
            (ProbStateId(1), ratio(-2000, 1801)),
        ]
    );
    assert_eq!(result.values[0], ExtRational::Finite(ratio(4, 5)));
    assert_eq!(result.values[1], ExtRational::Finite(ratio(4, 5)));

    let mut up_self = edge(0, 0, ratio(3, 4));
    push_reward(&mut up_self, "duration", Value::Integer(Integer::one()));
    let mut up_down = edge(0, 1, ratio(1, 4));
    push_reward(&mut up_down, "duration", Value::Integer(Integer::one()));
    let mut down_up = edge(1, 0, one());
    push_reward(
        &mut down_up,
        "duration",
        Value::Integer(Integer::from(3_i64)),
    );
    let weighted = graph(ProductKind::Dtmc, vec![up_self, up_down, down_up]);
    let weighted_result = decide_long_run_workload(
        &weighted,
        &[true, false],
        Some("duration"),
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("duration gives each position its leaving-step weight");
    assert_eq!(weighted_result.components[0].rho, ratio(4, 7));
}

/// Trace: FR-199-AC-3, FR-199-AC-4. A component whose every step has weight 0
/// takes its unweighted fraction: one state where `P` holds gives `1`.
#[trace("TC-634", "FR-199-AC-3")]
#[trace("TC-2177", "FR-199-AC-4")]
#[test]
fn a_zero_weight_component_takes_its_unweighted_fraction() {
    let mut zero_weight = edge(0, 0, one());
    push_reward(
        &mut zero_weight,
        "duration",
        Value::Integer(Integer::zero()),
    );
    let zero_component = graph(ProductKind::Dtmc, vec![zero_weight]);
    let result = decide_long_run_workload(
        &zero_component,
        &[true],
        Some("duration"),
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("a zero-weight component has its unweighted fraction");
    assert_eq!(result.components[0].rho, ratio(1, 1));
}

/// Trace: FR-199-AC-2.
#[trace("TC-634", "FR-199-AC-2")]
#[test]
fn mdp_long_run_optimizes_exact_fractions_per_mec() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, ratio(1999, 2000), 1),
            choice_edge(0, 1, ratio(1, 2000), 1),
            choice_edge(1, 0, ratio(9, 10), 2),
            choice_edge(1, 1, ratio(1, 10), 2),
            choice_edge(1, 0, ratio(1, 2), 3),
            choice_edge(1, 1, ratio(1, 2), 3),
        ],
    );
    let limits = ExactProbLimits::default();
    let minimum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Min,
        &limits,
        &item(),
    )
    .expect("the MDP MEC has two exact policies");
    let maximum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Max,
        &limits,
        &item(),
    )
    .expect("the MDP MEC has two exact policies");
    assert_eq!(minimum.components[0].rho, ratio(1000, 1001));
    assert_eq!(maximum.components[0].rho, ratio(1800, 1801));
    assert_eq!(minimum.policy.as_ref().and_then(|p| p[1]), Some(1));
    assert_eq!(maximum.policy.as_ref().and_then(|p| p[1]), Some(0));

    let workload = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(1999, 2000)),
            edge(0, 1, ratio(1, 2000)),
            edge(1, 0, ratio(7, 10)),
            edge(1, 1, ratio(3, 10)),
        ],
    );
    let expected = decide_long_run_workload(&workload, &[true, false], None, &limits, &item())
        .expect("the workload chooses the two repairs equally");
    assert_eq!(expected.components[0].rho, ratio(1400, 1401));
}

/// Trace: FR-199-AC-2.
#[trace("TC-634", "FR-199-AC-2")]
#[test]
fn mdp_long_run_uses_a_proper_sub_mec_reachable_from_the_maximal_mec() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 1),
            choice_edge(0, 1, one(), 2),
            choice_edge(1, 0, one(), 3),
        ],
    );
    let result = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the scheduler can reach and remain in the proper end component");
    assert_eq!(result.components.len(), 1);
    assert_eq!(
        result.components[0].states,
        vec![ProbStateId(0), ProbStateId(1)]
    );
    assert_eq!(result.components[0].rho, one());
    assert_eq!(
        result.values,
        vec![ExtRational::Finite(one()), ExtRational::Finite(one())]
    );
    assert_eq!(result.policy.as_ref().and_then(|policy| policy[0]), Some(0));
    assert_eq!(result.policy.as_ref().and_then(|policy| policy[1]), Some(0));
}

/// A policy that stays at each state has two bottom SCCs with different
/// values. An alternate policy can route every starting state to either
/// optimal recurrent class, so the extremum is uniform over the MEC.
#[trace("TC-634", "FR-199-AC-2")]
#[test]
fn mdp_long_run_routes_the_whole_mec_to_the_optimal_of_multiple_bsccs() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 0, one(), 1),
            choice_edge(0, 1, one(), 2),
            choice_edge(1, 1, one(), 3),
            choice_edge(1, 0, one(), 4),
        ],
    );
    let minimum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the scheduler can route both states to B");
    let maximum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the scheduler can route both states to A");
    assert_eq!(minimum.components[0].rho, zero());
    assert_eq!(minimum.values, vec![ExtRational::Finite(zero()); 2]);
    assert_eq!(
        minimum.policy.as_ref().and_then(|policy| policy[0]),
        Some(1)
    );
    assert_eq!(
        minimum.policy.as_ref().and_then(|policy| policy[1]),
        Some(0)
    );
    assert_eq!(
        minimum.gain_bias[0].bias,
        vec![(ProbStateId(0), one()), (ProbStateId(1), zero())]
    );
    assert_eq!(maximum.components[0].rho, one());
    assert_eq!(maximum.values, vec![ExtRational::Finite(one()); 2]);
    assert_eq!(
        maximum.policy.as_ref().and_then(|policy| policy[0]),
        Some(0)
    );
    assert_eq!(
        maximum.policy.as_ref().and_then(|policy| policy[1]),
        Some(1)
    );
    assert_eq!(
        maximum.gain_bias[0].bias,
        vec![(ProbStateId(0), zero()), (ProbStateId(1), ratio(-1, 1))]
    );
}

/// A stochastic transient action at S reaches A or B; B then reaches A.
/// The policy can reach the optimal proper end component {A} almost
/// surely even though the first step branches probabilistically.
#[trace("TC-634", "FR-199-AC-2")]
#[test]
fn mdp_long_run_routes_probabilistic_transient_successors_to_a_sub_mec() {
    let product = graph(
        ProductKind::Mdp,
        vec![
            choice_edge(0, 1, ratio(1, 2), 1),
            choice_edge(0, 2, ratio(1, 2), 1),
            choice_edge(1, 1, one(), 2),
            choice_edge(1, 0, one(), 3),
            choice_edge(2, 1, one(), 4),
        ],
    );
    let predicate = [false, true, false];
    let maximum = decide_long_run_mdp(
        &product,
        &predicate,
        None,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("both probabilistic route branches reach the optimal sub-MEC");
    assert_eq!(maximum.components.len(), 1);
    assert_eq!(maximum.components[0].states.len(), 3);
    assert_eq!(maximum.components[0].rho, one());
    assert_eq!(maximum.values, vec![ExtRational::Finite(one()); 3]);
    assert_eq!(
        maximum.policy.as_ref().and_then(|policy| policy[0]),
        Some(0)
    );
    assert_eq!(
        maximum.policy.as_ref().and_then(|policy| policy[1]),
        Some(0)
    );
    assert_eq!(
        maximum.policy.as_ref().and_then(|policy| policy[2]),
        Some(0)
    );

    let minimum = decide_long_run_mdp(
        &product,
        &predicate,
        None,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("the minimum can use a recurrent policy that includes the route");
    assert_eq!(minimum.components.len(), 1);
    assert_eq!(minimum.components[0].rho, ratio(2, 5));
    assert_eq!(minimum.values, vec![ExtRational::Finite(ratio(2, 5)); 3]);
    assert_eq!(
        minimum.policy.as_ref().and_then(|policy| policy[0]),
        Some(0)
    );
    assert_eq!(
        minimum.policy.as_ref().and_then(|policy| policy[1]),
        Some(1)
    );
    assert_eq!(
        minimum.policy.as_ref().and_then(|policy| policy[2]),
        Some(0)
    );
}

/// Two bottom components keep the shared kernel's order (reverse finish
/// of the first pass), not first-member order: {2, 3} precedes {1}.
// Characterisation test: no FR-196 acceptance criterion covers the shared-kernel reuse yet.
#[test]
fn long_run_components_keep_the_shared_kernel_order() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 1, ratio(1, 2)),
            edge(0, 2, ratio(1, 2)),
            edge(1, 1, one()),
            edge(2, 3, one()),
            edge(3, 2, one()),
        ],
    );
    let result = decide_long_run_workload(
        &product,
        &[true, false, true, false],
        None,
        &ExactProbLimits::default(),
        &item(),
    )
    .expect("two bottom components");
    assert_eq!(
        result
            .components
            .iter()
            .map(|component| component.states.clone())
            .collect::<Vec<_>>(),
        vec![vec![ProbStateId(2), ProbStateId(3)], vec![ProbStateId(1)]]
    );
}

/// Refused growth: a rational above the bit budget is refused, not kept.
// Characterisation test: no FR-196 acceptance criterion covers the shared-kernel reuse yet.
#[test]
fn long_run_refuses_rationals_above_the_bit_budget() {
    let product = graph(
        ProductKind::Dtmc,
        vec![
            edge(0, 0, ratio(3, 4)),
            edge(0, 1, ratio(1, 4)),
            edge(1, 0, one()),
        ],
    );
    let limits = ExactProbLimits {
        max_rational_bits: 1,
        ..ExactProbLimits::default()
    };
    assert_eq!(
        decide_long_run_workload(&product, &[true, false], None, &limits, &item()).map(|_| ()),
        Err(UnboundedError::MaxRationalBits)
    );
}

/// Consumed work: a zero working-storage allowance refuses the dense
/// stationary solve of the shared decomposition's bottom component.
#[trace("FR-203-AC-28")]
#[test]
fn long_run_refuses_a_zero_working_storage_allowance() {
    let product = graph(ProductKind::Dtmc, vec![edge(0, 0, one())]);
    let mut limits = ExactProbLimits::default();
    limits.document.storage_bytes = 0;
    assert_eq!(
        decide_long_run_workload(&product, &[true], None, &limits, &item()).map(|_| ()),
        Err(UnboundedError::MaxWorkingBytes)
    );
}

/// Cancellation reports the first cause: a later deadline does not
/// replace an earlier request.
// Characterisation test: no FR-196 acceptance criterion covers the shared-kernel reuse yet.
#[test]
fn long_run_cancellation_reports_the_first_cause() {
    let product = graph(ProductKind::Dtmc, vec![edge(0, 0, one())]);
    let cancel = Cancel::new();
    cancel.cancel(CancelCause::Requested);
    cancel.cancel(CancelCause::Deadline);
    let item = crate::exact_probabilistic::item::fixture::item_with(cancel, u64::MAX);
    let result =
        decide_long_run_workload(&product, &[true], None, &ExactProbLimits::default(), &item);
    assert!(
        matches!(&result, Err(UnboundedError::Stopped(stop))
            if stop.0.cause == fsl_foundation::stop_record::StopCause::Cancelled),
        "the first cause is the one recorded: {result:?}"
    );
}

#[trace("FR-199-AC-6")]
#[test]
fn weighted_actual_scheduler_routes_past_a_slack_zero_class_to_its_positive_attainer() {
    for zero_tie in [false, true] {
        let mut edges = vec![
            choice_edge(0, 0, one(), 0),
            choice_edge(0, 1, one(), 1),
            choice_edge(1, 1, one(), 0),
            choice_edge(1, 0, one(), 1),
            choice_edge(1, 0, one(), 2),
        ];
        for (edge, weight) in edges.iter_mut().zip([1_i64, 1, 0, 2, 1]) {
            edge.rewards = rewards_of("R", Value::Integer(weight.into()));
        }
        if zero_tie {
            let mut edge = choice_edge(0, 0, one(), 2);
            edge.rewards = rewards_of("R", Value::Integer(0_i64.into()));
            edges.insert(2, edge);
        }
        let mut product = graph(ProductKind::Mdp, edges);
        product.initial = vec![(0, None, ProbStateId(1))];
        let result = decide_long_run_mdp(
            &product,
            &[false, true],
            Some("R"),
            UnboundedObjective::Min,
            &ExactProbLimits::default(),
            &item(),
        )
        .unwrap();
        assert_eq!(result.values, vec![ExtRational::Finite(zero()); 2]);
        assert_eq!(result.component_policy.as_ref().unwrap()[1], Some(0),
        "the proof policy may retain the slack zero class; routing belongs to the actual scheduler");
        let source = Graph::new(&product, &item()).unwrap();
        let policy = result.policy.as_ref().unwrap();
        let mut induced = product.clone();
        induced.kind = ProductKind::Dtmc;
        induced.edges = source
            .choices
            .iter()
            .enumerate()
            .flat_map(|(state, choices)| {
                choices[policy[state].unwrap()]
                    .edges
                    .iter()
                    .map(|edge| (**edge).clone())
            })
            .collect();
        let actual = decide_long_run_workload(
            &induced,
            &[false, true],
            Some("R"),
            &ExactProbLimits::default(),
            &item(),
        )
        .unwrap();
        assert_eq!(
            actual.values, result.values,
            "the emitted scheduler must attain the computed optimum at every state"
        );
    }
}
