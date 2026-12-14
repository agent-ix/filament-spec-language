// SPDX-License-Identifier: AGPL-3.0-or-later
use super::*;
use crate::exact_probabilistic::ProbKey;
use fsl_replay_base::limits::spine_limits::default_accounting;
use ix_trace_rs::trace;

fn ratio(numerator: i64, denominator: i64) -> Rational {
    Rational::new(Integer::from(numerator), Integer::from(denominator))
        .expect("nonzero denominator")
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

fn edge(from: usize, to: usize, probability: Rational) -> ProbEdge {
    ProbEdge {
        from: ProbStateId(from),
        choice: ProductAction::TerminalStutter,
        action: None,
        draw: None,
        to: ProbStateId(to),
        probability,
        elapsed: Rational::from_integer(0_i64.into()),
        rewards: Vec::new(),
    }
}

fn choice_edge(from: usize, to: usize, probability: Rational, action: u8) -> ProbEdge {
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
        let cancel = Cancel::new();
        let result = decide_general_delay_long_run_mdp(
            &product,
            &[true, true],
            &[],
            objective,
            &ExactProbLimits::default(),
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    assert_eq!(Graph::new(&product).unwrap().choices[1].len(), 1);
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
    let minimum = decide_proper_terminal_expectation(
        &product,
        &terminal,
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("the reset process has proper policies");
    let maximum = decide_proper_terminal_expectation(
        &product,
        &terminal,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
    )
    .expect("the reset process has proper policies");
    assert_eq!(minimum.values[0], ExtRational::Finite(ratio(1, 2)));
    assert_eq!(maximum.values[0], ExtRational::Finite(one()));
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
    let cancel = Cancel::new();
    let result = decide_general_delay_long_run_mdp(
        &product,
        &[true, false],
        &[vec![1]],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &cancel,
        &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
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
        &cancel,
        &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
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
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
    assert_eq!(
        decide_general_delay_long_run_mdp(
            &product,
            &[true],
            &[],
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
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
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_delay_long_run_mdp(
            &product,
            &[true],
            objective,
            &ExactProbLimits::default(),
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
    for (objective, iterations) in [
        (UnboundedObjective::Min, 0),
        (UnboundedObjective::Min, 1_000),
        (UnboundedObjective::Max, 1_000),
    ] {
        let limits = ExactProbLimits {
            max_policy_iterations: iterations,
            ..ExactProbLimits::default()
        };
        let result = decide_delay_long_run_mdp(
            &product,
            &[false, false, true],
            objective,
            &limits,
            &cancel,
            &mut default_refinement_meter(&cancel),
        )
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
        &cancel,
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
            &cancel,
            &mut default_refinement_meter(&cancel),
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
    let cancel = Cancel::new();
    let mut meter = default_refinement_meter(&cancel);
    for (objective, expected) in [
        (UnboundedObjective::Min, ratio(1, 2)),
        (UnboundedObjective::Max, ratio(3, 4)),
    ] {
        let result =
            decide_delay_long_run_mdp(&product, &labels, objective, &limits, &cancel, &mut meter)
                .expect("each physical cycle has positive elapsed weight");
        assert_eq!(result.values[0], ExtRational::Finite(expected.clone()));
        assert_eq!(result.gain_bias[0].gain, expected);
        let positions = decide_long_run_mdp(&product, &labels, None, objective, &limits, &cancel)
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
    let cancel = Cancel::new();
    let mut meter = default_refinement_meter(&cancel);
    let result = decide_delay_long_run_mdp(
        &product,
        &[false, true, false, true, false],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &cancel,
        &mut meter,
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
    let cancel = Cancel::new();
    let mut meter = default_refinement_meter(&cancel);
    let result = decide_delay_long_run_mdp(
        &product,
        &[true, true, true],
        UnboundedObjective::Min,
        &ExactProbLimits::default(),
        &cancel,
        &mut meter,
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
    let duration = filament_exact::Identifier::new("duration").expect("identifier");
    for edge in &mut edges {
        edge.elapsed = one();
        edge.rewards
            .push((duration.clone(), Value::Integer(Integer::one())));
    }
    let product = graph(ProductKind::Mdp, edges);
    let labels = [true, false, true, false, false, false, false, false, false];
    let cancel = Cancel::new();
    let limits = ExactProbLimits::default();
    for mode in 0..4 {
        let mut product = product.clone();
        if mode == 3 {
            for edge in &mut product.edges {
                if edge.from.index() == 4 {
                    edge.rewards[0].1 = Value::Integer(Integer::zero());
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
                &cancel,
            ),
            1 | 3 => decide_long_run_mdp(
                &product,
                &labels,
                Some("duration"),
                UnboundedObjective::Max,
                &limits,
                &cancel,
            ),
            _ => decide_delay_long_run_mdp(
                &product,
                &labels,
                UnboundedObjective::Max,
                &limits,
                &cancel,
                &mut default_refinement_meter(&cancel),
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
                *bias[&edge.from.index()] >= centered.add(bias[&edge.to.index()]),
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
                *bias[&state.index()],
                centered.add(bias[&edge.to.index()]),
                "mode {mode}: selected action must attain the bias bound"
            );
        }
    }
}

/// Trace: FR-1041-AC-6. End-component refinement charges its graph walk
/// before processing a candidate, so a zero work allowance stops it.
#[trace("TC-3150", "FR-1041-AC-6")]
#[test]
fn fair_end_component_refinement_stops_at_its_work_limit() {
    let product = graph(ProductKind::Mdp, vec![edge(0, 0, ratio(1, 1))]);
    let graph = Graph::new(&product).expect("valid one-state graph");
    let cancel = Cancel::new();
    let mut meter = filament_exact::Meter::new(default_accounting(0)).with_cancel(cancel.clone());

    assert!(matches!(
        maximal_end_components_from_with_meter(
            &graph,
            [0].into_iter().collect(),
            &mut meter,
            &cancel,
        ),
        Err(UnboundedError::WorkLimit)
    ));
}

/// Trace: FR-1041-AC-6. Cancellation is polled at the start of a MEC walk.
#[trace("TC-3150", "FR-1041-AC-6")]
#[test]
fn fair_end_component_refinement_polls_cancellation_during_walk() {
    use std::sync::atomic::{AtomicU32, Ordering};
    use std::sync::{Arc, OnceLock};

    let product = graph(ProductKind::Mdp, vec![edge(0, 0, ratio(1, 1))]);
    let graph = Graph::new(&product).expect("valid one-state graph");
    let slot = Arc::new(OnceLock::<Cancel>::new());
    let weak = Arc::downgrade(&slot);
    let polls = AtomicU32::new(0);
    let cancel = Cancel::observing(move || {
        if polls.fetch_add(1, Ordering::Relaxed) == 0 {
            weak.upgrade()
                .expect("the test owns the cancel slot")
                .get()
                .expect("the cancel slot is initialized")
                .cancel(CancelCause::Requested);
        }
    });
    slot.set(cancel.clone()).expect("initialize once");
    let mut meter =
        filament_exact::Meter::new(default_accounting(u64::MAX)).with_cancel(cancel.clone());

    assert_eq!(
        maximal_end_components_from_with_meter(
            &graph,
            [0].into_iter().collect(),
            &mut meter,
            &cancel,
        ),
        Err(UnboundedError::Cancelled(CancelCause::Requested))
    );
}

/// The existing caller prefix and the solve share one Meter. Exhaust the
/// measured solve grant at its last back-substitution operation, rather
/// than at graph enumeration or matrix allocation.
#[trace("FR-203-AC-29", "FR-204-AC-45")]
#[test]
fn accounted_dense_solve_stops_at_its_unpaid_back_substitution() {
    let cancel = Cancel::new();
    let matrix = || {
        vec![
            vec![ratio(2, 1), one(), ratio(5, 1)],
            vec![one(), ratio(3, 1), ratio(7, 1)],
        ]
    };
    let run = |grant| {
        let mut meter = Meter::new(default_accounting(grant));
        for _ in 0..40 {
            charge_refinement_work(&mut meter, &cancel).expect("original caller prefix");
        }
        meter.enable_charge_capture(1000, 1000);
        let result = solve_linear_accounted(matrix(), Dense::unlimited(&cancel), 128, &mut meter);
        let work = meter.consumed(filament_exact::LimitKind::WorkUnits);
        let capture = meter.take_charge_capture().unwrap().unwrap();
        (result, work, capture)
    };
    let (result, required, _) = run(u64::MAX);
    assert_eq!(result.unwrap(), vec![ratio(8, 5), ratio(9, 5)]);
    assert!(required > 40);
    let (result, consumed, capture) = run(required - 1);
    let Err(UnboundedError::Accounting(error)) = result else {
        panic!("the unpaid solve charge must retain its native accounting cause");
    };
    assert_eq!(error.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(error.limit, required - 1);
    assert_eq!(
        error.charge_point,
        ChargePoint::RationalArithmeticArithmetic
    );
    assert_eq!(consumed, required - 1);
    let denied = capture.events().last().unwrap();
    assert_eq!(denied.point, ChargePoint::RationalArithmeticArithmetic);
    assert_eq!(denied.admission, filament_exact::ChargeAdmission::Denied);
    assert!(capture
        .events()
        .iter()
        .any(|event| event.point == ChargePoint::IntegerDivisionArithmetic));
}

/// Inputs and the final solution all fit in two bits. Elimination forms
/// larger coefficients, so an output-only bit check would wrongly accept.
#[trace("FR-203-AC-29", "FR-204-AC-45")]
#[test]
fn accounted_dense_solve_bounds_intermediates_before_forming_them() {
    let cancel = Cancel::new();
    let matrix = || {
        vec![
            vec![ratio(3, 1), ratio(2, 1), ratio(3, 1)],
            vec![ratio(2, 1), ratio(3, 1), ratio(2, 1)],
        ]
    };
    let mut meter = default_refinement_meter(&cancel);
    meter.enable_charge_capture(1000, 1000);
    assert_eq!(
        solve_linear_accounted(matrix(), Dense::unlimited(&cancel), 3, &mut meter),
        Err(UnboundedError::MaxRationalBits)
    );
    let captured = meter.take_charge_capture().unwrap().unwrap();
    // The last paid step selected an elimination pivot. Its next
    // multiplication would form 3*3=9 (four bits); the refusal precedes it.
    assert_eq!(
        captured.events().last().unwrap().point,
        ChargePoint::GraphEdge
    );
    assert_eq!(
        solve_linear_accounted(matrix(), Dense::unlimited(&cancel), 128, &mut meter).unwrap(),
        vec![one(), zero()]
    );
}

#[trace("FR-203-AC-29", "FR-204-AC-45")]
#[test]
fn accounted_dense_solve_retains_the_actual_scalar_accounting_denial() {
    let cancel = Cancel::new();
    let mut accounting = default_accounting(u64::MAX);
    accounting.integer_bits = 3;
    let mut meter = Meter::new(accounting);
    let matrix = vec![
        vec![ratio(3, 1), ratio(2, 1), ratio(3, 1)],
        vec![ratio(2, 1), ratio(3, 1), ratio(2, 1)],
    ];
    let Err(UnboundedError::Accounting(error)) =
        solve_linear_accounted(matrix, Dense::unlimited(&cancel), 128, &mut meter)
    else {
        panic!("the caller's integer ceiling must retain its native stop");
    };
    assert_eq!(error.limit_kind, filament_exact::LimitKind::IntegerBits);
    assert_eq!(error.limit, 3);
    assert_eq!(error.next_charge, Integer::from(4_u64));
    assert_eq!(error.charge_point, ChargePoint::IntegerArithmeticArithmetic);
}

/// Exercise the production fraction-bias entry, so bypassing the metered
/// solve cannot leave an unused, independently tested accounting helper.
#[trace("FR-203-AC-29", "FR-204-AC-45", "FR-199-AC-2", "FR-199-AC-6")]
#[test]
fn fraction_bias_preserves_the_caller_prefix_at_an_unpaid_solve_charge() {
    let cancel = Cancel::new();
    let mut there = edge(0, 1, one());
    there.elapsed = ratio(2, 1);
    let mut back = edge(1, 0, one());
    back.elapsed = one();
    let product = graph(ProductKind::Mdp, vec![there, back]);
    let graph = Graph::new(&product).unwrap();
    let run = |grant| {
        let mut meter = Meter::new(default_accounting(grant));
        for _ in 0..40 {
            charge_refinement_work(&mut meter, &cancel).unwrap();
        }
        meter.enable_charge_capture(1000, 1000);
        let result = fraction_bias(
            &graph,
            &[0, 1],
            &[true, false],
            &[vec![0], vec![0]],
            &ratio(2, 3),
            UnboundedObjective::Max,
            &ExactProbLimits::default(),
            &cancel,
            &mut meter,
            0,
            FractionWeight::Elapsed,
        );
        let consumed = meter.consumed(filament_exact::LimitKind::WorkUnits);
        let capture = meter.take_charge_capture().unwrap().unwrap();
        (result, consumed, capture)
    };
    let (result, _, capture) = run(u64::MAX);
    let (policy, bias, _) = result.unwrap();
    assert_eq!(policy, vec![Some(0), Some(0)]);
    assert_eq!(bias, vec![zero(), ratio(-2, 3)]);
    // Measure the actual numerical phase boundary, not a fixed price.
    let numerical = capture
        .events()
        .iter()
        .position(|event| event.point == ChargePoint::RationalArithmeticArithmetic)
        .expect("the real fraction-bias entry must charge its numerical solve");
    let grant = 40
        + capture.events()[..numerical]
            .iter()
            .map(|event| event.work_units.to_u64().unwrap())
            .sum::<u64>();
    let (result, consumed, _) = run(grant);
    let Err(UnboundedError::Accounting(error)) = result else {
        panic!("no bias is issued after an unpaid numerical charge");
    };
    assert_eq!(consumed, grant);
    assert_eq!(error.limit_kind, filament_exact::LimitKind::WorkUnits);
    assert_eq!(error.limit, grant);
    assert_eq!(
        error.charge_point,
        ChargePoint::RationalArithmeticArithmetic
    );
}

/// Trace: FR-203-AC-28. The dense system is refused against the working-
/// storage ceiling before any row exists: a request for 2^40 rows would abort
/// the process if it were allocated, and the bound is exact to the byte.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn dense_system_is_refused_before_its_rows_are_allocated() {
    let cancel = Cancel::new();
    let at = |max_bytes| Dense {
        max_bytes,
        cancel: &cancel,
    };
    let default_bound = ExactProbLimits::default().document.storage_bytes;
    assert!(matches!(
        dense_system(1 << 40, at(default_bound)),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        dense_system(usize::MAX, at(u64::MAX)),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    let rows = 5_usize;
    let exact = u64::try_from(rows * (rows + 1) * DENSE_CELL_BYTES).expect("small matrix");
    let Ok(matrix) = dense_system(rows, at(exact)) else {
        panic!("a matrix of exactly the bound fits");
    };
    assert_eq!(matrix.len(), rows);
    assert!(matrix.iter().all(|row| row.len() == rows + 1));
    assert!(matches!(
        dense_system(rows, at(exact - 1)),
        Err(UnboundedError::MaxWorkingBytes)
    ));
}

/// Trace: FR-203-AC-28. A handle cancelled while the elimination runs stops
/// it at the next pivot-row poll: the handle trips after five polls, the four
/// row conversions and the first pivot row, so a solver that stops polling
/// once the elimination starts finishes instead, and the stop is recorded.
#[trace("TC-638", "FR-203-AC-28")]
#[test]
fn a_cancelled_handle_stops_the_elimination() {
    use std::sync::atomic::{AtomicUsize, Ordering};
    use std::sync::{Arc, OnceLock};
    let slot: Arc<OnceLock<Cancel>> = Arc::new(OnceLock::new());
    let polls = Arc::new(AtomicUsize::new(0));
    let cancel = {
        let (slot, polls) = (Arc::downgrade(&slot), Arc::clone(&polls));
        Cancel::observing(move || {
            if polls.fetch_add(1, Ordering::SeqCst) + 1 == 5 {
                if let Some(handle) = slot.upgrade().and_then(|slot| slot.get().cloned()) {
                    handle.cancel(CancelCause::Requested);
                }
            }
        })
    };
    slot.set(cancel.clone()).expect("the slot is set once");
    let dense = Dense::unlimited(&cancel);
    let mut matrix = dense_system(4, dense).expect("a four-row system fits");
    for (row_index, row) in matrix.iter_mut().enumerate() {
        row[row_index] = one();
        row[4] = one();
    }
    assert!(matches!(
        solve_linear(matrix, dense),
        Err(UnboundedError::Cancelled(CancelCause::Requested))
    ));
    assert_eq!(cancel.tripped(), Some(CancelCause::Requested));
    assert_eq!(polls.load(Ordering::SeqCst), 5);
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
    let one_row = u64::try_from(std::mem::size_of::<Rational>()).expect("small");
    let mut limits = ExactProbLimits::default();
    limits.document.storage_bytes = one_row;
    assert!(matches!(
        decide_reachability(
            &product,
            &target,
            UnboundedObjective::Max,
            &limits,
            &Cancel::new()
        ),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    let decided = decide_reachability(
        &product,
        &target,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
    );
    assert!(decided.is_ok(), "{:?}", decided.err());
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
    let graph = Graph::new(&product).expect("a two-state chain");
    let cancel = Cancel::new();
    let dense = Dense {
        max_bytes: 0,
        cancel: &cancel,
    };
    let policy = vec![Some(0), Some(0)];
    let none = vec![None, None];
    let flags = [false, false];
    let zeros = vec![zero(), zero()];
    assert!(matches!(
        evaluate_policy(&graph, &none, &policy, dense),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        evaluate_reward_policy(
            &Graph::new(&sink_product).expect("a chain into a target"),
            &[None, Some(zero())],
            &[false, true],
            &flags,
            "r",
            &policy,
            dense
        ),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        stationary_distribution_with_policy(&graph, &[0, 1], &policy, dense),
        Err(UnboundedError::MaxWorkingBytes)
    ));
    assert!(matches!(
        component_bias(&graph, &[0, 1], &zeros, &zeros, &zero(), &policy, 0, dense),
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
        &Cancel::new(),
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
            &Cancel::new(),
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
        &Cancel::new(),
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
            &Cancel::new()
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
        &Cancel::new(),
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
        &Cancel::new(),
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
    assert!(lower[0].rational() > ratio(2, 5));
    assert!(lower[0].rational() < ratio(1, 2));
    assert!(upper[0].rational() > ratio(1, 2));
    assert!(upper[0].rational() < ratio(3, 5));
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
        &Cancel::new(),
    )
    .expect("intervals separate the threshold");
    let UnboundedOutcome::Bounds { lower, policy, .. } = result else {
        panic!("the interval should decide: {result:?}");
    };
    assert_eq!(lower[0].rational(), one());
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
        &Cancel::new(),
    )
    .expect("wait is a zero-probability scheduler");
    let maximum = decide_reachability(
        &product,
        &[false, true],
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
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
        &Cancel::new(),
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
        &Cancel::new(),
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
        &Cancel::new(),
    )
    .expect("policy iteration decides at equality");
    let second = decide_reachability_threshold(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &ratio(1, 2),
        &solved_limits,
        &Cancel::new(),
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
    let cancel = Cancel::new();
    let budget = Budget::from_settings(&limits, crate::test_support::scalar_limits(), &cancel);

    let error = decide_reachability_with_budget(
        &product,
        &[false, true, false],
        UnboundedObjective::Max,
        &limits,
        &cancel,
        &budget,
    )
    .expect_err("the shared policy-iteration allowance is exhausted");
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
        &Cancel::new(),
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
            &Cancel::new(),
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
            &Cancel::new(),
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
            &Cancel::new(),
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
    assert!(threshold < lower[0].rational());
    assert!(lower[0].rational() <= ratio(1, 2));
    assert!(ratio(1, 2) <= upper[0].rational());
    assert!(lower[0].rational() < upper[0].rational());
    let capped = decide(4);
    let UnboundedOutcome::PrecisionBudget { lower, upper } = capped else {
        panic!("precision 4 cannot separate the threshold: {capped:?}");
    };
    assert!(lower[0].rational() <= threshold && threshold <= upper[0].rational());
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
        &Cancel::new(),
    )
    .expect("the rational ceiling returns sound bounds");
    let UnboundedOutcome::PrecisionBudget { lower, upper } = result else {
        panic!("the rational ceiling is explicit: {result:?}");
    };
    assert!(lower[0].rational() <= ratio(1, 2));
    assert!(upper[0].rational() >= ratio(1, 2));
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
        &Cancel::new(),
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
    assert_eq!(lower[0].rational(), ratio(1, 2));
    assert_eq!(upper[0].rational(), ratio(1, 2));
    assert_eq!(policy[0], Some(1));
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn expected_reward_is_infinite_when_the_target_cannot_be_reached() {
    let mut loop_edge = edge(0, 0, one());
    loop_edge.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let product = graph(ProductKind::Dtmc, vec![loop_edge, edge(1, 1, one())]);
    for objective in [UnboundedObjective::Min, UnboundedObjective::Max] {
        let result = decide_expected_reward(
            &product,
            &[false, true],
            "cost",
            objective,
            &ExactProbLimits::default(),
            &Cancel::new(),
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
    loop_edge.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let mut target_edge = edge(0, 1, ratio(1, 2));
    target_edge.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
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
        &Cancel::new(),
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
    a_loop.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let mut a_goal = choice_edge(0, 1, ratio(10, 11), action_a);
    a_goal.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let product = graph(ProductKind::Mdp, vec![a_loop, a_goal, edge(1, 1, one())]);
    let limits = ExactProbLimits {
        max_policy_iterations: 0,
        ..ExactProbLimits::default()
    };
    let cancel = Cancel::new();
    let budget = Budget::from_settings(&limits, crate::test_support::scalar_limits(), &cancel);
    let error = decide_expected_reward_with_budget(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Min,
        &limits,
        &cancel,
        &budget,
    )
    .expect_err("the shared policy-iteration allowance is exhausted");
    assert_eq!(error, UnboundedError::MaxPolicyIterations);
}

/// Trace: FR-198-AC-2.
#[trace("TC-633", "FR-198-AC-2")]
#[test]
fn expected_reward_minimum_and_maximum_choose_exact_policies() {
    let action_a = 7;
    let action_b = 8;
    let mut a_loop = choice_edge(0, 0, ratio(1, 11), action_a);
    a_loop.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let mut a_goal = choice_edge(0, 1, ratio(10, 11), action_a);
    a_goal.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let mut b_loop = choice_edge(0, 0, ratio(1, 6), action_b);
    b_loop.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
    let mut b_goal = choice_edge(0, 1, ratio(5, 6), action_b);
    b_goal.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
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
        &Cancel::new(),
    )
    .expect("both actions reach the target almost surely");
    let maximum = decide_expected_reward(
        &product,
        &[false, true],
        "cost",
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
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
    good.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::from(10_i64)),
    ));
    let mut bad_target = choice_edge(0, 1, ratio(1, 2), 2);
    bad_target.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::zero()),
    ));
    let mut bad_recurrent = choice_edge(0, 2, ratio(1, 2), 2);
    bad_recurrent.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::zero()),
    ));
    let mut recurrent = choice_edge(2, 2, one(), 3);
    recurrent.rewards.push((
        filament_exact::Identifier::new("cost").expect("identifier"),
        Value::Integer(Integer::one()),
    ));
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
        &Cancel::new(),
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
        &Cancel::new(),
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
        &Cancel::new(),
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

    let duration = filament_exact::Identifier::new("duration").expect("identifier");
    let mut up_self = edge(0, 0, ratio(3, 4));
    up_self
        .rewards
        .push((duration.clone(), Value::Integer(Integer::one())));
    let mut up_down = edge(0, 1, ratio(1, 4));
    up_down
        .rewards
        .push((duration.clone(), Value::Integer(Integer::one())));
    let mut down_up = edge(1, 0, one());
    down_up
        .rewards
        .push((duration.clone(), Value::Integer(Integer::from(3_i64))));
    let weighted = graph(ProductKind::Dtmc, vec![up_self, up_down, down_up]);
    let weighted_result = decide_long_run_workload(
        &weighted,
        &[true, false],
        Some("duration"),
        &ExactProbLimits::default(),
        &Cancel::new(),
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
    let duration = filament_exact::Identifier::new("duration").expect("identifier");
    let mut zero_weight = edge(0, 0, one());
    zero_weight
        .rewards
        .push((duration, Value::Integer(Integer::zero())));
    let zero_component = graph(ProductKind::Dtmc, vec![zero_weight]);
    let result = decide_long_run_workload(
        &zero_component,
        &[true],
        Some("duration"),
        &ExactProbLimits::default(),
        &Cancel::new(),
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
        &Cancel::new(),
    )
    .expect("the MDP MEC has two exact policies");
    let maximum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Max,
        &limits,
        &Cancel::new(),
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
    let expected =
        decide_long_run_workload(&workload, &[true, false], None, &limits, &Cancel::new())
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
        &Cancel::new(),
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
        &Cancel::new(),
    )
    .expect("the scheduler can route both states to B");
    let maximum = decide_long_run_mdp(
        &product,
        &[true, false],
        None,
        UnboundedObjective::Max,
        &ExactProbLimits::default(),
        &Cancel::new(),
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
        &Cancel::new(),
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
        &Cancel::new(),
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
        &Cancel::new(),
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
        decide_long_run_workload(&product, &[true, false], None, &limits, &Cancel::new())
            .map(|_| ()),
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
        decide_long_run_workload(&product, &[true], None, &limits, &Cancel::new()).map(|_| ()),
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
    assert_eq!(
        decide_long_run_workload(
            &product,
            &[true],
            None,
            &ExactProbLimits::default(),
            &cancel
        )
        .map(|_| ()),
        Err(UnboundedError::Cancelled(CancelCause::Requested))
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
            edge.rewards = vec![(
                filament_exact::Identifier::new("R").unwrap(),
                Value::Integer(weight.into()),
            )];
        }
        if zero_tie {
            let mut edge = choice_edge(0, 0, one(), 2);
            edge.rewards = vec![(
                filament_exact::Identifier::new("R").unwrap(),
                Value::Integer(0_i64.into()),
            )];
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
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(result.values, vec![ExtRational::Finite(zero()); 2]);
        assert_eq!(result.component_policy.as_ref().unwrap()[1], Some(0),
        "the proof policy may retain the slack zero class; routing belongs to the actual scheduler");
        let source = Graph::new(&product).unwrap();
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
            &Cancel::new(),
        )
        .unwrap();
        assert_eq!(
            actual.values, result.values,
            "the emitted scheduler must attain the computed optimum at every state"
        );
    }
}
