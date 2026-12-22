// SPDX-License-Identifier: AGPL-3.0-or-later
//! Private producer assertions supplied with genuine upper-owned native operations.

use super::super::tests::{fraction, one, zero};
use super::*;
use crate::exact_probabilistic::item::fixture;
use crate::exact_probabilistic::private_scenarios::Scenario;
use crate::exact_probabilistic::route::ProbabilityOperations;
use crate::exact_probabilistic::Q;
use ix_trace_rs::trace;

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn native_workload_ties_keep_original_ready_shares_and_one_automatic_row<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    check_original_shares(scenario, 0, false, true, [fraction(1, 6), fraction(1, 6)]);
}

#[trace("FR-921-AC-33", "FSpec-FR-725-AC-13")]
fn native_workload_point_proposals_and_open_free_choices_have_distinct_objectives<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    check_original_shares(scenario, 0, false, false, [fraction(1, 2), fraction(1, 2)]);
    check_original_shares(scenario, 1, true, false, [zero(), one()]);
}

fn native_source<'model, S: Scenario<'model>>(scenario: &mut S, index: usize) -> Source {
    native_source_result(scenario, index).unwrap()
}

fn native_source_result<'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
) -> Result<Source, Error> {
    let (request, claim, reference) = scenario.fixture(index);
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let original = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let system = original.probability_worker(&mut item.ctx_mut()).unwrap();
    let timed = TimedSystem::new(&system, "M", &item.ctx()).unwrap();
    let limits = scenario.exact_limits();
    let document = ProbabilityDocumentLimits::for_exact(&limits);
    let mut admission = scenario.operations().admission(item);
    let grid =
        super::super::super::grid::derive(&timed, &item.ctx(), claim, &limits, &mut admission)
            .unwrap();
    let instance = claim.over().map(|over| {
        system
            .claim_bindings(over.1, item.bounds(), item.storage())
            .unwrap()
            .into_instances()
            .pop()
            .expect("the native bound object")
    });
    let reference = claim
        .over()
        .map(|_| reference.expect("the original source binding is supplied"));
    every_free_native(
        Subject {
            timed: &timed,
            claim,
            instance,
            binding: reference.as_ref(),
            activation: None,
            grid: &grid,
        },
        document,
        cancel,
        admission,
    )
}

#[trace("FR-204-AC-20", "FR-204-AC-21", "FSpec-FR-725-AC-20")]
fn a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let source = native_source(scenario, 0);
    let fire = source
        .positions
        .iter()
        .position(|position| {
            matches!(
                &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 2
            )
        })
        .expect("the original A/B due tie exists");
    let choices = source.product.outgoing(ProbStateId(fire));
    assert_eq!(choices.len(), 1);
    let selected = source.positions[choices[0].to.index()]
        .selected
        .as_ref()
        .unwrap();
    assert!(selected.operation().contains("Call/a"));
    assert_eq!(choices[0].probability, one());
    assert!(
        source
            .positions
            .iter()
            .filter_map(|position| position.selected.as_ref())
            .all(|selected| !selected.operation().contains("Call/b")),
        "zero support creates no Operation; after A, B is genuinely disabled"
    );
    assert!(source
        .product
        .edges
        .iter()
        .all(|edge| !edge.probability.is_zero()));
}

fn post_of(source: &Source, operation: ProbStateId) -> ProbStateId {
    let posts = source.product.outgoing(operation);
    assert_eq!(
        posts.len(),
        1,
        "the actual native current draw has one post"
    );
    assert_eq!(posts[0].probability, one());
    posts[0].to
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    for (index, outside_positive) in [false, true].into_iter().enumerate() {
        let zero_source = native_source(scenario, index * 2);
        let unit_source = native_source(scenario, index * 2 + 1);
        let mut distributions = Vec::new();
        for source in [&zero_source, &unit_source] {
            let fire = source
                .positions
                .iter()
                .position(|position| {
                    matches!(
                        &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 3
                    )
                })
                .expect("the original A0,A1,B0 minimum tie exists");
            assert_eq!(
                source.enabled[fire]
                    .iter()
                    .any(|identity| identity.operation().contains("Call/later")),
                outside_positive,
                "the positive outside-due identity is currently physically enabled",
            );
            let GeneralLongRunControl::Fire { given, .. } = &source.positions[fire].control else {
                unreachable!();
            };
            assert_eq!(
                given.len(),
                if outside_positive { 4 } else { 3 },
                "the original complete Given vector retains the Ready inventory"
            );
            let mut first_a = 0;
            let mut first_b = 0;
            let arithmetic = fixture::shared(Cancel::new());
            let mut b_last = zero();
            let mut first_probabilities = Vec::new();
            for edge in source.product.outgoing(ProbStateId(fire)) {
                let selected = source.positions[edge.to.index()].selected.as_ref().unwrap();
                let is_a = selected.operation().contains("Call/a");
                assert!(
                    is_a || selected.operation().contains("Call/b"),
                    "positive later is outside the minimum due set"
                );
                first_probabilities.push((is_a, edge.probability.clone()));
                if !is_a {
                    first_b += 1;
                    assert_eq!(edge.probability, fraction(1, 2));
                    continue;
                }
                first_a += 1;
                assert_eq!(edge.probability, fraction(1, 4));
                let tied = post_of(source, edge.to);
                let GeneralLongRunControl::Tied { remaining, .. } =
                    &source.positions[tied.index()].control
                else {
                    panic!("A leaves two original due identities");
                };
                assert_eq!(remaining.len(), 2);
                let mut second_a = 0;
                let mut second_b = 0;
                for next in source.product.outgoing(tied) {
                    let selected = source.positions[next.to.index()].selected.as_ref().unwrap();
                    if selected.operation().contains("Call/a") {
                        second_a += 1;
                        assert_eq!(next.probability, fraction(1, 3), "original N_A remains two");
                        let last = post_of(source, next.to);
                        let final_edges = source.product.outgoing(last);
                        assert_eq!(final_edges.len(), 1);
                        assert!(source.positions[final_edges[0].to.index()]
                            .selected
                            .as_ref()
                            .unwrap()
                            .operation()
                            .contains("Call/b"));
                        assert_eq!(final_edges[0].probability, one());
                        let share = arithmetic
                            .mul(&edge.probability, &next.probability)
                            .unwrap();
                        b_last = arithmetic.add(&b_last, &share).unwrap();
                    } else {
                        second_b += 1;
                        assert!(selected.operation().contains("Call/b"));
                        assert_eq!(next.probability, fraction(2, 3));
                    }
                }
                assert_eq!((second_a, second_b), (1, 1));
            }
            assert_eq!((first_a, first_b), (2, 1));
            assert_eq!(b_last, fraction(1, 6));
            // PORT-JUDGEMENT: the kernel rational has no total order, so the
            // pairs sort by the discriminant and then by numerator and
            // denominator. The order only has to be the same on both sources;
            // the two lists are compared for equality afterwards.
            first_probabilities.sort_by(|(left_a, left), (right_a, right)| {
                left_a
                    .cmp(right_a)
                    .then_with(|| left.numerator().cmp(right.numerator()))
                    .then_with(|| left.denominator().cmp(right.denominator()))
            });
            distributions.push(first_probabilities);
        }
        assert_eq!(
            distributions[0], distributions[1],
            "all-zero and unit weights agree against the same original Ready counts"
        );
    }
}

#[trace("FR-204-AC-20", "FR-921-AC-33", "FSpec-FR-725-AC-20")]
fn native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable<'model, S: Scenario<'model>>(
    scenario: &mut S,
) {
    let source = native_source(scenario, 0);
    let fire = source
        .positions
        .iter()
        .position(|position| {
            matches!(
                &position.control, GeneralLongRunControl::Fire { tie, .. } if tie.len() == 4
            )
        })
        .expect("the original A0,A1,B0,C0 minimum tie exists");
    let mut saw_c = false;
    for edge in source.product.outgoing(ProbStateId(fire)) {
        let selected = source.positions[edge.to.index()].selected.as_ref().unwrap();
        if selected.operation().contains("Call/a") {
            assert_eq!(edge.probability, zero(), "positive due suppresses zero A");
            continue;
        }
        assert_eq!(edge.probability, fraction(1, 2));
        if selected.operation().contains("Call/b") {
            continue;
        }
        assert!(selected.operation().contains("Call/c"));
        saw_c = true;
        let disabled_b = post_of(&source, edge.to);
        let GeneralLongRunControl::Tied { remaining, .. } =
            &source.positions[disabled_b.index()].control
        else {
            panic!("C retains the original due continuation");
        };
        assert_eq!(
            remaining.len(),
            3,
            "disabled B remains original due after C fires"
        );
        let mut enabled_a = 0;
        for next in source.product.outgoing(disabled_b) {
            let selected = source.positions[next.to.index()].selected.as_ref().unwrap();
            assert!(
                selected.operation().contains("Call/a"),
                "B is physically disabled"
            );
            assert_eq!(
                next.probability,
                fraction(1, 2),
                "exhausted C and disabled positive B do not suppress zero fallback"
            );
            enabled_a += 1;
            let reenabled_b = post_of(&source, next.to);
            let mut positive_b = 0;
            for after in source.product.outgoing(reenabled_b) {
                let selected = source.positions[after.to.index()]
                    .selected
                    .as_ref()
                    .unwrap();
                if selected.operation().contains("Call/a") {
                    assert_eq!(
                        after.probability,
                        zero(),
                        "re-enabled positive B suppresses A again"
                    );
                } else {
                    assert!(selected.operation().contains("Call/b"));
                    assert_eq!(after.probability, one());
                    positive_b += 1;
                }
            }
            assert_eq!(positive_b, 1);
        }
        assert_eq!(enabled_a, 2);
    }
    assert!(saw_c, "the actual native disabling post was visited");
}

fn check_original_shares<'model, S: Scenario<'model>>(
    scenario: &mut S,
    index: usize,
    residual: bool,
    original_shares: bool,
    values: [Q; 2],
) {
    let (request, claim, reference) = scenario.fixture(index);
    let reference = reference.expect("the original source binding is supplied");
    let item = fixture::shared(Cancel::new());
    let cancel = item.cancel();
    let original = ModelSystem::new(request, &mut item.ctx_mut()).expect("the system admits");
    let system = original.probability_worker(&mut item.ctx_mut()).unwrap();
    let timed = TimedSystem::new(&system, "M", &item.ctx()).unwrap();
    let instance = system
        .claim_bindings(claim.over().unwrap().1, item.bounds(), item.storage())
        .unwrap()
        .into_instances()
        .pop()
        .unwrap();
    let limits = scenario.exact_limits();
    let document = ProbabilityDocumentLimits::for_exact(&limits);
    let mut admission = scenario.operations().admission(item);
    let grid =
        super::super::super::grid::derive(&timed, &item.ctx(), claim, &limits, &mut admission)
            .unwrap();
    let source = every_free_native(
        Subject {
            timed: &timed,
            claim,
            instance: Some(instance),
            binding: Some(&reference),
            activation: None,
            grid: &grid,
        },
        document,
        cancel,
        admission,
    )
    .unwrap();
    assert_eq!(
        source.residual_choice, residual,
        "original proposal freedom determines the objective"
    );
    assert!(
        source.dead.is_empty(),
        "every original source position has its continuation"
    );
    let graph = crate::exact_probabilistic::Graph::new(&source.product, item).unwrap();
    let third = fraction(1, 3);
    let mut observed_second_a = false;
    for (at, position) in source.positions.iter().enumerate() {
        if !matches!(
            position.control,
            GeneralLongRunControl::Fire { .. } | GeneralLongRunControl::Tied { .. }
        ) {
            continue;
        }
        assert_eq!(graph.choices[at].len(), 1, "PM-2 dispatch is automatic");
        let GeneralLongRunControl::Tied { remaining, .. } = &position.control else {
            continue;
        };
        if !original_shares || remaining.len() != 2 {
            continue;
        }
        for edge in source.product.outgoing(ProbStateId(at)) {
            let target = &source.positions[edge.to.index()];
            if target
                .selected
                .as_ref()
                .is_some_and(|identity| identity.operation().contains("Call/a\""))
            {
                assert_eq!(
                    edge.probability, third,
                    "the remaining A share stays 1/4 against B's 1/2"
                );
                observed_second_a = true;
            }
        }
    }
    if original_shares {
        assert!(observed_second_a, "the real second A dispatch was checked");
    }
    let accepting = source.accepting_components(item).unwrap();
    let predicate = source
        .product
        .labels
        .iter()
        .map(|labels| labels[0])
        .collect::<Vec<_>>();
    for (objective, value) in [
        crate::exact_probabilistic::UnboundedObjective::Min,
        crate::exact_probabilistic::UnboundedObjective::Max,
    ]
    .into_iter()
    .zip(values)
    {
        let solution = crate::exact_probabilistic::decide_general_delay_long_run_mdp(
            &source.product,
            &predicate,
            &accepting,
            objective,
            &limits,
            item,
        )
        .unwrap();
        assert_eq!(
            solution.values[source.product.initial[0].2.index()],
            crate::exact_probabilistic::ExtRational::Finite(value)
        );
    }
}
#[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
fn original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let source = native_source(scenario, 0);
    let fire = source
        .positions
        .iter()
        .position(|position| {
            matches!(
                &position.control, GeneralLongRunControl::Fire { given, tie, .. }
                if given.len() == 3 && tie.len() == 3
            )
        })
        .expect("one original complete three-Given minimum");
    let first = source.product.outgoing(ProbStateId(fire));
    assert_eq!(
        first.len(),
        2,
        "only the two positive original identities stage Operations"
    );
    let a = first
        .iter()
        .find(|edge| {
            source.positions[edge.to.index()]
                .selected
                .as_ref()
                .unwrap()
                .operation()
                .contains("Call/a")
        })
        .unwrap();
    assert_eq!(a.probability, fraction(1, 2));
    let after_a = post_of(&source, a.to);
    let GeneralLongRunControl::Tied { remaining, .. } = &source.positions[after_a.index()].control
    else {
        panic!("original B and C remain due after the actual A post");
    };
    assert_eq!(remaining.len(), 2);
    assert!(
            !source.enabled[after_a.index()]
                .iter()
                .any(|identity| identity.operation().contains("Call/b")),
            "fairness keeps ALL-positive-draw-complete enabledness, separately from potential PM2 inventory"
        );
    let next = source.product.outgoing(after_a);
    assert_eq!(next.len(), 1);
    assert_eq!(next[0].probability, one());
    assert!(source.positions[next[0].to.index()]
        .selected
        .as_ref()
        .unwrap()
        .operation()
        .contains("Call/c"));
    assert!(
        source
            .positions
            .iter()
            .filter_map(|position| position.selected.as_ref())
            .all(|identity| !identity.operation().contains("Call/b")),
        "zero B never stages a draw before C's genuine disabling post"
    );
}

#[trace("FR-204-AC-20", "FR-187-AC-3", "FR-196-AC-29")]
fn original_given_workload_completion_keeps_a_positive_mixed_draw_refusal<
    'model,
    S: Scenario<'model>,
>(
    scenario: &mut S,
) {
    let error = native_source_result(scenario, 0)
        .err()
        .expect("positive B after A has a missing native post");
    let Error::Product(error) = error else {
        panic!("the original selected-law refusal must remain typed");
    };
    let ProductRefusal::NotMarkov(cause) = *error else {
        panic!("the original selected-law refusal must remain typed");
    };
    assert_eq!(cause.post_states, 0);
    assert!(cause.post_state_examples.is_empty());
    assert!(cause.transition.operation.contains("Call/b"));
    assert_eq!(cause.random.len(), 1);
}
pub(super) fn run_scenario<'model, S: Scenario<'model>>(name: &str, scenario: &mut S) -> bool {
    match name {
        "native_workload_ties_keep_original_ready_shares_and_one_automatic_row" => {
            native_workload_ties_keep_original_ready_shares_and_one_automatic_row(scenario)
        }
        "native_workload_point_proposals_and_open_free_choices_have_distinct_objectives" => {
            native_workload_point_proposals_and_open_free_choices_have_distinct_objectives(scenario)
        }
        "a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler" => {
            a_suppressed_zero_due_never_stages_its_undefined_post_before_the_positive_disabler(
                scenario,
            )
        }
        "native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth" => {
            native_zero_pm2_keeps_ready_counts_unit_parity_and_b_last_one_sixth(scenario)
        }
        "native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable" => {
            native_zero_pm2_tracks_positive_exhaustion_disable_and_reenable(scenario)
        }
        "original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post" => {
            original_given_workload_completion_suppresses_mixed_zero_before_native_disabling_post(
                scenario,
            )
        }
        "original_given_workload_completion_keeps_a_positive_mixed_draw_refusal" => {
            original_given_workload_completion_keeps_a_positive_mixed_draw_refusal(scenario)
        }
        _ => return false,
    }
    true
}
