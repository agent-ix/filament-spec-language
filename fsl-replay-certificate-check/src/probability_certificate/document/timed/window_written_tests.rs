// SPDX-License-Identifier: AGPL-3.0-or-later
//! Projection through the admitted package formula constructor.
use super::*;
use filament_checked::model::probabilistic::CheckedTemporalFormula;
use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::UnaryTemporal;
use filament_semantic_value::{bound::TimedInterval, provenance::OccurrenceKey};
use fsl_semantics::check::PackageFormulaNode;
use ix_trace_rs::trace;

// Retained parent body; only its name and recursive call are renamed.
fn prior_window_written<'a>(
    formula: &'a filament_checked::model::probabilistic::CheckedTemporalFormula,
    index: usize,
    base: u64,
    predicates: &mut Vec<&'a filament_checked::model::probabilistic::CheckedPredicate>,
) -> Option<residual::Written> {
    use filament_checked::model::temporal::BinaryTemporal;
    use filament_checked::model::temporal::CheckedInterval;
    use filament_checked::model::temporal::FormulaNode;
    use filament_checked::model::temporal::UnaryTemporal;
    use residual::{Span, Written};
    let span = |interval: &filament_semantic_value::bound::TimedInterval| {
        Some(Span {
            from: time_units(interval.lower(), base)?,
            from_included: interval.lower_closed(),
            to: time_units(interval.upper()?, base)?,
            to_included: interval.upper_closed(),
        })
    };
    let sub = |at: filament_checked::model::temporal::FormulaNodeId,
               predicates: &mut Vec<
        &'a filament_checked::model::probabilistic::CheckedPredicate,
    >| { prior_window_written(formula, at.index(), base, predicates).map(Box::new) };
    Some(match formula.formula().nodes().get(index)? {
        FormulaNode::Constant(value) => Written::Truth(*value),
        FormulaNode::Holds => {
            predicates.push(formula.condition(index)?);
            Written::Predicate {
                index: predicates.len() - 1,
                reads_clock: false,
            }
        }
        FormulaNode::Not(inner) => Written::Not(sub(*inner, predicates)?),
        FormulaNode::And(left, right) => {
            let left = sub(*left, predicates)?;
            Written::And(left, sub(*right, predicates)?)
        }
        FormulaNode::Or(left, right) => {
            let left = sub(*left, predicates)?;
            Written::Or(left, sub(*right, predicates)?)
        }
        FormulaNode::Implies(left, right) => {
            let left = sub(*left, predicates)?;
            Written::Implies(left, sub(*right, predicates)?)
        }
        FormulaNode::Unary {
            operator: operator @ (UnaryTemporal::Eventually | UnaryTemporal::Always),
            interval: Some(CheckedInterval::Timed(interval)),
            operand,
        } => {
            let span = span(interval)?;
            let body = sub(*operand, predicates)?;
            if *operator == UnaryTemporal::Eventually {
                Written::Eventually(span, body)
            } else {
                Written::Always(span, body)
            }
        }
        FormulaNode::Binary {
            operator: BinaryTemporal::Until,
            interval: Some(CheckedInterval::Timed(interval)),
            left,
            right,
        } => {
            let span = span(interval)?;
            let left = sub(*left, predicates)?;
            Written::Until(span, left, sub(*right, predicates)?)
        }
        _ => return None,
    })
}

fn owner() -> OccurrenceKey {
    OccurrenceKey::new(
        crate::fixture_node(90),
        fsl_replay_base::test_support::fixture_origin("claim", 0),
    )
}
fn interval(lower: u64, upper: u64) -> CheckedInterval {
    let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
    CheckedInterval::Timed(
        TimedInterval::new(
            crate::exec_fixture::fixture_rational(i64::try_from(lower).unwrap(), 1),
            true,
            crate::exec_fixture::fixture_rational(i64::try_from(upper).unwrap(), 1),
            true,
            context.bounds(),
            context.storage(),
        )
        .unwrap(),
    )
}
fn temporal(
    operator: UnaryTemporal,
    interval: Option<CheckedInterval>,
    operand: usize,
) -> PackageFormulaNode {
    PackageFormulaNode::Unary {
        operator,
        interval,
        operand,
    }
}
fn holds() -> PackageFormulaNode {
    PackageFormulaNode::Holds {
        span: fsl_foundation::Span { start: 0, end: 1 },
    }
}
fn checked(nodes: &[PackageFormulaNode]) -> CheckedTemporalFormula {
    let owner = owner();
    let predicates = nodes
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, PackageFormulaNode::Holds { .. }))
        .map(|(index, _)| {
            (
                index,
                fsl_semantics::check::package_probabilistic_predicate(
                    owner.clone(),
                    crate::fixture_node(index as u8),
                    index,
                ),
            )
        })
        .collect();
    let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
    fsl_semantics::check::package_temporal_formula(
        &owner,
        nodes,
        predicates,
        context.bounds(),
        context.storage(),
    )
    .unwrap()
    .0
}

#[trace("FR-204-AC-21")]
#[test]
fn window_written_preserves_checked_predicate_order_and_option_failures() {
    use filament_checked::model::temporal::BinaryTemporal;
    let fixtures = [
        vec![PackageFormulaNode::And(1, 2), holds(), holds()],
        vec![PackageFormulaNode::Or(1, 2), holds(), holds()],
        vec![PackageFormulaNode::Implies(1, 2), holds(), holds()],
        vec![PackageFormulaNode::And(1, 1), holds()],
        vec![PackageFormulaNode::Not(1), holds()],
        vec![
            temporal(UnaryTemporal::Eventually, Some(interval(0, 2)), 1),
            holds(),
        ],
        vec![
            temporal(UnaryTemporal::Always, Some(interval(1, 2)), 1),
            holds(),
        ],
        vec![
            PackageFormulaNode::Binary {
                operator: BinaryTemporal::Until,
                interval: Some(interval(0, 2)),
                left: 1,
                right: 2,
            },
            holds(),
            holds(),
        ],
        vec![
            PackageFormulaNode::And(1, 2),
            holds(),
            temporal(UnaryTemporal::Once, None, 3),
            holds(),
        ],
        vec![
            PackageFormulaNode::And(1, 2),
            temporal(UnaryTemporal::Once, None, 3),
            holds(),
            holds(),
        ],
        vec![PackageFormulaNode::Constant(true)],
    ];
    for nodes in fixtures {
        let formula = checked(&nodes);
        let mut predicates = Vec::new();
        let actual = window_written(&formula, 0, 1, &mut predicates);
        let mut prior_predicates = Vec::new();
        let prior = prior_window_written(&formula, 0, 1, &mut prior_predicates);
        assert_eq!(format!("{actual:?}"), format!("{prior:?}"));
        assert_eq!(predicates.len(), prior_predicates.len());
        for (actual, prior) in predicates.iter().zip(prior_predicates) {
            assert!(std::ptr::eq(*actual, prior));
        }
        let mut predicates = vec![];
        assert!(window_written(&formula, nodes.len(), 1, &mut predicates).is_none());
        assert!(predicates.is_empty());
    }
    let formula = checked(&[
        PackageFormulaNode::And(1, 2),
        holds(),
        temporal(UnaryTemporal::Once, None, 3),
        holds(),
    ]);
    let mut predicates = vec![];
    assert!(window_written(&formula, 0, 1, &mut predicates).is_none());
    assert_eq!(
        predicates.len(),
        1,
        "a failed right branch retains the left predicate push"
    );
    assert!(std::ptr::eq(predicates[0], formula.condition(1).unwrap()));
    let formula = checked(&[PackageFormulaNode::And(1, 1), holds()]);
    let mut predicates = vec![];
    let written = window_written(&formula, 0, 1, &mut predicates).unwrap();
    assert_eq!(
        predicates.len(),
        2,
        "shared arena operands are distinct written occurrences"
    );
    let residual::Written::And(a, b) = &written else {
        panic!("expected conjunction")
    };
    assert!(matches!(
        &**a,
        residual::Written::Predicate { index: 0, .. }
    ));
    assert!(matches!(
        &**b,
        residual::Written::Predicate { index: 1, .. }
    ));
    // Scaling failure happens before visiting the child (and its holds predicate).
    let half = crate::exec_fixture::fixture_rational(1, 2);
    let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
    let fraction = CheckedInterval::Timed(
        TimedInterval::new(
            half,
            true,
            crate::exec_fixture::fixture_rational(1, 1),
            true,
            context.bounds(),
            context.storage(),
        )
        .unwrap(),
    );
    let formula = checked(&[
        temporal(UnaryTemporal::Eventually, Some(fraction), 1),
        holds(),
    ]);
    let mut predicates = vec![];
    assert!(window_written(&formula, 0, 1, &mut predicates).is_none());
    assert!(predicates.is_empty());
    assert!(window_written(&formula, 0, 2, &mut predicates).is_some());
    assert_eq!(predicates.len(), 1);
}

#[trace("FR-204-AC-21", "FR-356-AC-14")]
#[test]
fn window_written_reads_a_valid_deep_checked_arena() {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(|| {
            const DEPTH: usize = 100_000;
            let mut nodes = Vec::with_capacity(DEPTH + 1);
            for index in 0..DEPTH {
                nodes.push(if index % 2 == 0 {
                    temporal(UnaryTemporal::Eventually, Some(interval(0, 1)), index + 1)
                } else {
                    PackageFormulaNode::Not(index + 1)
                });
            }
            nodes.push(PackageFormulaNode::Constant(true));
            let context = fsl_replay_base::test_support::prelude::FixtureContext::new();
            let (formula, step_horizon) = fsl_semantics::check::package_temporal_formula(
                &owner(),
                &nodes,
                BTreeMap::new(),
                context.bounds(),
                context.storage(),
            )
            .unwrap();
            assert_eq!(step_horizon, 0);
            let mut predicates = vec![];
            let written = window_written(&formula, 0, 1, &mut predicates).unwrap();
            assert!(predicates.is_empty());
            let mut at = &written;
            for index in 0..DEPTH {
                at = match (index % 2, at) {
                    (0, residual::Written::Eventually(span, child)) => {
                        assert_eq!(*span, residual::Span::closed(0, 1));
                        child
                    }
                    (1, residual::Written::Not(child)) => child,
                    _ => panic!("projection lost the admitted arena node {index}"),
                };
            }
            assert!(matches!(at, residual::Written::Truth(true)));
            assert_eq!(
                residual::Clause::new(&written).horizon(),
                (DEPTH / 2) as u64
            );
        })
        .unwrap()
        .join()
        .unwrap();
}
