// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-251-AC-41 (TC-1081): for `once`, `historically`, `since` and
//! `triggered` with no upper bound, every definite verdict of the tick
//! monitor equals the verdict of the infinite-trace evaluator on the same
//! trace; an `indeterminate` monitor verdict is not compared. The monitor
//! runs on a position counter (one tick per position, uncertainty 0).

use std::collections::BTreeMap;

use filament_checked::model::temporal::CheckedInterval;
use filament_checked::model::temporal::FormulaNode;
use filament_exact::{Integer, Rational};
use filament_semantic_value::bound::TemporalUpper;
use fsl_eval::temporal::{
    evaluate_at, TemporalOutcome, TemporalPosition, TickBound, TickMonitorReference,
    TickMonitorSpec, TickOutcome, TickStep,
};
use ix_trace_rs::trace;

use crate::temporal_trace::{counter, counters, finite, Fixture, Letters, INFINITE};

fn int(value: i64) -> Rational {
    crate::support::kernel::whole(Integer::from(value))
}

/// The level an atom `holds(c.level = k)` reads.
fn atom_level(fixture: &Fixture, index: usize, node: &FormulaNode) -> i64 {
    let FormulaNode::Holds = node else {
        panic!("a holds atom");
    };
    let span = fixture
        .facts
        .atom_span(index)
        .expect("a holds atom has its source span");
    let text = &fixture.text[span.start..span.end];
    let digits: String = text.chars().filter(char::is_ascii_digit).collect();
    digits.parse().expect("a level")
}

/// The monitor's definite verdict per position against the batch verdict.
fn agree(body: &str, levels: &[i64]) {
    let fixture = counter(INFINITE, body);
    let source_formula = fixture.source_clause.formula();
    let evaluator_clause = crate::clause_copy(&fixture.clause);
    let formula = evaluator_clause.formula();
    let mut bounds = BTreeMap::new();
    for operator in fixture.facts.operators() {
        if let Some(CheckedInterval::Steps(interval)) = &operator.interval {
            if let TemporalUpper::Open = interval.upper() {
                bounds.insert(
                    operator.node.index(),
                    TickBound {
                        lower: crate::boxed(int(
                            i64::try_from(interval.lower()).expect("a small bound")
                        )),
                        lower_closed: true,
                        upper: None,
                        upper_closed: false,
                    },
                );
            }
        }
    }
    let root = formula.root().index();
    let mut capacities = BTreeMap::new();
    capacities.insert(root, 64);
    let mut monitor = TickMonitorReference::new(
        TickMonitorSpec {
            formula,
            activation: evaluator_clause.activation(),
            bounds,
            uncertainty: crate::boxed(int(0)),
            width_bits: 20,
            max_reading_gap: 1,
            capacities,
            activation_capacity: 8,
            unprojectable: Default::default(),
            exact: true,
        },
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted");
    let atoms: Vec<(usize, i64)> = source_formula
        .nodes()
        .iter()
        .enumerate()
        .filter(|(_, node)| matches!(node, FormulaNode::Holds))
        .map(|(index, node)| (index, atom_level(&fixture, index, node)))
        .collect();
    let mut definite = Vec::new();
    for (position, level) in levels.iter().enumerate() {
        let step = TickStep::Reading {
            reading: u64::try_from(position).expect("a position"),
            atoms: atoms
                .iter()
                .map(|(index, k)| (*index, level == k))
                .collect(),
            guard: true,
        };
        for result in monitor.step(&step).expect("the reading applies") {
            if result.subformula == root {
                let at = usize::try_from(result.origin).expect("a tick");
                match result.outcome {
                    TickOutcome::True => definite.push((at, true)),
                    TickOutcome::False => definite.push((at, false)),
                    _ => {}
                }
            }
        }
    }
    // A finite prefix settles `Pending` where no bad prefix shows (FR-328), so
    // `Holds` and `Pending` both read as true here and `Violated` as false.
    for (at, holds) in definite {
        let mut letters = Letters::new(&fixture, counters(levels));
        let mut meter = crate::ctx();
        let batch = evaluate_at(
            &fixture.clause,
            finite(u64::try_from(levels.len()).expect("a length")),
            TemporalPosition::new(u64::try_from(at).expect("a position")),
            &mut letters,
            &mut meter,
        )
        .expect("the trace is readable");
        assert_eq!(
            !matches!(batch, TemporalOutcome::Violated { .. }),
            holds,
            "{body} at {at} over {levels:?}: monitor {holds}, batch {batch:?}"
        );
    }
}

/// Agree on `shapes` over a seeded family of random level traces.
fn agree_on(shapes: &[String]) {
    let mut state = 17_u64;
    let mut next = |bound: u64| {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        i64::try_from((state >> 33) % bound).expect("a level")
    };
    for shape in shapes {
        for _ in 0..40 {
            let levels: Vec<i64> = (0..12).map(|_| next(4)).collect();
            agree(shape, &levels);
        }
    }
}

#[trace("TC-1081", "FR-251-AC-41")]
#[test]
fn definite_monitor_verdicts_equal_the_infinite_trace_evaluator() {
    let (p, q) = ("holds(c.level = 1)", "holds(c.level = 2)");
    let mut shapes = vec![format!("{q} since {p}"), format!("{q} triggered {p}")];
    for bound in ["", "[1,*]", "[2,*]", "[3,*]"] {
        shapes.push(format!("once{bound} {p}"));
        shapes.push(format!("historically{bound} {p}"));
    }
    agree_on(&shapes);
}

/// ADR-018 IV-2 and FR-251 read `p since[a,*] q` with `p` required only on
/// the positions `j < k <= i - a`. The tick monitor folds `p` over every
/// position after the witness, the newest `a` included, for every `since`,
/// `triggered`, `until` and `release` with `a > 0`, so the two disagree.
#[trace("TC-1081", "FR-251-AC-41")]
#[test]
fn definite_monitor_verdicts_equal_the_infinite_trace_evaluator_with_a_lower_bound_on_since() {
    let (p, q) = ("holds(c.level = 1)", "holds(c.level = 2)");
    let mut shapes = Vec::new();
    for bound in ["[1,*]", "[2,*]", "[3,*]"] {
        shapes.push(format!("{q} since{bound} {p}"));
        shapes.push(format!("{q} triggered{bound} {p}"));
    }
    agree_on(&shapes);
}

/// The tick monitor's verdict at origin 0 for the root of `body` over one
/// position per level, each atom reading `truth(atom, level)`, and the batch
/// verdict over the same prefix.
fn monitor_and_batch(
    body: &str,
    levels: &[i64],
    truth: fn(&str, i64) -> bool,
) -> (Option<TickOutcome>, TemporalOutcome) {
    let fixture = counter(INFINITE, body);
    let source_formula = fixture.source_clause.formula();
    let evaluator_clause = crate::clause_copy(&fixture.clause);
    let formula = evaluator_clause.formula();
    let root = formula.root().index();
    let mut capacities = BTreeMap::new();
    capacities.insert(root, 64);
    let mut monitor = TickMonitorReference::new(
        TickMonitorSpec {
            formula,
            activation: evaluator_clause.activation(),
            bounds: BTreeMap::new(),
            uncertainty: crate::boxed(int(0)),
            width_bits: 20,
            max_reading_gap: 1,
            capacities,
            activation_capacity: 8,
            unprojectable: Default::default(),
            exact: true,
        },
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted");
    let atoms: Vec<(usize, &str)> = source_formula
        .nodes()
        .iter()
        .enumerate()
        .filter_map(|(index, node)| match node {
            FormulaNode::Holds => {
                let span = fixture
                    .facts
                    .atom_span(index)
                    .expect("a holds atom has its source span");
                Some((index, &fixture.text[span.start..span.end]))
            }
            _ => None,
        })
        .collect();
    for (position, level) in levels.iter().enumerate() {
        let step = TickStep::Reading {
            reading: u64::try_from(position).expect("a position"),
            atoms: atoms
                .iter()
                .map(|(index, text)| (*index, truth(text, *level)))
                .collect(),
            guard: true,
        };
        monitor.step(&step).expect("the reading applies");
    }
    let mut letters = Letters::new(&fixture, counters(levels));
    let mut meter = crate::ctx();
    let batch = fsl_eval::temporal::evaluate(
        &fixture.clause,
        finite(u64::try_from(levels.len()).expect("a length")),
        &mut letters,
        &mut meter,
    )
    .expect("the trace is readable");
    (monitor.outcome(root, 0), batch)
}

/// FR-328-AC-7 (TC-2974), step 2: over the positions 0, 1, 2 the tick
/// monitor settles `eventually holds(c.level = 1)` `true` at its witness,
/// the batch good prefix `Holds`, and leaves `always holds(c.level <= 5)`
/// `Pending`, the batch `Pending`: no absence of a counterexample decides it.
#[trace("TC-2974", "FR-328-AC-7")]
#[test]
fn the_tick_monitor_agrees_with_a_good_prefix_and_a_pending_always() {
    let levels = [0, 1, 2];
    let (monitor, batch) =
        monitor_and_batch("eventually holds(c.level = 1)", &levels, |_, level| {
            level == 1
        });
    assert_eq!(monitor, Some(TickOutcome::True));
    assert!(matches!(batch, TemporalOutcome::Holds));
    let (monitor, batch) =
        monitor_and_batch("always holds(c.level <= 5)", &levels, |_, level| level <= 5);
    assert_eq!(monitor, Some(TickOutcome::Pending));
    assert!(matches!(batch, TemporalOutcome::Pending));
}
