// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 and FR-356-AC-11 (TC-902): temporal entry points take deep
//! inputs on a 512 KiB stack, at 100,000 levels or at the depth each test
//! states with the super-linear cost that sets it.
//!
//! Every formula is built in code as a checked arena, never parsed, and every
//! case runs on a thread spawned with a 512 KiB stack, so a recursive walk
//! anywhere on the path overflows the test instead of passing quietly.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::construct;
use filament_checked::model::temporal::{
    Activation, CaptureSite, CheckedFormula, CheckedTemporalClause, FormulaNode, FormulaNodeId,
    TemporalProfile, UnaryTemporal,
};
use filament_exact::{Integer, PathSegment, ValueType};
use fsl_eval::temporal::{
    AtomReading, ClauseStream, LetterStop, TemporalLetters, TemporalOutcome, TemporalOutcomeView,
    TemporalPosition, TickBound, TickMonitorReference, TickMonitorSpec, TickOutcome, TickStep,
};
use ix_trace_rs::trace;

const DEPTH: usize = 100_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("spawns")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

fn id(index: usize) -> FormulaNodeId {
    FormulaNodeId::from_arena_index(index)
}

fn formula(nodes: Vec<FormulaNode>) -> CheckedFormula {
    construct::checked_formula(nodes, id(0))
}

fn eventually(operand: usize) -> FormulaNode {
    FormulaNode::Unary {
        operator: UnaryTemporal::Eventually,
        interval: None,
        operand: id(operand),
    }
}

/// `not` and `and` alternating `depth` levels deep over one `holds` atom,
/// root first: node `i` reads node `i + 1`, and every `and` also reads the
/// atom, which is the last node.
fn not_and_chain(depth: usize) -> Vec<FormulaNode> {
    let atom = depth;
    let mut nodes: Vec<FormulaNode> = (0..depth)
        .map(|index| {
            if index % 2 == 0 {
                FormulaNode::Not(id(index + 1))
            } else {
                FormulaNode::And(id(index + 1), id(atom))
            }
        })
        .collect();
    nodes.push(FormulaNode::Holds);
    nodes
}

/// The value of [`not_and_chain`] when its atom reads `atom`.
fn not_and_value(depth: usize, atom: bool) -> bool {
    (0..depth).rev().fold(atom, |value, index| {
        if index % 2 == 0 {
            !value
        } else {
            value && atom
        }
    })
}

fn tick_spec(formula: &CheckedFormula, bounds: BTreeMap<usize, TickBound>) -> TickMonitorSpec<'_> {
    TickMonitorSpec {
        formula,
        activation: Activation::Origin,
        bounds,
        uncertainty: crate::boxed(crate::support::kernel::whole(Integer::from(0_i64))),
        width_bits: 20,
        max_reading_gap: 100_000,
        capacities: BTreeMap::new(),
        activation_capacity: 8,
        unprojectable: BTreeSet::new(),
        exact: false,
    }
}

fn reading(reading: u64, atom: usize, value: bool) -> TickStep {
    TickStep::Reading {
        reading,
        atoms: BTreeMap::from([(atom, value)]),
        guard: true,
    }
}

/// TC-902: a 100,000-deep `not`/`and` root formula steps through the
/// tick-monitor reference evaluator on a 512 KiB stack and reads the value
/// the formula has.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn tick_monitor_steps_a_deep_boolean_formula_on_a_small_stack() {
    on_small_stack(|| {
        let formula = formula(not_and_chain(DEPTH));
        let mut monitor = TickMonitorReference::new(
            tick_spec(&formula, BTreeMap::new()),
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("admitted");
        let results = monitor
            .step(&reading(0, DEPTH, true))
            .expect("the atom has a value");
        let expected = if not_and_value(DEPTH, true) {
            TickOutcome::True
        } else {
            TickOutcome::False
        };
        assert_eq!(monitor.current(0, 0), expected);
        assert!(results
            .iter()
            .any(|result| result.subformula == 0 && result.outcome == expected));
    });
}

/// `always` over `depth` nested `eventually[0, 1]` operators over one
/// `holds` atom, with the bound of each interval operator.
fn nested_eventually(depth: usize) -> (Vec<FormulaNode>, BTreeMap<usize, TickBound>) {
    let atom = depth + 1;
    let mut nodes = vec![FormulaNode::Unary {
        operator: UnaryTemporal::Always,
        interval: None,
        operand: id(1),
    }];
    let mut bounds = BTreeMap::new();
    for index in 1..=depth {
        nodes.push(eventually(index + 1));
        bounds.insert(
            index,
            TickBound {
                lower: crate::boxed(crate::support::kernel::whole(Integer::from(0_i64))),
                lower_closed: true,
                upper: Some(crate::boxed(crate::support::kernel::whole(Integer::from(
                    1_i64,
                )))),
                upper_closed: true,
            },
        );
    }
    nodes.push(FormulaNode::Holds);
    debug_assert_eq!(nodes.len(), atom + 1);
    (nodes, bounds)
}

/// The outcomes of the root and its operand evaluated after a reading whose
/// atom is false, and the outcomes emitted for them once a watermark closes
/// every window.
fn nested_outcomes(depth: usize) -> [Option<TickOutcome>; 4] {
    let (nodes, bounds) = nested_eventually(depth);
    let formula = formula(nodes);
    let mut monitor = TickMonitorReference::new(
        tick_spec(&formula, bounds),
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted");
    monitor
        .step(&reading(0, depth + 1, false))
        .expect("the atom has a value");
    let open = [monitor.current(0, 0), monitor.current(1, 0)];
    monitor
        .step(&TickStep::Watermark { boundary: 10 })
        .expect("a watermark applies");
    [
        Some(open[0]),
        Some(open[1]),
        monitor.outcome(0, 0),
        monitor.outcome(1, 0),
    ]
}

/// The nesting of temporal operators the monitor test drives. Each level is
/// one pass through every function of the operator evaluation cycle
/// (`expr`, the temporal value, the buffer cell, the window computation and
/// the operand read, and the unbounded root's accumulator). The monitor's
/// shape and its per-reading buffer work are quadratic in the number of
/// temporal operators, so the depth is the largest that runs in seconds; a
/// native recursion through the cycle overflows a 512 KiB stack well before
/// it.
const TEMPORAL_DEPTH: usize = 2_000;

/// TC-902: `always` over 2,000 nested bounded `eventually` operators steps
/// through the tick-monitor reference evaluator on a 512 KiB stack, while
/// every window is open and after a watermark closes them, with the outcomes
/// of a two-level formula.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn tick_monitor_steps_nested_temporal_operators_on_a_small_stack() {
    let shallow = nested_outcomes(2);
    assert_eq!(
        shallow,
        [
            Some(TickOutcome::Pending),
            Some(TickOutcome::Pending),
            Some(TickOutcome::False),
            Some(TickOutcome::False)
        ]
    );
    let deep = on_small_stack(|| nested_outcomes(TEMPORAL_DEPTH));
    assert_eq!(deep, shallow);
}

/// Letters that read every atom from one map, the same at every position.
struct Fixed(BTreeMap<usize, bool>);

impl TemporalLetters for Fixed {
    fn reads_captures(&self, _atom: FormulaNodeId) -> bool {
        false
    }

    fn atom(
        &mut self,
        atom: FormulaNodeId,
        _position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        Ok(match self.0.get(&atom.index()) {
            Some(true) => AtomReading::True,
            _ => AtomReading::False,
        })
    }

    fn activation(
        &mut self,
        _position: TemporalPosition,
        _meter: &mut fsl_eval::context::EvalContext<'_>,
    ) -> Result<AtomReading, LetterStop> {
        Ok(AtomReading::True)
    }
}

fn clause(formula: CheckedFormula) -> CheckedTemporalClause {
    let key = crate::support::kernel::node_key("fixture", vec![PathSegment::Text("c".into())], 0)
        .expect("a key");
    construct::checked_temporal_clause(
        "deep".into(),
        TemporalProfile::EventPositionFalseExtension,
        ("t".into(), ValueType::Boolean),
        "c".into(),
        key,
        None,
        formula,
        Activation::Origin,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        construct::temporal_claim(BTreeMap::new(), false, Vec::new(), BTreeSet::new(), false),
        CaptureSite::Never,
        Default::default(),
        None,
        false,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted")
}

/// `and` and `or` alternating `depth` levels deep, each also reading one of
/// two `eventually` scans, so the root's residual at a position is a
/// conjunction holding a disjunction holding a conjunction, `depth` deep,
/// that no flattening or deduplication shortens.
fn alternating_scans(depth: usize) -> Vec<FormulaNode> {
    let (first, second) = (depth, depth + 1);
    let mut nodes: Vec<FormulaNode> = (0..depth)
        .map(|index| {
            let next = if index + 1 == depth {
                id(second)
            } else {
                id(index + 1)
            };
            if index % 2 == 0 {
                FormulaNode::And(id(first), next)
            } else {
                FormulaNode::Or(id(second), next)
            }
        })
        .collect();
    nodes.push(eventually(depth + 2));
    nodes.push(eventually(depth + 3));
    nodes.push(FormulaNode::Holds);
    nodes.push(FormulaNode::Holds);
    nodes
}

/// The stream's outcome after one position where both atoms are false.
fn stream_outcome(depth: usize) -> TemporalOutcomeView {
    let clause = clause(formula(alternating_scans(depth)));
    let mut meter = crate::ctx();
    let mut stream = ClauseStream::open(&clause, &mut meter)
        .expect("a position profile")
        .expect("an unlimited meter");
    let mut letters = Fixed(BTreeMap::new());
    stream
        .push(&clause, &mut letters, TemporalPosition::new(0), &mut meter)
        .expect("an unlimited meter");
    assert_eq!(stream.held(), 1, "one activation holds the deep residual");
    stream.outcome(&mut meter).expect("a position profile")
}

/// The nesting of the stream test. Each cell of the stream's plan holds a
/// copy of its operands' cells, so a reading costs the square of the
/// formula's nesting; 5,000 levels give a residual 5,000 deep, which a
/// native recursion over it overflows on a 512 KiB stack.
const STREAM_DEPTH: usize = 5_000;

/// TC-902: a clause whose residual is 5,000 levels of alternating `and` and
/// `or` reads a position, is cloned and compared as it is carried, and
/// progresses and evaluates at the end of the trace on a 512 KiB stack, with
/// the outcome a three-level clause has.
#[trace("FR-356-AC-11", "TC-902")]
#[test]
fn clause_stream_carries_a_deep_residual_on_a_small_stack() {
    let shallow = stream_outcome(3);
    match shallow {
        TemporalOutcomeView::Owned(TemporalOutcome::Violated { at }) => {
            assert_eq!(at, TemporalPosition::new(0));
        }
        other => panic!("the shallow stream violates at position zero: {other:?}"),
    }
    let deep = on_small_stack(|| stream_outcome(STREAM_DEPTH));
    match deep {
        TemporalOutcomeView::Owned(TemporalOutcome::Violated { at }) => {
            assert_eq!(at, TemporalPosition::new(0));
        }
        other => panic!("the deep stream matches the shallow violation: {other:?}"),
    }
}
