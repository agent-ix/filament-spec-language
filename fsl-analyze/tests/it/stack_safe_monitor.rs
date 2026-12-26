// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-9 (TC-902 step 6): monitor generation takes a 100,000-deep
//! formula on a 512 KiB stack.
//!
//! The plan is a produced one whose formula arena is replaced by a deep one
//! built in code (never parsed), so a recursive walk anywhere between
//! `spec_from_plan` and `render` overflows the test instead of passing
//! quietly.

use filament_checked::construct;
use filament_checked::model::temporal::{CheckedInterval, FormulaNode, FormulaNodeId};
use filament_semantic_value::bound::TimedInterval;
use fsl_analyze::monitor_entries::{render, spec_from_plan, EntrySpec, Expr};
use fsl_replay::{MonitorAtom, MonitorProgram, SubformulaId, TimedMonitorPlan};
use fsl_replay_base::test_support::{FixtureCheckedCopy, FixtureContext};
use ix_trace_rs::trace;

use crate::monitor_entries::deadline_plan;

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

/// `not` and `and` alternating from node `first` to node `first + DEPTH -
/// 1`, each `and` also reading `atom`, the innermost reading `bottom`.
fn chain(first: usize, bottom: usize, atom: usize) -> Vec<FormulaNode> {
    (first..first + DEPTH)
        .map(|index| {
            let next = if index + 1 == first + DEPTH {
                bottom
            } else {
                index + 1
            };
            if (index - first).is_multiple_of(2) {
                FormulaNode::Not(id(next))
            } else {
                FormulaNode::And(id(next), id(atom))
            }
        })
        .collect()
}

/// The deadline plan with its formula arena replaced by `nodes` rooted at
/// `root`, its one interval operator moved to `temporal` over `operand`.
fn rebuilt(
    plan: &TimedMonitorPlan,
    mut nodes: Vec<FormulaNode>,
    root: usize,
    temporal: usize,
    operand: usize,
) -> TimedMonitorPlan {
    let fixture = FixtureContext::new();
    let copy_interval = |interval: &Option<CheckedInterval>| {
        interval.as_ref().map(|interval| match interval {
            CheckedInterval::Steps(steps) => CheckedInterval::Steps(*steps),
            CheckedInterval::Timed(timed) => {
                let copied = match timed.upper() {
                    Some(upper) => TimedInterval::new(
                        timed.lower().fixture_copy(),
                        timed.lower_closed(),
                        upper.fixture_copy(),
                        timed.upper_closed(),
                        fixture.bounds(),
                        fixture.storage(),
                    ),
                    None => TimedInterval::unbounded(
                        timed.lower().fixture_copy(),
                        timed.lower_closed(),
                        fixture.bounds(),
                    ),
                };
                CheckedInterval::Timed(copied.expect("the fixture interval readmits"))
            }
        })
    };
    let program = plan.program();
    let arena = program.evaluator_formula().nodes();
    let (old, node) = arena
        .iter()
        .enumerate()
        .find_map(|(index, node)| match node {
            FormulaNode::Unary {
                operator, interval, ..
            } => Some((
                index,
                FormulaNode::Unary {
                    operator: *operator,
                    interval: copy_interval(interval),
                    operand: id(operand),
                },
            )),
            _ => None,
        })
        .expect("the deadline formula has one interval operator");
    nodes[temporal] = node;
    let moved = |at: SubformulaId| {
        if at.index() == old {
            SubformulaId::new(temporal)
        } else {
            at
        }
    };
    let formula = construct::checked_formula(nodes, id(root));
    let source = program.formula();
    let source = construct::checked_formula(
        source
            .nodes()
            .iter()
            .map(|node| match node {
                FormulaNode::Holds => FormulaNode::Holds,
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => FormulaNode::Unary {
                    operator: *operator,
                    interval: copy_interval(interval),
                    operand: *operand,
                },
                other => panic!("unexpected deadline formula node {other:?}"),
            })
            .collect(),
        source.root(),
    );
    let program = MonitorProgram::new(
        SubformulaId::new(root),
        source,
        formula,
        program.activation(),
        program
            .atoms()
            .iter()
            .map(|atom| {
                MonitorAtom::new(
                    atom.id(),
                    atom.body()
                        .checked_copy(fixture.bounds(), fixture.storage())
                        .expect("the deadline atom copies"),
                    atom.slots(),
                )
            })
            .collect(),
        program.guard().map(|(body, slots)| {
            (
                body.checked_copy(fixture.bounds(), fixture.storage())
                    .expect("the deadline guard copies"),
                slots,
            )
        }),
    );
    TimedMonitorPlan::new(
        plan.subject().clone(),
        fsl_replay::ClockBindingKey::new(
            plan.binding().counter(),
            plan.binding().unit(),
            plan.binding().unit_seconds().fixture_copy(),
            plan.binding().width_bits(),
        ),
        plan.uncertainty().fixture_copy(),
        plan.max_reading_gap(),
        program,
        plan.intervals()
            .iter()
            .map(|(at, interval)| {
                let lower = interval.lower().fixture_copy();
                let copy = match interval.upper() {
                    Some(upper) => fsl_replay::TickInterval::new(
                        lower,
                        interval.lower_closed(),
                        upper.fixture_copy(),
                        interval.upper_closed(),
                    ),
                    None => fsl_replay::TickInterval::unbounded(lower, interval.lower_closed()),
                };
                (moved(*at), copy)
            })
            .collect(),
        plan.buffers()
            .iter()
            .map(|(at, capacity)| (moved(*at), *capacity))
            .collect(),
        plan.rate_limit().fixture_copy(),
        plan.activation_capacity(),
    )
}

/// Derive the spec and render it; the spec also clones, compares and
/// drops on the same stack.
fn generated(plan: TimedMonitorPlan) -> (EntrySpec, String) {
    let context = FixtureContext::new();
    let spec = spec_from_plan(&plan, context.bounds(), context.storage())
        .expect("the deep plan is in the generated fragment");
    let text = render(&spec);
    let copy = spec.clone();
    assert_eq!(copy, spec);
    drop(copy);
    (spec, text)
}

/// FR-356-AC-9 (TC-902 step 6): a clause whose root is a 100,000-deep
/// `not`/`and` chain over an atom and an interval operator generates its
/// entries on a 512 KiB stack: the root expression is lowered, rendered and
/// its operator leaves collected.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn a_deep_root_expression_generates_on_a_small_stack() {
    let plan = deadline_plan();
    on_small_stack(move || {
        // Nodes 0..DEPTH: the chain; DEPTH: the atom; DEPTH + 1: the
        // interval operator over the atom.
        let mut nodes = chain(0, DEPTH, DEPTH + 1);
        nodes.push(FormulaNode::Holds);
        nodes.push(FormulaNode::Holds);
        let plan = rebuilt(&plan, nodes, 0, DEPTH + 1, DEPTH);
        let (spec, text) = generated(plan);
        let root = spec.root_expr.as_ref().expect("the root is not temporal");
        assert!(matches!(root, Expr::Not(_)));
        assert!(text.contains("function rootX"));
        assert!(text.contains("vNot(vAnd(vNot(vAnd("));
        assert!(text.matches(&format!("_{}(s, ", DEPTH + 1)).count() >= DEPTH / 2);
    });
}

/// FR-356-AC-9 (TC-902 step 6): an interval operator whose operand is a
/// 100,000-deep `not`/`and` chain generates its entries on a 512 KiB stack:
/// the operand is lowered, rendered and its leaves collected.
#[trace("FR-356-AC-9", "TC-902")]
#[test]
fn a_deep_operand_generates_on_a_small_stack() {
    let plan = deadline_plan();
    on_small_stack(move || {
        // Node 0: the interval operator over node 1; nodes 1..=DEPTH: the
        // chain; DEPTH + 1: the atom.
        let mut nodes = vec![FormulaNode::Holds];
        nodes.extend(chain(1, DEPTH + 1, DEPTH + 1));
        nodes.push(FormulaNode::Holds);
        let plan = rebuilt(&plan, nodes, 0, 0, 1);
        let (spec, text) = generated(plan);
        assert!(spec.root_expr.is_none());
        let node = spec
            .nodes
            .iter()
            .find(|node| node.id == 0)
            .expect("the interval operator is a node");
        assert!(matches!(node.psi, Expr::Not(_)));
        assert!(text.contains("vNot(vAnd(vNot(vAnd("));
        assert!(text.matches(&format!("vOf(a.a{})", DEPTH + 1)).count() >= DEPTH / 2);
    });
}
