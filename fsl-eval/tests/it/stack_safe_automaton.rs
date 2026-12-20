// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-356-AC-5 (TC-902): automaton entry points take 100,000-deep inputs on a
//! 512 KiB stack.
//!
//! The timed claim automaton (`TimedClaim::new` and its successors) and the
//! TT-2 window automaton (`bounded_formula_verdict`, through `WindowClaim`)
//! each read a 100,000-deep formula built in code, never parsed. Each
//! formula is shaped to the recursion edges its entry point reaches:
//! boolean connectives in negation normal form, past operators and their
//! value, and state predicates under an interval operator.

use std::collections::{BTreeMap, BTreeSet};

use filament_checked::construct::{checked_formula, checked_temporal_clause, temporal_claim};
use filament_checked::model::temporal::{
    Activation, CaptureSite, CheckedFormula, CheckedInterval, CheckedTemporalClause, FormulaNode,
    FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{Integer, PathSegment, Rational, ValueType};
use filament_semantic_value::bound::TimedInterval;
use fsl_eval::automaton::{bounded_formula_verdict, Letter, TimedClaim};
use fsl_eval::temporal::{AtomReading, TemporalOutcome};
use ix_trace_rs::trace;

const DEPTH: usize = 100_000;

fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
    std::thread::Builder::new()
        .stack_size(512 * 1024)
        .spawn(run)
        .expect("the thread starts")
        .join()
        .expect("no overflow or panic on a 512 KiB stack")
}

fn rational(value: i64) -> Rational {
    crate::support::kernel::whole(Integer::from(value))
}

/// A formula arena built bottom-up: each node's operands are pushed first.
#[derive(Default)]
struct Arena(Vec<FormulaNode>);

impl Arena {
    fn push(&mut self, node: FormulaNode) -> FormulaNodeId {
        self.0.push(node);
        FormulaNodeId::from_arena_index(self.0.len() - 1)
    }

    /// `levels` levels over `inner`, alternating `true and _` with
    /// `not not _`: a conjunction in negation normal form at every level.
    fn chain(&mut self, mut inner: FormulaNodeId, levels: usize) -> FormulaNodeId {
        let truth = self.push(FormulaNode::Constant(true));
        for level in 0..levels {
            inner = if level % 2 == 0 {
                self.push(FormulaNode::And(truth, inner))
            } else {
                let not = self.push(FormulaNode::Not(inner));
                self.push(FormulaNode::Not(not))
            };
        }
        inner
    }

    fn formula(self, root: FormulaNodeId) -> CheckedFormula {
        checked_formula(self.0, root)
    }
}

/// What `claim` reads from its initial state through three positions of
/// every letter over one atom: each state reached in order, whether it is
/// accepting, and its edges under each letter.
fn explored(claim: &mut TimedClaim) -> Vec<(bool, Vec<Vec<crate::EdgeView>>)> {
    let mut seen = Vec::new();
    let mut frontier = vec![claim
        .initial(crate::shared_bounds(), &crate::builder())
        .expect("the initial state")];
    for _ in 0..3 {
        let mut next = Vec::new();
        for state in frontier {
            let edges: Vec<_> = [Letter::from_bits(0), Letter::from_bits(1)]
                .into_iter()
                .map(|letter| {
                    claim
                        .successors(state, letter, crate::shared_bounds(), &crate::builder())
                        .expect("a position reads")
                        .iter()
                        .map(crate::edge_view)
                        .collect::<Vec<_>>()
                })
                .collect();
            next.extend(edges.iter().flatten().map(|edge| edge.0));
            seen.push((claim.is_accepting_in(0, state), edges));
        }
        next.sort();
        next.dedup();
        frontier = next;
    }
    seen
}

fn timed_clause(formula: CheckedFormula) -> CheckedTemporalClause {
    let binding = crate::support::kernel::node_key(
        "stack-safe-automaton",
        vec![PathSegment::Text("clock".to_owned())],
        0,
    )
    .expect("a node key");
    checked_temporal_clause(
        "deep".to_owned(),
        TemporalProfile::Timed,
        ("c".to_owned(), ValueType::Boolean),
        "clock".to_owned(),
        binding,
        None,
        formula,
        Activation::Origin,
        None,
        Vec::new(),
        Vec::new(),
        Vec::new(),
        temporal_claim(BTreeMap::new(), true, Vec::new(), BTreeSet::new(), false),
        CaptureSite::Never,
        Default::default(),
        None,
        true,
        crate::shared_bounds(),
        &crate::builder(),
    )
    .expect("admitted")
}

/// `TimedClaim::new` lowers a 100,000-deep boolean formula (its negation's
/// negation normal form) and a past operator over a 100,000-deep past
// formula, reads three positions of every letter exactly as the claim of the
/// equivalent shallow formula reads them (the same states, acceptance and
/// edges), and drops, on a 512 KiB stack.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn timed_claim_reads_deep_formulas_on_a_small_stack() {
    on_small_stack(|| {
        // `not (true and not not (true and ... holds))`: the negation
        // lowers the chain as conjunctions.
        let mut arena = Arena::default();
        let holds = arena.push(FormulaNode::Holds);
        let chain = arena.chain(holds, DEPTH);
        let root = arena.push(FormulaNode::Not(chain));
        let mut claim = TimedClaim::new(
            &timed_clause(arena.formula(root)),
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the deep boolean formula translates");
        // The chain is `holds`, so the claim reads as the one of `not holds`.
        let mut shallow = Arena::default();
        let holds = shallow.push(FormulaNode::Holds);
        let root = shallow.push(FormulaNode::Not(holds));
        let mut expected = TimedClaim::new(
            &timed_clause(shallow.formula(root)),
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the shallow formula translates");
        let read = explored(&mut claim);
        assert!(read
            .iter()
            .any(|(_, edges)| edges.iter().any(|edges| !edges.is_empty())));
        assert_eq!(read, explored(&mut expected));
        drop(claim);

        // `once` over a 100,000-deep past formula.
        let mut arena = Arena::default();
        let holds = arena.push(FormulaNode::Holds);
        let past = arena.chain(holds, DEPTH);
        let root = arena.push(FormulaNode::Unary {
            operator: UnaryTemporal::Once,
            interval: None,
            operand: past,
        });
        let mut claim = TimedClaim::new(
            &timed_clause(arena.formula(root)),
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the deep past formula translates");
        // The past chain is `holds`, so the claim reads as `once holds`.
        let mut shallow = Arena::default();
        let holds = shallow.push(FormulaNode::Holds);
        let root = shallow.push(FormulaNode::Unary {
            operator: UnaryTemporal::Once,
            interval: None,
            operand: holds,
        });
        let mut expected = TimedClaim::new(
            &timed_clause(shallow.formula(root)),
            1 << 20,
            crate::shared_bounds(),
            &crate::builder(),
        )
        .expect("the shallow past formula translates");
        assert_eq!(explored(&mut claim), explored(&mut expected));
        drop(claim);
    });
}

/// `bounded_formula_verdict` builds the TT-2 window automaton of a formula
/// 100,000 deep on origin over `eventually[0, 2]` of a 100,000-deep state
/// predicate, reads it on a two-position trace and values the root, on a
/// 512 KiB stack.
#[trace("FR-356-AC-5", "TC-902")]
#[test]
fn window_claim_reads_deep_formulas_on_a_small_stack() {
    on_small_stack(|| {
        let mut arena = Arena::default();
        let holds = arena.push(FormulaNode::Holds);
        let predicate = arena.chain(holds, DEPTH);
        let eventually = arena.push(FormulaNode::Unary {
            operator: UnaryTemporal::Eventually,
            interval: Some(CheckedInterval::Timed(
                TimedInterval::new(
                    rational(0),
                    true,
                    rational(2),
                    true,
                    crate::shared_bounds(),
                    &crate::builder(),
                )
                .expect("an interval"),
            )),
            operand: predicate,
        });
        let root = arena.chain(eventually, DEPTH);
        let formula = arena.formula(root);
        let outcome = bounded_formula_verdict(
            &formula,
            &[rational(0), rational(1)],
            &mut |_, _| AtomReading::True,
            &crate::ctx(),
        )
        .expect("the deep window formula reads");
        assert!(matches!(outcome, TemporalOutcome::Holds));
    });
}
