// SPDX-License-Identifier: AGPL-3.0-or-later
//! The evaluation plan of a checked formula: its nodes in the four scan
//! families the evaluator runs, the past reach and left floor each node
//! needs (ADR-018 SM-8), and the safety-fragment test (ADR-014 A-4 as
//! amended by ADR-018 IV-4).
//!
//! `eventually`/`always`, `once`/`historically`, `until`/`release` and
//! `since`/`triggered` are one scan each: the second of each pair is the
//! Boolean dual of the first, `not (not p until[a,b] not q)`, so it is the
//! same scan over negated operands with a negated result. Every walk here
//! runs over the arena in index order, forward or reverse, so none recurses.

pub(super) use crate::fault::temporal_plan as fault;
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
use filament_semantic_value::catalog::InternalFault;

pub(super) const STAGE: &str = "eval.temporal";

/// The slot `index` of `slice`, or the fault that the plan indexes outside
/// its own arena.
pub(super) fn slot<T: Copy>(slice: &[T], index: usize) -> Result<T, InternalFault> {
    slice
        .get(index)
        .copied()
        .ok_or_else(|| crate::fault::identity(STAGE, "plan-index-in-arena"))
}

/// Whether a scan looks forward or back from its position.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Direction {
    Future,
    Past,
}

/// The four scan families; each has a dual that negates its operands and
/// its result.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Base {
    /// `eventually`; dual `always`.
    Eventually,
    /// `once`; dual `historically`.
    Once,
    /// `until`; dual `release`.
    Until,
    /// `since`; dual `triggered`.
    Since,
}

impl Base {
    pub(super) const fn direction(self) -> Direction {
        match self {
            Self::Eventually | Self::Until => Direction::Future,
            Self::Once | Self::Since => Direction::Past,
        }
    }
}

/// An operator's offsets.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub(super) enum Window {
    /// `[lower, upper]`, both inclusive.
    Closed { lower: u64, upper: u64 },
    /// `[lower, *]`; an operator with no interval is `[0, *]`.
    From { lower: u64 },
}

impl Window {
    /// The offsets of a step interval, or of a finite-window interval in
    /// ticks. A timed interval of any other profile counts rational time, not
    /// positions, and has no offsets: the timed evaluator reads it
    /// (`temporal::timed`), and a clause holding one is refused before a
    /// step reader sees it.
    fn of(interval: Option<&CheckedInterval>) -> Result<Self, InternalFault> {
        Ok(match interval {
            None => Self::From { lower: 0 },
            Some(CheckedInterval::Steps(interval)) => match interval.upper() {
                TemporalUpper::Finite(upper) => Self::Closed {
                    lower: interval.lower(),
                    upper,
                },
                TemporalUpper::Open => Self::From {
                    lower: interval.lower(),
                },
            },
            // A finite-window clause holds only tick intervals, as step
            // intervals (FR-326): a timed interval has no offsets.
            Some(CheckedInterval::Timed(_)) => {
                return Err(crate::fault::identity(STAGE, "step-interval-has-offsets"))
            }
        })
    }
}

/// One scan node.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Scan {
    pub(super) base: Base,
    /// Whether this is the dual of `base`.
    pub(super) dual: bool,
    pub(super) window: Window,
    /// The left operand of `until`/`since` and their duals.
    pub(super) guard: Option<usize>,
    /// The operand whose value is the scan's witness.
    pub(super) witness: usize,
}

/// One node of the plan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Node {
    Constant(bool),
    Atom,
    Not(usize),
    And(usize, usize),
    Or(usize, usize),
    Implies(usize, usize),
    Scan(Scan),
}

/// A checked formula as the evaluator reads it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Plan {
    pub(super) nodes: Vec<Node>,
    pub(super) root: usize,
    /// The `holds` atoms, in clause-node (arena) order.
    pub(super) atoms: Vec<usize>,
    /// For each node, `T` such that its truth at every position `q <= -T`
    /// equals its truth at `-T`: atoms read false before position 0 and
    /// constants are unchanged (FSpec FR-092), so a node's truth settles a
    /// bounded distance before the origin.
    pub(super) left_floor: Vec<u128>,
}

impl Plan {
    /// Whether some operator has an interval, so that the truth of the
    /// formula depends on how distance is counted (ADR-027 PB-3). A formula
    /// without one reads the same whether a step counts or not.
    pub(super) fn measures_distance(&self) -> bool {
        self.nodes.iter().any(|node| match node {
            Node::Scan(scan) => scan.window != Window::From { lower: 0 },
            Node::Constant(_)
            | Node::Atom
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Implies(..) => false,
        })
    }

    pub(super) fn new(formula: &CheckedFormula) -> Result<Self, InternalFault> {
        let mut nodes = Vec::with_capacity(formula.nodes().len());
        let mut atoms = Vec::new();
        for (index, node) in formula.nodes().iter().enumerate() {
            nodes.push(match node {
                FormulaNode::Constant(value) => Node::Constant(*value),
                // A window aggregate atom is an atom of the plan: the letter
                // reads it at a position as it reads a `holds` atom (FR-532
                // "Window aggregates").
                FormulaNode::Holds | FormulaNode::Aggregate => {
                    atoms.push(index);
                    Node::Atom
                }
                FormulaNode::Not(operand) => Node::Not(operand.index()),
                FormulaNode::And(left, right) => Node::And(left.index(), right.index()),
                FormulaNode::Or(left, right) => Node::Or(left.index(), right.index()),
                FormulaNode::Implies(left, right) => Node::Implies(left.index(), right.index()),
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => {
                    let (base, dual) = match operator {
                        UnaryTemporal::Eventually => (Base::Eventually, false),
                        UnaryTemporal::Always => (Base::Eventually, true),
                        UnaryTemporal::Once => (Base::Once, false),
                        UnaryTemporal::Historically => (Base::Once, true),
                    };
                    Node::Scan(Scan {
                        base,
                        dual,
                        window: Window::of(interval.as_ref())?,
                        guard: None,
                        witness: operand.index(),
                    })
                }
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => {
                    let (base, dual) = match operator {
                        BinaryTemporal::Until => (Base::Until, false),
                        BinaryTemporal::Release => (Base::Until, true),
                        BinaryTemporal::Since => (Base::Since, false),
                        BinaryTemporal::Triggered => (Base::Since, true),
                    };
                    Node::Scan(Scan {
                        base,
                        dual,
                        window: Window::of(interval.as_ref())?,
                        guard: Some(left.index()),
                        witness: right.index(),
                    })
                }
            });
        }
        Self::from_nodes(nodes, formula.root().index(), atoms)
    }

    /// The plan of `nodes`, in an order that lists an operator before its
    /// operands, rooted at `root`, whose atoms are at `atoms`.
    pub(super) fn from_nodes(
        nodes: Vec<Node>,
        root: usize,
        atoms: Vec<usize>,
    ) -> Result<Self, InternalFault> {
        let mut plan = Self {
            nodes,
            root,
            atoms,
            left_floor: Vec::new(),
        };
        plan.left_floor = plan.floors()?;
        Ok(plan)
    }

    /// The operands of `node`.
    fn operands(node: Node) -> [Option<usize>; 2] {
        match node {
            Node::Constant(_) | Node::Atom => [None, None],
            Node::Not(operand) => [Some(operand), None],
            Node::And(left, right) | Node::Or(left, right) | Node::Implies(left, right) => {
                [Some(left), Some(right)]
            }
            Node::Scan(scan) => [scan.guard, Some(scan.witness)],
        }
    }

    /// Fold `per_node` over the arena from the last node to the first, so
    /// every operand's value exists before its operator's. `combine` gets
    /// the node and the maximum of its operands' values.
    fn fold_up(&self, combine: impl Fn(Node, u128) -> u128) -> Result<Vec<u128>, InternalFault> {
        let mut values = vec![0_u128; self.nodes.len()];
        for index in (0..self.nodes.len()).rev() {
            let node = slot(&self.nodes, index)?;
            let mut deepest = 0_u128;
            for operand in Self::operands(node).into_iter().flatten() {
                if operand <= index {
                    return Err(crate::fault::identity(STAGE, "operands-follow-operator"));
                }
                deepest = deepest.max(slot(&values, operand)?);
            }
            let value = combine(node, deepest);
            *values
                .get_mut(index)
                .ok_or_else(|| crate::fault::identity(STAGE, "plan-index-in-arena"))? = value;
        }
        Ok(values)
    }

    fn floors(&self) -> Result<Vec<u128>, InternalFault> {
        self.fold_up(|node, operands| match node {
            Node::Constant(_) => 0,
            Node::Atom => 1,
            Node::Not(_) | Node::And(..) | Node::Or(..) | Node::Implies(..) => operands,
            Node::Scan(scan) => match (scan.base.direction(), scan.window) {
                (Direction::Future, Window::Closed { upper, .. }) => {
                    operands.saturating_add(u128::from(upper))
                }
                (Direction::Future, Window::From { lower }) => {
                    operands.saturating_add(u128::from(lower))
                }
                (Direction::Past, _) => operands,
            },
        })
    }

    /// ADR-018 SM-8: each node's past reach, in positions, on a lasso whose
    /// loop holds `loop_len` positions. `per_pass` is the counted steps of
    /// one pass of the loop when some step does not count (ADR-027 PB-3):
    /// a window of `b` counted steps then reaches back over `ceil(b /
    /// per_pass) + 1` passes, and over every earlier pass of a loop that has
    /// none, as an open window does.
    pub(super) fn past_reach(
        &self,
        loop_len: u128,
        per_pass: Option<u128>,
    ) -> Result<Vec<u128>, InternalFault> {
        let positions = |steps: u64| match per_pass {
            None => u128::from(steps),
            Some(0) => loop_len,
            Some(counted) => u128::from(steps)
                .div_ceil(counted)
                .saturating_add(1)
                .saturating_mul(loop_len),
        };
        self.fold_up(|node, operands| match node {
            Node::Constant(_) | Node::Atom => 0,
            Node::Not(_) | Node::And(..) | Node::Or(..) | Node::Implies(..) => operands,
            Node::Scan(scan) => match (scan.base.direction(), scan.window) {
                (Direction::Future, _) => operands,
                (Direction::Past, Window::Closed { upper, .. }) => {
                    operands.saturating_add(positions(upper))
                }
                (Direction::Past, Window::From { lower }) => operands
                    .saturating_add(positions(lower))
                    .saturating_add(loop_len),
            },
        })
    }

    /// Whether the formula is in the safety fragment (ADR-014 A-4, ADR-018
    /// IV-4): its negation normal form uses only atoms, negated atoms,
    /// `and`, `or`, `always`, `release`, the past operators and interval
    /// operators, so `eventually[a,*]` and `until[a,*]` are excluded like
    /// `eventually` and `until`. Read from the checked formula alone.
    pub(super) fn is_safety(&self) -> Result<bool, InternalFault> {
        let mut pending = vec![(self.root, false)];
        while let Some((index, negated)) = pending.pop() {
            match slot(&self.nodes, index)? {
                Node::Constant(_) | Node::Atom => {}
                Node::Not(operand) => pending.push((operand, !negated)),
                Node::And(left, right) | Node::Or(left, right) => {
                    pending.push((left, negated));
                    pending.push((right, negated));
                }
                Node::Implies(left, right) => {
                    pending.push((left, !negated));
                    pending.push((right, negated));
                }
                Node::Scan(scan) => {
                    // A scan is `eventually`/`until`-shaped unless negation
                    // normal form makes it `always`/`release`-shaped.
                    let universal = scan.dual != negated;
                    let admitted = match (scan.base.direction(), scan.window) {
                        (Direction::Past, _) => true,
                        (Direction::Future, Window::Closed { .. }) => true,
                        (Direction::Future, Window::From { .. }) => universal,
                    };
                    if !admitted {
                        return Ok(false);
                    }
                    pending.extend(scan.guard.map(|guard| (guard, negated)));
                    pending.push((scan.witness, negated));
                }
            }
        }
        Ok(true)
    }
}

#[cfg(test)]
mod tests {
    use filament_checked::model::temporal::CheckedInterval;
    use filament_exact::Integer;
    use filament_semantic_value::bound::{TemporalInterval, TemporalUpper, TimedInterval};

    use super::super::numbers::Numbers;
    use super::super::testing;
    use super::Window;

    /// FR-326: a step interval has offsets, an open one reads from its lower
    /// bound, and a timed interval, closed and integral or not, has none: it
    /// is an internal fault, never read as ticks.
    #[test]
    fn a_timed_interval_has_no_offsets() {
        let bounds = testing::bounds();
        testing::with_context(&bounds, |ctx| {
            let numbers = Numbers::of(&*ctx);
            let whole = |value: i64| {
                numbers
                    .rational(&Integer::from(value))
                    .expect("a whole number")
            };
            let steps = |upper| {
                CheckedInterval::Steps(
                    TemporalInterval::new(1, upper).expect("an ordered interval"),
                )
            };
            assert_eq!(
                Window::of(Some(&steps(TemporalUpper::Finite(5)))).expect("offsets"),
                Window::Closed { lower: 1, upper: 5 }
            );
            assert_eq!(
                Window::of(Some(&steps(TemporalUpper::Open))).expect("offsets"),
                Window::From { lower: 1 }
            );
            let timed = TimedInterval::new(
                whole(1),
                true,
                whole(5),
                true,
                numbers.bounds(),
                numbers.storage(),
            )
            .expect("a valid interval");
            assert!(Window::of(Some(&CheckedInterval::Timed(timed))).is_err());
        });
    }
}
