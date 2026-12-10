// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-242's claim automaton for a timed-profile clause with intervals that
//! is not a flat TT-2 window (TT-3, TT-4, and a TT-2 window that nests one
//! interval operator under another): the timed Büchi automaton of the
//! clause's negation, read over positions, whose clocks join the zone of
//! EN-6's liveness product (ADR-026 EZ-9).
//!
//! The negation, with the clause's activation, is put in negation normal
//! form over `until` and `release` (`eventually_I φ` is `true until_I φ`,
//! `always_I φ` is `false release_I φ`). A state of the automaton is the
//! set of `until` and `release` obligations pending from earlier positions,
//! the memory of every past operator, and, per unbounded `until`, whether
//! the last position fulfilled it. Each obligation with an interval owns
//! one clock, reset where the obligation starts, so its value at a position
//! is the stamp difference the reference evaluator reads (FR-231). Reading
//! a position expands the formulas it must satisfy, as a tableau does:
//!
//! - `ψ until_I χ` started now holds `χ` now when `0 ∈ I`, or holds `ψ` now
//!   and is pending; pending, at a position whose clock lies in `I` it may
//!   hold `χ` and be discharged, before `I` or in it it may hold `ψ` and
//!   stay pending, and past `I` the run dies;
//! - `ψ release_I χ` holds `χ` at every position whose clock lies in `I`
//!   until a position holds `ψ`, after which it is discharged; past `I` it
//!   is discharged.
//!
//! Every choice is a branch, so the automaton accepts a timed word exactly
//! when the negation holds on it. An `until` with no interval has an
//! acceptance set (FR-240); an interval's deadline needs none, since a run
//! of EN-6's product takes infinitely many positions and lets time diverge.
//!
//! **Copies, bounded by variability (MightyL).** A clock per pending
//! instance would need unboundedly many clocks; the construction keeps a
//! number bounded by the interval's variability, as MightyL bounds the
//! copies of each location of its one-clock alternating automaton
//! (Brihaye, Geeraerts, Ho and Monmege, CAV 2017). The negation starts an
//! operator at one position, or at many: under the left operand of an
//! `until` or the right operand of a `release` (each read at many
//! positions), or under an operator itself started at many. Then:
//!
//! - started at one position, an operator has one pending instance at most
//!   and one clock, whatever its interval, punctual included;
//! - started at many with no interval, or one from a closed 0, of two
//!   pending instances one implies the other: the older `until`'s window
//!   ends first and holds the newer's remaining positions, and the newer
//!   `release`'s window covers the older's. One clock suffices; the
//!   construction keeps the older `until` and the newer `release`;
//! - started at many with a non-punctual interval `I` from `a` to `b`
//!   otherwise, instances are grouped into *blocks* of consecutive starts,
//!   each with a clock at its first start `s` and one at its last `e`. A
//!   `release` block holds its right operand wherever `s` has reached `a`
//!   and `e` not passed `b`: the union of its starts' windows, exactly,
//!   since a start joins the newest block only when its window meets that
//!   block's (`e <= b - a`); blocks then begin at least `d = b - a` apart,
//!   and all but the oldest pending one within the last `a`, so at most
//!   `m + 1` are pending, `m` the starts that fit `d` apart in `a`
//!   (`spread`). An `until` block is
//!   discharged at one position read by all its starts, `e` at least `a`
//!   and `s` at most `b`; a start joins the newest block or begins a new
//!   one, a nondeterministic choice. A run that discharges each block at
//!   the latest position its first start can use keeps every other block
//!   `d` apart, all but the oldest within the last `a`: at most `2 m + 1`
//!   pending, and every accepted word has such a run, so the bound loses
//!   none.
//!
//! A punctual interval started at many positions is refused
//! [`AutomatonError::RepeatedPunctualInterval`]: no timed automaton reads
//! such a negation in general (Alur and Dill, 1994), and FR-234 admits
//! punctual intervals in TT-2 windows only.
//!
//! **No upper end (`[q, *]`, FR-1034).** An interval with no upper end has
//! no deadline, so it takes neither blocks nor a horizon: one clock per
//! operator, compared with `q` only, however many positions start it. Of two
//! pending `until[q, *]` instances the newer implies the older, so the newer
//! is kept and the clock reset at each start; of two `release[q, *]`
//! instances the older implies the newer, so the older keeps its clock. Such
//! an `until` has an acceptance set, fulfilled where it is discharged or
//! kept pending at a position holding its right operand: on a time-divergent
//! run its left operand then holds from every start on and its right one
//! infinitely often, so every instance is discharged. `since[q, *]` keeps one
//! clock from its earliest live candidate, and `once[q, *]` stays true, its
//! clock inactive, once its lower guard holds. `[0, *]` is the operator with
//! no interval.
//!
//! **Past operators** are tracked deterministically as memory. One read at
//! position 0 only reads its single offset 0. Otherwise `since_I`
//! remembers, after the last position its guard failed, the witnesses whose
//! window may still hold: with no interval or one from a closed 0, whether
//! one holds and the clock since the latest; otherwise blocks of witnesses
//! whose windows meet, read as a `release` block's are, at most `m + 1`. A punctual interval below a future operator is
//! refused alike. A past operator over a future operator is refused, as in
//! [`translate`](crate::automaton::translate).
//!
//! EN-6 (`fsl-analyze`) and FR-245's checker (`fsl-replay`) both build this
//! one automaton from the clause, so the checker rebuilds what the search
//! read and never trusts a certificate's automaton (ADR-018 LA-5).

use std::collections::{BTreeMap, BTreeSet};
use std::fmt;

use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::{
    Activation, BinaryTemporal, CheckedFormula, CheckedInterval, CheckedTemporalClause,
    FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{Integer, NonZeroInteger, Rational};
use filament_semantic_value::bound::TimedInterval;
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Flow, Fold, Kids};
use ix_trace_rs::implements;

use crate::automaton::error::AutomatonError;
use crate::automaton::letter::{Atom, Letter};
use crate::automaton::state::StateId;
use crate::automaton::translate::{translate_position_negation, PropertyAutomaton};
use crate::simulation::model::PlaceConstraint;

/// A formula node of the negation in negation normal form.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Node {
    Const(bool),
    /// An atom of the letter, or its negation.
    Lit {
        atom: usize,
        positive: bool,
    },
    /// A past tracker's value, or its negation.
    Past {
        tracker: usize,
        positive: bool,
    },
    And(usize, usize),
    Or(usize, usize),
    /// `left until_I right`.
    Until {
        left: usize,
        right: usize,
        window: Option<TimedInterval>,
    },
    /// `left release_I right`.
    Release {
        left: usize,
        right: usize,
        window: Option<TimedInterval>,
    },
}

/// A past-only formula, read deterministically from the history.
///
/// Its nesting follows the source formula's, so `Drop` and `Debug` walk it
/// from a heap stack.
enum PastExpr {
    Const(bool),
    Lit(usize),
    Tracker(usize),
    Not(Box<PastExpr>),
    And(Box<PastExpr>, Box<PastExpr>),
    Or(Box<PastExpr>, Box<PastExpr>),
}

impl PastExpr {
    /// Move the expression out of `slot`, leaving a constant behind.
    fn take(slot: &mut Self) -> Self {
        std::mem::replace(slot, Self::Const(false))
    }
}

impl Drop for PastExpr {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |expr, out| match expr {
            Self::Const(_) | Self::Lit(_) | Self::Tracker(_) => {}
            Self::Not(inner) => out.push(Self::take(inner)),
            Self::And(left, right) | Self::Or(left, right) => {
                out.push(Self::take(left));
                out.push(Self::take(right));
            }
        });
    }
}

/// The derived form, `Not(And(Lit(0), Const(true)))`, written from a heap
/// stack.
impl fmt::Debug for PastExpr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |expr| match expr {
            Self::Const(value) => DebugNode::tuple("Const", [DebugField::Value(value)]),
            Self::Lit(atom) => DebugNode::tuple("Lit", [DebugField::Value(atom)]),
            Self::Tracker(at) => DebugNode::tuple("Tracker", [DebugField::Value(at)]),
            Self::Not(inner) => DebugNode::tuple("Not", [DebugField::Node(&**inner)]),
            Self::And(left, right) => DebugNode::tuple(
                "And",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Or(left, right) => DebugNode::tuple(
                "Or",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
        })
    }
}

/// How an operator's pending instances, or a tracker's witnesses, are kept.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Shape {
    /// One at most, with one clock when the operator has an interval.
    Single,
    /// Up to `capacity` blocks, two clocks each: block `k` reads clock
    /// `base + 2k` from its first start and `base + 2k + 1` from its last.
    Blocks(usize),
}

/// `guard since_I witness`.
#[derive(Debug)]
struct Tracker {
    guard: PastExpr,
    witness: PastExpr,
    window: Option<TimedInterval>,
    /// Read at position 0 only.
    origin: bool,
    shape: Shape,
    /// Its first clock.
    clock: Option<usize>,
}

/// One automaton state.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Config {
    /// Whether position 0 has been read.
    started: bool,
    /// Per tracker: whether a witness holds with its guard ever since.
    seen: Vec<bool>,
    /// Per open-window tracker whose guard is `true` (`once[q, *]`): whether
    /// its lower guard has held, after which it stays true and its clock is
    /// inactive (FR-1034).
    held: Vec<bool>,
    /// The single-instance `until` and `release` nodes with a pending
    /// instance.
    pending: BTreeSet<usize>,
    /// Per block-shaped node with a pending block: its blocks' slots,
    /// oldest first.
    blocks: BTreeMap<usize, Vec<usize>>,
    /// Per block-shaped tracker: its blocks' slots, oldest first.
    witnesses: Vec<Vec<usize>>,
    /// Per unbounded `until`: whether the last position fulfilled it.
    fulfilled: Vec<bool>,
}

/// A transition of a claim automaton: its target, a conjunction of clock
/// constraints over the automaton's clocks (each constraint's place is the
/// automaton clock's index), and the automaton clocks it resets.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct ClockedEdge {
    /// The target state.
    pub target: StateId,
    /// The clock guard read at the position.
    pub guard: Vec<PlaceConstraint>,
    /// The automaton clocks reset at the position, ascending.
    pub resets: Vec<usize>,
}

/// FR-242's timed claim automaton of one clause's negation.
#[derive(Debug)]
pub struct TimedClaim {
    nodes: Vec<Node>,
    root: usize,
    trackers: Vec<Tracker>,
    /// Each interval or block-shaped node's shape.
    shapes: BTreeMap<usize, Shape>,
    /// Each node's first clock, by node.
    clocks: BTreeMap<usize, usize>,
    clock_count: usize,
    /// The unbounded `until` nodes, one acceptance set each.
    eventualities: Vec<usize>,
    atoms: Vec<FormulaNodeId>,
    when: Option<Atom>,
    states: Vec<Config>,
    index: BTreeMap<Config, usize>,
    expanded: BTreeMap<(usize, Letter), Vec<ClockedEdge>>,
    max_states: u64,
}

/// The lowering of a checked formula into the automaton's nodes.
struct Lowering<'f> {
    formula: &'f CheckedFormula,
    atoms: Vec<FormulaNodeId>,
    nodes: Vec<Node>,
    index: BTreeMap<Node, usize>,
    trackers: Vec<Tracker>,
    shapes: BTreeMap<usize, Shape>,
}

impl Lowering<'_> {
    fn add(&mut self, node: Node) -> usize {
        if let Some(&at) = self.index.get(&node) {
            return at;
        }
        let at = self.nodes.len();
        self.index.insert(node.clone(), at);
        self.nodes.push(node);
        at
    }

    /// An `until` or `release` occurrence of `shape`: never shared with an
    /// equal one elsewhere, whose starts it would mix with its own.
    fn add_temporal(&mut self, node: Node, shape: Shape) -> usize {
        let at = self.nodes.len();
        self.nodes.push(node);
        self.shapes.insert(at, shape);
        at
    }

    fn form(&self, id: FormulaNodeId) -> Result<&FormulaNode, AutomatonError> {
        self.formula
            .nodes()
            .get(id.index())
            .ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-node-in-arena",
            })
    }

    fn atom(&self, id: FormulaNodeId) -> Result<usize, AutomatonError> {
        self.atoms
            .iter()
            .position(|known| *known == id)
            .ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-atom-known",
            })
    }

    /// `id` (negated when `!positive`) in negation normal form; `many`
    /// when the negation starts it at many positions, `deep` when a future
    /// operator lies above it.
    fn lower(
        &mut self,
        id: FormulaNodeId,
        polarity: Polarity,
        occurrences: OccurrenceCount,
        depth: NestingDepth,
    ) -> Result<usize, AutomatonError> {
        #[cfg(any(test, feature = "test-support"))]
        let positive = matches!(polarity, Polarity::Positive);
        #[cfg(not(any(test, feature = "test-support")))]
        let positive = false;
        #[cfg(any(test, feature = "test-support"))]
        let many = matches!(occurrences, OccurrenceCount::Many);
        #[cfg(not(any(test, feature = "test-support")))]
        let many = false;
        #[cfg(not(any(test, feature = "test-support")))]
        let _ = (polarity, occurrences);
        fold(
            &mut Lower(self),
            LowerNode {
                id,
                positive,
                many,
                deep: matches!(depth, NestingDepth::Deep),
            },
        )
    }

    /// A past-only formula, its inner past operators tracked first;
    /// `deep` when a future operator lies above it.
    fn past(&mut self, id: FormulaNodeId, deep: bool) -> Result<PastExpr, AutomatonError> {
        fold(
            &mut Past {
                lowering: self,
                deep,
            },
            id,
        )
    }

    /// A tracker of `guard since_I witness`; `deep` when a future operator
    /// lies above it, so that it is read at positions after 0.
    fn tracker(
        &mut self,
        guard: PastExpr,
        witness: PastExpr,
        window: Option<TimedInterval>,
        deep: bool,
    ) -> Result<usize, AutomatonError> {
        let shape = match &window {
            Some(window) if deep && !from_zero(window) && !open(window) => {
                if window.is_punctual() {
                    return Err(AutomatonError::RepeatedPunctualInterval);
                }
                Shape::Blocks(spread(window)? + 1)
            }
            _ => Shape::Single,
        };
        self.trackers.push(Tracker {
            guard,
            witness,
            window,
            origin: !deep,
            shape,
            clock: None,
        });
        Ok(self.trackers.len() - 1)
    }
}

/// A formula node to lower, with the attributes its parent gives it.
#[derive(Clone, Copy)]
struct LowerNode {
    id: FormulaNodeId,
    positive: bool,
    many: bool,
    deep: bool,
}

#[derive(Clone, Copy)]
enum Polarity {
    #[cfg(any(test, feature = "test-support"))]
    Positive,
    Negative,
}

#[derive(Clone, Copy)]
enum OccurrenceCount {
    One,
    #[cfg(any(test, feature = "test-support"))]
    Many,
}

#[derive(Clone, Copy)]
enum NestingDepth {
    Shallow,
    Deep,
}

/// What a lowered node does once its operands are lowered.
enum LowerFrame {
    /// `not` lowers to its operand.
    Operand,
    /// A conjunction (`and`) or a disjunction of the two operands.
    Join { and: bool },
    /// An `until` (`until`) or a `release`; a unary operator's left operand
    /// is the constant `until`.
    Temporal {
        until: bool,
        unary: bool,
        window: Option<Box<TimedInterval>>,
        shape: Shape,
    },
}

/// [`Lowering::lower`] on a heap stack: each node's nodes are added after
/// its operands', in the order the operands are lowered.
struct Lower<'l, 'f>(&'l mut Lowering<'f>);

impl Fold for Lower<'_, '_> {
    type Node = LowerNode;
    type Frame = LowerFrame;
    type Out = usize;
    type Err = AutomatonError;

    fn enter(
        &mut self,
        node: LowerNode,
        kids: &mut Kids<'_, '_, LowerNode>,
    ) -> Result<Entered<LowerFrame, usize>, AutomatonError> {
        let LowerNode {
            id,
            positive,
            many,
            deep,
        } = node;
        let lowering = &mut *self.0;
        let operand = |id, positive, many, deep| LowerNode {
            id,
            positive,
            many,
            deep,
        };
        let form = lowering.form(id)?.clone();
        Ok(match form {
            FormulaNode::Constant(value) => {
                Entered::Done(lowering.add(Node::Const(value == positive)))
            }
            FormulaNode::Holds => {
                let atom = lowering.atom(id)?;
                Entered::Done(lowering.add(Node::Lit { atom, positive }))
            }
            FormulaNode::Aggregate => {
                return Err(AutomatonError::Invariant {
                    invariant: "timed-claim-no-aggregate",
                })
            }
            FormulaNode::Not(inner) => {
                kids.push(operand(inner, !positive, many, deep));
                Entered::Open(LowerFrame::Operand)
            }
            FormulaNode::And(left, right) => {
                kids.extend([
                    operand(left, positive, many, deep),
                    operand(right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: positive })
            }
            FormulaNode::Or(left, right) => {
                kids.extend([
                    operand(left, positive, many, deep),
                    operand(right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: !positive })
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([
                    operand(left, !positive, many, deep),
                    operand(right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: !positive })
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand: inner,
            } => {
                let window = window(interval.as_ref())?;
                match operator {
                    UnaryTemporal::Eventually | UnaryTemporal::Always => {
                        // `eventually` is `true until`; `always` is
                        // `false release`; negation swaps them.
                        let eventually = (operator == UnaryTemporal::Eventually) == positive;
                        let shape = future_shape(window.as_ref(), many, eventually)?;
                        // An `until`'s right operand is read once per
                        // instance; a `release`'s at many positions.
                        kids.push(operand(inner, positive, many || !eventually, true));
                        Entered::Open(LowerFrame::Temporal {
                            until: eventually,
                            unary: true,
                            window: window.map(Box::new),
                            shape,
                        })
                    }
                    UnaryTemporal::Once | UnaryTemporal::Historically => {
                        let witness = lowering.past(inner, deep)?;
                        // `once φ` is `true since φ`; `historically φ` is
                        // `not (true since not φ)`.
                        let tracker = if operator == UnaryTemporal::Once {
                            lowering.tracker(PastExpr::Const(true), witness, window, deep)?
                        } else {
                            lowering.tracker(
                                PastExpr::Const(true),
                                PastExpr::Not(Box::new(witness)),
                                window,
                                deep,
                            )?
                        };
                        let value = (operator == UnaryTemporal::Once) == positive;
                        Entered::Done(lowering.add(Node::Past {
                            tracker,
                            positive: value,
                        }))
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let window = window(interval.as_ref())?;
                match operator {
                    BinaryTemporal::Until | BinaryTemporal::Release => {
                        let until = (operator == BinaryTemporal::Until) == positive;
                        let shape = future_shape(window.as_ref(), many, until)?;
                        // An `until` reads its left operand at many
                        // positions, a `release` its right.
                        kids.extend([
                            operand(left, positive, many || until, true),
                            operand(right, positive, many || !until, true),
                        ]);
                        Entered::Open(LowerFrame::Temporal {
                            until,
                            unary: false,
                            window: window.map(Box::new),
                            shape,
                        })
                    }
                    BinaryTemporal::Since | BinaryTemporal::Triggered => {
                        let (guard, witness) =
                            (lowering.past(left, deep)?, lowering.past(right, deep)?);
                        // `triggered` is `not (not left since not right)`.
                        let tracker = if operator == BinaryTemporal::Since {
                            lowering.tracker(guard, witness, window, deep)?
                        } else {
                            lowering.tracker(
                                PastExpr::Not(Box::new(guard)),
                                PastExpr::Not(Box::new(witness)),
                                window,
                                deep,
                            )?
                        };
                        let value = (operator == BinaryTemporal::Since) == positive;
                        Entered::Done(lowering.add(Node::Past {
                            tracker,
                            positive: value,
                        }))
                    }
                }
            }
        })
    }

    fn exit(&mut self, frame: LowerFrame, kids: &mut [usize]) -> Result<usize, AutomatonError> {
        let lowering = &mut *self.0;
        let operand = |at: usize| {
            kids.get(at).copied().ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-operand-lowered",
            })
        };
        Ok(match frame {
            LowerFrame::Operand => operand(0)?,
            LowerFrame::Join { and } => {
                let (left, right) = (operand(0)?, operand(1)?);
                lowering.add(if and {
                    Node::And(left, right)
                } else {
                    Node::Or(left, right)
                })
            }
            LowerFrame::Temporal {
                until,
                unary,
                window,
                shape,
            } => {
                let window = window.map(|window| *window);
                let (left, right) = if unary {
                    (lowering.add(Node::Const(until)), operand(0)?)
                } else {
                    (operand(0)?, operand(1)?)
                };
                lowering.add_temporal(
                    if until {
                        Node::Until {
                            left,
                            right,
                            window,
                        }
                    } else {
                        Node::Release {
                            left,
                            right,
                            window,
                        }
                    },
                    shape,
                )
            }
        })
    }
}

/// What a past node builds once its operands are built.
enum PastFrame {
    Not,
    And,
    Or,
    /// `left implies right`, read as `not left or right`.
    Implies,
    /// `once` (`once`) or `historically` of the operand.
    Unary {
        once: bool,
        window: Option<TimedInterval>,
    },
    /// `since` (`since`) or `triggered` of the operands.
    Binary {
        since: bool,
        window: Option<TimedInterval>,
    },
}

/// [`Lowering::past`] on a heap stack: an inner past operator's tracker is
/// added once its operands are built, before any tracker of an operator
/// over it.
struct Past<'l, 'f> {
    lowering: &'l mut Lowering<'f>,
    deep: bool,
}

impl Fold for Past<'_, '_> {
    type Node = FormulaNodeId;
    type Frame = PastFrame;
    type Out = PastExpr;
    type Err = AutomatonError;

    fn enter(
        &mut self,
        id: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<PastFrame, PastExpr>, AutomatonError> {
        let form = self.lowering.form(id)?.clone();
        Ok(match form {
            FormulaNode::Constant(value) => Entered::Done(PastExpr::Const(value)),
            FormulaNode::Holds => Entered::Done(PastExpr::Lit(self.lowering.atom(id)?)),
            FormulaNode::Aggregate => {
                return Err(AutomatonError::Invariant {
                    invariant: "timed-claim-no-aggregate",
                })
            }
            FormulaNode::Not(inner) => {
                kids.push(inner);
                Entered::Open(PastFrame::Not)
            }
            FormulaNode::And(left, right) => {
                kids.extend([left, right]);
                Entered::Open(PastFrame::And)
            }
            FormulaNode::Or(left, right) => {
                kids.extend([left, right]);
                Entered::Open(PastFrame::Or)
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([left, right]);
                Entered::Open(PastFrame::Implies)
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let window = window(interval.as_ref())?;
                match operator {
                    UnaryTemporal::Once | UnaryTemporal::Historically => {
                        kids.push(operand);
                        Entered::Open(PastFrame::Unary {
                            once: operator == UnaryTemporal::Once,
                            window,
                        })
                    }
                    UnaryTemporal::Eventually | UnaryTemporal::Always => {
                        return Err(AutomatonError::PastOverFuture)
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let window = window(interval.as_ref())?;
                match operator {
                    BinaryTemporal::Since | BinaryTemporal::Triggered => {
                        kids.extend([left, right]);
                        Entered::Open(PastFrame::Binary {
                            since: operator == BinaryTemporal::Since,
                            window,
                        })
                    }
                    BinaryTemporal::Until | BinaryTemporal::Release => {
                        return Err(AutomatonError::PastOverFuture)
                    }
                }
            }
        })
    }

    fn exit(
        &mut self,
        frame: PastFrame,
        kids: &mut [PastExpr],
    ) -> Result<PastExpr, AutomatonError> {
        let mut operand = |at: usize| {
            kids.get_mut(at)
                .map(PastExpr::take)
                .ok_or(AutomatonError::Invariant {
                    invariant: "timed-claim-operand-lowered",
                })
        };
        let deep = self.deep;
        Ok(match frame {
            PastFrame::Not => PastExpr::Not(Box::new(operand(0)?)),
            PastFrame::And => PastExpr::And(Box::new(operand(0)?), Box::new(operand(1)?)),
            PastFrame::Or => PastExpr::Or(Box::new(operand(0)?), Box::new(operand(1)?)),
            PastFrame::Implies => PastExpr::Or(
                Box::new(PastExpr::Not(Box::new(operand(0)?))),
                Box::new(operand(1)?),
            ),
            PastFrame::Unary { once, window } => {
                let witness = operand(0)?;
                if once {
                    PastExpr::Tracker(self.lowering.tracker(
                        PastExpr::Const(true),
                        witness,
                        window,
                        deep,
                    )?)
                } else {
                    PastExpr::Not(Box::new(PastExpr::Tracker(self.lowering.tracker(
                        PastExpr::Const(true),
                        PastExpr::Not(Box::new(witness)),
                        window,
                        deep,
                    )?)))
                }
            }
            PastFrame::Binary { since, window } => {
                let (guard, witness) = (operand(0)?, operand(1)?);
                if since {
                    PastExpr::Tracker(self.lowering.tracker(guard, witness, window, deep)?)
                } else {
                    PastExpr::Not(Box::new(PastExpr::Tracker(self.lowering.tracker(
                        PastExpr::Not(Box::new(guard)),
                        PastExpr::Not(Box::new(witness)),
                        window,
                        deep,
                    )?)))
                }
            }
        })
    }
}

/// The timed interval an operator reads, `None` for an unbounded one.
fn window(interval: Option<&CheckedInterval>) -> Result<Option<TimedInterval>, AutomatonError> {
    match interval {
        None => Ok(None),
        // `[0, *]` is the operator with no interval (FR-943).
        Some(CheckedInterval::Timed(interval))
            if interval.upper().is_none() && from_zero(interval) =>
        {
            Ok(None)
        }
        Some(CheckedInterval::Timed(interval)) => Ok(Some(interval.clone())),
        Some(CheckedInterval::Steps(_)) => Err(AutomatonError::Invariant {
            invariant: "timed-claim-reads-timed-intervals",
        }),
    }
}

/// The greatest constant `window` compares a clock with: its upper end, or
/// its lower end when it has none (FR-1034). Only a bounded window builds
/// blocks, so the block guards read a real upper end.
fn upper(window: &TimedInterval) -> Rational {
    window.upper().unwrap_or_else(|| window.lower()).clone()
}

/// Whether `window` has no upper end (`[q, *]`, FR-1034): its operator keeps
/// one lower-bound-only clock however many positions start it.
fn open(window: &TimedInterval) -> bool {
    window.upper().is_none()
}

/// Whether `window` starts at a closed 0.
fn from_zero(window: &TimedInterval) -> bool {
    window.lower() == &zero() && window.lower_closed()
}

/// How the pending instances of an `until` (`until`) or `release` with
/// `window` are kept; `many` when the negation starts it at many positions.
fn future_shape(
    window: Option<&TimedInterval>,
    many: bool,
    until: bool,
) -> Result<Shape, AutomatonError> {
    match window {
        Some(window) if many && !from_zero(window) && !open(window) => {
            if window.is_punctual() {
                return Err(AutomatonError::RepeatedPunctualInterval);
            }
            let spread = spread(window)?;
            Ok(Shape::Blocks(if until {
                2 * spread + 1
            } else {
                spread + 1
            }))
        }
        _ => Ok(Shape::Single),
    }
}

/// The most automaton clocks a claim builds: a zone over them has their
/// square of bounds, so a copy count grown by an interval's variability is
/// refused past it rather than exhausting memory.
const MAX_CLOCKS: usize = 64;

/// The most block starts of a non-punctual `window` from `a` to `b` that
/// lie within the last `a` and at least `d = b - a` apart, more than `d`
/// apart when either end is closed: `max(1, ceil(a / d))` then, and
/// `floor(a / d) + 1` with both ends open. Blocks after the oldest pending
/// one begin within the last `a` (a `release` block, or one parity class
/// of `until` blocks), so this bounds the copies by the interval's
/// variability.
fn spread(window: &TimedInterval) -> Result<usize, AutomatonError> {
    let width = upper(window).sub(window.lower());
    let ratio = window
        .lower()
        .div(&width)
        .ok_or(AutomatonError::Invariant {
            invariant: "timed-claim-non-punctual-width",
        })?;
    let denominator =
        NonZeroInteger::try_from(ratio.denominator()).map_err(|_| AutomatonError::Invariant {
            invariant: "timed-claim-rational-denominator",
        })?;
    let (floor, remainder) = ratio.numerator().div_mod_floor(denominator);
    // At least `floor` blocks of two clocks each: past the limit, refuse
    // before counting, naming that lower bound (saturated when `floor`
    // does not fit a `usize`).
    let floor = floor
        .to_u64()
        .and_then(|floor| usize::try_from(floor).ok())
        .unwrap_or(usize::MAX);
    if floor > MAX_CLOCKS {
        return Err(AutomatonError::ClockLimit {
            clocks: floor.saturating_mul(2),
            limit: MAX_CLOCKS,
        });
    }
    let strict = window.lower_closed() || window.upper_closed();
    Ok(if strict && remainder.is_zero() {
        floor.max(1)
    } else {
        floor + 1
    })
}

/// `b - a` of `window`.
fn width(window: &TimedInterval) -> Rational {
    upper(window).sub(window.lower())
}

/// `clock` has reached `window`'s lower end; empty for a closed 0.
fn lower_ok(window: &TimedInterval, clock: usize) -> Vec<PlaceConstraint> {
    if from_zero(window) {
        return Vec::new();
    }
    let op = if window.lower_closed() {
        ClockOp::GreaterOrEqual
    } else {
        ClockOp::Greater
    };
    vec![PlaceConstraint::new(clock, op, window.lower().clone())]
}

/// `clock` has not reached `window`'s lower end; `None` for a closed 0.
fn lower_fail(window: &TimedInterval, clock: usize) -> Option<Vec<PlaceConstraint>> {
    if from_zero(window) {
        return None;
    }
    let op = if window.lower_closed() {
        ClockOp::Less
    } else {
        ClockOp::LessOrEqual
    };
    Some(vec![PlaceConstraint::new(
        clock,
        op,
        window.lower().clone(),
    )])
}

/// `clock` has not passed `window`'s upper end.
fn upper_ok(window: &TimedInterval, clock: usize) -> Vec<PlaceConstraint> {
    let op = if window.upper_closed() {
        ClockOp::LessOrEqual
    } else {
        ClockOp::Less
    };
    vec![PlaceConstraint::new(clock, op, upper(window))]
}

/// `clock` has passed `window`'s upper end.
fn upper_fail(window: &TimedInterval, clock: usize) -> Vec<PlaceConstraint> {
    let op = if window.upper_closed() {
        ClockOp::Greater
    } else {
        ClockOp::GreaterOrEqual
    };
    vec![PlaceConstraint::new(clock, op, upper(window))]
}

/// A block whose first start is `clock` ago can still be discharged at one
/// position with a start now: some later offset lies in `window` from both.
fn joins(window: &TimedInterval, clock: usize) -> PlaceConstraint {
    let op = if window.lower_closed() && window.upper_closed() {
        ClockOp::LessOrEqual
    } else {
        ClockOp::Less
    };
    PlaceConstraint::new(clock, op, width(window))
}

/// A start now has a window that meets, or touches at a covered point, the
/// window of a start `clock` ago (`meets`), or does not (`!meets`).
fn meets(window: &TimedInterval, clock: usize, meets: bool) -> PlaceConstraint {
    let touching = window.lower_closed() || window.upper_closed();
    let op = match (meets, touching) {
        (true, true) => ClockOp::LessOrEqual,
        (true, false) => ClockOp::Less,
        (false, true) => ClockOp::Greater,
        (false, false) => ClockOp::GreaterOrEqual,
    };
    PlaceConstraint::new(clock, op, width(window))
}

/// The lowest slot of `capacity` not in `taken`.
fn free_slot(taken: &[usize], capacity: usize) -> Option<usize> {
    (0..capacity).find(|slot| !taken.contains(slot))
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

/// Where a clock lies against an interval.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Region {
    Before,
    In,
    After,
}

/// The clock constraints of `region` of `window` on `clock`; `None` when
/// the region is empty.
fn region(window: &TimedInterval, clock: usize, region: Region) -> Option<Vec<PlaceConstraint>> {
    let lower = window.lower().clone();
    let upper = upper(window);
    match region {
        Region::Before => {
            if lower == zero() && window.lower_closed() {
                return None;
            }
            let op = if window.lower_closed() {
                ClockOp::Less
            } else {
                ClockOp::LessOrEqual
            };
            Some(vec![PlaceConstraint::new(clock, op, lower)])
        }
        Region::In => {
            let low = if window.lower_closed() {
                ClockOp::GreaterOrEqual
            } else {
                ClockOp::Greater
            };
            let high = if window.upper_closed() {
                ClockOp::LessOrEqual
            } else {
                ClockOp::Less
            };
            let mut constraints = Vec::new();
            if !(lower == zero() && window.lower_closed()) {
                constraints.push(PlaceConstraint::new(clock, low, lower));
            }
            // An open window has no upper guard (FR-1034).
            if !open(window) {
                constraints.push(PlaceConstraint::new(clock, high, upper));
            }
            Some(constraints)
        }
        // An open window never closes.
        Region::After if open(window) => None,
        Region::After => {
            let op = if window.upper_closed() {
                ClockOp::Greater
            } else {
                ClockOp::GreaterOrEqual
            };
            Some(vec![PlaceConstraint::new(clock, op, upper)])
        }
    }
}

/// One past-tracker case of a position: its clock guard, each tracker's
/// value and memory after the position, and the tracker clocks reset.
#[derive(Clone, Debug)]
struct PastCase {
    guard: Vec<PlaceConstraint>,
    values: Vec<bool>,
    seen: Vec<bool>,
    held: Vec<bool>,
    /// Per tracker, its witness blocks after the position.
    witnesses: Vec<Vec<usize>>,
    resets: BTreeSet<usize>,
}

/// One branch of a position's expansion.
#[derive(Clone, Debug)]
struct Branch {
    guard: Vec<PlaceConstraint>,
    resets: BTreeSet<usize>,
    /// The pending instances kept from the state read.
    kept: BTreeSet<usize>,
    /// The pending instances after the position.
    pending: BTreeSet<usize>,
    /// The blocks after the position, by block-shaped node.
    blocks: BTreeMap<usize, Vec<usize>>,
    /// The block-shaped nodes started at the position.
    started: BTreeSet<usize>,
    discharged: BTreeSet<usize>,
    /// The open-window `until` nodes kept pending at a position that holds
    /// their right operand.
    witnessed: BTreeSet<usize>,
    /// The formulas the position must satisfy, still to expand.
    now: Vec<usize>,
}

impl TimedClaim {
    /// The automaton of `clause`'s negation, with its activation, numbering
    /// at most `max_states` states as they are reached.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::ProfileNotTranslated`] for a clause not under the
    /// timed profile; [`AutomatonError::RepeatedPunctualInterval`] for a
    /// punctual interval started or read at many positions;
    /// [`AutomatonError::ClockLimit`] past the clocks it builds;
    /// [`AutomatonError::PastOverFuture`]; [`AutomatonError::AtomOutOfRange`]
    /// when the letter needs more atoms than it holds.
    pub fn new(clause: &CheckedTemporalClause, max_states: u64) -> Result<Self, AutomatonError> {
        if clause.profile() != TemporalProfile::Timed {
            return Err(AutomatonError::ProfileNotTranslated {
                profile: clause.profile(),
            });
        }
        let formula = clause.formula();
        let atoms: Vec<FormulaNodeId> = formula
            .nodes()
            .iter()
            .enumerate()
            .filter(|(_, node)| matches!(node, FormulaNode::Holds))
            .filter_map(|(index, _)| formula.node_id(index))
            .collect();
        let mut lowering = Lowering {
            formula,
            atoms,
            nodes: Vec::new(),
            index: BTreeMap::new(),
            trackers: Vec::new(),
            shapes: BTreeMap::new(),
        };
        let each = matches!(clause.activation(), Activation::Each { .. });
        // Under `on each` the negation is read once, at the activating
        // position the `until` below chooses, which is not position 0.
        let negation = lowering.lower(
            formula.root(),
            Polarity::Negative,
            OccurrenceCount::One,
            if each {
                NestingDepth::Deep
            } else {
                NestingDepth::Shallow
            },
        )?;
        let when = match clause.activation() {
            Activation::Each { guarded: true } => Some(Atom::new(lowering.atoms.len())?),
            _ => None,
        };
        let root = if each {
            // `on each`: some activating position violates the body.
            let violation = match when {
                Some(when) => {
                    let lit = lowering.add(Node::Lit {
                        atom: when.index(),
                        positive: true,
                    });
                    lowering.add(Node::And(lit, negation))
                }
                None => negation,
            };
            let left = lowering.add(Node::Const(true));
            lowering.add_temporal(
                Node::Until {
                    left,
                    right: violation,
                    window: None,
                },
                Shape::Single,
            )
        } else {
            negation
        };
        let Lowering {
            nodes,
            mut trackers,
            atoms,
            shapes,
            ..
        } = lowering;
        // One clock for a single instance with an interval, two per block.
        let span = |shape: Shape| match shape {
            Shape::Single => 1,
            Shape::Blocks(capacity) => 2 * capacity,
        };
        let mut clock_count = 0_usize;
        let mut clocks = BTreeMap::new();
        for (at, node) in nodes.iter().enumerate() {
            if let Node::Until {
                window: Some(_), ..
            }
            | Node::Release {
                window: Some(_), ..
            } = node
            {
                clocks.insert(at, clock_count);
                clock_count = clock_count
                    .saturating_add(span(shapes.get(&at).copied().unwrap_or(Shape::Single)));
            }
        }
        for tracker in &mut trackers {
            if tracker.window.is_some() {
                tracker.clock = Some(clock_count);
                clock_count = clock_count.saturating_add(span(tracker.shape));
            }
        }
        if clock_count > MAX_CLOCKS {
            return Err(AutomatonError::ClockLimit {
                clocks: clock_count,
                limit: MAX_CLOCKS,
            });
        }
        let eventualities = nodes
            .iter()
            .enumerate()
            // An `until` with no deadline: no interval, or one with no upper
            // end (FR-1034).
            .filter(|(_, node)| {
                matches!(node, Node::Until { window, .. } if window.as_ref().is_none_or(open))
            })
            .map(|(at, _)| at)
            .collect();
        // Every atom fits the letter.
        if let Some(last) = atoms.len().checked_sub(1) {
            Atom::new(last)?;
        }
        let mut claim = Self {
            nodes,
            root,
            trackers,
            shapes,
            clocks,
            clock_count,
            eventualities,
            atoms,
            when,
            states: Vec::new(),
            index: BTreeMap::new(),
            expanded: BTreeMap::new(),
            max_states,
        };
        claim.initial()?;
        Ok(claim)
    }

    /// The `holds` atoms of the clause: atom `i` of the letter is
    /// `atoms()[i]`.
    pub fn atoms(&self) -> &[FormulaNodeId] {
        &self.atoms
    }

    /// The atom that holds where an `on each` activation's `when` holds.
    pub fn when(&self) -> Option<Atom> {
        self.when
    }

    /// The number of automaton clocks.
    pub fn clock_count(&self) -> usize {
        self.clock_count
    }

    /// The greatest constant each automaton clock is compared with, by
    /// clock: its operator's interval's upper end. Each joins that clock's
    /// `L` and `U` and the scale (FR-242).
    pub fn constants(&self) -> Vec<Rational> {
        let mut constants = vec![zero(); self.clock_count];
        let mut set = |first: usize, shape: Shape, window: &TimedInterval| {
            let count = match shape {
                Shape::Single => 1,
                Shape::Blocks(capacity) => 2 * capacity,
            };
            for clock in first..first + count {
                if let Some(constant) = constants.get_mut(clock) {
                    *constant = upper(window);
                }
            }
        };
        for (&node, &clock) in &self.clocks {
            if let Some(
                Node::Until {
                    window: Some(window),
                    ..
                }
                | Node::Release {
                    window: Some(window),
                    ..
                },
            ) = self.nodes.get(node)
            {
                set(clock, self.shape(node), window);
            }
        }
        for tracker in &self.trackers {
            if let (Some(clock), Some(window)) = (tracker.clock, &tracker.window) {
                set(clock, tracker.shape, window);
            }
        }
        constants
    }

    fn shape(&self, node: usize) -> Shape {
        self.shapes.get(&node).copied().unwrap_or(Shape::Single)
    }

    /// Every constant the automaton's guards compare a clock with, which
    /// joins the scale.
    pub fn all_constants(&self) -> Vec<Rational> {
        let mut all = Vec::new();
        let windows = self
            .nodes
            .iter()
            .filter_map(|node| match node {
                Node::Until { window, .. } | Node::Release { window, .. } => window.as_ref(),
                _ => None,
            })
            .chain(
                self.trackers
                    .iter()
                    .filter_map(|tracker| tracker.window.as_ref()),
            );
        for window in windows {
            all.push(window.lower().clone());
            // An open window's lower end is its only constant (FR-1034).
            if !open(window) {
                all.push(upper(window));
                // Blocks join and meet by the width.
                all.push(width(window));
            }
        }
        all.sort();
        all.dedup();
        all
    }

    /// The initial state, read before position 0. It is state 0.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::StateLimit`] when the limit admits no state.
    pub fn initial(&mut self) -> Result<StateId, AutomatonError> {
        let config = Config {
            started: false,
            seen: vec![false; self.trackers.len()],
            held: vec![false; self.trackers.len()],
            pending: BTreeSet::new(),
            blocks: BTreeMap::new(),
            witnesses: vec![Vec::new(); self.trackers.len()],
            fulfilled: vec![true; self.eventualities.len()],
        };
        self.intern(config)
    }

    /// The number of acceptance sets: one per `until` with no deadline.
    pub fn acceptance_set_count(&self) -> usize {
        self.eventualities.len()
    }

    /// Whether `state` is in acceptance set `set`: the last position
    /// fulfilled that `until`.
    pub fn is_accepting_in(&self, set: usize, state: StateId) -> bool {
        self.states
            .get(state.index())
            .and_then(|config| config.fulfilled.get(set))
            .copied()
            .unwrap_or(false)
    }

    /// The state numbered `index`, once reached.
    pub fn reached_state(&self, index: usize) -> Option<StateId> {
        (index < self.states.len()).then(|| StateId::new(index))
    }

    fn intern(&mut self, config: Config) -> Result<StateId, AutomatonError> {
        if let Some(&at) = self.index.get(&config) {
            return Ok(StateId::new(at));
        }
        if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
            return Err(AutomatonError::StateLimit {
                limit: self.max_states,
            });
        }
        let at = self.states.len();
        self.index.insert(config.clone(), at);
        self.states.push(config);
        Ok(StateId::new(at))
    }

    /// The transitions from `from` reading `letter` at a position, ordered
    /// and without repeats.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::UnknownState`] for a state not reached;
    /// [`AutomatonError::StateLimit`] past the state limit.
    pub fn successors(
        &mut self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<ClockedEdge>, AutomatonError> {
        if let Some(known) = self.expanded.get(&(from.index(), letter)) {
            return Ok(known.clone());
        }
        let config = self
            .states
            .get(from.index())
            .cloned()
            .ok_or(AutomatonError::UnknownState { state: from })?;
        let mut found: Vec<(Config, Vec<PlaceConstraint>, Vec<usize>)> = Vec::new();
        for case in self.past_cases(&config, letter)? {
            for branch in self.branches(&config, &case, letter)? {
                let fulfilled = self
                    .eventualities
                    .iter()
                    .map(|node| {
                        !config.pending.contains(node)
                            || branch.discharged.contains(node)
                            || branch.witnessed.contains(node)
                    })
                    .collect();
                let mut blocks = branch.blocks.clone();
                blocks.retain(|_, slots| !slots.is_empty());
                let target = Config {
                    started: true,
                    seen: case.seen.clone(),
                    held: case.held.clone(),
                    pending: branch.pending.clone(),
                    blocks,
                    witnesses: case.witnesses.clone(),
                    fulfilled,
                };
                // Clocks of no pending instance, block or remembered
                // witness read nothing until reset: reset them now, so
                // equal obligations meet in equal zones.
                let mut resets = branch.resets.clone();
                for (&node, &clock) in &self.clocks {
                    match self.shape(node) {
                        Shape::Single => {
                            if !target.pending.contains(&node) {
                                resets.insert(clock);
                            }
                        }
                        Shape::Blocks(capacity) => {
                            let taken = target.blocks.get(&node).map_or(&[][..], Vec::as_slice);
                            for slot in (0..capacity).filter(|slot| !taken.contains(slot)) {
                                resets.insert(clock + 2 * slot);
                                resets.insert(clock + 2 * slot + 1);
                            }
                        }
                    }
                }
                for (at, tracker) in self.trackers.iter().enumerate() {
                    let Some(clock) = tracker.clock else {
                        continue;
                    };
                    match tracker.shape {
                        Shape::Single => {
                            if !target.seen.get(at).copied().unwrap_or(false)
                                || target.held.get(at).copied().unwrap_or(false)
                            {
                                resets.insert(clock);
                            }
                        }
                        Shape::Blocks(capacity) => {
                            let taken = target.witnesses.get(at).map_or(&[][..], Vec::as_slice);
                            for slot in (0..capacity).filter(|slot| !taken.contains(slot)) {
                                resets.insert(clock + 2 * slot);
                                resets.insert(clock + 2 * slot + 1);
                            }
                        }
                    }
                }
                let mut guard = branch.guard.clone();
                guard.sort();
                guard.dedup();
                if !satisfiable(&guard) {
                    continue;
                }
                found.push((target, guard, resets.into_iter().collect()));
            }
        }
        found.sort();
        found.dedup();
        let mut edges = Vec::with_capacity(found.len());
        for (target, guard, resets) in found {
            let target = self.intern(target)?;
            edges.push(ClockedEdge {
                target,
                guard,
                resets,
            });
        }
        edges.sort();
        edges.dedup();
        self.expanded.insert((from.index(), letter), edges.clone());
        Ok(edges)
    }

    /// The past trackers' cases at a position reading `letter`.
    fn past_cases(&self, config: &Config, letter: Letter) -> Result<Vec<PastCase>, AutomatonError> {
        let mut cases = vec![PastCase {
            guard: Vec::new(),
            values: Vec::with_capacity(self.trackers.len()),
            seen: Vec::with_capacity(self.trackers.len()),
            held: Vec::with_capacity(self.trackers.len()),
            witnesses: Vec::with_capacity(self.trackers.len()),
            resets: BTreeSet::new(),
        }];
        for (at, tracker) in self.trackers.iter().enumerate() {
            let mut next = Vec::with_capacity(cases.len());
            for case in cases {
                if let (Shape::Blocks(capacity), Some(window), Some(clock)) =
                    (tracker.shape, &tracker.window, tracker.clock)
                {
                    let witness = past_value(&tracker.witness, letter, &case.values)?;
                    let guard = past_value(&tracker.guard, letter, &case.values)?;
                    let previous = match (config.started && guard, config.witnesses.get(at)) {
                        (true, Some(slots)) => slots.clone(),
                        _ => Vec::new(),
                    };
                    for (mut case, slots, value) in
                        witness_blocks(window, clock, capacity, &previous, witness, case)
                    {
                        case.values.push(value);
                        case.seen.push(false);
                        case.held.push(false);
                        case.witnesses.push(slots);
                        next.push(case);
                    }
                    continue;
                }
                let mut case = case;
                case.witnesses.push(Vec::new());
                if tracker.origin && config.started {
                    // Read at position 0 only.
                    let mut case = case;
                    case.values.push(false);
                    case.seen.push(false);
                    case.held.push(false);
                    next.push(case);
                    continue;
                }
                let witness = past_value(&tracker.witness, letter, &case.values)?;
                let guard = past_value(&tracker.guard, letter, &case.values)?;
                let previous = config.started && config.seen.get(at).copied().unwrap_or(false);
                if let (Some(window), Some(clock)) = (
                    tracker.window.as_ref().filter(|window| open(window)),
                    tracker.clock,
                ) {
                    let held = config.started && config.held.get(at).copied().unwrap_or(false);
                    next.extend(open_tracker_cases(
                        case,
                        window,
                        clock,
                        OpenRead {
                            settles: matches!(tracker.guard, PastExpr::Const(true)),
                            held,
                            previous,
                            guard,
                            witness,
                        },
                    ));
                    continue;
                }
                case.held.push(false);
                if witness {
                    let mut case = case;
                    case.values
                        .push(tracker.window.as_ref().is_none_or(|w| w.contains(&zero())));
                    case.seen.push(true);
                    if let Some(clock) = tracker.clock {
                        case.resets.insert(clock);
                    }
                    next.push(case);
                } else if !guard || !previous {
                    let mut case = case;
                    case.values.push(false);
                    case.seen.push(false);
                    next.push(case);
                } else {
                    match (&tracker.window, tracker.clock) {
                        (Some(window), Some(clock)) => {
                            for (inside, part) in [(true, Region::In), (false, Region::After)] {
                                let Some(constraints) = region(window, clock, part) else {
                                    continue;
                                };
                                let mut case = case.clone();
                                case.guard.extend(constraints);
                                case.values.push(inside);
                                // An expired witness stays expired.
                                case.seen.push(inside);
                                next.push(case);
                            }
                        }
                        _ => {
                            let mut case = case;
                            case.values.push(true);
                            case.seen.push(true);
                            next.push(case);
                        }
                    }
                }
            }
            cases = next;
        }
        Ok(cases)
    }

    /// The branches of a position from `config` under the past `case`.
    fn branches(
        &self,
        config: &Config,
        case: &PastCase,
        letter: Letter,
    ) -> Result<Vec<Branch>, AutomatonError> {
        let start = Branch {
            guard: case.guard.clone(),
            resets: case.resets.clone(),
            kept: BTreeSet::new(),
            pending: BTreeSet::new(),
            blocks: BTreeMap::new(),
            started: BTreeSet::new(),
            discharged: BTreeSet::new(),
            witnessed: BTreeSet::new(),
            now: if config.started {
                Vec::new()
            } else {
                vec![self.root]
            },
        };
        let mut branches = vec![start];
        // The pending instances, each in its clock's region.
        for &node in &config.pending {
            let (left, right, window, until) = match self.nodes.get(node) {
                Some(Node::Until {
                    left,
                    right,
                    window,
                }) => (*left, *right, window.as_ref(), true),
                Some(Node::Release {
                    left,
                    right,
                    window,
                }) => (*left, *right, window.as_ref(), false),
                _ => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-pending-is-temporal",
                    })
                }
            };
            let regions: Vec<(Region, Vec<PlaceConstraint>)> =
                match (window, self.clocks.get(&node)) {
                    (Some(window), Some(&clock)) => [Region::Before, Region::In, Region::After]
                        .into_iter()
                        .filter_map(|part| region(window, clock, part).map(|c| (part, c)))
                        .collect(),
                    _ => vec![(Region::In, Vec::new())],
                };
            let lower_only = window.is_some_and(open);
            let mut next = Vec::new();
            for branch in branches {
                for (part, constraints) in &regions {
                    let mut base = branch.clone();
                    base.guard.extend(constraints.iter().cloned());
                    // FR-1034: an open-window `until` keeps its newest
                    // instance, which implies the older ones; a run that keeps
                    // it pending at a position holding its right operand
                    // fulfils it. Every instance it superseded is then
                    // discharged on a time-divergent run (EN-6's divergence
                    // set), as its left operand holds at every later
                    // position and the right one infinitely often.
                    if until && lower_only && *part != Region::After {
                        let mut witness = base.clone();
                        witness.now.push(left);
                        witness.now.push(right);
                        witness.kept.insert(node);
                        witness.pending.insert(node);
                        witness.witnessed.insert(node);
                        next.push(witness);
                    }
                    match (until, part) {
                        (true, Region::After) => {}
                        (true, Region::Before) => {
                            let mut keep = base;
                            keep.now.push(left);
                            keep.kept.insert(node);
                            keep.pending.insert(node);
                            next.push(keep);
                        }
                        (true, Region::In) => {
                            let mut discharge = base.clone();
                            discharge.now.push(right);
                            discharge.discharged.insert(node);
                            next.push(discharge);
                            let mut keep = base;
                            keep.now.push(left);
                            keep.kept.insert(node);
                            keep.pending.insert(node);
                            next.push(keep);
                        }
                        (false, Region::After) => next.push(base),
                        (false, before_or_in) => {
                            if *before_or_in == Region::In {
                                base.now.push(right);
                            }
                            let mut escape = base.clone();
                            escape.now.push(left);
                            next.push(escape);
                            let mut keep = base;
                            keep.kept.insert(node);
                            keep.pending.insert(node);
                            next.push(keep);
                        }
                    }
                }
            }
            branches = next;
        }
        // The pending blocks, oldest first.
        for (&node, slots) in &config.blocks {
            let (left, right, window, until, base) = self.blocked(node)?;
            for &slot in slots {
                let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
                let mut next = Vec::new();
                for branch in branches {
                    let keep = |mut branch: Branch| {
                        branch.blocks.entry(node).or_default().push(slot);
                        branch
                    };
                    if until {
                        // Alive while its first start's window lasts; it
                        // may be discharged where its last start's window
                        // has begun.
                        let mut alive = branch;
                        alive.guard.extend(upper_ok(window, first));
                        let mut discharge = alive.clone();
                        discharge.guard.extend(lower_ok(window, last));
                        push_now(&mut discharge, right);
                        next.push(discharge);
                        push_now(&mut alive, left);
                        next.push(keep(alive));
                    } else {
                        let before = lower_fail(window, first);
                        let mut inside = lower_ok(window, first);
                        inside.extend(upper_ok(window, last));
                        for (guard, holds) in before
                            .map(|guard| (guard, false))
                            .into_iter()
                            .chain([(inside, true)])
                        {
                            let mut base = branch.clone();
                            base.guard.extend(guard);
                            if holds {
                                push_now(&mut base, right);
                            }
                            let mut escape = base.clone();
                            push_now(&mut escape, left);
                            next.push(escape);
                            next.push(keep(base));
                        }
                        // Past every start's window: done.
                        let mut after = branch;
                        after.guard.extend(lower_ok(window, first));
                        after.guard.extend(upper_fail(window, last));
                        next.push(after);
                    }
                }
                branches = next;
            }
        }
        // The formulas the position must satisfy.
        let mut done = Vec::new();
        while let Some(mut branch) = branches.pop() {
            let Some(node) = branch.now.pop() else {
                done.push(branch);
                continue;
            };
            match self.nodes.get(node) {
                Some(Node::Const(true)) => branches.push(branch),
                Some(Node::Const(false)) | None => {}
                Some(Node::Lit { atom, positive }) => {
                    if letter.holds(Atom::new(*atom)?) == *positive {
                        branches.push(branch);
                    }
                }
                Some(Node::Past { tracker, positive }) => {
                    if case.values.get(*tracker).copied() == Some(*positive) {
                        branches.push(branch);
                    }
                }
                Some(Node::And(left, right)) => {
                    branch.now.push(*left);
                    branch.now.push(*right);
                    branches.push(branch);
                }
                Some(Node::Or(left, right)) => {
                    let mut other = branch.clone();
                    branch.now.push(*left);
                    other.now.push(*right);
                    branches.push(branch);
                    branches.push(other);
                }
                Some(Node::Until { left, .. } | Node::Release { left, .. })
                    if matches!(self.shape(node), Shape::Blocks(_)) =>
                {
                    // A block-shaped start, once per position.
                    if !branch.started.insert(node) {
                        branches.push(branch);
                        continue;
                    }
                    let left = *left;
                    let (_, _, window, until, base) = self.blocked(node)?;
                    let Shape::Blocks(capacity) = self.shape(node) else {
                        continue;
                    };
                    let slots = branch.blocks.get(&node).cloned().unwrap_or_default();
                    // A start's window misses 0, so it reads nothing now.
                    if !until {
                        let mut escape = branch.clone();
                        escape.now.push(left);
                        branches.push(escape);
                    } else {
                        branch.now.push(left);
                    }
                    let newest = slots
                        .last()
                        .map(|slot| (base + 2 * slot, base + 2 * slot + 1));
                    let mut fresh = branch.clone();
                    if let Some((first, last)) = newest {
                        let mut join = branch;
                        join.guard.push(if until {
                            joins(window, first)
                        } else {
                            meets(window, last, true)
                        });
                        join.resets.insert(last);
                        branches.push(join);
                        if !until {
                            fresh.guard.push(meets(window, last, false));
                        }
                    }
                    if let Some(slot) = free_slot(&slots, capacity) {
                        fresh.blocks.entry(node).or_default().push(slot);
                        fresh.resets.insert(base + 2 * slot);
                        fresh.resets.insert(base + 2 * slot + 1);
                        branches.push(fresh);
                    }
                }
                Some(Node::Until {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(|w| w.contains(&zero())) {
                        let mut now = branch.clone();
                        now.now.push(*right);
                        branches.push(now);
                    }
                    branch.now.push(*left);
                    // With an upper end from a closed 0 the older instance
                    // implies the one started now; with no upper end the one
                    // started now implies the older (FR-1034), so it is kept
                    // and its clock reset.
                    let newest = window.as_ref().is_some_and(open);
                    if newest || !branch.pending.contains(&node) {
                        branch.pending.insert(node);
                        if let Some(&clock) = self.clocks.get(&node) {
                            branch.resets.insert(clock);
                        }
                    }
                    branches.push(branch);
                }
                Some(Node::Release {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(|w| w.contains(&zero())) {
                        branch.now.push(*right);
                    }
                    let mut escape = branch.clone();
                    escape.now.push(*left);
                    branches.push(escape);
                    // With an upper end the instance started now implies an
                    // older one; with no upper end the older implies it
                    // (FR-1034), so the older keeps its clock.
                    let oldest = window.as_ref().is_some_and(open);
                    if !(oldest && branch.pending.contains(&node)) {
                        if let Some(&clock) = self.clocks.get(&node) {
                            branch.resets.insert(clock);
                        }
                    }
                    branch.pending.insert(node);
                    branches.push(branch);
                }
            }
        }
        Ok(done)
    }
}

impl TimedClaim {
    /// A block-shaped node's operands, interval, kind (`until` or not) and
    /// first clock.
    fn blocked(
        &self,
        node: usize,
    ) -> Result<(usize, usize, &TimedInterval, bool, usize), AutomatonError> {
        let broken = AutomatonError::Invariant {
            invariant: "timed-claim-block-has-interval-and-clock",
        };
        let base = *self.clocks.get(&node).ok_or(broken)?;
        match self.nodes.get(node) {
            Some(Node::Until {
                left,
                right,
                window: Some(window),
            }) => Ok((*left, *right, window, true, base)),
            Some(Node::Release {
                left,
                right,
                window: Some(window),
            }) => Ok((*left, *right, window, false, base)),
            _ => Err(broken),
        }
    }
}

/// Adds `node` to what the position must satisfy, once.
fn push_now(branch: &mut Branch, node: usize) {
    if !branch.now.contains(&node) {
        branch.now.push(node);
    }
}

/// A block-shaped tracker's cases at a position: from its blocks
/// `previous` (none when its guard failed now), each block before its
/// window (kept), in it (kept, the tracker holds) or past it (dropped);
/// then a witness now joins the newest block when their windows meet, or
/// begins a new one. Each case is the past case extended, the blocks after
/// the position and the tracker's value.
fn witness_blocks(
    window: &TimedInterval,
    base: usize,
    capacity: usize,
    previous: &[usize],
    witness: bool,
    case: PastCase,
) -> Vec<(PastCase, Vec<usize>, bool)> {
    let mut partial = vec![(case, Vec::new(), false)];
    for &slot in previous {
        let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
        let mut next = Vec::new();
        for (case, slots, value) in partial {
            if let Some(guard) = lower_fail(window, first) {
                let mut before = (case.clone(), slots.clone(), value);
                before.0.guard.extend(guard);
                before.1.push(slot);
                next.push(before);
            }
            let mut inside = (case.clone(), slots.clone(), true);
            inside.0.guard.extend(lower_ok(window, first));
            inside.0.guard.extend(upper_ok(window, last));
            inside.1.push(slot);
            next.push(inside);
            let mut after = (case, slots, value);
            after.0.guard.extend(lower_ok(window, first));
            after.0.guard.extend(upper_fail(window, last));
            next.push(after);
        }
        partial = next;
    }
    if !witness {
        return partial;
    }
    let mut found = Vec::new();
    for (case, slots, value) in partial {
        let mut fresh = (case.clone(), slots.clone(), value);
        if let Some(&newest) = slots.last() {
            let last = base + 2 * newest + 1;
            let mut join = (case, slots, value);
            join.0.guard.push(meets(window, last, true));
            join.0.resets.insert(last);
            found.push(join);
            fresh.0.guard.push(meets(window, last, false));
        }
        if let Some(slot) = free_slot(&fresh.1, capacity) {
            fresh.1.push(slot);
            fresh.0.resets.insert(base + 2 * slot);
            fresh.0.resets.insert(base + 2 * slot + 1);
            found.push(fresh);
        }
    }
    found
}

/// What an open-window tracker reads at a position.
struct OpenRead {
    /// Its guard is `true`, so once its lower guard holds it stays true.
    settles: bool,
    /// It has settled true.
    held: bool,
    /// A candidate was live before the position.
    previous: bool,
    guard: bool,
    witness: bool,
}

/// The cases of `guard since[q, *] witness` at a position (FR-1034): one
/// clock from the earliest live candidate, a witness with the guard at every
/// later position. A false guard clears the candidate, and a witness then
/// starts a new one; a witness while one is live keeps its clock. The
/// operator is true where a candidate is live and its clock has reached the
/// lower end.
fn open_tracker_cases(
    case: PastCase,
    window: &TimedInterval,
    clock: usize,
    read: OpenRead,
) -> Vec<PastCase> {
    let mut case = case;
    if read.held {
        case.values.push(true);
        case.seen.push(true);
        case.held.push(true);
        return vec![case];
    }
    if read.previous && read.guard {
        let mut found = Vec::with_capacity(2);
        for (inside, part) in [(false, Region::Before), (true, Region::In)] {
            let Some(constraints) = region(window, clock, part) else {
                continue;
            };
            let mut case = case.clone();
            case.guard.extend(constraints);
            case.values.push(inside);
            case.seen.push(true);
            case.held.push(inside && read.settles);
            found.push(case);
        }
        return found;
    }
    if read.witness {
        case.values.push(window.contains(&zero()));
        case.seen.push(true);
        case.held.push(false);
        case.resets.insert(clock);
    } else {
        case.values.push(false);
        case.seen.push(false);
        case.held.push(false);
    }
    vec![case]
}

/// Whether a conjunction of single-clock constraints has a solution.
fn satisfiable(guard: &[PlaceConstraint]) -> bool {
    let mut by_clock: BTreeMap<usize, Vec<&PlaceConstraint>> = BTreeMap::new();
    for constraint in guard {
        by_clock
            .entry(constraint.place())
            .or_default()
            .push(constraint);
    }
    by_clock.values().all(|constraints| {
        // The interval of values: lower end and whether it is open, upper.
        let mut low = (zero(), false);
        let mut high: Option<(Rational, bool)> = None;
        for constraint in constraints {
            let value = constraint.bound().clone();
            let tighten_low = |low: &mut (Rational, bool), open: bool| {
                if value > low.0 || (value == low.0 && open) {
                    *low = (value.clone(), open);
                }
            };
            let tighten_high = |high: &mut Option<(Rational, bool)>, open: bool| match high {
                Some((at, was_open)) if value > *at || (value == *at && *was_open) => {}
                _ => *high = Some((value.clone(), open)),
            };
            match constraint.op() {
                ClockOp::Less => tighten_high(&mut high, true),
                ClockOp::LessOrEqual => tighten_high(&mut high, false),
                ClockOp::Equal => {
                    tighten_low(&mut low, false);
                    tighten_high(&mut high, false);
                }
                ClockOp::GreaterOrEqual => tighten_low(&mut low, false),
                ClockOp::Greater => tighten_low(&mut low, true),
            }
        }
        match high {
            None => true,
            Some((upper, open)) => low.0 < upper || (low.0 == upper && !open && !low.1),
        }
    })
}

/// A past formula's value at the position, the trackers before it valued.
///
/// `and` and `or` short-circuit: an operand the left one decides is not
/// read, so a fault in it is not raised.
fn past_value(expr: &PastExpr, letter: Letter, values: &[bool]) -> Result<bool, AutomatonError> {
    fold(&mut PastValue { letter, values }, expr)
}

/// The connective of an open [`PastValue`] node.
#[derive(Clone, Copy)]
enum Connective {
    Not,
    And,
    Or,
}

/// [`past_value`] on a heap stack.
struct PastValue<'v> {
    letter: Letter,
    values: &'v [bool],
}

impl<'e> Fold for PastValue<'e> {
    type Node = &'e PastExpr;
    type Frame = Connective;
    type Out = bool;
    type Err = AutomatonError;

    fn enter(
        &mut self,
        expr: &'e PastExpr,
        kids: &mut Kids<'_, '_, &'e PastExpr>,
    ) -> Result<Entered<Connective, bool>, AutomatonError> {
        Ok(match expr {
            PastExpr::Const(value) => Entered::Done(*value),
            PastExpr::Lit(atom) => Entered::Done(self.letter.holds(Atom::new(*atom)?)),
            PastExpr::Tracker(at) => {
                Entered::Done(*self.values.get(*at).ok_or(AutomatonError::Invariant {
                    invariant: "timed-claim-inner-tracker-first",
                })?)
            }
            PastExpr::Not(inner) => {
                kids.push(inner);
                Entered::Open(Connective::Not)
            }
            PastExpr::And(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Connective::And)
            }
            PastExpr::Or(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Connective::Or)
            }
        })
    }

    fn after_child(
        &mut self,
        connective: &mut Connective,
        child: &bool,
    ) -> Result<Flow, AutomatonError> {
        Ok(match (*connective, *child) {
            (Connective::And, false) | (Connective::Or, true) => Flow::Skip,
            _ => Flow::Continue,
        })
    }

    fn exit(&mut self, connective: Connective, kids: &mut [bool]) -> Result<bool, AutomatonError> {
        Ok(match connective {
            Connective::Not => kids.first().is_some_and(|value| !value),
            Connective::And => kids.iter().all(|value| *value),
            Connective::Or => kids.iter().any(|value| *value),
        })
    }
}

/// Whether `clause` has a timed interval, which [`TimedClaim`] reads.
pub fn has_timed_interval(clause: &CheckedTemporalClause) -> bool {
    clause.profile() == TemporalProfile::Timed
        && clause.formula().nodes().iter().any(|node| {
            matches!(
                node,
                FormulaNode::Unary {
                    interval: Some(_),
                    ..
                } | FormulaNode::Binary {
                    interval: Some(_),
                    ..
                }
            )
        })
}

/// The claim automaton of EN-6's liveness product for a clause (FR-240,
/// FR-242): the negation automaton read over positions, untimed for a
/// clause with no timed interval and FR-242's timed automaton otherwise.
#[derive(Debug)]
pub enum PositionAutomaton {
    /// [`translate_position_negation`]'s automaton, with no clock.
    Untimed(Box<PropertyAutomaton>),
    /// [`TimedClaim`].
    Timed(Box<TimedClaim>),
}

/// The claim automaton of `clause` for EN-6's liveness product.
///
/// # Errors
///
/// As [`translate_position_negation`] and [`TimedClaim::new`].
pub fn position_automaton(
    clause: &CheckedTemporalClause,
    max_states: u64,
    meter: filament_exact::Meter,
) -> Result<PositionAutomaton, AutomatonError> {
    if has_timed_interval(clause) {
        Ok(PositionAutomaton::Timed(Box::new(TimedClaim::new(
            clause, max_states,
        )?)))
    } else {
        Ok(PositionAutomaton::Untimed(Box::new(
            translate_position_negation(clause, max_states, meter)?,
        )))
    }
}

impl PositionAutomaton {
    /// The initial state, read before position 0.
    ///
    /// # Errors
    ///
    /// [`AutomatonError::StateLimit`] when the limit admits no state.
    pub fn initial(&mut self) -> Result<StateId, AutomatonError> {
        match self {
            Self::Untimed(automaton) => automaton.initial(),
            Self::Timed(claim) => claim.initial(),
        }
    }

    /// The transitions from `from` reading `letter`.
    ///
    /// # Errors
    ///
    /// As the automaton's own.
    pub fn successors(
        &mut self,
        from: StateId,
        letter: Letter,
    ) -> Result<Vec<ClockedEdge>, AutomatonError> {
        match self {
            Self::Untimed(automaton) => Ok(automaton
                .successors(from, letter)?
                .into_iter()
                .map(|target| ClockedEdge {
                    target,
                    guard: Vec::new(),
                    resets: Vec::new(),
                })
                .collect()),
            Self::Timed(claim) => claim.successors(from, letter),
        }
    }

    /// The `holds` atoms the letter reads.
    pub fn atoms(&self) -> &[FormulaNodeId] {
        match self {
            Self::Untimed(automaton) => automaton.atoms(),
            Self::Timed(claim) => claim.atoms(),
        }
    }

    /// The `when` atom of an `on each` activation.
    pub fn when(&self) -> Option<Atom> {
        match self {
            Self::Untimed(automaton) => automaton.when(),
            Self::Timed(claim) => claim.when(),
        }
    }

    /// The number of acceptance sets.
    pub fn acceptance_set_count(&self) -> usize {
        match self {
            Self::Untimed(automaton) => automaton.acceptance_set_count(),
            Self::Timed(claim) => claim.acceptance_set_count(),
        }
    }

    /// Whether `state` is in acceptance set `set`.
    pub fn is_accepting_in(&self, set: usize, state: StateId) -> bool {
        match self {
            Self::Untimed(automaton) => automaton.is_accepting_in(set, state),
            Self::Timed(claim) => claim.is_accepting_in(set, state),
        }
    }

    /// The state numbered `index`, once reached.
    pub fn reached_state(&self, index: usize) -> Option<StateId> {
        match self {
            Self::Untimed(automaton) => automaton.reached_state(index),
            Self::Timed(claim) => claim.reached_state(index),
        }
    }

    /// The number of automaton clocks.
    pub fn clock_count(&self) -> usize {
        match self {
            Self::Untimed(_) => 0,
            Self::Timed(claim) => claim.clock_count(),
        }
    }

    /// The greatest constant each automaton clock is compared with.
    pub fn constants(&self) -> Vec<Rational> {
        match self {
            Self::Untimed(_) => Vec::new(),
            Self::Timed(claim) => claim.constants(),
        }
    }

    /// Every constant the automaton's guards compare a clock with.
    pub fn all_constants(&self) -> Vec<Rational> {
        match self {
            Self::Untimed(_) => Vec::new(),
            Self::Timed(claim) => claim.all_constants(),
        }
    }
}

#[cfg(any(test, feature = "test-support"))]
/// Test-support access to checked-formula lowering differential assertions.
pub mod test_support {
    use super::*;
    use filament_checked::construct::checked_formula;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const DROP_DEPTH: usize = 1_000_000;
    const SMALL_STACK: usize = 512 * 1024;

    fn on_small_stack(run: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(SMALL_STACK)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }

    /// The recursive lowering the walks replaced, kept as their oracle.
    impl Lowering<'_> {
        /// `id` (negated when `!positive`) in negation normal form; `many`
        /// when the negation starts it at many positions, `deep` when a future
        /// operator lies above it.
        fn lower_recursive(
            &mut self,
            id: FormulaNodeId,
            positive: bool,
            many: bool,
            deep: bool,
        ) -> Result<usize, AutomatonError> {
            let form = self.form(id)?.clone();
            Ok(match form {
                FormulaNode::Constant(value) => self.add(Node::Const(value == positive)),
                FormulaNode::Holds => {
                    let atom = self.atom(id)?;
                    self.add(Node::Lit { atom, positive })
                }
                FormulaNode::Aggregate => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-no-aggregate",
                    })
                }
                FormulaNode::Not(inner) => self.lower_recursive(inner, !positive, many, deep)?,
                FormulaNode::And(left, right) => {
                    let (left, right) = (
                        self.lower_recursive(left, positive, many, deep)?,
                        self.lower_recursive(right, positive, many, deep)?,
                    );
                    self.add(if positive {
                        Node::And(left, right)
                    } else {
                        Node::Or(left, right)
                    })
                }
                FormulaNode::Or(left, right) => {
                    let (left, right) = (
                        self.lower_recursive(left, positive, many, deep)?,
                        self.lower_recursive(right, positive, many, deep)?,
                    );
                    self.add(if positive {
                        Node::Or(left, right)
                    } else {
                        Node::And(left, right)
                    })
                }
                FormulaNode::Implies(left, right) => {
                    let (left, right) = (
                        self.lower_recursive(left, !positive, many, deep)?,
                        self.lower_recursive(right, positive, many, deep)?,
                    );
                    self.add(if positive {
                        Node::Or(left, right)
                    } else {
                        Node::And(left, right)
                    })
                }
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => {
                    let window = window(interval.as_ref())?;
                    match operator {
                        UnaryTemporal::Eventually | UnaryTemporal::Always => {
                            // `eventually` is `true until`; `always` is
                            // `false release`; negation swaps them.
                            let eventually = (operator == UnaryTemporal::Eventually) == positive;
                            let shape = future_shape(window.as_ref(), many, eventually)?;
                            // An `until`'s right operand is read once per
                            // instance; a `release`'s at many positions.
                            let operand =
                                self.lower_recursive(operand, positive, many || !eventually, true)?;
                            let left = self.add(Node::Const(eventually));
                            self.add_temporal(
                                if eventually {
                                    Node::Until {
                                        left,
                                        right: operand,
                                        window,
                                    }
                                } else {
                                    Node::Release {
                                        left,
                                        right: operand,
                                        window,
                                    }
                                },
                                shape,
                            )
                        }
                        UnaryTemporal::Once | UnaryTemporal::Historically => {
                            let witness = self.past_recursive(operand, deep)?;
                            // `once φ` is `true since φ`; `historically φ` is
                            // `not (true since not φ)`.
                            let tracker = if operator == UnaryTemporal::Once {
                                self.tracker(PastExpr::Const(true), witness, window, deep)?
                            } else {
                                self.tracker(
                                    PastExpr::Const(true),
                                    PastExpr::Not(Box::new(witness)),
                                    window,
                                    deep,
                                )?
                            };
                            let value = (operator == UnaryTemporal::Once) == positive;
                            self.add(Node::Past {
                                tracker,
                                positive: value,
                            })
                        }
                    }
                }
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => {
                    let window = window(interval.as_ref())?;
                    match operator {
                        BinaryTemporal::Until | BinaryTemporal::Release => {
                            let until = (operator == BinaryTemporal::Until) == positive;
                            let shape = future_shape(window.as_ref(), many, until)?;
                            // An `until` reads its left operand at many
                            // positions, a `release` its right.
                            let (left, right) = (
                                self.lower_recursive(left, positive, many || until, true)?,
                                self.lower_recursive(right, positive, many || !until, true)?,
                            );
                            self.add_temporal(
                                if until {
                                    Node::Until {
                                        left,
                                        right,
                                        window,
                                    }
                                } else {
                                    Node::Release {
                                        left,
                                        right,
                                        window,
                                    }
                                },
                                shape,
                            )
                        }
                        BinaryTemporal::Since | BinaryTemporal::Triggered => {
                            let (guard, witness) = (
                                self.past_recursive(left, deep)?,
                                self.past_recursive(right, deep)?,
                            );
                            // `triggered` is `not (not left since not right)`.
                            let tracker = if operator == BinaryTemporal::Since {
                                self.tracker(guard, witness, window, deep)?
                            } else {
                                self.tracker(
                                    PastExpr::Not(Box::new(guard)),
                                    PastExpr::Not(Box::new(witness)),
                                    window,
                                    deep,
                                )?
                            };
                            let value = (operator == BinaryTemporal::Since) == positive;
                            self.add(Node::Past {
                                tracker,
                                positive: value,
                            })
                        }
                    }
                }
            })
        }

        /// A past-only formula, its inner past operators tracked first;
        /// `deep` when a future operator lies above it.
        fn past_recursive(
            &mut self,
            id: FormulaNodeId,
            deep: bool,
        ) -> Result<PastExpr, AutomatonError> {
            let form = self.form(id)?.clone();
            Ok(match form {
                FormulaNode::Constant(value) => PastExpr::Const(value),
                FormulaNode::Holds => PastExpr::Lit(self.atom(id)?),
                FormulaNode::Aggregate => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-no-aggregate",
                    })
                }
                FormulaNode::Not(inner) => {
                    PastExpr::Not(Box::new(self.past_recursive(inner, deep)?))
                }
                FormulaNode::And(left, right) => PastExpr::And(
                    Box::new(self.past_recursive(left, deep)?),
                    Box::new(self.past_recursive(right, deep)?),
                ),
                FormulaNode::Or(left, right) => PastExpr::Or(
                    Box::new(self.past_recursive(left, deep)?),
                    Box::new(self.past_recursive(right, deep)?),
                ),
                FormulaNode::Implies(left, right) => PastExpr::Or(
                    Box::new(PastExpr::Not(Box::new(self.past_recursive(left, deep)?))),
                    Box::new(self.past_recursive(right, deep)?),
                ),
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => {
                    let window = window(interval.as_ref())?;
                    match operator {
                        UnaryTemporal::Once | UnaryTemporal::Historically => {
                            let witness = self.past_recursive(operand, deep)?;
                            if operator == UnaryTemporal::Once {
                                PastExpr::Tracker(self.tracker(
                                    PastExpr::Const(true),
                                    witness,
                                    window,
                                    deep,
                                )?)
                            } else {
                                PastExpr::Not(Box::new(PastExpr::Tracker(self.tracker(
                                    PastExpr::Const(true),
                                    PastExpr::Not(Box::new(witness)),
                                    window,
                                    deep,
                                )?)))
                            }
                        }
                        UnaryTemporal::Eventually | UnaryTemporal::Always => {
                            return Err(AutomatonError::PastOverFuture)
                        }
                    }
                }
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => {
                    let window = window(interval.as_ref())?;
                    match operator {
                        BinaryTemporal::Since | BinaryTemporal::Triggered => {
                            let (guard, witness) = (
                                self.past_recursive(left, deep)?,
                                self.past_recursive(right, deep)?,
                            );
                            if operator == BinaryTemporal::Since {
                                PastExpr::Tracker(self.tracker(guard, witness, window, deep)?)
                            } else {
                                PastExpr::Not(Box::new(PastExpr::Tracker(self.tracker(
                                    PastExpr::Not(Box::new(guard)),
                                    PastExpr::Not(Box::new(witness)),
                                    window,
                                    deep,
                                )?)))
                            }
                        }
                        BinaryTemporal::Until | BinaryTemporal::Release => {
                            return Err(AutomatonError::PastOverFuture)
                        }
                    }
                }
            })
        }
    }

    /// The recursive [`past_value`] the walk replaced, kept as its oracle.
    fn past_value_recursive(
        expr: &PastExpr,
        letter: Letter,
        values: &[bool],
    ) -> Result<bool, AutomatonError> {
        Ok(match expr {
            PastExpr::Const(value) => *value,
            PastExpr::Lit(atom) => letter.holds(Atom::new(*atom)?),
            PastExpr::Tracker(at) => *values.get(*at).ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-inner-tracker-first",
            })?,
            PastExpr::Not(inner) => !past_value_recursive(inner, letter, values)?,
            PastExpr::And(left, right) => {
                past_value_recursive(left, letter, values)?
                    && past_value_recursive(right, letter, values)?
            }
            PastExpr::Or(left, right) => {
                past_value_recursive(left, letter, values)?
                    || past_value_recursive(right, letter, values)?
            }
        })
    }

    /// The derived `Debug` of a past expression, to compare the hand one
    /// with.
    #[derive(Debug)]
    #[expect(
        dead_code,
        reason = "the fields are read through the derived Debug only"
    )]
    enum Mirror {
        Const(bool),
        Lit(usize),
        Tracker(usize),
        Not(Box<Mirror>),
        And(Box<Mirror>, Box<Mirror>),
        Or(Box<Mirror>, Box<Mirror>),
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("fits")).expect("fits")
        }

        fn flip(&mut self) -> bool {
            self.below(2) == 0
        }
    }

    fn rational(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    /// An interval of each kind the lowering tells apart: none, from zero,
    /// bounded away from zero, punctual, open-ended, and a step interval.
    fn interval(rng: &mut Rng) -> Option<CheckedInterval> {
        let timed = |interval| Some(CheckedInterval::Timed(interval));
        match rng.below(7) {
            0 | 1 => None,
            2 => timed(TimedInterval::new(rational(0), true, rational(2), true).expect("valid")),
            3 => timed(TimedInterval::new(rational(1), true, rational(3), false).expect("valid")),
            4 => timed(TimedInterval::new(rational(2), true, rational(2), true).expect("valid")),
            5 => timed(TimedInterval::unbounded(rational(1), false).expect("valid")),
            _ => Some(CheckedInterval::Steps(
                filament_semantic_value::bound::TemporalInterval::new(
                    0,
                    filament_semantic_value::bound::TemporalUpper::Finite(2),
                )
                .expect("valid"),
            )),
        }
    }

    /// A random formula of at most `depth` levels in `nodes`, operands
    /// first; rarely an aggregate or a node outside the arena.
    fn random_formula(rng: &mut Rng, nodes: &mut Vec<FormulaNode>, depth: usize) -> FormulaNodeId {
        let id = FormulaNodeId::from_arena_index;
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(12)
        };
        let node = match choice {
            0 => FormulaNode::Constant(rng.flip()),
            1 => FormulaNode::Holds,
            2 => match rng.below(30) {
                0 => FormulaNode::Aggregate,
                1 => FormulaNode::Not(id(usize::MAX)),
                _ => FormulaNode::Holds,
            },
            3 => FormulaNode::Not(random_formula(rng, nodes, depth - 1)),
            4 => {
                let left = random_formula(rng, nodes, depth - 1);
                FormulaNode::And(left, random_formula(rng, nodes, depth - 1))
            }
            5 => {
                let left = random_formula(rng, nodes, depth - 1);
                FormulaNode::Or(left, random_formula(rng, nodes, depth - 1))
            }
            6 => {
                let left = random_formula(rng, nodes, depth - 1);
                FormulaNode::Implies(left, random_formula(rng, nodes, depth - 1))
            }
            7 | 8 => FormulaNode::Unary {
                operator: [
                    UnaryTemporal::Eventually,
                    UnaryTemporal::Always,
                    UnaryTemporal::Once,
                    UnaryTemporal::Historically,
                ][rng.below(4)],
                interval: interval(rng),
                operand: random_formula(rng, nodes, depth - 1),
            },
            _ => {
                let operator = [
                    BinaryTemporal::Until,
                    BinaryTemporal::Release,
                    BinaryTemporal::Since,
                    BinaryTemporal::Triggered,
                ][rng.below(4)];
                let interval = interval(rng);
                let left = random_formula(rng, nodes, depth - 1);
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right: random_formula(rng, nodes, depth - 1),
                }
            }
        };
        nodes.push(node);
        id(nodes.len() - 1)
    }

    fn lowering(formula: &CheckedFormula) -> Lowering<'_> {
        Lowering {
            formula,
            atoms: formula
                .nodes()
                .iter()
                .enumerate()
                .filter(|(_, node)| matches!(node, FormulaNode::Holds))
                .filter_map(|(index, _)| formula.node_id(index))
                .collect(),
            nodes: Vec::new(),
            index: BTreeMap::new(),
            trackers: Vec::new(),
            shapes: BTreeMap::new(),
        }
    }

    /// Everything a lowering built, in order.
    fn built(lowering: &Lowering<'_>) -> String {
        format!(
            "{:?} {:?} {:?} {:?}",
            lowering.nodes, lowering.index, lowering.trackers, lowering.shapes
        )
    }

    /// Run the checked-formula differential corpus against the original
    /// recursive oracle, retaining the private-lowering assertions.
    pub fn lowering_walks_match_the_recursive_bodies() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let (mut lowered, mut refused) = (0, 0);
        for _ in 0..4000 {
            let mut nodes = Vec::new();
            let depth = 1 + rng.below(6);
            let root = random_formula(&mut rng, &mut nodes, depth);
            let formula = checked_formula(nodes, root);
            let (positive, many, deep) = (rng.flip(), rng.flip(), rng.flip());

            let mut walk = lowering(&formula);
            let mut oracle = lowering(&formula);
            let got = walk.lower(
                root,
                if positive {
                    Polarity::Positive
                } else {
                    Polarity::Negative
                },
                if many {
                    OccurrenceCount::Many
                } else {
                    OccurrenceCount::One
                },
                if deep {
                    NestingDepth::Deep
                } else {
                    NestingDepth::Shallow
                },
            );
            let expected = oracle.lower_recursive(root, positive, many, deep);
            assert_eq!(got, expected);
            assert_eq!(built(&walk), built(&oracle));
            lowered += usize::from(expected.is_ok());
            refused += usize::from(expected.is_err());

            let mut walk = lowering(&formula);
            let mut oracle = lowering(&formula);
            let got = walk.past(root, deep);
            let expected = oracle.past_recursive(root, deep);
            assert_eq!(format!("{got:?}"), format!("{expected:?}"));
            assert_eq!(built(&walk), built(&oracle));
        }
        assert!(
            lowered > 500 && refused > 500,
            "{lowered} lowered, {refused} refused"
        );
    }

    /// A random past expression and its derived-`Debug` mirror.
    fn random_past(rng: &mut Rng, depth: usize) -> (PastExpr, Mirror) {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(6)
        };
        match choice {
            0 => {
                let value = rng.flip();
                (PastExpr::Const(value), Mirror::Const(value))
            }
            // Atoms past `MAX_ATOMS` and trackers past the values read
            // refuse, when read.
            1 => {
                let atom = if rng.below(8) == 0 { 70 } else { rng.below(3) };
                (PastExpr::Lit(atom), Mirror::Lit(atom))
            }
            2 => {
                let at = rng.below(4);
                (PastExpr::Tracker(at), Mirror::Tracker(at))
            }
            3 => {
                let (inner, mirror) = random_past(rng, depth - 1);
                (
                    PastExpr::Not(Box::new(inner)),
                    Mirror::Not(Box::new(mirror)),
                )
            }
            choice => {
                let (left, left_mirror) = random_past(rng, depth - 1);
                let (right, right_mirror) = random_past(rng, depth - 1);
                if choice == 4 {
                    (
                        PastExpr::And(Box::new(left), Box::new(right)),
                        Mirror::And(Box::new(left_mirror), Box::new(right_mirror)),
                    )
                } else {
                    (
                        PastExpr::Or(Box::new(left), Box::new(right)),
                        Mirror::Or(Box::new(left_mirror), Box::new(right_mirror)),
                    )
                }
            }
        }
    }

    /// `past_value` gives the recursive body's value or refusal on random
    /// expressions: `and`/`or` leave a decided right operand unread, so a
    /// refusal there is not raised. The hand `Debug` writes the derived
    /// form.
    #[trace("FR-356-AC-11", "TC-902")]
    #[cfg_attr(test, test)]
    fn past_value_and_debug_match_the_recursive_and_derived_forms() {
        let mut rng = Rng(0xD1B5_4A32_D192_ED03);
        let (mut valued, mut refused) = (0, 0);
        for _ in 0..4000 {
            let depth = 1 + rng.below(7);
            let (expr, mirror) = random_past(&mut rng, depth);
            assert_eq!(format!("{expr:?}"), format!("{mirror:?}"));
            assert_eq!(format!("{expr:#?}"), format!("{mirror:#?}"));
            assert_eq!(format!("{expr:x?}"), format!("{mirror:x?}"));
            let letter = Letter::from_bits(u64::try_from(rng.below(8)).expect("fits"));
            let values: Vec<bool> = (0..rng.below(4)).map(|_| rng.flip()).collect();
            let expected = past_value_recursive(&expr, letter, &values);
            assert_eq!(past_value(&expr, letter, &values), expected);
            valued += usize::from(expected.is_ok());
            refused += usize::from(expected.is_err());
        }
        assert!(
            valued > 500 && refused > 500,
            "{valued} valued, {refused} refused"
        );
    }

    /// A 1,000,000-deep past expression, through every connective, drops on
    /// a 512 KiB stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[cfg_attr(test, test)]
    fn a_deep_past_expression_drops_on_a_small_stack() {
        on_small_stack(|| {
            let mut expr = PastExpr::Lit(0);
            for level in 0..DROP_DEPTH {
                expr = match level % 3 {
                    0 => PastExpr::Not(Box::new(expr)),
                    1 => PastExpr::And(Box::new(PastExpr::Tracker(0)), Box::new(expr)),
                    _ => PastExpr::Or(Box::new(expr), Box::new(PastExpr::Const(true))),
                };
            }
            drop(expr);
        });
    }

    /// A 100,000-deep past expression is valued and written on a 512 KiB
    /// stack; every `and` level reads its right operand, every `or` level
    /// skips it.
    #[trace("FR-356-AC-11", "TC-902")]
    #[cfg_attr(test, test)]
    fn a_deep_past_expression_is_valued_and_written_on_a_small_stack() {
        on_small_stack(|| {
            let mut expr = PastExpr::Lit(0);
            for level in 0..DEPTH {
                expr = if level % 2 == 0 {
                    PastExpr::And(Box::new(PastExpr::Const(true)), Box::new(expr))
                } else {
                    // `Tracker(9)` refuses if read; the true left operand
                    // decides the `or` first.
                    PastExpr::Or(Box::new(expr), Box::new(PastExpr::Tracker(9)))
                };
            }
            let letter = Letter::from_bits(1);
            assert_eq!(past_value(&expr, letter, &[]), Ok(true));
            let written = format!("{expr:?}");
            assert!(written.starts_with("Or(And(Const(true), Or(And(Const(true), "));
            assert!(written.contains("And(Const(true), Lit(0)), Tracker(9))"));
        });
    }
}
