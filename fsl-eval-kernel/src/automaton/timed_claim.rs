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
//! EN-6 (`fsl-engine-zone`) and FR-245's checker (`fsl-replay-certificate-check`) both build this
//! one automaton from the clause, so the checker rebuilds what the search
//! read and never trusts a certificate's automaton (ADR-018 LA-5).

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;

use crate::PlaceConstraint;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::{
    Activation, BinaryTemporal, CheckedFormula, CheckedInterval, CheckedTemporalClause,
    FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
};
use filament_exact::{Integer, NonZeroInteger, Rational};
use filament_semantic_value::bound::TimedInterval;
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, DebugField, DebugNode, Entered, Flow, Fold, Kids};
use ix_trace_rs::implements;

use super::timed_claim_funding::{Funding, TimedClaimError};
use crate::policy_budget::Budget;

use crate::automaton::error::AutomatonError;
use crate::automaton::letter::{Atom, Letter};
use crate::automaton::state::StateId;
use crate::automaton::translate::{translate_position_negation, PropertyAutomaton};

/// Clausal endpoints were validated by the checked formula owner. Copying
/// their owned representation need not reconstruct or revalidate an interval.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
struct Window {
    lower: Rational,
    lower_closed: bool,
    upper: Option<Rational>,
    upper_closed: bool,
}

impl Window {
    fn copy_checked(
        interval: &TimedInterval,
        funding: Funding<'_, '_>,
    ) -> Result<Self, TimedClaimError> {
        let lower = funding.copy_ratio(interval.lower())?;
        let upper = interval
            .upper()
            .map(|end| funding.copy_ratio(end))
            .transpose()?;
        Ok(Self {
            lower,
            lower_closed: interval.lower_closed(),
            upper,
            upper_closed: interval.upper_closed(),
        })
    }

    fn lower(&self) -> &Rational {
        &self.lower
    }

    fn lower_closed(&self) -> bool {
        self.lower_closed
    }

    fn upper(&self) -> Option<&Rational> {
        self.upper.as_ref()
    }

    fn upper_closed(&self) -> bool {
        self.upper_closed
    }

    fn is_punctual(&self, funding: Funding<'_, '_>) -> Result<bool, TimedClaimError> {
        self.upper.as_ref().map_or(Ok(false), |upper| {
            Ok(self
                .lower
                .same_with_funding(upper, &mut |request| funding.event(request))?)
        })
    }

    fn contains_zero(&self) -> bool {
        self.lower.is_zero() && self.lower_closed
    }
}

fn ordinary_error(original: TimedClaimError) -> AutomatonError {
    match original {
        TimedClaimError::Automaton(original) => original,
        _ => unreachable!("ordinary claim translation carries no native funding policy"),
    }
}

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
        window: Option<Window>,
    },
    /// `left release_I right`.
    Release {
        left: usize,
        right: usize,
        window: Option<Window>,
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
    window: Option<Window>,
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
    pending: Vec<usize>,
    /// Per block-shaped node with a pending block: its blocks' slots,
    /// oldest first.
    blocks: Vec<(usize, Vec<usize>)>,
    /// Per block-shaped tracker: its blocks' slots, oldest first.
    witnesses: Vec<Vec<usize>>,
    /// Per unbounded `until`: whether the last position fulfilled it.
    fulfilled: Vec<bool>,
}

impl Config {
    fn order(&self, other: &Self, funding: Funding<'_, '_>) -> Result<Ordering, TimedClaimError> {
        funding.work(1)?;
        let mut order = self.started.cmp(&other.started);
        if order.is_eq() {
            order = funding.order(&self.seen, &other.seen)?;
        }
        if order.is_eq() {
            order = funding.order(&self.held, &other.held)?;
        }
        if order.is_eq() {
            order = funding.order(&self.pending, &other.pending)?;
        }
        if order.is_eq() {
            order = funding.order_by(&self.blocks, &other.blocks, |(left, a), (right, b)| {
                let index = left.cmp(right);
                if index.is_eq() {
                    funding.order(a, b)
                } else {
                    Ok(index)
                }
            })?;
        }
        if order.is_eq() {
            order = funding.order_by(&self.witnesses, &other.witnesses, |a, b| {
                funding.order(a, b)
            })?;
        }
        if order.is_eq() {
            order = funding.order(&self.fulfilled, &other.fulfilled)?;
        }
        Ok(order)
    }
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
    shapes: Vec<(usize, Shape)>,
    /// Each node's first clock, by node.
    clocks: Vec<(usize, usize)>,
    clock_count: usize,
    /// The unbounded `until` nodes, one acceptance set each.
    eventualities: Vec<usize>,
    atoms: Vec<FormulaNodeId>,
    when: Option<Atom>,
    states: Vec<Config>,
    index: BTreeMap<Config, usize>,
    expanded: BTreeMap<(usize, Letter), Vec<ClockedEdge>>,
    metered_states: Vec<usize>,
    metered_expansions: Vec<((usize, Letter), Vec<ClockedEdge>)>,
    max_states: u64,
    plan_mode: bool,
}

/// The lowering of a checked formula into the automaton's nodes.
struct Lowering<'f, 'a, 'm> {
    formula: &'f CheckedFormula,
    funding: Funding<'a, 'm>,
    atoms: Vec<FormulaNodeId>,
    nodes: Vec<Node>,
    index: BTreeMap<Node, usize>,
    metered_index: Vec<(Node, usize)>,
    trackers: Vec<Tracker>,
    shapes: Vec<(usize, Shape)>,
}

impl Lowering<'_, '_, '_> {
    fn add(&mut self, node: Node) -> Result<usize, TimedClaimError> {
        let at = self.nodes.len();
        if self.funding.is_metered() {
            let insertion = match self
                .funding
                .locate(&self.metered_index, |(known, _)| Ok(known.cmp(&node)))?
            {
                Ok(found) => return Ok(self.metered_index[found].1),
                Err(position) => position,
            };
            self.funding
                .insert(&mut self.metered_index, insertion, (node.clone(), at))?;
        } else {
            if let Some(&at) = self.index.get(&node) {
                return Ok(at);
            }
            self.index.insert(node.clone(), at);
        }
        self.funding.push(&mut self.nodes, node)?;
        Ok(at)
    }

    /// An `until` or `release` occurrence of `shape`: never shared with an
    /// equal one elsewhere, whose starts it would mix with its own.
    fn add_temporal(&mut self, node: Node, shape: Shape) -> Result<usize, TimedClaimError> {
        let at = self.nodes.len();
        self.funding.push(&mut self.nodes, node)?;
        self.funding.push(&mut self.shapes, (at, shape))?;
        Ok(at)
    }

    fn form(&self, id: FormulaNodeId) -> Result<&FormulaNode, AutomatonError> {
        self.formula
            .nodes()
            .get(id.index())
            .ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-node-in-arena",
            })
    }

    fn atom(&self, id: FormulaNodeId) -> Result<usize, TimedClaimError> {
        for (index, &known) in self.atoms.iter().enumerate() {
            self.funding.work(1)?;
            if known == id {
                return Ok(index);
            }
        }
        Err(AutomatonError::Invariant {
            invariant: "timed-claim-atom-known",
        }
        .into())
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
    ) -> Result<usize, TimedClaimError> {
        let positive = false;
        let many = false;
        let _ = (polarity, occurrences);
        let funding = self.funding;
        funding.walk(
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
    fn past(&mut self, id: FormulaNodeId, deep: bool) -> Result<PastExpr, TimedClaimError> {
        let funding = self.funding;
        funding.walk(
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
        window: Option<Window>,
        deep: bool,
    ) -> Result<usize, TimedClaimError> {
        let shape = match &window {
            Some(window) if deep && !from_zero(window) && !open(window) => {
                if window.is_punctual(self.funding)? {
                    return Err(AutomatonError::RepeatedPunctualInterval.into());
                }
                Shape::Blocks(spread(window, self.funding)? + 1)
            }
            _ => Shape::Single,
        };
        self.funding.push(
            &mut self.trackers,
            Tracker {
                guard,
                witness,
                window,
                origin: !deep,
                shape,
                clock: None,
            },
        )?;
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
    Negative,
}

#[derive(Clone, Copy)]
enum OccurrenceCount {
    One,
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
        window: Option<Window>,
        shape: Shape,
    },
}

/// [`Lowering::lower`] on a heap stack: each node's nodes are added after
/// its operands', in the order the operands are lowered.
struct Lower<'l, 'f, 'a, 'm>(&'l mut Lowering<'f, 'a, 'm>);

impl Fold for Lower<'_, '_, '_, '_> {
    type Node = LowerNode;
    type Frame = LowerFrame;
    type Out = usize;
    type Err = TimedClaimError;

    fn enter(
        &mut self,
        node: LowerNode,
        kids: &mut Kids<'_, '_, LowerNode>,
    ) -> Result<Entered<LowerFrame, usize>, TimedClaimError> {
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
        lowering.funding.work(1)?;
        let formula = lowering.formula;
        let form = formula
            .nodes()
            .get(id.index())
            .ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-node-in-arena",
            })?;
        Ok(match form {
            FormulaNode::Constant(value) => {
                Entered::Done(lowering.add(Node::Const(*value == positive))?)
            }
            FormulaNode::Holds => {
                let atom = lowering.atom(id)?;
                Entered::Done(lowering.add(Node::Lit { atom, positive })?)
            }
            FormulaNode::Aggregate => {
                return Err(AutomatonError::Invariant {
                    invariant: "timed-claim-no-aggregate",
                }
                .into())
            }
            FormulaNode::Not(inner) => {
                kids.push(operand(*inner, !positive, many, deep));
                Entered::Open(LowerFrame::Operand)
            }
            FormulaNode::And(left, right) => {
                kids.extend([
                    operand(*left, positive, many, deep),
                    operand(*right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: positive })
            }
            FormulaNode::Or(left, right) => {
                kids.extend([
                    operand(*left, positive, many, deep),
                    operand(*right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: !positive })
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([
                    operand(*left, !positive, many, deep),
                    operand(*right, positive, many, deep),
                ]);
                Entered::Open(LowerFrame::Join { and: !positive })
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand: inner,
            } => {
                let window = window_funded(interval.as_ref(), lowering.funding)?;
                match operator {
                    UnaryTemporal::Eventually | UnaryTemporal::Always => {
                        // `eventually` is `true until`; `always` is
                        // `false release`; negation swaps them.
                        let eventually = (*operator == UnaryTemporal::Eventually) == positive;
                        let shape = future_shape_funded(
                            window.as_ref(),
                            many,
                            eventually,
                            lowering.funding,
                        )?;
                        // An `until`'s right operand is read once per
                        // instance; a `release`'s at many positions.
                        kids.push(operand(*inner, positive, many || !eventually, true));
                        Entered::Open(LowerFrame::Temporal {
                            until: eventually,
                            unary: true,
                            window,
                            shape,
                        })
                    }
                    UnaryTemporal::Once | UnaryTemporal::Historically => {
                        let witness = lowering.past(*inner, deep)?;
                        // `once φ` is `true since φ`; `historically φ` is
                        // `not (true since not φ)`.
                        let tracker = if *operator == UnaryTemporal::Once {
                            lowering.tracker(PastExpr::Const(true), witness, window, deep)?
                        } else {
                            lowering.tracker(
                                PastExpr::Const(true),
                                PastExpr::Not(lowering.funding.boxed(witness)?),
                                window,
                                deep,
                            )?
                        };
                        let value = (*operator == UnaryTemporal::Once) == positive;
                        Entered::Done(lowering.add(Node::Past {
                            tracker,
                            positive: value,
                        })?)
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let window = window_funded(interval.as_ref(), lowering.funding)?;
                match operator {
                    BinaryTemporal::Until | BinaryTemporal::Release => {
                        let until = (*operator == BinaryTemporal::Until) == positive;
                        let shape =
                            future_shape_funded(window.as_ref(), many, until, lowering.funding)?;
                        // An `until` reads its left operand at many
                        // positions, a `release` its right.
                        kids.extend([
                            operand(*left, positive, many || until, true),
                            operand(*right, positive, many || !until, true),
                        ]);
                        Entered::Open(LowerFrame::Temporal {
                            until,
                            unary: false,
                            window,
                            shape,
                        })
                    }
                    BinaryTemporal::Since | BinaryTemporal::Triggered => {
                        let (guard, witness) =
                            (lowering.past(*left, deep)?, lowering.past(*right, deep)?);
                        // `triggered` is `not (not left since not right)`.
                        let tracker = if *operator == BinaryTemporal::Since {
                            lowering.tracker(guard, witness, window, deep)?
                        } else {
                            lowering.tracker(
                                PastExpr::Not(lowering.funding.boxed(guard)?),
                                PastExpr::Not(lowering.funding.boxed(witness)?),
                                window,
                                deep,
                            )?
                        };
                        let value = (*operator == BinaryTemporal::Since) == positive;
                        Entered::Done(lowering.add(Node::Past {
                            tracker,
                            positive: value,
                        })?)
                    }
                }
            }
        })
    }

    fn exit(&mut self, frame: LowerFrame, kids: &mut [usize]) -> Result<usize, TimedClaimError> {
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
                })?
            }
            LowerFrame::Temporal {
                until,
                unary,
                window,
                shape,
            } => {
                let (left, right) = if unary {
                    (lowering.add(Node::Const(until))?, operand(0)?)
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
                )?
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
        window: Option<Window>,
    },
    /// `since` (`since`) or `triggered` of the operands.
    Binary {
        since: bool,
        window: Option<Window>,
    },
}

/// [`Lowering::past`] on a heap stack: an inner past operator's tracker is
/// added once its operands are built, before any tracker of an operator
/// over it.
struct Past<'l, 'f, 'a, 'm> {
    lowering: &'l mut Lowering<'f, 'a, 'm>,
    deep: bool,
}

impl Fold for Past<'_, '_, '_, '_> {
    type Node = FormulaNodeId;
    type Frame = PastFrame;
    type Out = PastExpr;
    type Err = TimedClaimError;

    fn enter(
        &mut self,
        id: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<PastFrame, PastExpr>, TimedClaimError> {
        let funding = self.lowering.funding;
        funding.work(1)?;
        let form = self.lowering.form(id)?;
        Ok(match form {
            FormulaNode::Constant(value) => Entered::Done(PastExpr::Const(*value)),
            FormulaNode::Holds => Entered::Done(PastExpr::Lit(self.lowering.atom(id)?)),
            FormulaNode::Aggregate => {
                return Err(AutomatonError::Invariant {
                    invariant: "timed-claim-no-aggregate",
                }
                .into())
            }
            FormulaNode::Not(inner) => {
                kids.push(*inner);
                Entered::Open(PastFrame::Not)
            }
            FormulaNode::And(left, right) => {
                kids.extend([*left, *right]);
                Entered::Open(PastFrame::And)
            }
            FormulaNode::Or(left, right) => {
                kids.extend([*left, *right]);
                Entered::Open(PastFrame::Or)
            }
            FormulaNode::Implies(left, right) => {
                kids.extend([*left, *right]);
                Entered::Open(PastFrame::Implies)
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let window = window_funded(interval.as_ref(), funding)?;
                match operator {
                    UnaryTemporal::Once | UnaryTemporal::Historically => {
                        kids.push(*operand);
                        Entered::Open(PastFrame::Unary {
                            once: *operator == UnaryTemporal::Once,
                            window,
                        })
                    }
                    UnaryTemporal::Eventually | UnaryTemporal::Always => {
                        return Err(AutomatonError::PastOverFuture.into())
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let window = window_funded(interval.as_ref(), funding)?;
                match operator {
                    BinaryTemporal::Since | BinaryTemporal::Triggered => {
                        kids.extend([*left, *right]);
                        Entered::Open(PastFrame::Binary {
                            since: *operator == BinaryTemporal::Since,
                            window,
                        })
                    }
                    BinaryTemporal::Until | BinaryTemporal::Release => {
                        return Err(AutomatonError::PastOverFuture.into())
                    }
                }
            }
        })
    }

    fn exit(
        &mut self,
        frame: PastFrame,
        kids: &mut [PastExpr],
    ) -> Result<PastExpr, TimedClaimError> {
        let mut operand = |at: usize| {
            kids.get_mut(at)
                .map(PastExpr::take)
                .ok_or(AutomatonError::Invariant {
                    invariant: "timed-claim-operand-lowered",
                })
        };
        let deep = self.deep;
        let funding = self.lowering.funding;
        Ok(match frame {
            PastFrame::Not => PastExpr::Not(funding.boxed(operand(0)?)?),
            PastFrame::And => {
                PastExpr::And(funding.boxed(operand(0)?)?, funding.boxed(operand(1)?)?)
            }
            PastFrame::Or => PastExpr::Or(funding.boxed(operand(0)?)?, funding.boxed(operand(1)?)?),
            PastFrame::Implies => PastExpr::Or(
                funding.boxed(PastExpr::Not(funding.boxed(operand(0)?)?))?,
                funding.boxed(operand(1)?)?,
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
                    PastExpr::Not(funding.boxed(PastExpr::Tracker(self.lowering.tracker(
                        PastExpr::Const(true),
                        PastExpr::Not(funding.boxed(witness)?),
                        window,
                        deep,
                    )?))?)
                }
            }
            PastFrame::Binary { since, window } => {
                let (guard, witness) = (operand(0)?, operand(1)?);
                if since {
                    PastExpr::Tracker(self.lowering.tracker(guard, witness, window, deep)?)
                } else {
                    PastExpr::Not(funding.boxed(PastExpr::Tracker(self.lowering.tracker(
                        PastExpr::Not(funding.boxed(guard)?),
                        PastExpr::Not(funding.boxed(witness)?),
                        window,
                        deep,
                    )?))?)
                }
            }
        })
    }
}

/// The timed interval an operator reads, `None` for an unbounded one.
fn window_funded(
    interval: Option<&CheckedInterval>,
    funding: Funding<'_, '_>,
) -> Result<Option<Window>, TimedClaimError> {
    match interval {
        None => Ok(None),
        // `[0, *]` is the operator with no interval (FR-943).
        Some(CheckedInterval::Timed(interval))
            if interval.upper().is_none()
                && interval.lower().is_zero()
                && interval.lower_closed() =>
        {
            Ok(None)
        }
        Some(CheckedInterval::Timed(interval)) => {
            Ok(Some(Window::copy_checked(interval, funding)?))
        }
        Some(CheckedInterval::Steps(_)) => Err(AutomatonError::Invariant {
            invariant: "timed-claim-reads-timed-intervals",
        }
        .into()),
    }
}

/// The greatest constant `window` compares a clock with: its upper end, or
/// its lower end when it has none (FR-1034). Only a bounded window builds
/// blocks, so the block guards read a real upper end.
fn upper(window: &Window) -> Rational {
    window.upper().unwrap_or_else(|| window.lower()).clone()
}

/// Whether `window` has no upper end (`[q, *]`, FR-1034): its operator keeps
/// one lower-bound-only clock however many positions start it.
fn open(window: &Window) -> bool {
    window.upper().is_none()
}

/// Whether `window` starts at a closed 0.
fn from_zero(window: &Window) -> bool {
    window.contains_zero()
}

/// How the pending instances of an `until` (`until`) or `release` with
/// `window` are kept; `many` when the negation starts it at many positions.
fn future_shape_funded(
    window: Option<&Window>,
    many: bool,
    until: bool,
    funding: Funding<'_, '_>,
) -> Result<Shape, TimedClaimError> {
    match window {
        Some(window) if many && !from_zero(window) && !open(window) => {
            if window.is_punctual(funding)? {
                return Err(AutomatonError::RepeatedPunctualInterval.into());
            }
            let spread = spread(window, funding)?;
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
fn spread(window: &Window, funding: Funding<'_, '_>) -> Result<usize, TimedClaimError> {
    let mut event = |event| funding.event(event);
    let upper = window.upper().ok_or(AutomatonError::Invariant {
        invariant: "timed-claim-block-window-has-upper-end",
    })?;
    let width = upper.sub_with_funding(window.lower(), &mut event)?;
    funding.ratio_size(&width)?;
    let ratio =
        window
            .lower()
            .div_with_funding(&width, &mut event)?
            .ok_or(AutomatonError::Invariant {
                invariant: "timed-claim-non-punctual-width",
            })?;
    let denominator =
        NonZeroInteger::try_from(ratio.denominator()).map_err(|_| AutomatonError::Invariant {
            invariant: "timed-claim-rational-denominator",
        })?;
    funding.ratio_size(&ratio)?;
    let (floor, remainder) = funding.divide_floor(ratio.numerator(), denominator)?;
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
        }
        .into());
    }
    let strict = window.lower_closed() || window.upper_closed();
    Ok(if strict && remainder.is_zero() {
        floor.max(1)
    } else {
        floor + 1
    })
}

/// `b - a` of `window`.
fn width(window: &Window) -> Rational {
    upper(window).sub(window.lower())
}

/// `clock` has reached `window`'s lower end; empty for a closed 0.
fn lower_ok(
    window: &Window,
    clock: usize,
    funding: Funding<'_, '_>,
) -> Result<Vec<PlaceConstraint>, TimedClaimError> {
    if from_zero(window) {
        return Ok(Vec::new());
    }
    let op = if window.lower_closed() {
        ClockOp::GreaterOrEqual
    } else {
        ClockOp::Greater
    };
    single_guard(clock, op, window.lower(), funding)
}

/// `clock` has not reached `window`'s lower end; `None` for a closed 0.
fn lower_fail(
    window: &Window,
    clock: usize,
    funding: Funding<'_, '_>,
) -> Result<Option<Vec<PlaceConstraint>>, TimedClaimError> {
    if from_zero(window) {
        return Ok(None);
    }
    let op = if window.lower_closed() {
        ClockOp::Less
    } else {
        ClockOp::LessOrEqual
    };
    Ok(Some(single_guard(clock, op, window.lower(), funding)?))
}

/// `clock` has not passed `window`'s upper end.
fn upper_ok(
    window: &Window,
    clock: usize,
    funding: Funding<'_, '_>,
) -> Result<Vec<PlaceConstraint>, TimedClaimError> {
    let op = if window.upper_closed() {
        ClockOp::LessOrEqual
    } else {
        ClockOp::Less
    };
    single_guard(
        clock,
        op,
        window.upper().unwrap_or_else(|| window.lower()),
        funding,
    )
}

/// `clock` has passed `window`'s upper end.
fn upper_fail(
    window: &Window,
    clock: usize,
    funding: Funding<'_, '_>,
) -> Result<Vec<PlaceConstraint>, TimedClaimError> {
    let op = if window.upper_closed() {
        ClockOp::Greater
    } else {
        ClockOp::GreaterOrEqual
    };
    single_guard(
        clock,
        op,
        window.upper().unwrap_or_else(|| window.lower()),
        funding,
    )
}

fn single_guard(
    clock: usize,
    op: ClockOp,
    endpoint: &Rational,
    funding: Funding<'_, '_>,
) -> Result<Vec<PlaceConstraint>, TimedClaimError> {
    let constraint = PlaceConstraint::new(clock, op, funding.copy_ratio(endpoint)?);
    let mut found = Vec::new();
    funding.push(&mut found, constraint)?;
    Ok(found)
}

/// A block whose first start is `clock` ago can still be discharged at one
/// position with a start now: some later offset lies in `window` from both.
fn joins(
    window: &Window,
    clock: usize,
    funding: Funding<'_, '_>,
) -> Result<PlaceConstraint, TimedClaimError> {
    let op = if window.lower_closed() && window.upper_closed() {
        ClockOp::LessOrEqual
    } else {
        ClockOp::Less
    };
    let value = funded_width(window, funding)?;
    Ok(PlaceConstraint::new(clock, op, value))
}

/// A start now has a window that meets, or touches at a covered point, the
/// window of a start `clock` ago (`meets`), or does not (`!meets`).
fn meets(
    window: &Window,
    clock: usize,
    meets: bool,
    funding: Funding<'_, '_>,
) -> Result<PlaceConstraint, TimedClaimError> {
    let touching = window.lower_closed() || window.upper_closed();
    let op = match (meets, touching) {
        (true, true) => ClockOp::LessOrEqual,
        (true, false) => ClockOp::Less,
        (false, true) => ClockOp::Greater,
        (false, false) => ClockOp::GreaterOrEqual,
    };
    let value = funded_width(window, funding)?;
    Ok(PlaceConstraint::new(clock, op, value))
}

fn funded_width(window: &Window, funding: Funding<'_, '_>) -> Result<Rational, TimedClaimError> {
    let upper = window.upper().ok_or(AutomatonError::Invariant {
        invariant: "timed-claim-block-window-has-upper-end",
    })?;
    let width = upper.sub_with_funding(window.lower(), &mut |request| funding.event(request))?;
    funding.ratio_size(&width)?;
    Ok(width)
}

/// The lowest slot of `capacity` not in `taken`.
fn free_slot(
    taken: &[usize],
    capacity: usize,
    funding: Funding<'_, '_>,
) -> Result<Option<usize>, TimedClaimError> {
    for slot in 0..capacity {
        funding.work(1)?;
        if !has_slot(taken, slot, funding)? {
            return Ok(Some(slot));
        }
    }
    Ok(None)
}

fn has_slot(
    taken: &[usize],
    slot: usize,
    funding: Funding<'_, '_>,
) -> Result<bool, TimedClaimError> {
    for known in taken {
        funding.work(1)?;
        if *known == slot {
            return Ok(true);
        }
    }
    Ok(false)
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
fn region(
    window: &Window,
    clock: usize,
    region: Region,
    funding: Funding<'_, '_>,
) -> Result<Option<Vec<PlaceConstraint>>, TimedClaimError> {
    match region {
        Region::Before => lower_fail(window, clock, funding),
        Region::In => {
            let mut constraints = lower_ok(window, clock, funding)?;
            // An open window has no upper guard (FR-1034).
            if !open(window) {
                funding.extend(&mut constraints, upper_ok(window, clock, funding)?)?;
            }
            Ok(Some(constraints))
        }
        // An open window never closes.
        Region::After if open(window) => Ok(None),
        Region::After => Ok(Some(upper_fail(window, clock, funding)?)),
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
    resets: Vec<usize>,
}

impl PastCase {
    fn copied(&self, funding: Funding<'_, '_>) -> Result<Self, TimedClaimError> {
        Ok(Self {
            guard: copy_guard(&self.guard, funding)?,
            values: funding.copy(&self.values)?,
            seen: funding.copy(&self.seen)?,
            held: funding.copy(&self.held)?,
            witnesses: copy_slots(&self.witnesses, funding)?,
            resets: funding.copy(&self.resets)?,
        })
    }
}

/// One branch of a position's expansion.
#[derive(Clone, Debug)]
struct Branch {
    guard: Vec<PlaceConstraint>,
    resets: Vec<usize>,
    /// The pending instances kept from the state read.
    kept: Vec<usize>,
    /// The pending instances after the position.
    pending: Vec<usize>,
    /// The blocks after the position, by block-shaped node.
    blocks: Vec<(usize, Vec<usize>)>,
    /// The block-shaped nodes started at the position.
    started: Vec<usize>,
    discharged: Vec<usize>,
    /// The open-window `until` nodes kept pending at a position that holds
    /// their right operand.
    witnessed: Vec<usize>,
    /// The formulas the position must satisfy, still to expand.
    now: Vec<usize>,
}

impl Branch {
    fn copied(&self, funding: Funding<'_, '_>) -> Result<Self, TimedClaimError> {
        let mut blocks = Vec::new();
        for (node, slots) in &self.blocks {
            funding.push(&mut blocks, (*node, funding.copy(slots)?))?;
        }
        Ok(Self {
            guard: copy_guard(&self.guard, funding)?,
            resets: funding.copy(&self.resets)?,
            kept: funding.copy(&self.kept)?,
            pending: funding.copy(&self.pending)?,
            blocks,
            started: funding.copy(&self.started)?,
            discharged: funding.copy(&self.discharged)?,
            witnessed: funding.copy(&self.witnessed)?,
            now: funding.copy(&self.now)?,
        })
    }
}

fn copy_slots(
    items: &[Vec<usize>],
    funding: Funding<'_, '_>,
) -> Result<Vec<Vec<usize>>, TimedClaimError> {
    let mut result = Vec::new();
    for item in items {
        funding.push(&mut result, funding.copy(item)?)?;
    }
    Ok(result)
}

fn copy_guard(
    items: &[PlaceConstraint],
    funding: Funding<'_, '_>,
) -> Result<Vec<PlaceConstraint>, TimedClaimError> {
    let mut result = Vec::new();
    for item in items {
        funding.work(1)?;
        let bound = funding.copy_ratio(item.bound())?;
        funding.push(
            &mut result,
            PlaceConstraint::new(item.place(), item.op(), bound),
        )?;
    }
    Ok(result)
}

fn copy_edges(
    edges: &[ClockedEdge],
    funding: Funding<'_, '_>,
) -> Result<Vec<ClockedEdge>, TimedClaimError> {
    let mut result = Vec::new();
    for edge in edges {
        funding.push(
            &mut result,
            ClockedEdge {
                target: edge.target,
                guard: copy_guard(&edge.guard, funding)?,
                resets: funding.copy(&edge.resets)?,
            },
        )?;
    }
    Ok(result)
}

fn order_guard(
    left: &PlaceConstraint,
    right: &PlaceConstraint,
    funding: Funding<'_, '_>,
) -> Result<Ordering, TimedClaimError> {
    funding.work(1)?;
    let first = (left.place(), left.op()).cmp(&(right.place(), right.op()));
    if !first.is_eq() {
        return Ok(first);
    }
    Ok(left
        .bound()
        .compare_with_funding(right.bound(), &mut |request| funding.event(request))?)
}

fn order_edge(
    left: &ClockedEdge,
    right: &ClockedEdge,
    funding: Funding<'_, '_>,
) -> Result<Ordering, TimedClaimError> {
    funding.work(1)?;
    let mut first = left.target.cmp(&right.target);
    if first.is_eq() {
        first = funding.order_by(&left.guard, &right.guard, |a, b| order_guard(a, b, funding))?;
    }
    if first.is_eq() {
        first = funding.order(&left.resets, &right.resets)?;
    }
    Ok(first)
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
        let mut claim =
            Self::build(clause, max_states, false, Funding::ordinary()).map_err(ordinary_error)?;
        claim.initial()?;
        Ok(claim)
    }

    /// Prepare the producer's original checked operators and clock layout
    /// before any policy instance, word, or verdict is considered.
    ///
    /// # Errors
    /// The original profile, atom, layout, accounting or storage refusal.
    #[implements("FR-1012-AC-19", "FR-1012-AC-24")]
    pub fn prepare_plan_negation(
        clause: &CheckedTemporalClause,
        meter: &mut filament_exact::Meter,
    ) -> Result<Self, TimedClaimError> {
        let budget = Budget::new(meter);
        Self::build(clause, 0, true, Funding::metered(&budget))
    }

    /// Number the initial state for a new capture word using the originally
    /// prepared policy and the request's state bound for that word.
    /// # Errors
    /// The original profile, clock, atom, accounting or storage refusal.
    pub fn begin_plan_word(
        &mut self,
        max_states: u64,
        meter: &mut filament_exact::Meter,
    ) -> Result<StateId, TimedClaimError> {
        let budget = Budget::new(meter);
        let funding = Funding::metered(&budget);
        if !self.plan_mode {
            return Err(AutomatonError::Invariant {
                invariant: "native-plan-word-uses-its-prepared-program",
            }
            .into());
        }
        funding.work(self.states.len())?;
        funding.work(self.metered_states.len())?;
        funding.work(self.metered_expansions.len())?;
        self.max_states = max_states;
        self.states.clear();
        self.metered_states.clear();
        self.metered_expansions.clear();
        self.initial_funded(funding)
    }

    fn build(
        clause: &CheckedTemporalClause,
        max_states: u64,
        explicit_each_activation: bool,
        funding: Funding<'_, '_>,
    ) -> Result<Self, TimedClaimError> {
        if clause.profile() != TemporalProfile::Timed {
            return Err(AutomatonError::ProfileNotTranslated {
                profile: clause.profile(),
            }
            .into());
        }
        let formula = clause.formula();
        let mut atoms = Vec::new();
        for (index, node) in formula.nodes().iter().enumerate() {
            funding.work(1)?;
            if explicit_each_activation
                && matches!(
                    node,
                    FormulaNode::Aggregate
                        | FormulaNode::Unary {
                            interval: Some(CheckedInterval::Steps(_)),
                            ..
                        }
                        | FormulaNode::Binary {
                            interval: Some(CheckedInterval::Steps(_)),
                            ..
                        }
                )
            {
                return Err(AutomatonError::ProfileNotTranslated {
                    profile: clause.profile(),
                }
                .into());
            }
            if matches!(node, FormulaNode::Holds) {
                let id = formula.node_id(index).ok_or(AutomatonError::Invariant {
                    invariant: "timed-claim-node-in-arena",
                })?;
                funding.push(&mut atoms, id)?;
            }
        }
        let mut lowering = Lowering {
            formula,
            funding,
            atoms,
            nodes: Vec::new(),
            index: BTreeMap::new(),
            metered_index: Vec::new(),
            trackers: Vec::new(),
            shapes: Vec::new(),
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
            Activation::Each { guarded } if guarded || explicit_each_activation => {
                Some(Atom::new(lowering.atoms.len())?)
            }
            _ => None,
        };
        let root = if each {
            // `on each`: some activating position violates the body.
            let violation = match when {
                Some(when) => {
                    let lit = lowering.add(Node::Lit {
                        atom: when.index(),
                        positive: true,
                    })?;
                    lowering.add(Node::And(lit, negation))?
                }
                None => negation,
            };
            let left = lowering.add(Node::Const(true))?;
            lowering.add_temporal(
                Node::Until {
                    left,
                    right: violation,
                    window: None,
                },
                Shape::Single,
            )?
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
        let mut clocks = Vec::new();
        let mut eventualities = Vec::new();
        let mut clock_shapes = shapes.iter().peekable();
        for (at, node) in nodes.iter().enumerate() {
            funding.work(1)?;
            let shape = match clock_shapes.peek() {
                Some((position, shape)) if *position == at => {
                    let shape = *shape;
                    clock_shapes.next();
                    shape
                }
                _ => Shape::Single,
            };
            if let Node::Until {
                window: Some(_), ..
            }
            | Node::Release {
                window: Some(_), ..
            } = node
            {
                funding.push(&mut clocks, (at, clock_count))?;
                clock_count = clock_count.saturating_add(span(shape));
            }
            if matches!(node, Node::Until { window, .. } if window.as_ref().is_none_or(open)) {
                funding.push(&mut eventualities, at)?;
            }
        }
        for tracker in &mut trackers {
            funding.work(1)?;
            if tracker.window.is_some() {
                tracker.clock = Some(clock_count);
                clock_count = clock_count.saturating_add(span(tracker.shape));
            }
        }
        if clock_count > MAX_CLOCKS {
            return Err(AutomatonError::ClockLimit {
                clocks: clock_count,
                limit: MAX_CLOCKS,
            }
            .into());
        }
        // Every atom fits the letter.
        if let Some(last) = atoms.len().checked_sub(1) {
            Atom::new(last)?;
        }
        Ok(Self {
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
            metered_states: Vec::new(),
            metered_expansions: Vec::new(),
            max_states,
            plan_mode: explicit_each_activation,
        })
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
        let mut set = |first: usize, shape: Shape, window: &Window| {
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
        for &(node, clock) in &self.clocks {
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
        self.shapes
            .binary_search_by_key(&node, |&(id, _)| id)
            .map_or(Shape::Single, |position| self.shapes[position].1)
    }

    fn shape_funded(
        &self,
        node: usize,
        funding: Funding<'_, '_>,
    ) -> Result<Shape, TimedClaimError> {
        Ok(funding
            .locate(&self.shapes, |(id, _)| Ok(id.cmp(&node)))?
            .map_or(Shape::Single, |position| self.shapes[position].1))
    }

    fn clock_funded(
        &self,
        node: usize,
        funding: Funding<'_, '_>,
    ) -> Result<Option<usize>, TimedClaimError> {
        Ok(funding
            .locate(&self.clocks, |(id, _)| Ok(id.cmp(&node)))?
            .ok()
            .map(|position| self.clocks[position].1))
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
        self.initial_funded(Funding::ordinary())
            .map_err(ordinary_error)
    }

    fn initial_funded(&mut self, funding: Funding<'_, '_>) -> Result<StateId, TimedClaimError> {
        if !self.states.is_empty() {
            return Ok(StateId::new(0));
        }
        if self.max_states == 0 {
            return Err(AutomatonError::StateLimit { limit: 0 }.into());
        }
        let config = Config {
            started: false,
            seen: funding.fill(self.trackers.len(), false)?,
            held: funding.fill(self.trackers.len(), false)?,
            pending: Vec::new(),
            blocks: Vec::new(),
            witnesses: funding.fill(self.trackers.len(), Vec::new())?,
            fulfilled: funding.fill(self.eventualities.len(), true)?,
        };
        if funding.is_metered() {
            self.intern_funded(config, funding)
        } else {
            Ok(self.intern(config)?)
        }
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

    fn intern_funded(
        &mut self,
        config: Config,
        funding: Funding<'_, '_>,
    ) -> Result<StateId, TimedClaimError> {
        if !funding.is_metered() {
            return Ok(self.intern(config)?);
        }
        let position = match funding.locate(&self.metered_states, |at| {
            self.states[*at].order(&config, funding)
        })? {
            Ok(found) => return Ok(StateId::new(self.metered_states[found])),
            Err(position) => position,
        };
        if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
            return Err(AutomatonError::StateLimit {
                limit: self.max_states,
            }
            .into());
        }
        let at = self.states.len();
        funding.push_permit(&mut self.states)?;
        funding.insert_permit(&mut self.metered_states, position)?;
        self.states.push(config);
        self.metered_states.insert(position, at);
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
        self.successors_funded(from, letter, Funding::ordinary())
            .map_err(ordinary_error)
    }

    /// Expand a native plan claim using the supplied original evaluation meter.
    /// # Errors
    /// Original state, work, storage, exact numeric or cancellation refusal.
    pub fn plan_successors(
        &mut self,
        from: StateId,
        letter: Letter,
        meter: &mut filament_exact::Meter,
    ) -> Result<Vec<ClockedEdge>, TimedClaimError> {
        if !self.plan_mode {
            return Err(AutomatonError::Invariant {
                invariant: "native-plan-word-uses-its-prepared-program",
            }
            .into());
        }
        let budget = Budget::new(meter);
        self.successors_funded(from, letter, Funding::metered(&budget))
    }

    fn successors_funded(
        &mut self,
        from: StateId,
        letter: Letter,
        funding: Funding<'_, '_>,
    ) -> Result<Vec<ClockedEdge>, TimedClaimError> {
        let cache_key = (from.index(), letter);
        let cache_position = if funding.is_metered() {
            match funding.locate(&self.metered_expansions, |(key, _)| Ok(key.cmp(&cache_key)))? {
                Ok(found) => return copy_edges(&self.metered_expansions[found].1, funding),
                Err(missing) => missing,
            }
        } else {
            if let Some(known) = self.expanded.get(&cache_key) {
                return Ok(known.clone());
            }
            0
        };
        let config = self
            .states
            .get(from.index())
            .ok_or(AutomatonError::UnknownState { state: from })?;
        let mut found: Vec<(Config, Vec<PlaceConstraint>, Vec<usize>)> = Vec::new();
        for case in self.past_cases(config, letter, funding)? {
            for branch in self.branches(config, &case, letter, funding)? {
                let mut fulfilled = Vec::new();
                for &node in &self.eventualities {
                    let discharged = !funding.contains(&config.pending, node)?
                        || funding.contains(&branch.discharged, node)?
                        || funding.contains(&branch.witnessed, node)?;
                    funding.push(&mut fulfilled, discharged)?;
                }
                let target = Config {
                    started: true,
                    seen: funding.copy(&case.seen)?,
                    held: funding.copy(&case.held)?,
                    pending: branch.pending,
                    blocks: branch.blocks,
                    witnesses: copy_slots(&case.witnesses, funding)?,
                    fulfilled,
                };
                // Clocks of no pending instance, block or remembered
                // witness read nothing until reset: reset them now, so
                // equal obligations meet in equal zones.
                let mut resets = branch.resets;
                for &(node, clock) in &self.clocks {
                    funding.work(1)?;
                    match self.shape_funded(node, funding)? {
                        Shape::Single => {
                            if !funding.contains(&target.pending, node)? {
                                funding.include(&mut resets, clock)?;
                            }
                        }
                        Shape::Blocks(capacity) => {
                            let taken = funding.slots(&target.blocks, node)?;
                            for slot in 0..capacity {
                                if !has_slot(taken, slot, funding)? {
                                    funding.include(&mut resets, clock + 2 * slot)?;
                                    funding.include(&mut resets, clock + 2 * slot + 1)?;
                                }
                            }
                        }
                    }
                }
                for (at, tracker) in self.trackers.iter().enumerate() {
                    funding.work(1)?;
                    let Some(clock) = tracker.clock else {
                        continue;
                    };
                    match tracker.shape {
                        Shape::Single => {
                            if !target.seen.get(at).copied().unwrap_or(false)
                                || target.held.get(at).copied().unwrap_or(false)
                            {
                                funding.include(&mut resets, clock)?;
                            }
                        }
                        Shape::Blocks(capacity) => {
                            let taken = target.witnesses.get(at).map_or(&[][..], Vec::as_slice);
                            for slot in 0..capacity {
                                if !has_slot(taken, slot, funding)? {
                                    funding.include(&mut resets, clock + 2 * slot)?;
                                    funding.include(&mut resets, clock + 2 * slot + 1)?;
                                }
                            }
                        }
                    }
                }
                let mut guard = branch.guard;
                funding.sort_unique(&mut guard, |a, b| order_guard(a, b, funding))?;
                if !satisfiable(&guard, funding)? {
                    continue;
                }
                funding.push(&mut found, (target, guard, resets))?;
            }
        }
        funding.sort_unique(
            &mut found,
            |(left, a_guard, a_resets), (right, b_guard, b_resets)| {
                let mut order = left.order(right, funding)?;
                if order.is_eq() {
                    order =
                        funding.order_by(a_guard, b_guard, |a, b| order_guard(a, b, funding))?;
                }
                if order.is_eq() {
                    order = funding.order(a_resets, b_resets)?;
                }
                Ok(order)
            },
        )?;
        let mut edges = Vec::new();
        for (target, guard, resets) in found {
            let target = self.intern_funded(target, funding)?;
            funding.push(
                &mut edges,
                ClockedEdge {
                    target,
                    guard,
                    resets,
                },
            )?;
        }
        funding.sort_unique(&mut edges, |left, right| order_edge(left, right, funding))?;
        if funding.is_metered() {
            let copy = copy_edges(&edges, funding)?;
            funding.insert(
                &mut self.metered_expansions,
                cache_position,
                (cache_key, copy),
            )?;
        } else {
            self.expanded.insert(cache_key, edges.clone());
        }
        Ok(edges)
    }

    /// The past trackers' cases at a position reading `letter`.
    fn past_cases(
        &self,
        config: &Config,
        letter: Letter,
        funding: Funding<'_, '_>,
    ) -> Result<Vec<PastCase>, TimedClaimError> {
        let mut cases = Vec::new();
        funding.push(
            &mut cases,
            PastCase {
                guard: Vec::new(),
                values: Vec::new(),
                seen: Vec::new(),
                held: Vec::new(),
                witnesses: Vec::new(),
                resets: Vec::new(),
            },
        )?;
        for (at, tracker) in self.trackers.iter().enumerate() {
            funding.work(1)?;
            let mut next = Vec::new();
            for case in cases {
                funding.work(1)?;
                if let (Shape::Blocks(capacity), Some(window), Some(clock)) =
                    (tracker.shape, &tracker.window, tracker.clock)
                {
                    let witness =
                        past_value_funded(&tracker.witness, letter, &case.values, funding)?;
                    let guard = past_value_funded(&tracker.guard, letter, &case.values, funding)?;
                    let previous = match (config.started && guard, config.witnesses.get(at)) {
                        (true, Some(slots)) => slots.as_slice(),
                        _ => &[],
                    };
                    for (mut case, slots, value) in
                        witness_blocks(window, clock, capacity, previous, witness, case, funding)?
                    {
                        funding.push(&mut case.values, value)?;
                        funding.push(&mut case.seen, false)?;
                        funding.push(&mut case.held, false)?;
                        funding.push(&mut case.witnesses, slots)?;
                        funding.push(&mut next, case)?;
                    }
                    continue;
                }
                let mut case = case;
                funding.push(&mut case.witnesses, Vec::new())?;
                if tracker.origin && config.started {
                    // Read at position 0 only.
                    funding.push(&mut case.values, false)?;
                    funding.push(&mut case.seen, false)?;
                    funding.push(&mut case.held, false)?;
                    funding.push(&mut next, case)?;
                    continue;
                }
                let witness = past_value_funded(&tracker.witness, letter, &case.values, funding)?;
                let guard = past_value_funded(&tracker.guard, letter, &case.values, funding)?;
                let previous = config.started && config.seen.get(at).copied().unwrap_or(false);
                if let (Some(window), Some(clock)) = (
                    tracker.window.as_ref().filter(|window| open(window)),
                    tracker.clock,
                ) {
                    let held = config.started && config.held.get(at).copied().unwrap_or(false);
                    funding.extend(
                        &mut next,
                        open_tracker_cases(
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
                            funding,
                        )?,
                    )?;
                    continue;
                }
                funding.push(&mut case.held, false)?;
                if witness {
                    funding.push(
                        &mut case.values,
                        tracker.window.as_ref().is_none_or(Window::contains_zero),
                    )?;
                    funding.push(&mut case.seen, true)?;
                    if let Some(clock) = tracker.clock {
                        funding.include(&mut case.resets, clock)?;
                    }
                    funding.push(&mut next, case)?;
                } else if !guard || !previous {
                    funding.push(&mut case.values, false)?;
                    funding.push(&mut case.seen, false)?;
                    funding.push(&mut next, case)?;
                } else {
                    match (&tracker.window, tracker.clock) {
                        (Some(window), Some(clock)) => {
                            for (inside, part) in [(true, Region::In), (false, Region::After)] {
                                let Some(constraints) = region(window, clock, part, funding)?
                                else {
                                    continue;
                                };
                                let mut case = case.copied(funding)?;
                                funding.extend(&mut case.guard, constraints)?;
                                funding.push(&mut case.values, inside)?;
                                // An expired witness stays expired.
                                funding.push(&mut case.seen, inside)?;
                                funding.push(&mut next, case)?;
                            }
                        }
                        _ => {
                            funding.push(&mut case.values, true)?;
                            funding.push(&mut case.seen, true)?;
                            funding.push(&mut next, case)?;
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
        funding: Funding<'_, '_>,
    ) -> Result<Vec<Branch>, TimedClaimError> {
        let mut now = Vec::new();
        if !config.started {
            funding.push(&mut now, self.root)?;
        }
        let start = Branch {
            guard: copy_guard(&case.guard, funding)?,
            resets: funding.copy(&case.resets)?,
            kept: Vec::new(),
            pending: Vec::new(),
            blocks: Vec::new(),
            started: Vec::new(),
            discharged: Vec::new(),
            witnessed: Vec::new(),
            now,
        };
        let mut branches = Vec::new();
        funding.push(&mut branches, start)?;
        // The pending instances, each in its clock's region.
        for &node in &config.pending {
            funding.work(1)?;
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
                    }
                    .into())
                }
            };
            let mut regions = Vec::new();
            if let (Some(window), Some(clock)) = (window, self.clock_funded(node, funding)?) {
                for part in [Region::Before, Region::In, Region::After] {
                    if let Some(guard) = region(window, clock, part, funding)? {
                        funding.push(&mut regions, (part, guard))?;
                    }
                }
            } else {
                funding.push(&mut regions, (Region::In, Vec::new()))?;
            }
            let lower_only = window.is_some_and(open);
            let mut next = Vec::new();
            for branch in branches {
                for (part, constraints) in &regions {
                    let mut base = branch.copied(funding)?;
                    funding.extend(&mut base.guard, copy_guard(constraints, funding)?)?;
                    // FR-1034: an open-window `until` keeps its newest
                    // instance, which implies the older ones; a run that keeps
                    // it pending at a position holding its right operand
                    // fulfils it. Every instance it superseded is then
                    // discharged on a time-divergent run (EN-6's divergence
                    // set), as its left operand holds at every later
                    // position and the right one infinitely often.
                    if until && lower_only && *part != Region::After {
                        let mut witness = base.copied(funding)?;
                        funding.push(&mut witness.now, left)?;
                        funding.push(&mut witness.now, right)?;
                        funding.include(&mut witness.kept, node)?;
                        funding.include(&mut witness.pending, node)?;
                        funding.include(&mut witness.witnessed, node)?;
                        funding.push(&mut next, witness)?;
                    }
                    match (until, part) {
                        (true, Region::After) => {}
                        (true, Region::Before) => {
                            let mut keep = base;
                            funding.push(&mut keep.now, left)?;
                            funding.include(&mut keep.kept, node)?;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                        (true, Region::In) => {
                            let mut discharge = base.copied(funding)?;
                            funding.push(&mut discharge.now, right)?;
                            funding.include(&mut discharge.discharged, node)?;
                            funding.push(&mut next, discharge)?;
                            let mut keep = base;
                            funding.push(&mut keep.now, left)?;
                            funding.include(&mut keep.kept, node)?;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                        (false, Region::After) => funding.push(&mut next, base)?,
                        (false, before_or_in) => {
                            if *before_or_in == Region::In {
                                funding.push(&mut base.now, right)?;
                            }
                            let mut escape = base.copied(funding)?;
                            funding.push(&mut escape.now, left)?;
                            funding.push(&mut next, escape)?;
                            let mut keep = base;
                            funding.include(&mut keep.kept, node)?;
                            funding.include(&mut keep.pending, node)?;
                            funding.push(&mut next, keep)?;
                        }
                    }
                }
            }
            branches = next;
        }
        // The pending blocks, oldest first.
        for (node, slots) in &config.blocks {
            funding.work(1)?;
            let node = *node;
            let (left, right, window, until, base) = self.blocked(node, funding)?;
            for &slot in slots {
                let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
                let mut next = Vec::new();
                for branch in branches {
                    let keep = |mut branch: Branch| {
                        funding.keep_slot(&mut branch.blocks, node, slot)?;
                        Ok::<_, TimedClaimError>(branch)
                    };
                    if until {
                        // Alive while its first start's window lasts; it
                        // may be discharged where its last start's window
                        // has begun.
                        let mut alive = branch;
                        funding.extend(&mut alive.guard, upper_ok(window, first, funding)?)?;
                        let mut discharge = alive.copied(funding)?;
                        funding.extend(&mut discharge.guard, lower_ok(window, last, funding)?)?;
                        push_now(&mut discharge, right, funding)?;
                        funding.push(&mut next, discharge)?;
                        push_now(&mut alive, left, funding)?;
                        funding.push(&mut next, keep(alive)?)?;
                    } else {
                        let before = lower_fail(window, first, funding)?;
                        let mut inside = lower_ok(window, first, funding)?;
                        funding.extend(&mut inside, upper_ok(window, last, funding)?)?;
                        for (guard, holds) in before
                            .map(|guard| (guard, false))
                            .into_iter()
                            .chain([(inside, true)])
                        {
                            let mut base = branch.copied(funding)?;
                            funding.extend(&mut base.guard, guard)?;
                            if holds {
                                push_now(&mut base, right, funding)?;
                            }
                            let mut escape = base.copied(funding)?;
                            push_now(&mut escape, left, funding)?;
                            funding.push(&mut next, escape)?;
                            funding.push(&mut next, keep(base)?)?;
                        }
                        // Past every start's window: done.
                        let mut after = branch;
                        funding.extend(&mut after.guard, lower_ok(window, first, funding)?)?;
                        funding.extend(&mut after.guard, upper_fail(window, last, funding)?)?;
                        funding.push(&mut next, after)?;
                    }
                }
                branches = next;
            }
        }
        // The formulas the position must satisfy.
        let mut done = Vec::new();
        while let Some(mut branch) = branches.pop() {
            funding.work(1)?;
            let Some(node) = branch.now.pop() else {
                funding.push(&mut done, branch)?;
                continue;
            };
            match self.nodes.get(node) {
                Some(Node::Const(true)) => funding.push(&mut branches, branch)?,
                Some(Node::Const(false)) | None => {}
                Some(Node::Lit { atom, positive }) => {
                    if letter.holds(Atom::new(*atom)?) == *positive {
                        funding.push(&mut branches, branch)?;
                    }
                }
                Some(Node::Past { tracker, positive }) => {
                    if case.values.get(*tracker).copied() == Some(*positive) {
                        funding.push(&mut branches, branch)?;
                    }
                }
                Some(Node::And(left, right)) => {
                    funding.push(&mut branch.now, *left)?;
                    funding.push(&mut branch.now, *right)?;
                    funding.push(&mut branches, branch)?;
                }
                Some(Node::Or(left, right)) => {
                    let mut other = branch.copied(funding)?;
                    funding.push(&mut branch.now, *left)?;
                    funding.push(&mut other.now, *right)?;
                    funding.push(&mut branches, branch)?;
                    funding.push(&mut branches, other)?;
                }
                Some(Node::Until { left, .. } | Node::Release { left, .. })
                    if matches!(self.shape_funded(node, funding)?, Shape::Blocks(_)) =>
                {
                    // A block-shaped start, once per position.
                    if !funding.include(&mut branch.started, node)? {
                        funding.push(&mut branches, branch)?;
                        continue;
                    }
                    let left = *left;
                    let (_, _, window, until, base) = self.blocked(node, funding)?;
                    let Shape::Blocks(capacity) = self.shape_funded(node, funding)? else {
                        continue;
                    };
                    let slots = funding.slots(&branch.blocks, node)?;
                    // A start's window misses 0, so it reads nothing now.
                    if !until {
                        let mut escape = branch.copied(funding)?;
                        funding.push(&mut escape.now, left)?;
                        funding.push(&mut branches, escape)?;
                    } else {
                        funding.push(&mut branch.now, left)?;
                    }
                    let newest = slots
                        .last()
                        .map(|slot| (base + 2 * slot, base + 2 * slot + 1));
                    let free = free_slot(slots, capacity, funding)?;
                    let mut fresh = branch.copied(funding)?;
                    if let Some((first, last)) = newest {
                        let mut join = branch;
                        let overlap = if until {
                            joins(window, first, funding)?
                        } else {
                            meets(window, last, true, funding)?
                        };
                        funding.push(&mut join.guard, overlap)?;
                        funding.include(&mut join.resets, last)?;
                        funding.push(&mut branches, join)?;
                        if !until {
                            funding.push(&mut fresh.guard, meets(window, last, false, funding)?)?;
                        }
                    }
                    if let Some(slot) = free {
                        funding.keep_slot(&mut fresh.blocks, node, slot)?;
                        funding.include(&mut fresh.resets, base + 2 * slot)?;
                        funding.include(&mut fresh.resets, base + 2 * slot + 1)?;
                        funding.push(&mut branches, fresh)?;
                    }
                }
                Some(Node::Until {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(Window::contains_zero) {
                        let mut now = branch.copied(funding)?;
                        funding.push(&mut now.now, *right)?;
                        funding.push(&mut branches, now)?;
                    }
                    funding.push(&mut branch.now, *left)?;
                    // With an upper end from a closed 0 the older instance
                    // implies the one started now; with no upper end the one
                    // started now implies the older (FR-1034), so it is kept
                    // and its clock reset.
                    let newest = window.as_ref().is_some_and(open);
                    if newest || !funding.contains(&branch.pending, node)? {
                        funding.include(&mut branch.pending, node)?;
                        if let Some(clock) = self.clock_funded(node, funding)? {
                            funding.include(&mut branch.resets, clock)?;
                        }
                    }
                    funding.push(&mut branches, branch)?;
                }
                Some(Node::Release {
                    left,
                    right,
                    window,
                }) => {
                    if window.as_ref().is_none_or(Window::contains_zero) {
                        funding.push(&mut branch.now, *right)?;
                    }
                    let mut escape = branch.copied(funding)?;
                    funding.push(&mut escape.now, *left)?;
                    funding.push(&mut branches, escape)?;
                    // With an upper end the instance started now implies an
                    // older one; with no upper end the older implies it
                    // (FR-1034), so the older keeps its clock.
                    let oldest = window.as_ref().is_some_and(open);
                    if !(oldest && funding.contains(&branch.pending, node)?) {
                        if let Some(clock) = self.clock_funded(node, funding)? {
                            funding.include(&mut branch.resets, clock)?;
                        }
                    }
                    funding.include(&mut branch.pending, node)?;
                    funding.push(&mut branches, branch)?;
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
        funding: Funding<'_, '_>,
    ) -> Result<(usize, usize, &Window, bool, usize), TimedClaimError> {
        let broken = AutomatonError::Invariant {
            invariant: "timed-claim-block-has-interval-and-clock",
        };
        let base = self.clock_funded(node, funding)?.ok_or(broken)?;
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
            _ => Err(broken.into()),
        }
    }
}

/// Adds `node` to what the position must satisfy, once.
fn push_now(
    branch: &mut Branch,
    node: usize,
    funding: Funding<'_, '_>,
) -> Result<(), TimedClaimError> {
    if !has_slot(&branch.now, node, funding)? {
        funding.push(&mut branch.now, node)?;
    }
    Ok(())
}

/// A block-shaped tracker's cases at a position: from its blocks
/// `previous` (none when its guard failed now), each block before its
/// window (kept), in it (kept, the tracker holds) or past it (dropped);
/// then a witness now joins the newest block when their windows meet, or
/// begins a new one. Each case is the past case extended, the blocks after
/// the position and the tracker's value.
fn witness_blocks(
    window: &Window,
    base: usize,
    capacity: usize,
    previous: &[usize],
    witness: bool,
    case: PastCase,
    funding: Funding<'_, '_>,
) -> Result<Vec<(PastCase, Vec<usize>, bool)>, TimedClaimError> {
    let mut partial = Vec::new();
    funding.push(&mut partial, (case, Vec::new(), false))?;
    for &slot in previous {
        funding.work(1)?;
        let (first, last) = (base + 2 * slot, base + 2 * slot + 1);
        let mut next = Vec::new();
        for (case, slots, value) in partial {
            if let Some(guard) = lower_fail(window, first, funding)? {
                let mut before = (case.copied(funding)?, funding.copy(&slots)?, value);
                funding.extend(&mut before.0.guard, guard)?;
                funding.push(&mut before.1, slot)?;
                funding.push(&mut next, before)?;
            }
            let mut inside = (case.copied(funding)?, funding.copy(&slots)?, true);
            funding.extend(&mut inside.0.guard, lower_ok(window, first, funding)?)?;
            funding.extend(&mut inside.0.guard, upper_ok(window, last, funding)?)?;
            funding.push(&mut inside.1, slot)?;
            funding.push(&mut next, inside)?;
            let mut after = (case, slots, value);
            funding.extend(&mut after.0.guard, lower_ok(window, first, funding)?)?;
            funding.extend(&mut after.0.guard, upper_fail(window, last, funding)?)?;
            funding.push(&mut next, after)?;
        }
        partial = next;
    }
    if !witness {
        return Ok(partial);
    }
    let mut found = Vec::new();
    for (case, slots, value) in partial {
        let mut fresh = (case.copied(funding)?, funding.copy(&slots)?, value);
        if let Some(&newest) = slots.last() {
            let last = base + 2 * newest + 1;
            let mut join = (case, slots, value);
            funding.push(&mut join.0.guard, meets(window, last, true, funding)?)?;
            funding.include(&mut join.0.resets, last)?;
            funding.push(&mut found, join)?;
            funding.push(&mut fresh.0.guard, meets(window, last, false, funding)?)?;
        }
        if let Some(slot) = free_slot(&fresh.1, capacity, funding)? {
            funding.push(&mut fresh.1, slot)?;
            funding.include(&mut fresh.0.resets, base + 2 * slot)?;
            funding.include(&mut fresh.0.resets, base + 2 * slot + 1)?;
            funding.push(&mut found, fresh)?;
        }
    }
    Ok(found)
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
    window: &Window,
    clock: usize,
    read: OpenRead,
    funding: Funding<'_, '_>,
) -> Result<Vec<PastCase>, TimedClaimError> {
    let mut case = case;
    if read.held {
        funding.push(&mut case.values, true)?;
        funding.push(&mut case.seen, true)?;
        funding.push(&mut case.held, true)?;
        let mut found = Vec::new();
        funding.push(&mut found, case)?;
        return Ok(found);
    }
    if read.previous && read.guard {
        let mut found = Vec::new();
        for (inside, part) in [(false, Region::Before), (true, Region::In)] {
            let Some(constraints) = region(window, clock, part, funding)? else {
                continue;
            };
            let mut case = case.copied(funding)?;
            funding.extend(&mut case.guard, constraints)?;
            funding.push(&mut case.values, inside)?;
            funding.push(&mut case.seen, true)?;
            funding.push(&mut case.held, inside && read.settles)?;
            funding.push(&mut found, case)?;
        }
        return Ok(found);
    }
    if read.witness {
        funding.push(&mut case.values, window.contains_zero())?;
        funding.push(&mut case.seen, true)?;
        funding.push(&mut case.held, false)?;
        funding.include(&mut case.resets, clock)?;
    } else {
        funding.push(&mut case.values, false)?;
        funding.push(&mut case.seen, false)?;
        funding.push(&mut case.held, false)?;
    }
    let mut found = Vec::new();
    funding.push(&mut found, case)?;
    Ok(found)
}

/// Whether a conjunction of single-clock constraints has a solution.
fn satisfiable(
    guard: &[PlaceConstraint],
    funding: Funding<'_, '_>,
) -> Result<bool, TimedClaimError> {
    let zero = zero();
    let order = |a: &Rational, b: &Rational| {
        a.compare_with_funding(b, &mut |request| funding.event(request))
            .map_err(TimedClaimError::from)
    };
    let mut constraints = guard.iter().peekable();
    while let Some(first) = constraints.peek() {
        funding.work(1)?;
        let place = first.place();
        let mut lower = (&zero, false);
        let mut upper: Option<(&Rational, bool)> = None;
        while let Some(test) = constraints.peek() {
            funding.work(1)?;
            if test.place() != place {
                break;
            }
            let value = test.bound();
            if matches!(
                test.op(),
                ClockOp::Greater | ClockOp::GreaterOrEqual | ClockOp::Equal
            ) {
                let opened = test.op() == ClockOp::Greater;
                let relation = order(value, lower.0)?;
                if relation.is_gt() || relation.is_eq() && opened {
                    lower = (value, opened);
                }
            }
            if matches!(
                test.op(),
                ClockOp::Less | ClockOp::LessOrEqual | ClockOp::Equal
            ) {
                let opened = test.op() == ClockOp::Less;
                let replace = match upper {
                    None => true,
                    Some((current, was_open)) => {
                        let relation = order(value, current)?;
                        relation.is_lt() || relation.is_eq() && !was_open
                    }
                };
                if replace {
                    upper = Some((value, opened));
                }
            }
            constraints.next();
        }
        if let Some((upper, opened)) = upper {
            let relation = order(lower.0, upper)?;
            if relation.is_gt() || relation.is_eq() && (opened || lower.1) {
                return Ok(false);
            }
        }
    }
    Ok(true)
}

/// A past formula's value at the position, the trackers before it valued.
///
/// `and` and `or` short-circuit: an operand the left one decides is not
/// read, so a fault in it is not raised.
#[cfg(any(test, feature = "test-support"))]
fn past_value(expr: &PastExpr, letter: Letter, values: &[bool]) -> Result<bool, AutomatonError> {
    past_value_funded(expr, letter, values, Funding::ordinary()).map_err(ordinary_error)
}

fn past_value_funded(
    expr: &PastExpr,
    letter: Letter,
    values: &[bool],
    funding: Funding<'_, '_>,
) -> Result<bool, TimedClaimError> {
    funding.walk(
        &mut PastValue {
            letter,
            values,
            funding,
        },
        expr,
    )
}

/// The connective of an open [`PastValue`] node.
#[derive(Clone, Copy)]
enum Connective {
    Not,
    And,
    Or,
}

/// [`past_value_funded`] on the same explicit heap walk used for lowering.
struct PastValue<'v, 'a, 'm> {
    letter: Letter,
    values: &'v [bool],
    funding: Funding<'a, 'm>,
}

impl<'e> Fold for PastValue<'e, '_, '_> {
    type Node = &'e PastExpr;
    type Frame = Connective;
    type Out = bool;
    type Err = TimedClaimError;

    fn enter(
        &mut self,
        expr: &'e PastExpr,
        kids: &mut Kids<'_, '_, &'e PastExpr>,
    ) -> Result<Entered<Connective, bool>, TimedClaimError> {
        self.funding.work(1)?;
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
    ) -> Result<Flow, TimedClaimError> {
        self.funding.work(1)?;
        Ok(match (*connective, *child) {
            (Connective::And, false) | (Connective::Or, true) => Flow::Skip,
            _ => Flow::Continue,
        })
    }

    fn exit(&mut self, connective: Connective, kids: &mut [bool]) -> Result<bool, TimedClaimError> {
        self.funding.work(1)?;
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
#[allow(dead_code, reason = "test-support builds use only the oracle hooks")]
mod tests {
    use super::*;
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
    impl Lowering<'_, '_, '_> {
        /// `id` (negated when `!positive`) in negation normal form; `many`
        /// when the negation starts it at many positions, `deep` when a future
        /// operator lies above it.
        fn lower_recursive(
            &mut self,
            id: FormulaNodeId,
            positive: bool,
            many: bool,
            deep: bool,
        ) -> Result<usize, TimedClaimError> {
            let form = self.form(id)?.clone();
            Ok(match form {
                FormulaNode::Constant(value) => self.add(Node::Const(value == positive))?,
                FormulaNode::Holds => {
                    let atom = self.atom(id)?;
                    self.add(Node::Lit { atom, positive })?
                }
                FormulaNode::Aggregate => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-no-aggregate",
                    }
                    .into())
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
                    })?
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
                    })?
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
                    })?
                }
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => {
                    let window = window_funded(interval.as_ref(), Funding::ordinary())?;
                    match operator {
                        UnaryTemporal::Eventually | UnaryTemporal::Always => {
                            // `eventually` is `true until`; `always` is
                            // `false release`; negation swaps them.
                            let eventually = (operator == UnaryTemporal::Eventually) == positive;
                            let shape = future_shape_funded(
                                window.as_ref(),
                                many,
                                eventually,
                                Funding::ordinary(),
                            )?;
                            // An `until`'s right operand is read once per
                            // instance; a `release`'s at many positions.
                            let operand =
                                self.lower_recursive(operand, positive, many || !eventually, true)?;
                            let left = self.add(Node::Const(eventually))?;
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
                            )?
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
                            })?
                        }
                    }
                }
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => {
                    let window = window_funded(interval.as_ref(), Funding::ordinary())?;
                    match operator {
                        BinaryTemporal::Until | BinaryTemporal::Release => {
                            let until = (operator == BinaryTemporal::Until) == positive;
                            let shape = future_shape_funded(
                                window.as_ref(),
                                many,
                                until,
                                Funding::ordinary(),
                            )?;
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
                            )?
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
                            })?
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
        ) -> Result<PastExpr, TimedClaimError> {
            let form = self.form(id)?.clone();
            Ok(match form {
                FormulaNode::Constant(value) => PastExpr::Const(value),
                FormulaNode::Holds => PastExpr::Lit(self.atom(id)?),
                FormulaNode::Aggregate => {
                    return Err(AutomatonError::Invariant {
                        invariant: "timed-claim-no-aggregate",
                    }
                    .into())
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
                    let window = window_funded(interval.as_ref(), Funding::ordinary())?;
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
                            return Err(AutomatonError::PastOverFuture.into())
                        }
                    }
                }
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => {
                    let window = window_funded(interval.as_ref(), Funding::ordinary())?;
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
                            return Err(AutomatonError::PastOverFuture.into())
                        }
                    }
                }
            })
        }
    }

    /// Recursive value oracle for the hand-written past-expression evaluator.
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

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    /// Result category for a test-support comparison with the recursive claim oracle.
    pub enum ClaimOracleOutcome {
        /// The checked clause lowers and constructs a timed claim.
        Accepted,
        /// The checker-built formula is rejected for putting past under future.
        PastOverFuture,
        /// The checker-built formula repeats a punctual interval.
        RepeatedPunctualInterval,
    }

    fn lowering(formula: &CheckedFormula) -> Lowering<'_, 'static, 'static> {
        Lowering {
            formula,
            funding: Funding::ordinary(),
            atoms: formula
                .nodes()
                .iter()
                .enumerate()
                .filter(|(_, node)| matches!(node, FormulaNode::Holds))
                .filter_map(|(index, _)| formula.node_id(index))
                .collect(),
            nodes: Vec::new(),
            index: BTreeMap::new(),
            metered_index: Vec::new(),
            trackers: Vec::new(),
            shapes: Vec::new(),
        }
    }

    fn built(lowering: &Lowering<'_, '_, '_>) -> String {
        format!(
            "{:?} {:?} {:?} {:?}",
            lowering.nodes, lowering.index, lowering.trackers, lowering.shapes
        )
    }

    /// Compare iterative claim lowering with its recursive oracle for a checked clause.
    pub fn compare_claim_oracle(
        clause: &CheckedTemporalClause,
        seed: u64,
        deep: bool,
    ) -> ClaimOracleOutcome {
        let formula = clause.formula();
        let depth = if deep {
            NestingDepth::Deep
        } else {
            NestingDepth::Shallow
        };
        let mut walked = lowering(formula);
        let mut oracle = lowering(formula);
        let got = walked.lower(
            formula.root(),
            Polarity::Negative,
            OccurrenceCount::One,
            depth,
        );
        let expected = oracle.lower_recursive(
            formula.root(),
            false,
            false,
            matches!(depth, NestingDepth::Deep),
        );
        assert_eq!(got, expected, "lowering result for checker-built formula");
        assert_eq!(built(&walked), built(&oracle), "lowering state");

        let outcome = match TimedClaim::new(clause, 1 << 20) {
            Ok(_) => ClaimOracleOutcome::Accepted,
            Err(AutomatonError::PastOverFuture) => ClaimOracleOutcome::PastOverFuture,
            Err(AutomatonError::RepeatedPunctualInterval) => {
                ClaimOracleOutcome::RepeatedPunctualInterval
            }
            Err(error) => panic!("unexpected checker-built timed-claim result: {error:?}"),
        };
        let mut rng = Rng(seed);
        if outcome == ClaimOracleOutcome::Accepted {
            let mut walked = lowering(formula);
            let mut oracle = lowering(formula);
            let got = walked.past(formula.root(), false);
            let expected = oracle.past_recursive(formula.root(), false);
            assert_eq!(
                format!("{got:?}"),
                format!("{expected:?}"),
                "past expression"
            );
            assert_eq!(built(&walked), built(&oracle), "past lowering state");
            let got = got.expect("accepted past-only formula lowers");
            let expected = expected.expect("accepted past-only oracle lowers");
            let letter =
                Letter::from_bits(u64::try_from(rng.below(1 << 12)).expect("small letter bits"));
            let tracker_values = (0..walked.trackers.len())
                .map(|_| rng.flip())
                .collect::<Vec<_>>();
            assert_eq!(
                past_value(&got, letter, &tracker_values),
                past_value_recursive(&expected, letter, &tracker_values),
                "past expression value"
            );
        }
        outcome
    }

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
    #[test]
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
    #[test]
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
    #[test]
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

#[cfg(feature = "test-support")]
pub use tests::{compare_claim_oracle, ClaimOracleOutcome};
