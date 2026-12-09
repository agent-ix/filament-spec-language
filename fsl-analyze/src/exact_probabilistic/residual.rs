// SPDX-License-Identifier: AGPL-3.0-or-later
//! The producer's FR-196 timed window monitor: the `["window",residual]`
//! key of "Timed window monitor key" and the tail value of "Idle tail of a
//! timed window monitor" (FR-204 "Form shapes", FSpec FR-416 "Pointwise
//! meaning").
//!
//! Written from the spec text. The checker has its own monitor, normal form,
//! encoder, reader and tail (`fsl-replay`, `document/timed/residual.rs`); this
//! file shares no function with it and names no checker function (FR-921
//! item 7, FR-1051). The two meet only in the key bytes, which the hand
//! vectors of `testdata/timed/window_residual_bytes.json` and
//! `window_words.json` pin on each side.
//!
//! Times are in scaled units: every interval end is an integer after the
//! FR-196 LCD scale, and an obligation clock lies in a region like a model
//! clock. Its place is an integer part and a fraction class, the 1-based rank
//! of its fraction among every nonzero fraction of the key, model clocks
//! included (0 for a zero fraction). An obligation never saturates: past its
//! upper end it becomes a constant.

use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use filament_exact::{Integer, Rational};
use filament_walk::drop_children;
use fsl_foundation::walk::{
    debug_tree, fold as fold_tree, DebugField, DebugNode, Entered, Flow, Fold, Kids,
};
use fsl_replay::ClockPlace;
use num_bigint::BigInt;
use num_integer::Integer as _;
use serde_json::{json, Value};

use super::region::Region;

/// The kind of an interval operator in negation normal form.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Kind {
    Eventually,
    Always,
    Until,
    Release,
}

impl Kind {
    fn spelling(self) -> &'static str {
        match self {
            Self::Eventually => "eventually",
            Self::Always => "always",
            Self::Until => "until",
            Self::Release => "release",
        }
    }

    fn of(spelling: &str) -> Option<Self> {
        match spelling {
            "eventually" => Some(Self::Eventually),
            "always" => Some(Self::Always),
            "until" => Some(Self::Until),
            "release" => Some(Self::Release),
            _ => None,
        }
    }

    /// An `eventually` or `until` is met by a position; an `always` or
    /// `release` is broken by one.
    fn is_existential(self) -> bool {
        matches!(self, Self::Eventually | Self::Until)
    }
}

/// An interval in scaled units.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Window {
    pub(super) lower: u64,
    pub(super) lower_closed: bool,
    pub(super) upper: u64,
    pub(super) upper_closed: bool,
}

impl Window {
    /// A closed interval `[lower, upper]`.
    #[cfg(test)]
    pub(super) fn closed(lower: u64, upper: u64) -> Self {
        Self {
            lower,
            lower_closed: true,
            upper,
            upper_closed: true,
        }
    }

    /// Whether an elapsed time at `place` lies in the interval.
    fn contains(self, place: Place) -> bool {
        let above_lower = if self.lower_closed {
            place.integer >= self.lower
        } else {
            place.integer > self.lower || (place.integer == self.lower && place.class > 0)
        };
        let below_upper = if self.upper_closed {
            place.integer < self.upper || (place.integer == self.upper && place.class == 0)
        } else {
            place.integer < self.upper
        };
        above_lower && below_upper
    }

    /// Whether an elapsed time at `place` has passed the upper end, so no
    /// later position lies in the interval.
    fn passed(self, place: Place) -> bool {
        if self.upper_closed {
            place.integer > self.upper || (place.integer == self.upper && place.class > 0)
        } else {
            place.integer >= self.upper
        }
    }

    /// The region cap of the obligation clock: one above the upper end, so
    /// that saturation is the first region past it.
    fn cap(self) -> u64 {
        self.upper.saturating_add(1)
    }
}

/// The checked formula as its nodes give it, before negation normal form;
/// the product maps the checked formula's nodes onto it one to one.
///
/// Its nesting is the formula's, so it is as deep as the claim's author wrote
/// it. `Clone`, `Debug` and `Drop` walk it on a heap stack, so a source of any
/// depth uses a small fixed native stack; `Debug` writes the text the derived
/// form would.
pub(super) enum Source {
    Constant(bool),
    /// A state predicate; `clocked` when it reads a clock atom.
    Atom {
        atom: usize,
        clocked: bool,
    },
    Not(Box<Source>),
    And(Box<Source>, Box<Source>),
    Or(Box<Source>, Box<Source>),
    Implies(Box<Source>, Box<Source>),
    Eventually(Window, Box<Source>),
    Always(Window, Box<Source>),
    Until(Window, Box<Source>, Box<Source>),
}

/// How a [`Source`] node is rebuilt over its operands' copies.
#[derive(Clone, Copy)]
enum SourceOp {
    Not,
    And,
    Or,
    Implies,
    Eventually(Window),
    Always(Window),
    Until(Window),
}

impl Source {
    /// The operator of a compound node and its operands in order; `None` for
    /// a leaf.
    fn compound(&self) -> Option<(SourceOp, &Self, Option<&Self>)> {
        match self {
            Self::Not(operand) => Some((SourceOp::Not, operand, None)),
            Self::And(left, right) => Some((SourceOp::And, left, Some(right))),
            Self::Or(left, right) => Some((SourceOp::Or, left, Some(right))),
            Self::Implies(left, right) => Some((SourceOp::Implies, left, Some(right))),
            Self::Eventually(window, operand) => {
                Some((SourceOp::Eventually(*window), operand, None))
            }
            Self::Always(window, operand) => Some((SourceOp::Always(*window), operand, None)),
            Self::Until(window, left, right) => Some((SourceOp::Until(*window), left, Some(right))),
            Self::Constant(_) | Self::Atom { .. } => None,
        }
    }
}

/// The copy [`Source::clone`] builds, bottom-up.
struct SourceCopy<'s>(std::marker::PhantomData<&'s Source>);

impl<'s> Fold for SourceCopy<'s> {
    type Node = &'s Source;
    type Frame = SourceOp;
    type Out = Source;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        source: &'s Source,
        kids: &mut Kids<'_, '_, &'s Source>,
    ) -> Result<Entered<SourceOp, Source>, Self::Err> {
        Ok(match source.compound() {
            Some((op, first, second)) => {
                kids.push(first);
                kids.extend(second);
                Entered::Open(op)
            }
            None => Entered::Done(match source {
                Source::Atom { atom, clocked } => Source::Atom {
                    atom: *atom,
                    clocked: *clocked,
                },
                Source::Constant(value) => Source::Constant(*value),
                _ => unreachable!("a node with no operand is a constant or an atom"),
            }),
        })
    }

    fn exit(&mut self, op: SourceOp, kids: &mut [Source]) -> Result<Source, Self::Err> {
        let mut take =
            |at: usize| Box::new(std::mem::replace(&mut kids[at], Source::Constant(false)));
        Ok(match op {
            SourceOp::Not => Source::Not(take(0)),
            SourceOp::And => Source::And(take(0), take(1)),
            SourceOp::Or => Source::Or(take(0), take(1)),
            SourceOp::Implies => Source::Implies(take(0), take(1)),
            SourceOp::Eventually(window) => Source::Eventually(window, take(0)),
            SourceOp::Always(window) => Source::Always(window, take(0)),
            SourceOp::Until(window) => Source::Until(window, take(0), take(1)),
        })
    }
}

impl Clone for Source {
    fn clone(&self) -> Self {
        let Ok(copy) = fold_tree(&mut SourceCopy(std::marker::PhantomData), self);
        copy
    }
}

impl std::fmt::Debug for Source {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, self, |source| match source {
            Self::Constant(value) => DebugNode::tuple("Constant", [DebugField::Value(value)]),
            Self::Atom { atom, clocked } => DebugNode::record(
                "Atom",
                [
                    ("atom", DebugField::Value(atom)),
                    ("clocked", DebugField::Value(clocked)),
                ],
            ),
            Self::Not(operand) => DebugNode::tuple("Not", [DebugField::Node(&**operand)]),
            Self::And(left, right) => DebugNode::tuple(
                "And",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Or(left, right) => DebugNode::tuple(
                "Or",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Implies(left, right) => DebugNode::tuple(
                "Implies",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Eventually(window, operand) => DebugNode::tuple(
                "Eventually",
                [DebugField::Value(window), DebugField::Node(&**operand)],
            ),
            Self::Always(window, operand) => DebugNode::tuple(
                "Always",
                [DebugField::Value(window), DebugField::Node(&**operand)],
            ),
            Self::Until(window, left, right) => DebugNode::tuple(
                "Until",
                [
                    DebugField::Value(window),
                    DebugField::Node(&**left),
                    DebugField::Node(&**right),
                ],
            ),
        })
    }
}

impl Drop for Source {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |source, out| {
            let mut take = |child: &mut Box<Self>| {
                out.push(std::mem::replace(&mut **child, Self::Constant(false)));
            };
            match source {
                Self::Constant(_) | Self::Atom { .. } => {}
                Self::Not(operand) | Self::Eventually(_, operand) | Self::Always(_, operand) => {
                    take(operand);
                }
                Self::And(left, right)
                | Self::Or(left, right)
                | Self::Implies(left, right)
                | Self::Until(_, left, right) => {
                    take(left);
                    take(right);
                }
            }
        });
    }
}

/// A formula in negation normal form; interval operators are named by their
/// occurrence. `Clone`, `Debug` and `Drop` walk it on a heap stack, as
/// [`Source`]'s do.
pub(super) enum Nnf {
    Constant(bool),
    Atom {
        atom: usize,
        clocked: bool,
        negated: bool,
    },
    And(Box<Nnf>, Box<Nnf>),
    Or(Box<Nnf>, Box<Nnf>),
    Operator(usize),
}

impl Nnf {
    /// The connective of a compound node and its operands; `None` for a leaf.
    fn connective(&self) -> Option<(bool, &Self, &Self)> {
        match self {
            Self::And(left, right) => Some((true, left, right)),
            Self::Or(left, right) => Some((false, left, right)),
            Self::Constant(_) | Self::Atom { .. } | Self::Operator(_) => None,
        }
    }

    /// A node with no operand, copied.
    fn leaf(&self) -> Self {
        match self {
            Self::Constant(value) => Self::Constant(*value),
            Self::Atom {
                atom,
                clocked,
                negated,
            } => Self::Atom {
                atom: *atom,
                clocked: *clocked,
                negated: *negated,
            },
            Self::Operator(occurrence) => Self::Operator(*occurrence),
            Self::And(..) | Self::Or(..) => unreachable!("a connective has operands"),
        }
    }
}

/// The copy [`Nnf::clone`] builds, bottom-up; the frame is whether the node
/// is a conjunction.
struct NnfCopy<'n>(std::marker::PhantomData<&'n Nnf>);

impl<'n> Fold for NnfCopy<'n> {
    type Node = &'n Nnf;
    type Frame = bool;
    type Out = Nnf;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'n Nnf,
        kids: &mut Kids<'_, '_, &'n Nnf>,
    ) -> Result<Entered<bool, Nnf>, Self::Err> {
        Ok(match node.connective() {
            Some((conjunction, left, right)) => {
                kids.extend([left, right]);
                Entered::Open(conjunction)
            }
            None => Entered::Done(node.leaf()),
        })
    }

    fn exit(&mut self, conjunction: bool, kids: &mut [Nnf]) -> Result<Nnf, Self::Err> {
        let left = Box::new(std::mem::replace(&mut kids[0], Nnf::Constant(false)));
        let right = Box::new(std::mem::replace(&mut kids[1], Nnf::Constant(false)));
        Ok(if conjunction {
            Nnf::And(left, right)
        } else {
            Nnf::Or(left, right)
        })
    }
}

impl Clone for Nnf {
    fn clone(&self) -> Self {
        let Ok(copy) = fold_tree(&mut NnfCopy(std::marker::PhantomData), self);
        copy
    }
}

impl std::fmt::Debug for Nnf {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, self, |node| match node {
            Self::Constant(value) => DebugNode::tuple("Constant", [DebugField::Value(value)]),
            Self::Atom {
                atom,
                clocked,
                negated,
            } => DebugNode::record(
                "Atom",
                [
                    ("atom", DebugField::Value(atom)),
                    ("clocked", DebugField::Value(clocked)),
                    ("negated", DebugField::Value(negated)),
                ],
            ),
            Self::And(left, right) => DebugNode::tuple(
                "And",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Or(left, right) => DebugNode::tuple(
                "Or",
                [DebugField::Node(&**left), DebugField::Node(&**right)],
            ),
            Self::Operator(occurrence) => {
                DebugNode::tuple("Operator", [DebugField::Value(occurrence)])
            }
        })
    }
}

impl Drop for Nnf {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |node, out| {
            if let Self::And(left, right) | Self::Or(left, right) = node {
                out.push(std::mem::replace(&mut **left, Self::Constant(false)));
                out.push(std::mem::replace(&mut **right, Self::Constant(false)));
            }
        });
    }
}

/// One interval operator occurrence in negation normal form.
#[derive(Clone, Debug)]
pub(super) struct Operator {
    pub(super) kind: Kind,
    pub(super) window: Window,
    /// The left operand of an `until` or `release`.
    pub(super) left: Option<Nnf>,
    /// The operand of `eventually` or `always`, the right operand of `until`
    /// or `release`.
    pub(super) body: Nnf,
}

/// The claim's formula in negation normal form with its operator table.
#[derive(Clone, Debug)]
pub(super) struct Formula {
    root: Nnf,
    /// By occurrence: the zero-based pre-order index among the interval
    /// operator nodes of the formula as written.
    operators: Vec<Operator>,
}

impl Formula {
    /// Negation normal form of `source` (FR-196 "Formula"): `not` pushed to
    /// the atoms, `implies` as `(not p) or q`, each operator keeping the
    /// pre-order index it has in `source`.
    #[implements("FR-204-AC-21")]
    pub(super) fn of(source: &Source) -> Self {
        let mut operators = Vec::new();
        let root = nnf(source, false, &mut operators);
        let operators = operators
            .into_iter()
            .map(|operator| operator.expect("every reserved occurrence is filled"))
            .collect();
        Self { root, operators }
    }

    fn operator(&self, occurrence: u64) -> Option<&Operator> {
        usize::try_from(occurrence)
            .ok()
            .and_then(|index| self.operators.get(index))
    }

    /// FR-196 "Fragment F": no clock atom, and no interval operator in the
    /// left operand of an `until` or `release`.
    pub(super) fn in_fragment(&self) -> bool {
        !has_clock_atom(&self.root, self)
            && self.operators.iter().all(|operator| {
                operator
                    .left
                    .as_ref()
                    .is_none_or(|left| !has_operator(left))
            })
    }

    /// FR-196's `H`: the largest sum of upper ends along a root-to-leaf chain.
    fn horizon(&self) -> u64 {
        chain_sum(&self.root, self)
    }
}

/// [`Formula::of`]'s walk on an explicit heap stack, so a source of any depth
/// is read in constant native stack. An interval operator reserves its
/// occurrence on entry, so the occurrences keep the source's pre-order, and
/// fills it on exit.
struct ToNnf<'o, 's> {
    sources: std::marker::PhantomData<&'s Source>,
    operators: &'o mut Vec<Option<Operator>>,
}

/// What a [`Source`] node becomes over its operands' normal forms.
enum Build {
    /// The operand's own form (a negation moves to its operand).
    Same,
    Join {
        conjunction: bool,
    },
    Interval {
        occurrence: usize,
        kind: Kind,
        window: Window,
        has_left: bool,
    },
}

impl<'s> Fold for ToNnf<'_, 's> {
    /// A source node and whether an odd number of `not` encloses it.
    type Node = (&'s Source, bool);
    type Frame = Build;
    type Out = Nnf;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        (source, negated): (&'s Source, bool),
        kids: &mut Kids<'_, '_, (&'s Source, bool)>,
    ) -> Result<Entered<Build, Nnf>, Self::Err> {
        let build = match source {
            Source::Constant(value) => return Ok(Entered::Done(Nnf::Constant(*value != negated))),
            Source::Atom { atom, clocked } => {
                return Ok(Entered::Done(Nnf::Atom {
                    atom: *atom,
                    clocked: *clocked,
                    negated,
                }))
            }
            Source::Not(operand) => {
                kids.push((operand, !negated));
                Build::Same
            }
            Source::And(left, right) | Source::Or(left, right) => {
                kids.extend([(&**left, negated), (&**right, negated)]);
                Build::Join {
                    conjunction: matches!(source, Source::And(..)) != negated,
                }
            }
            Source::Implies(left, right) => {
                // `p implies q` is `(not p) or q`; its negation `p and not q`.
                kids.extend([(&**left, !negated), (&**right, negated)]);
                Build::Join {
                    conjunction: negated,
                }
            }
            Source::Eventually(window, body) | Source::Always(window, body) => {
                let occurrence = self.operators.len();
                self.operators.push(None);
                kids.push((body, negated));
                let eventually = matches!(source, Source::Eventually(..));
                Build::Interval {
                    occurrence,
                    kind: if eventually != negated {
                        Kind::Eventually
                    } else {
                        Kind::Always
                    },
                    window: *window,
                    has_left: false,
                }
            }
            Source::Until(window, left, right) => {
                let occurrence = self.operators.len();
                self.operators.push(None);
                kids.extend([(&**left, negated), (&**right, negated)]);
                Build::Interval {
                    occurrence,
                    kind: if negated { Kind::Release } else { Kind::Until },
                    window: *window,
                    has_left: true,
                }
            }
        };
        Ok(Entered::Open(build))
    }

    fn exit(&mut self, build: Build, kids: &mut [Nnf]) -> Result<Nnf, Self::Err> {
        let mut take = |at: usize| std::mem::replace(&mut kids[at], Nnf::Constant(false));
        Ok(match build {
            Build::Same => take(0),
            Build::Join { conjunction } => {
                let (left, right) = (Box::new(take(0)), Box::new(take(1)));
                if conjunction {
                    Nnf::And(left, right)
                } else {
                    Nnf::Or(left, right)
                }
            }
            Build::Interval {
                occurrence,
                kind,
                window,
                has_left,
            } => {
                let left = has_left.then(|| take(0));
                let body = take(usize::from(has_left));
                self.operators[occurrence] = Some(Operator {
                    kind,
                    window,
                    left,
                    body,
                });
                Nnf::Operator(occurrence)
            }
        })
    }
}

fn nnf(source: &Source, negated: bool, operators: &mut Vec<Option<Operator>>) -> Nnf {
    let Ok(form) = fold_tree(
        &mut ToNnf {
            sources: std::marker::PhantomData,
            operators,
        },
        (source, negated),
    );
    form
}

/// What a read of the normal form joins at an open node.
#[derive(Clone, Copy)]
enum Join<'f> {
    And,
    Or,
    /// An interval operator: its left operand (if any) then its body.
    Operator(&'f Operator),
}

/// Name the operands of `node` for a read of the normal form, left operand
/// first, and say how they join; `None` for a leaf. A read follows an
/// `Operator` node into its operator's operands.
fn operands<'f>(
    formula: &'f Formula,
    node: &'f Nnf,
    kids: &mut Kids<'_, '_, &'f Nnf>,
) -> Option<Join<'f>> {
    match node {
        Nnf::And(left, right) => {
            kids.extend([&**left, &**right]);
            Some(Join::And)
        }
        Nnf::Or(left, right) => {
            kids.extend([&**left, &**right]);
            Some(Join::Or)
        }
        Nnf::Operator(occurrence) => {
            let operator = &formula.operators[*occurrence];
            kids.extend(operator.left.as_ref());
            kids.push(&operator.body);
            Some(Join::Operator(operator))
        }
        Nnf::Constant(_) | Nnf::Atom { .. } => None,
    }
}

fn has_operator(node: &Nnf) -> bool {
    // An operator node is found before any operand is read, so no operator
    // table is needed: a connective is searched through its operands only.
    let mut pending = vec![node];
    while let Some(node) = pending.pop() {
        match node {
            Nnf::Constant(_) | Nnf::Atom { .. } => {}
            Nnf::And(left, right) | Nnf::Or(left, right) => pending.extend([&**right, &**left]),
            Nnf::Operator(_) => return true,
        }
    }
    false
}

/// [`has_clock_atom`] on a heap stack: the first clocked atom ends the read.
struct ClockAtom<'f>(&'f Formula);

impl<'f> Fold for ClockAtom<'f> {
    type Node = &'f Nnf;
    type Frame = ();
    type Out = bool;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'f Nnf,
        kids: &mut Kids<'_, '_, &'f Nnf>,
    ) -> Result<Entered<(), bool>, Self::Err> {
        Ok(match operands(self.0, node, kids) {
            Some(_) => Entered::Open(()),
            None => Entered::Done(matches!(node, Nnf::Atom { clocked: true, .. })),
        })
    }

    fn after_child(&mut self, (): &mut (), child: &bool) -> Result<Flow, Self::Err> {
        Ok(if *child { Flow::Skip } else { Flow::Continue })
    }

    fn exit(&mut self, (): (), kids: &mut [bool]) -> Result<bool, Self::Err> {
        Ok(kids.iter().any(|clocked| *clocked))
    }
}

fn has_clock_atom(node: &Nnf, formula: &Formula) -> bool {
    let Ok(found) = fold_tree(&mut ClockAtom(formula), node);
    found
}

/// [`chain_sum`] on a heap stack.
struct ChainSum<'f>(&'f Formula);

impl<'f> Fold for ChainSum<'f> {
    type Node = &'f Nnf;
    type Frame = u64;
    type Out = u64;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'f Nnf,
        kids: &mut Kids<'_, '_, &'f Nnf>,
    ) -> Result<Entered<u64, u64>, Self::Err> {
        Ok(match operands(self.0, node, kids) {
            Some(Join::Operator(operator)) => Entered::Open(operator.window.upper),
            Some(_) => Entered::Open(0),
            None => Entered::Done(0),
        })
    }

    fn exit(&mut self, upper: u64, kids: &mut [u64]) -> Result<u64, Self::Err> {
        Ok(upper.saturating_add(kids.iter().copied().max().unwrap_or(0)))
    }
}

fn chain_sum(node: &Nnf, formula: &Formula) -> u64 {
    let Ok(sum) = fold_tree(&mut ChainSum(formula), node);
    sum
}

/// Where an obligation clock lies: its integer part and fraction class.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Place {
    pub(super) integer: u64,
    /// 0 for a zero fraction; otherwise the 1-based rank of the fraction.
    pub(super) class: u32,
}

impl Place {
    const ZERO: Self = Self {
        integer: 0,
        class: 0,
    };
}

/// One pending obligation. `tag` is carried unchanged and never read by the
/// monitor: the product uses `()`, the word tests the start time.
#[derive(Clone, Debug)]
pub(super) struct Obligation<T> {
    pub(super) kind: Kind,
    pub(super) occurrence: u64,
    pub(super) place: Place,
    #[cfg_attr(
        not(test),
        allow(dead_code, reason = "only the word tests read the start time they tag")
    )]
    pub(super) tag: T,
}

/// A residual (FR-196 "Residual").
///
/// Its nesting is the formula's, so a residual started from a deep formula is
/// as deep. `Clone`, `Debug` and `Drop` (through [`Operands`]) walk it on a
/// heap stack, and so do its consumers, so a residual of any depth uses a
/// small fixed native stack; `Debug` writes the text the derived form would.
///
/// The limit is the `serde_json::Value` of [`encode`] and [`monitor_key`]:
/// it is built from a heap stack, but its own `Clone`, `Drop`, `PartialEq`
/// and `Hash` recurse, so a `Value` of a deep residual is not stack-safe
/// (QSL-3996).
pub(super) enum Residual<T> {
    Accept,
    Reject,
    Pending(Obligation<T>),
    And(Operands<T>),
    Or(Operands<T>),
}

/// The operands of a connective. Its `Drop` moves every nested residual onto
/// a heap stack, so a residual drops without recursion. (A `serde_json::Value`
/// built from a residual by [`encode`] is a separate value and does not.)
pub(super) struct Operands<T>(Vec<Residual<T>>);

impl<T> From<Vec<Residual<T>>> for Operands<T> {
    fn from(operands: Vec<Residual<T>>) -> Self {
        Self(operands)
    }
}

impl<T> Operands<T> {
    /// The operands, handed over.
    fn into_vec(mut self) -> Vec<Residual<T>> {
        std::mem::take(&mut self.0)
    }
}

impl<T> Drop for Operands<T> {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        if self.0.is_empty() {
            return;
        }
        let mut root = Residual::And(Operands(std::mem::take(&mut self.0)));
        drop_children(&mut root, |node, out| {
            if let Residual::And(operands) | Residual::Or(operands) = node {
                out.append(&mut operands.0);
            }
        });
    }
}

/// A finished child taken out of a fold's result list, leaving a constant.
fn taken<T>(kid: &mut Residual<T>) -> Residual<T> {
    std::mem::replace(kid, Residual::Accept)
}

/// The copy [`Residual::clone`] builds, bottom-up; the frame is whether the
/// node is a conjunction.
struct ResidualCopy<'r, T>(std::marker::PhantomData<&'r T>);

impl<'r, T: Clone> Fold for ResidualCopy<'r, T> {
    type Node = &'r Residual<T>;
    type Frame = bool;
    type Out = Residual<T>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'r Residual<T>,
        kids: &mut Kids<'_, '_, &'r Residual<T>>,
    ) -> Result<Entered<bool, Residual<T>>, Self::Err> {
        Ok(match node {
            Residual::Accept => Entered::Done(Residual::Accept),
            Residual::Reject => Entered::Done(Residual::Reject),
            Residual::Pending(obligation) => Entered::Done(Residual::Pending(obligation.clone())),
            Residual::And(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open(true)
            }
            Residual::Or(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open(false)
            }
        })
    }

    fn exit(
        &mut self,
        conjunction: bool,
        kids: &mut [Residual<T>],
    ) -> Result<Residual<T>, Self::Err> {
        let operands = Operands(kids.iter_mut().map(taken).collect());
        Ok(if conjunction {
            Residual::And(operands)
        } else {
            Residual::Or(operands)
        })
    }
}

impl<T: Clone> Clone for Residual<T> {
    fn clone(&self) -> Self {
        let Ok(copy) = fold_tree(&mut ResidualCopy(std::marker::PhantomData), self);
        copy
    }
}

impl<T: std::fmt::Debug> std::fmt::Debug for Residual<T> {
    /// The derived form, written from a heap stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, self, |node| match node {
            Self::Accept => DebugNode::unit("Accept"),
            Self::Reject => DebugNode::unit("Reject"),
            Self::Pending(obligation) => {
                DebugNode::tuple("Pending", [DebugField::Value(obligation)])
            }
            Self::And(operands) => {
                DebugNode::tuple("And", [DebugField::Nodes(operands.0.iter().collect())])
            }
            Self::Or(operands) => {
                DebugNode::tuple("Or", [DebugField::Nodes(operands.0.iter().collect())])
            }
        })
    }
}

impl<T> Residual<T> {
    pub(super) fn constant(value: bool) -> Self {
        if value {
            Self::Accept
        } else {
            Self::Reject
        }
    }

    /// The residual's value when it is `["accept"]` or `["reject"]`.
    pub(super) fn decided(&self) -> Option<bool> {
        match self {
            Self::Accept => Some(true),
            Self::Reject => Some(false),
            _ => None,
        }
    }

    /// Every pending obligation, in order, found on a heap stack.
    pub(super) fn obligations<'r>(&'r self, found: &mut Vec<&'r Obligation<T>>) {
        let mut pending = vec![self];
        while let Some(node) = pending.pop() {
            match node {
                Self::Accept | Self::Reject => {}
                Self::Pending(obligation) => found.push(obligation),
                Self::And(operands) | Self::Or(operands) => pending.extend(operands.0.iter().rev()),
            }
        }
    }

    fn map_obligations(self, change: &mut dyn FnMut(Obligation<T>) -> Self) -> Self {
        let Ok(mapped) = fold_tree(&mut MapObligations { change }, self);
        mapped
    }
}

/// [`Residual::map_obligations`] on a heap stack: each obligation is replaced
/// by what `change` gives, in order, and the connectives are rebuilt over
/// their operands' results.
struct MapObligations<'c, T> {
    change: &'c mut dyn FnMut(Obligation<T>) -> Residual<T>,
}

impl<T> Fold for MapObligations<'_, T> {
    type Node = Residual<T>;
    type Frame = bool;
    type Out = Residual<T>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Residual<T>,
        kids: &mut Kids<'_, '_, Residual<T>>,
    ) -> Result<Entered<bool, Residual<T>>, Self::Err> {
        Ok(match node {
            Residual::Pending(obligation) => Entered::Done((self.change)(obligation)),
            Residual::And(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(true)
            }
            Residual::Or(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(false)
            }
            constant => Entered::Done(constant),
        })
    }

    fn exit(
        &mut self,
        conjunction: bool,
        kids: &mut [Residual<T>],
    ) -> Result<Residual<T>, Self::Err> {
        let operands = Operands(kids.iter_mut().map(taken).collect());
        Ok(if conjunction {
            Residual::And(operands)
        } else {
            Residual::Or(operands)
        })
    }
}

// --- Start and read (FR-196 "Start at a position", "Read a position") -----

/// `S(node)` at a position whose atoms are `letter`; a new obligation starts
/// at elapsed 0 with `fresh` and is read at once.
///
/// `S` and `R` call each other once per nested interval operator, so both run
/// on one heap stack ([`Begin`]) and a formula of any depth uses a small
/// fixed native stack.
#[implements("FR-204-AC-21")]
fn start<T: Clone>(
    formula: &Formula,
    node: &Nnf,
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    begin(formula, Task::Start(node), letter, fresh)
}

/// `R` of one obligation at a position.
#[implements("FR-204-AC-21")]
fn read_obligation<T: Clone>(
    formula: &Formula,
    obligation: Obligation<T>,
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    begin(formula, Task::Read(obligation), letter, fresh)
}

fn begin<'a, T: Clone>(
    formula: &'a Formula,
    task: Task<'a, T>,
    letter: &'a dyn Fn(usize) -> bool,
    fresh: &'a T,
) -> Residual<T> {
    let Ok(residual) = fold_tree(
        &mut Begin {
            formula,
            letter,
            fresh,
        },
        task,
    );
    residual
}

/// One step of [`Begin`]: `S` of a node or `R` of an obligation.
enum Task<'a, T> {
    Start(&'a Nnf),
    Read(Obligation<T>),
}

/// What [`Begin`] joins at an open node.
enum Joined<T> {
    /// An `and` or an `or` (`true` for `and`) of its two operands' starts.
    Connective(bool),
    /// An obligation read: `inside` says the body was started, `left` the
    /// left operand was.
    Operator {
        kind: Kind,
        inside: bool,
        left: bool,
        obligation: Obligation<T>,
    },
}

struct Begin<'a, T> {
    formula: &'a Formula,
    letter: &'a dyn Fn(usize) -> bool,
    fresh: &'a T,
}

impl<'a, T: Clone> Begin<'a, T> {
    fn read(
        &self,
        obligation: Obligation<T>,
        kids: &mut Kids<'_, '_, Task<'a, T>>,
    ) -> Entered<Joined<T>, Residual<T>> {
        let Some(operator) = self.formula.operator(obligation.occurrence) else {
            // A reader admits no unknown occurrence; keep it pending.
            return Entered::Done(Residual::Pending(obligation));
        };
        let inside = operator.window.contains(obligation.place);
        let left = matches!(operator.kind, Kind::Until | Kind::Release) && operator.left.is_some();
        // The body is started before the left operand, as `S` and `R` did.
        if inside {
            kids.push(Task::Start(&operator.body));
        }
        if let (true, Some(node)) = (left, operator.left.as_ref()) {
            kids.push(Task::Start(node));
        }
        Entered::Open(Joined::Operator {
            kind: operator.kind,
            inside,
            left,
            obligation,
        })
    }
}

impl<'a, T: Clone> Fold for Begin<'a, T> {
    type Node = Task<'a, T>;
    type Frame = Joined<T>;
    type Out = Residual<T>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        task: Task<'a, T>,
        kids: &mut Kids<'_, '_, Task<'a, T>>,
    ) -> Result<Entered<Joined<T>, Residual<T>>, Self::Err> {
        let node = match task {
            Task::Read(obligation) => return Ok(self.read(obligation, kids)),
            Task::Start(node) => node,
        };
        Ok(match node {
            Nnf::Constant(value) => Entered::Done(Residual::constant(*value)),
            Nnf::Atom { atom, negated, .. } => {
                Entered::Done(Residual::constant((self.letter)(*atom) != *negated))
            }
            Nnf::And(left, right) => {
                kids.extend([Task::Start(left), Task::Start(right)]);
                Entered::Open(Joined::Connective(true))
            }
            Nnf::Or(left, right) => {
                kids.extend([Task::Start(left), Task::Start(right)]);
                Entered::Open(Joined::Connective(false))
            }
            Nnf::Operator(occurrence) => {
                let operator = &self.formula.operators[*occurrence];
                let obligation = Obligation {
                    kind: operator.kind,
                    occurrence: u64::try_from(*occurrence).unwrap_or(u64::MAX),
                    place: Place::ZERO,
                    tag: self.fresh.clone(),
                };
                self.read(obligation, kids)
            }
        })
    }

    fn exit(
        &mut self,
        join: Joined<T>,
        kids: &mut [Residual<T>],
    ) -> Result<Residual<T>, Self::Err> {
        let mut kids = kids.iter_mut().map(taken);
        Ok(match join {
            Joined::Connective(conjunction) => {
                let operands = Operands(kids.collect());
                if conjunction {
                    Residual::And(operands)
                } else {
                    Residual::Or(operands)
                }
            }
            Joined::Operator {
                kind,
                inside,
                left,
                obligation,
            } => {
                let body = inside.then(|| kids.next().expect("the body was started"));
                let left = if left {
                    kids.next().expect("the left operand was started")
                } else {
                    Residual::Accept
                };
                let met = |otherwise: bool| body.unwrap_or_else(|| Residual::constant(otherwise));
                let pending = Residual::Pending(obligation);
                let pair = |first: Residual<T>, second: Residual<T>| Operands(vec![first, second]);
                match kind {
                    Kind::Eventually => Residual::Or(pair(met(false), pending)),
                    Kind::Always => Residual::And(pair(met(true), pending)),
                    Kind::Until => {
                        Residual::Or(pair(met(false), Residual::And(pair(left, pending))))
                    }
                    Kind::Release => {
                        Residual::And(pair(met(true), Residual::Or(pair(left, pending))))
                    }
                }
            }
        })
    }
}

/// The residual at position zero of an `on origin` claim: `S` of the whole
/// formula, normalized with the model clocks' places.
#[implements("FR-204-AC-21")]
pub(super) fn initial<T: Clone>(
    formula: &Formula,
    model: &mut [ClockPlace],
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    let residual = start(formula, &formula.root, letter, fresh);
    normalize(model, residual)
}

/// Read one position: `R` once on every obligation present before the read,
/// then normalize.
#[implements("FR-204-AC-21")]
pub(super) fn read<T: Clone>(
    formula: &Formula,
    model: &mut [ClockPlace],
    residual: Residual<T>,
    letter: &dyn Fn(usize) -> bool,
    fresh: &T,
) -> Residual<T> {
    let residual = residual
        .map_obligations(&mut |obligation| read_obligation(formula, obligation, letter, fresh));
    normalize(model, residual)
}

// --- Delay and expiry (FR-196 "Delay") ------------------------------------

/// Move every obligation clock to the place `moved` gives it, turn each
/// obligation past its upper end into its constant, and normalize.
#[implements("FR-204-AC-21")]
pub(super) fn advance<T: Clone>(
    formula: &Formula,
    model: &mut [ClockPlace],
    residual: Residual<T>,
    moved: &mut dyn FnMut(&Obligation<T>) -> Place,
) -> Residual<T> {
    let residual = residual.map_obligations(&mut |mut obligation| {
        obligation.place = moved(&obligation);
        match formula.operator(obligation.occurrence) {
            Some(operator) if operator.window.passed(obligation.place) => {
                Residual::constant(!operator.kind.is_existential())
            }
            _ => Residual::Pending(obligation),
        }
    });
    normalize(model, residual)
}

/// The obligation clocks as region clocks after the model clocks: one clock
/// per distinct place and cap, so that equal clocks move together.
pub(super) fn region_clocks<T>(
    formula: &Formula,
    model_caps: &[u64],
    model: &[ClockPlace],
    residual: &Residual<T>,
) -> Option<(Region, Vec<(Place, u64)>)> {
    let mut found = Vec::new();
    residual.obligations(&mut found);
    let mut clocks: Vec<(Place, u64)> = Vec::new();
    for obligation in found {
        let cap = formula.operator(obligation.occurrence)?.window.cap();
        if !clocks.contains(&(obligation.place, cap)) {
            clocks.push((obligation.place, cap));
        }
    }
    let mut caps = model_caps.to_vec();
    let mut places = model.to_vec();
    for (place, cap) in &clocks {
        caps.push(*cap);
        places.push(if place.class == 0 {
            ClockPlace::Integer(place.integer)
        } else {
            ClockPlace::Open {
                integer: place.integer,
                class: place.class,
            }
        });
    }
    Some((Region::of(&caps, &places)?, clocks))
}

/// The key a positive delay first reaches: the region time successor of the
/// model and obligation clocks together (FR-922), then expiry.
#[implements("FR-204-AC-21")]
pub(super) fn successor<T: Clone>(
    formula: &Formula,
    model_caps: &[u64],
    model: &[ClockPlace],
    residual: Residual<T>,
) -> Option<(Vec<ClockPlace>, Residual<T>)> {
    let (region, clocks) = region_clocks(formula, model_caps, model, &residual)?;
    let after = region.successor().places();
    Some(at_region(formula, model_caps, &after, residual, &clocks))
}

/// Move the monitor to a selected class of its joint clock region.
#[implements("FR-204-AC-21")]
pub(super) fn at_region<T: Clone>(
    formula: &Formula,
    model_caps: &[u64],
    after: &[ClockPlace],
    residual: Residual<T>,
    clocks: &[(Place, u64)],
) -> (Vec<ClockPlace>, Residual<T>) {
    // A model clock past its largest constant `cap - 1` is saturated whatever
    // its fraction (FR-920 "Keys"); the region's successor passes through the
    // open interval below the cap first.
    let mut next_model: Vec<ClockPlace> = after[..model_caps.len()]
        .iter()
        .zip(model_caps)
        .map(|(place, cap)| match place {
            ClockPlace::Open { integer, .. } if integer.saturating_add(1) >= *cap => {
                ClockPlace::Saturated
            }
            other => *other,
        })
        .collect();
    let moved: BTreeMap<(u64, u32, u64), Place> = clocks
        .iter()
        .zip(&after[model_caps.len()..])
        .map(|((place, cap), next)| {
            let next = match *next {
                ClockPlace::Integer(integer) => Place { integer, class: 0 },
                ClockPlace::Open { integer, class } => Place { integer, class },
                // Saturated: past the upper end.
                ClockPlace::Saturated => Place {
                    integer: *cap,
                    class: 0,
                },
            };
            ((place.integer, place.class, *cap), next)
        })
        .collect();
    let residual = advance(formula, &mut next_model, residual, &mut |obligation| {
        let cap = formula
            .operator(obligation.occurrence)
            .map_or(0, |operator| operator.window.cap());
        moved
            .get(&(obligation.place.integer, obligation.place.class, cap))
            .copied()
            .unwrap_or(obligation.place)
    });
    (next_model, residual)
}

/// Whether a positive delay can stay inside the region: no unsaturated
/// clock, model or obligation, is at an integer.
fn region_is_open<T>(model: &[ClockPlace], residual: &Residual<T>) -> bool {
    let mut found = Vec::new();
    residual.obligations(&mut found);
    model
        .iter()
        .all(|place| !matches!(place, ClockPlace::Integer(_)))
        && found.iter().all(|obligation| obligation.place.class > 0)
}

/// The run ends at a time-lock with time frozen (FSpec FR-416 "How claims
/// read a time-lock"): a pending `eventually` or `until` is never met, a
/// pending `always` or `release` holds.
#[implements("FR-204-AC-21")]
pub(super) fn time_lock_value<T>(residual: &Residual<T>) -> bool {
    let Ok(value) = fold_tree(&mut TimeLock(std::marker::PhantomData), residual);
    value
}

/// [`time_lock_value`] on a heap stack; the frame is whether the node is a
/// conjunction.
struct TimeLock<'r, T>(std::marker::PhantomData<&'r T>);

impl<'r, T> Fold for TimeLock<'r, T> {
    type Node = &'r Residual<T>;
    type Frame = bool;
    type Out = bool;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'r Residual<T>,
        kids: &mut Kids<'_, '_, &'r Residual<T>>,
    ) -> Result<Entered<bool, bool>, Self::Err> {
        Ok(match node {
            Residual::Accept => Entered::Done(true),
            Residual::Reject => Entered::Done(false),
            Residual::Pending(obligation) => Entered::Done(!obligation.kind.is_existential()),
            Residual::And(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open(true)
            }
            Residual::Or(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open(false)
            }
        })
    }

    fn exit(&mut self, conjunction: bool, kids: &mut [bool]) -> Result<bool, Self::Err> {
        Ok(if conjunction {
            kids.iter().all(|kid| *kid)
        } else {
            kids.iter().any(|kid| *kid)
        })
    }
}

// --- Normal form, encoding and the clock count ----------------------------

/// The canonical JCS bytes of a key member.
fn jcs(value: &Value) -> Vec<u8> {
    filament_canonical::to_vec(value, filament_canonical::Limits::new(u64::MAX))
        .expect("a residual member is a finite JSON array of strings")
}

/// The residual's member value (`["window", this]` is the monitor key),
/// built from a heap stack. The `Value` itself is not stack-safe to drop,
/// copy or compare when deep; a caller that holds a deep residual uses
/// [`encode_bytes`], or hands the value on to a consumer that does not copy it
/// and drops it with `filament_canonical::drop_value` (QSL-3996).
/// [`monitor_key`] holds the same limits.
pub(super) fn encode<T>(residual: &Residual<T>) -> Value {
    let Ok(member) = fold_tree(&mut EncodeMember(std::marker::PhantomData), residual);
    member
}

/// [`encode`]'s walk; the frame is the connective's head.
struct EncodeMember<'r, T>(std::marker::PhantomData<&'r T>);

impl<'r, T> Fold for EncodeMember<'r, T> {
    type Node = &'r Residual<T>;
    type Frame = &'static str;
    type Out = Value;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'r Residual<T>,
        kids: &mut Kids<'_, '_, &'r Residual<T>>,
    ) -> Result<Entered<&'static str, Value>, Self::Err> {
        Ok(match node {
            Residual::Accept => Entered::Done(json!(["accept"])),
            Residual::Reject => Entered::Done(json!(["reject"])),
            Residual::Pending(obligation) => Entered::Done(json!([
                obligation.kind.spelling(),
                obligation.occurrence.to_string(),
                obligation.place.integer.to_string(),
                obligation.place.class.to_string()
            ])),
            Residual::And(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open("and")
            }
            Residual::Or(operands) => {
                kids.extend(operands.0.iter());
                Entered::Open("or")
            }
        })
    }

    fn exit(&mut self, head: &'static str, kids: &mut [Value]) -> Result<Value, Self::Err> {
        let mut members = vec![json!(head)];
        members.extend(kids.iter_mut().map(Value::take));
        Ok(Value::Array(members))
    }
}

/// The residual's JCS bytes, written from a heap stack: an array of strings
/// of the characters a spelling or a decimal has, so none needs escaping.
pub(super) fn encode_bytes<T>(residual: &Residual<T>) -> Vec<u8> {
    EncodedBytes::of(residual).collect()
}

/// A step of [`EncodedBytes`]: a node still to write, or text between nodes.
enum ByteStep<'r, T> {
    Node(&'r Residual<T>),
    Text(&'static [u8]),
}

/// A residual's JCS bytes one at a time, from a heap stack. Two residuals
/// compare in byte order without either being written out whole, so a sort
/// of operands stops at the first byte that differs.
struct EncodedBytes<'r, T> {
    stack: Vec<ByteStep<'r, T>>,
    /// Bytes written but not yet yielded, last first.
    ready: Vec<u8>,
}

impl<'r, T> EncodedBytes<'r, T> {
    fn of(residual: &'r Residual<T>) -> Self {
        Self {
            stack: vec![ByteStep::Node(residual)],
            ready: Vec::new(),
        }
    }

    fn write(&mut self, text: &[u8]) {
        self.ready.extend(text.iter().rev());
    }
}

impl<T> Iterator for EncodedBytes<'_, T> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        loop {
            if let Some(byte) = self.ready.pop() {
                return Some(byte);
            }
            let node = match self.stack.pop()? {
                ByteStep::Text(text) => {
                    self.write(text);
                    continue;
                }
                ByteStep::Node(node) => node,
            };
            match node {
                Residual::Accept => self.write(br#"["accept"]"#),
                Residual::Reject => self.write(br#"["reject"]"#),
                Residual::Pending(obligation) => {
                    let text = format!(
                        r#"["{}","{}","{}","{}"]"#,
                        obligation.kind.spelling(),
                        obligation.occurrence,
                        obligation.place.integer,
                        obligation.place.class
                    );
                    self.write(text.as_bytes());
                }
                Residual::And(operands) | Residual::Or(operands) => {
                    self.write(if matches!(node, Residual::And(_)) {
                        br#"["and""#
                    } else {
                        br#"["or""#
                    });
                    self.stack.push(ByteStep::Text(b"]"));
                    for operand in operands.0.iter().rev() {
                        self.stack.push(ByteStep::Node(operand));
                        self.stack.push(ByteStep::Text(b","));
                    }
                }
            }
        }
    }
}

/// The bytes of a key member that is an array of strings, one at a time,
/// from a heap stack: the JCS form of every member [`read_member`] accepts.
struct MemberBytes<'v> {
    stack: Vec<MemberStep<'v>>,
    ready: Vec<u8>,
}

enum MemberStep<'v> {
    Node(&'v Value),
    Text(&'static [u8]),
}

impl<'v> MemberBytes<'v> {
    fn of(member: &'v Value) -> Self {
        Self {
            stack: vec![MemberStep::Node(member)],
            ready: Vec::new(),
        }
    }
}

impl Iterator for MemberBytes<'_> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        loop {
            if let Some(byte) = self.ready.pop() {
                return Some(byte);
            }
            match self.stack.pop()? {
                MemberStep::Text(text) => self.ready.extend(text.iter().rev()),
                MemberStep::Node(Value::String(text)) => {
                    self.ready.push(b'"');
                    self.ready.extend(text.bytes().rev());
                    self.ready.push(b'"');
                }
                MemberStep::Node(Value::Array(members)) => {
                    self.ready.push(b'[');
                    self.stack.push(MemberStep::Text(b"]"));
                    for (at, member) in members.iter().enumerate().rev() {
                        self.stack.push(MemberStep::Node(member));
                        if at > 0 {
                            self.stack.push(MemberStep::Text(b","));
                        }
                    }
                }
                MemberStep::Node(other) => {
                    self.ready.extend(other.to_string().bytes().rev());
                }
            }
        }
    }
}

/// A residual `levels` deep with two obligations left at every level: an
/// `and` or `or` (alternating) over an `always` obligation (occurrence 0) and
/// the level below, which ends in an `eventually` obligation (occurrence 1).
/// Unsorted, the level below comes first and every third level repeats the
/// obligation; sorted, the obligation comes first, once. The test seam of
/// QSL-3996 keys it through the digital builder.
#[cfg(any(test, feature = "test-support"))]
pub(super) fn pending_chain(levels: usize, sorted: bool) -> Residual<()> {
    let obligation = || {
        Residual::Pending(Obligation {
            kind: Kind::Always,
            occurrence: 0,
            place: Place::ZERO,
            tag: (),
        })
    };
    let mut chain = Residual::Pending(Obligation {
        kind: Kind::Eventually,
        occurrence: 1,
        place: Place::ZERO,
        tag: (),
    });
    for level in 0..levels {
        let operands = if sorted {
            vec![obligation(), chain]
        } else if level % 3 == 0 {
            vec![chain, obligation(), obligation()]
        } else {
            vec![chain, obligation()]
        };
        chain = if level % 2 == 0 {
            Residual::Or(Operands(operands))
        } else {
            Residual::And(Operands(operands))
        };
    }
    chain
}

/// The bytes of `["window", residual]`, written from a heap stack.
#[cfg(feature = "test-support")]
pub(super) fn monitor_key_bytes<T>(residual: &Residual<T>) -> Vec<u8> {
    let mut bytes = b"[\"window\",".to_vec();
    bytes.extend(encode_bytes(residual));
    bytes.push(b']');
    bytes
}

/// The monitor key member, `["window", residual]`.
pub(super) fn monitor_key<T>(residual: &Residual<T>) -> Value {
    Value::Array(vec![json!("window"), encode(residual)])
}

/// Flatten, fold constants, remove duplicate operands, sort them on their
/// JCS bytes and replace a one-operand connective by its operand, bottom up.
fn shape<T>(residual: Residual<T>) -> Residual<T> {
    let Ok(shaped) = fold_tree(&mut Shape(std::marker::PhantomData), residual);
    shaped
}

/// [`shape`] on a heap stack; the frame is whether the node is a conjunction.
struct Shape<T>(std::marker::PhantomData<T>);

impl<T> Fold for Shape<T> {
    type Node = Residual<T>;
    type Frame = bool;
    type Out = Residual<T>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Residual<T>,
        kids: &mut Kids<'_, '_, Residual<T>>,
    ) -> Result<Entered<bool, Residual<T>>, Self::Err> {
        Ok(match node {
            Residual::And(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(true)
            }
            Residual::Or(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(false)
            }
            leaf => Entered::Done(leaf),
        })
    }

    /// An operand that decides the connective leaves the rest unread.
    fn after_child(
        &mut self,
        conjunction: &mut bool,
        operand: &Residual<T>,
    ) -> Result<Flow, Self::Err> {
        Ok(if operand.decided() == Some(!*conjunction) {
            Flow::Skip
        } else {
            Flow::Continue
        })
    }

    fn exit(
        &mut self,
        conjunction: bool,
        kids: &mut [Residual<T>],
    ) -> Result<Residual<T>, Self::Err> {
        // `and` drops accept and is absorbed by reject; `or` the dual.
        let (unit, absorbing) = (conjunction, !conjunction);
        let mut flat = Vec::new();
        for operand in kids.iter_mut().map(taken) {
            match operand {
                Residual::And(inner) if conjunction => flat.extend(inner.into_vec()),
                Residual::Or(inner) if !conjunction => flat.extend(inner.into_vec()),
                other => match other.decided() {
                    Some(value) if value == absorbing => return Ok(Residual::constant(absorbing)),
                    Some(value) if value == unit => {}
                    _ => flat.push(other),
                },
            }
        }
        // Fewer than two operands need no sort or duplicate check.
        if flat.len() < 2 {
            return Ok(flat.pop().unwrap_or_else(|| Residual::constant(unit)));
        }
        // Sorted and deduplicated on the operands' bytes, compared as they
        // are written, so no operand's bytes are kept or written whole.
        let mut operands = flat;
        operands.sort_by(|left, right| EncodedBytes::of(left).cmp(EncodedBytes::of(right)));
        operands.dedup_by(|later, earlier| EncodedBytes::of(later).eq(EncodedBytes::of(earlier)));
        Ok(match operands.len() {
            1 => operands.pop().expect("one operand"),
            _ if conjunction => Residual::And(Operands(operands)),
            _ => Residual::Or(Operands(operands)),
        })
    }
}

/// Renumber the fraction classes of the model clocks and the obligations
/// together to `1..=K` with no gap, keeping their order.
fn compact<T>(model: &mut [ClockPlace], residual: Residual<T>) -> Residual<T> {
    let mut found = Vec::new();
    residual.obligations(&mut found);
    let mut classes: BTreeSet<u32> = found
        .iter()
        .map(|obligation| obligation.place.class)
        .collect();
    for place in model.iter() {
        if let ClockPlace::Open { class, .. } = place {
            classes.insert(*class);
        }
    }
    classes.remove(&0);
    let rank: BTreeMap<u32, u32> = classes.into_iter().zip(1_u32..).collect();
    for place in model.iter_mut() {
        if let ClockPlace::Open { class, .. } = place {
            *class = rank[&*class];
        }
    }
    residual.map_obligations(&mut |mut obligation| {
        if obligation.place.class > 0 {
            obligation.place.class = rank[&obligation.place.class];
        }
        Residual::Pending(obligation)
    })
}

/// The FR-196 normal form, with the model clocks' classes compacted together
/// with the obligations'. The classes are compacted before the final sort,
/// since byte order is not numeric order (`"10"` sorts before `"9"`).
#[implements("FR-196-AC-19")]
pub(super) fn normalize<T>(model: &mut [ClockPlace], residual: Residual<T>) -> Residual<T> {
    let survivors = shape(residual);
    shape(compact(model, survivors))
}

/// The clocks a state of this monitor holds: the model clocks plus one per
/// distinct obligation (FR-922 "The clock count is the model's clocks plus
/// the obligation clocks the claim adds").
pub(super) fn clock_count<T>(model_clocks: usize, residual: &Residual<T>) -> usize {
    let mut found = Vec::new();
    residual.obligations(&mut found);
    let distinct: BTreeSet<Vec<u8>> = found
        .into_iter()
        .map(|obligation| encode_bytes(&Residual::Pending(obligation.clone_untagged())))
        .collect();
    model_clocks.saturating_add(distinct.len())
}

impl<T> Obligation<T> {
    fn clone_untagged(&self) -> Obligation<()> {
        Obligation {
            kind: self.kind,
            occurrence: self.occurrence,
            place: self.place,
            tag: (),
        }
    }
}

// --- The reader -----------------------------------------------------------

/// Why a `["window",residual]` member is refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum KeyRefusal {
    /// Not a nonempty array headed by a string.
    Shape,
    /// The wrong number of members for its head.
    Arity,
    /// Not a canonical nonnegative decimal string.
    Decimal,
    /// An unknown kind, or not the kind of its occurrence.
    Kind,
    /// No interval operator has this occurrence.
    Occurrence,
    /// The obligation's clock is past its upper end.
    Expired,
    /// A constant operand of a connective.
    ConstantOperand,
    /// An `and` operand of an `and`, or an `or` of an `or`.
    NestedConnective,
    /// Operands not strictly ascending in JCS byte order.
    Order,
    /// The fraction classes of the model and obligation clocks are not
    /// `1..=K` without a gap.
    ClassGap,
}

fn decimal<N: std::str::FromStr>(value: &Value) -> Result<N, KeyRefusal> {
    let text = value.as_str().ok_or(KeyRefusal::Decimal)?;
    let canonical = !text.is_empty()
        && text.bytes().all(|byte| byte.is_ascii_digit())
        && (text == "0" || !text.starts_with('0'));
    if !canonical {
        return Err(KeyRefusal::Decimal);
    }
    text.parse().map_err(|_| KeyRefusal::Decimal)
}

/// [`read_member`] on a heap stack: the members are entered in order, and the
/// checks of each operand run when it is finished, before the next is entered.
struct ReadMember<'f, 'v> {
    formula: &'f Formula,
    value: std::marker::PhantomData<&'v Value>,
}

/// An open `and` or `or` member.
struct Connective<'v> {
    conjunction: bool,
    /// The operand members, and how many are finished.
    members: &'v [Value],
    seen: usize,
}

impl<'v> Fold for ReadMember<'_, 'v> {
    type Node = &'v Value;
    type Frame = Connective<'v>;
    type Out = Residual<()>;
    type Err = KeyRefusal;

    fn enter(
        &mut self,
        value: &'v Value,
        kids: &mut Kids<'_, '_, &'v Value>,
    ) -> Result<Entered<Connective<'v>, Residual<()>>, KeyRefusal> {
        let members = value.as_array().ok_or(KeyRefusal::Shape)?;
        let head = members
            .first()
            .and_then(Value::as_str)
            .ok_or(KeyRefusal::Shape)?;
        match head {
            "accept" | "reject" => {
                if members.len() != 1 {
                    return Err(KeyRefusal::Arity);
                }
                Ok(Entered::Done(Residual::constant(head == "accept")))
            }
            "and" | "or" => {
                if members.len() < 3 {
                    return Err(KeyRefusal::Arity);
                }
                kids.extend(&members[1..]);
                Ok(Entered::Open(Connective {
                    conjunction: head == "and",
                    members: &members[1..],
                    seen: 0,
                }))
            }
            kind => {
                if members.len() != 4 {
                    return Err(KeyRefusal::Arity);
                }
                let kind = Kind::of(kind).ok_or(KeyRefusal::Kind)?;
                let occurrence: u64 = decimal(&members[1])?;
                let integer: u64 = decimal(&members[2])?;
                let class: u32 = decimal(&members[3])?;
                let operator = self
                    .formula
                    .operator(occurrence)
                    .ok_or(KeyRefusal::Occurrence)?;
                if operator.kind != kind {
                    return Err(KeyRefusal::Kind);
                }
                let place = Place { integer, class };
                if operator.window.passed(place) {
                    return Err(KeyRefusal::Expired);
                }
                Ok(Entered::Done(Residual::Pending(Obligation {
                    kind,
                    occurrence,
                    place,
                    tag: (),
                })))
            }
        }
    }

    fn after_child(
        &mut self,
        open: &mut Connective<'v>,
        operand: &Residual<()>,
    ) -> Result<Flow, KeyRefusal> {
        match operand {
            Residual::Accept | Residual::Reject => return Err(KeyRefusal::ConstantOperand),
            Residual::And(_) if open.conjunction => return Err(KeyRefusal::NestedConnective),
            Residual::Or(_) if !open.conjunction => return Err(KeyRefusal::NestedConnective),
            _ => {}
        }
        // An accepted operand's member is its JCS form (an array of
        // strings), compared as it is written, so no member is written whole.
        let at = open.seen;
        open.seen += 1;
        if let Some(previous) = at.checked_sub(1).and_then(|at| open.members.get(at)) {
            if MemberBytes::of(previous).cmp(MemberBytes::of(&open.members[at]))
                != std::cmp::Ordering::Less
            {
                return Err(KeyRefusal::Order);
            }
        }
        Ok(Flow::Continue)
    }

    fn exit(
        &mut self,
        open: Connective<'v>,
        kids: &mut [Residual<()>],
    ) -> Result<Residual<()>, KeyRefusal> {
        let operands = Operands(kids.iter_mut().map(taken).collect());
        Ok(if open.conjunction {
            Residual::And(operands)
        } else {
            Residual::Or(operands)
        })
    }
}

fn read_member(formula: &Formula, value: &Value) -> Result<Residual<()>, KeyRefusal> {
    fold_tree(
        &mut ReadMember {
            formula,
            value: std::marker::PhantomData,
        },
        value,
    )
}

/// Read a residual member of a key whose model clocks have the fraction
/// classes `model_classes` (0 for an integer or saturated clock), refusing
/// any member that is not in normal form for `formula`.
pub(super) fn read_key(
    formula: &Formula,
    value: &Value,
    model_classes: &[u32],
) -> Result<Residual<()>, KeyRefusal> {
    let residual = read_member(formula, value)?;
    let mut found = Vec::new();
    residual.obligations(&mut found);
    let classes: BTreeSet<u32> = found
        .iter()
        .map(|obligation| obligation.place.class)
        .chain(model_classes.iter().copied())
        .filter(|class| *class > 0)
        .collect();
    if !classes
        .iter()
        .copied()
        .eq(1..=u32::try_from(classes.len()).unwrap_or(u32::MAX))
    {
        return Err(KeyRefusal::ClassGap);
    }
    Ok(residual)
}

// --- The idle tail (FR-196 "Idle tail of a timed window monitor") ---------

/// The item's own optimization.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Optimization {
    Minimum,
    Maximum,
}

/// Which of FR-196 item 5's stops decided a tail.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TailStop {
    /// (a): a layer holds the target.
    Target,
    /// (b): the next layer is empty.
    Exhausted,
    /// (c): the formula is in F and layer `K` is complete.
    Bound,
}

/// The outcome of one tail search.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TailOutcome {
    /// The tail value, the layer and stop that decided it, and the tail count
    /// of item 6.
    Decided {
        value: bool,
        layer: u64,
        stop: TailStop,
        count: u64,
    },
    /// Stop (d): the count exceeded `limit`; `count` is what was counted.
    Limit { count: u64 },
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Tag {
    Ready,
    Delayed,
}

#[derive(Clone)]
struct TailState {
    tag: Tag,
    model: Vec<ClockPlace>,
    residual: Residual<()>,
}

impl TailState {
    /// The state's key bytes: the discrete state is `q`'s throughout, so the
    /// tail tag, the model clocks and the residual identify it.
    fn key(&self) -> Vec<u8> {
        let model: Vec<Value> = self
            .model
            .iter()
            .map(|place| match place {
                ClockPlace::Integer(integer) => json!([integer.to_string(), "0"]),
                ClockPlace::Open { integer, class } => {
                    json!([integer.to_string(), class.to_string()])
                }
                ClockPlace::Saturated => json!(["saturated"]),
            })
            .collect();
        let tag = match self.tag {
            Tag::Ready => "idle-ready",
            Tag::Delayed => "idle-delayed",
        };
        // The member is written from bytes: a `Value` of a deep residual is not
        // stack-safe to copy or drop (QSL-3996). The bytes are `jcs` of the array.
        let mut key = b"[".to_vec();
        key.extend(jcs(&json!(tag)));
        key.push(b',');
        key.extend(jcs(&Value::Array(model)));
        key.push(b',');
        key.extend(encode_bytes(&self.residual));
        key.push(b']');
        key
    }
}

/// Item 3's tail truth of `node` at `q`'s letter: `None` where it has none.
fn tail_truth(formula: &Formula, node: &Nnf, letter: &dyn Fn(usize) -> bool) -> Option<bool> {
    let Ok(truth) = fold_tree(&mut TailTruth { formula, letter }, node);
    truth
}

/// [`tail_truth`] on a heap stack. An interval operator reads its body only.
struct TailTruth<'f, 'l> {
    formula: &'f Formula,
    letter: &'l dyn Fn(usize) -> bool,
}

/// What [`TailTruth`] joins at an open node.
enum Tail {
    And,
    Or,
    Operator(Kind),
}

impl<'f> Fold for TailTruth<'f, '_> {
    type Node = &'f Nnf;
    type Frame = Tail;
    type Out = Option<bool>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: &'f Nnf,
        kids: &mut Kids<'_, '_, &'f Nnf>,
    ) -> Result<Entered<Tail, Option<bool>>, Self::Err> {
        Ok(match node {
            Nnf::Constant(value) => Entered::Done(Some(*value)),
            Nnf::Atom {
                atom,
                clocked,
                negated,
            } => Entered::Done((!clocked).then(|| (self.letter)(*atom) != *negated)),
            Nnf::And(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Tail::And)
            }
            Nnf::Or(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Tail::Or)
            }
            Nnf::Operator(occurrence) => {
                let operator = &self.formula.operators[*occurrence];
                kids.push(&operator.body);
                Entered::Open(Tail::Operator(operator.kind))
            }
        })
    }

    fn exit(&mut self, tail: Tail, kids: &mut [Option<bool>]) -> Result<Option<bool>, Self::Err> {
        Ok(match tail {
            Tail::And => {
                if kids[0] == Some(false) || kids[1] == Some(false) {
                    Some(false)
                } else if kids[0] == Some(true) && kids[1] == Some(true) {
                    Some(true)
                } else {
                    None
                }
            }
            Tail::Or => {
                if kids[0] == Some(true) || kids[1] == Some(true) {
                    Some(true)
                } else if kids[0] == Some(false) && kids[1] == Some(false) {
                    Some(false)
                } else {
                    None
                }
            }
            Tail::Operator(Kind::Eventually | Kind::Until) => {
                (kids[0] == Some(false)).then_some(false)
            }
            Tail::Operator(Kind::Always | Kind::Release) => (kids[0] == Some(true)).then_some(true),
        })
    }
}

/// Item 3: fold a copy of `q`'s residual on `q`'s discrete state.
fn fold(
    formula: &Formula,
    model: &mut [ClockPlace],
    residual: Residual<()>,
    letter: &dyn Fn(usize) -> bool,
) -> Residual<()> {
    let folded = residual.map_obligations(&mut |obligation| {
        let Some(operator) = formula.operator(obligation.occurrence) else {
            return Residual::Pending(obligation);
        };
        match (
            operator.kind.is_existential(),
            tail_truth(formula, &operator.body, letter),
        ) {
            (true, Some(false)) => Residual::Reject,
            (false, Some(true)) => Residual::Accept,
            _ => Residual::Pending(obligation),
        }
    });
    normalize(model, folded)
}

/// Item 5 (c)'s `K = (m + 2) · Σ_{d=0..D} n^d`, `D = (n + 1)(⌊H⌋ + 1)`,
/// saturating at `u64::MAX`.
fn completeness_bound(formula: &Formula, obligations: u64) -> u64 {
    let n = u64::try_from(formula.operators.len()).unwrap_or(u64::MAX);
    let depth = n
        .saturating_add(1)
        .saturating_mul(formula.horizon().saturating_add(1));
    let sum = match n {
        // n^0 = 1 and n^d = 0 for d > 0.
        0 => 1,
        1 => depth.saturating_add(1),
        _ => {
            let (mut sum, mut power, mut d) = (0_u64, 1_u64, 0_u64);
            while d <= depth && sum < u64::MAX {
                sum = sum.saturating_add(power);
                power = power.saturating_mul(n);
                d += 1;
            }
            sum
        }
    };
    obligations.saturating_add(2).saturating_mul(sum)
}

/// The tail value of the tail-entry state of `q` (items 2 to 6), for the
/// item's own `optimization`, counting at most `limit` states.
///
/// `model_caps` and `model` are `q`'s model clocks, `residual` its unfolded
/// residual, and `letter(atom, model)` an atom's truth at `q`'s discrete state
/// with the model clocks at `model`; an atom without a clock atom ignores
/// `model`.
#[implements("FR-196-AC-19")]
pub(super) fn tail_value(
    formula: &Formula,
    model_caps: &[u64],
    model: &[ClockPlace],
    residual: &Residual<()>,
    letter: &dyn Fn(usize, &[ClockPlace]) -> bool,
    optimization: Optimization,
    limit: u64,
) -> Option<TailOutcome> {
    let target = optimization == Optimization::Maximum;
    let mut start_model = model.to_vec();
    let at_q = |atom: usize| letter(atom, model);
    let folded = fold(formula, &mut start_model, residual.clone(), &at_q);
    let mut obligations = Vec::new();
    folded.obligations(&mut obligations);
    let bound = completeness_bound(
        formula,
        u64::try_from(obligations.len()).unwrap_or(u64::MAX),
    );
    let in_fragment = formula.in_fragment();
    let mut seen: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut count: u64 = 0;
    let mut seeds = vec![TailState {
        tag: Tag::Ready,
        model: start_model,
        residual: folded,
    }];
    let mut layer: u64 = 0;
    loop {
        // The layer: its seeds and every state their delays reach first.
        let mut members = Vec::new();
        let mut stack = Vec::new();
        for seed in seeds {
            if seen.insert(seed.key()) {
                count += 1;
                stack.push(seed);
            }
        }
        if count > limit {
            return Some(TailOutcome::Limit { count });
        }
        while let Some(state) = stack.pop() {
            if state.residual.decided().is_none() {
                let mut delayed = Vec::new();
                if region_is_open(&state.model, &state.residual) {
                    delayed.push(TailState {
                        tag: Tag::Delayed,
                        model: state.model.clone(),
                        residual: state.residual.clone(),
                    });
                }
                let (next_model, next) =
                    successor(formula, model_caps, &state.model, state.residual.clone())?;
                delayed.push(TailState {
                    tag: Tag::Delayed,
                    model: next_model,
                    residual: next,
                });
                for next in delayed {
                    if seen.insert(next.key()) {
                        count += 1;
                        if count > limit {
                            return Some(TailOutcome::Limit { count });
                        }
                        stack.push(next);
                    }
                }
            }
            members.push(state);
        }
        if members
            .iter()
            .any(|state| state.residual.decided() == Some(target))
        {
            return Some(TailOutcome::Decided {
                value: target,
                layer,
                stop: TailStop::Target,
                count,
            });
        }
        if in_fragment && layer >= bound {
            return Some(TailOutcome::Decided {
                value: !target,
                layer,
                stop: TailStop::Bound,
                count,
            });
        }
        // The next layer's seeds: one stutter at each undecided delayed state.
        let mut next_seeds = Vec::new();
        let mut next_keys = BTreeSet::new();
        for state in &members {
            if state.tag != Tag::Delayed || state.residual.decided().is_some() {
                continue;
            }
            let mut stutter_model = state.model.clone();
            let places = state.model.clone();
            let at = |atom: usize| letter(atom, &places);
            let residual = read(
                formula,
                &mut stutter_model,
                state.residual.clone(),
                &at,
                &(),
            );
            let stuttered = TailState {
                tag: Tag::Ready,
                model: stutter_model,
                residual,
            };
            let key = stuttered.key();
            if !seen.contains(&key) && next_keys.insert(key) {
                next_seeds.push(stuttered);
            }
        }
        if next_seeds.is_empty() {
            return Some(TailOutcome::Decided {
                value: !target,
                layer,
                stop: TailStop::Exhausted,
                count,
            });
        }
        layer += 1;
        seeds = next_seeds;
    }
}

// --- One concrete run (a witness path's delays) ---------------------------

/// The monitor along one concrete run: every pending obligation tagged with
/// its exact clock value in scaled units. The producer's witness realiser
/// threads it through a path so that a region delay edge gets an exact delay
/// putting the model clocks and the obligation clocks together in the edge's
/// target key (FR-922: the obligation clocks are clocks of the region).
#[derive(Clone, Debug)]
pub(crate) struct ConcreteRun {
    formula: Formula,
    residual: Residual<Rational>,
}

fn whole(value: u64) -> Rational {
    Rational::from_integer(Integer::from_big(BigInt::from(value)))
}

fn floor(value: &Rational) -> BigInt {
    value
        .numerator()
        .as_big()
        .div_floor(value.denominator().as_big())
}

/// The places of exact `values` under `caps`, all in scaled units: a value
/// above `cap - 1` is saturated; the others sit at an integer or in an open
/// class, the rank of their fraction among the distinct nonzero fractions of
/// the unsaturated values.
fn exact_places(values: &[Rational], caps: &[u64]) -> Option<Vec<ClockPlace>> {
    let mut fractions: Vec<Rational> = Vec::new();
    let mut parts: Vec<Option<(u64, Rational)>> = Vec::with_capacity(values.len());
    for (value, cap) in values.iter().zip(caps) {
        if *value > whole(cap.checked_sub(1)?) {
            parts.push(None);
            continue;
        }
        let integer = floor(value);
        let fraction = value.sub(&Rational::from_integer(Integer::from_big(integer.clone())));
        let integer = u64::try_from(integer).ok()?;
        if fraction != whole(0) && !fractions.contains(&fraction) {
            fractions.push(fraction.clone());
        }
        parts.push(Some((integer, fraction)));
    }
    fractions.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
    parts
        .into_iter()
        .map(|part| match part {
            None => Some(ClockPlace::Saturated),
            Some((integer, fraction)) if fraction == whole(0) => Some(ClockPlace::Integer(integer)),
            Some((integer, fraction)) => {
                let class = fractions.iter().position(|known| *known == fraction)? + 1;
                Some(ClockPlace::Open {
                    integer,
                    class: u32::try_from(class).ok()?,
                })
            }
        })
        .collect()
}

/// An obligation clock's place from its region place; saturated is past the
/// upper end.
fn obligation_place(place: ClockPlace, cap: u64) -> Place {
    match place {
        ClockPlace::Integer(integer) => Place { integer, class: 0 },
        ClockPlace::Open { integer, class } => Place { integer, class },
        ClockPlace::Saturated => Place {
            integer: cap,
            class: 0,
        },
    }
}

fn retag<T, U>(residual: Residual<T>, change: &mut dyn FnMut(&Obligation<T>) -> U) -> Residual<U> {
    let Ok(retagged) = fold_tree(&mut Retag { change }, residual);
    retagged
}

/// [`retag`] on a heap stack.
struct Retag<'c, T, U> {
    change: &'c mut dyn FnMut(&Obligation<T>) -> U,
}

impl<T, U> Fold for Retag<'_, T, U> {
    type Node = Residual<T>;
    type Frame = bool;
    type Out = Residual<U>;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Residual<T>,
        kids: &mut Kids<'_, '_, Residual<T>>,
    ) -> Result<Entered<bool, Residual<U>>, Self::Err> {
        Ok(match node {
            Residual::Accept => Entered::Done(Residual::Accept),
            Residual::Reject => Entered::Done(Residual::Reject),
            Residual::Pending(obligation) => {
                let tag = (self.change)(&obligation);
                Entered::Done(Residual::Pending(Obligation {
                    kind: obligation.kind,
                    occurrence: obligation.occurrence,
                    place: obligation.place,
                    tag,
                }))
            }
            Residual::And(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(true)
            }
            Residual::Or(operands) => {
                kids.extend(operands.into_vec());
                Entered::Open(false)
            }
        })
    }

    fn exit(
        &mut self,
        conjunction: bool,
        kids: &mut [Residual<U>],
    ) -> Result<Residual<U>, Self::Err> {
        let operands = Operands(kids.iter_mut().map(taken).collect());
        Ok(if conjunction {
            Residual::And(operands)
        } else {
            Residual::Or(operands)
        })
    }
}

impl ConcreteRun {
    /// Exact obligation coordinates, in the class chain's canonical
    /// traversal order, coalescing equal places with equal caps.
    #[implements("FR-204-AC-10", "FR-202-AC-8")]
    pub(crate) fn race_clocks(&self) -> Option<Vec<(Rational, u64)>> {
        let mut found = Vec::new();
        self.residual.obligations(&mut found);
        let mut seen = Vec::new();
        let mut clocks = Vec::new();
        for obligation in found {
            let cap = self.cap_of(obligation)?;
            if !seen.contains(&(obligation.place, cap)) {
                seen.push((obligation.place, cap));
                clocks.push((obligation.tag.clone(), cap));
            }
        }
        Some(clocks)
    }
    /// The run at the initial key: every obligation of `member` started at
    /// position 0, so every obligation clock is 0.
    pub(super) fn start(formula: Formula, member: &Value, model_classes: &[u32]) -> Option<Self> {
        let residual = read_key(&formula, member, model_classes).ok()?;
        let residual = retag(residual, &mut |_| whole(0));
        Some(Self { formula, residual })
    }

    fn cap_of<T>(&self, obligation: &Obligation<T>) -> Option<u64> {
        Some(self.formula.operator(obligation.occurrence)?.window.cap())
    }

    /// The model places and the residual after a delay `delay` with no
    /// position: every obligation clock moved by `delay` and placed together
    /// with the model clocks at `model` (after the delay), expired past its
    /// window, in normal form.
    fn delayed(
        &self,
        model: &[Rational],
        caps: &[u64],
        delay: &Rational,
    ) -> Option<(Vec<ClockPlace>, Residual<Rational>)> {
        let mut found = Vec::new();
        self.residual.obligations(&mut found);
        let mut values = model.to_vec();
        let mut all_caps = caps.to_vec();
        for obligation in &found {
            values.push(obligation.tag.add(delay));
            all_caps.push(self.cap_of(obligation)?);
        }
        let joint = exact_places(&values, &all_caps)?;
        let mut model_places = joint[..model.len()].to_vec();
        let mut placed = BTreeMap::new();
        for ((obligation, place), cap) in found
            .iter()
            .zip(&joint[model.len()..])
            .zip(&all_caps[model.len()..])
        {
            placed.insert(
                encode_bytes(&Residual::Pending(Obligation {
                    kind: obligation.kind,
                    occurrence: obligation.occurrence,
                    place: obligation.place,
                    tag: (),
                })),
                obligation_place(*place, *cap),
            );
        }
        let moved = retag(self.residual.clone(), &mut |obligation| {
            obligation.tag.add(delay)
        });
        let mut missing = false;
        let residual =
            advance(
                &self.formula,
                &mut model_places,
                moved,
                &mut |obligation| match placed.get(&encode_bytes(&Residual::Pending(Obligation {
                    kind: obligation.kind,
                    occurrence: obligation.occurrence,
                    place: obligation.place,
                    tag: (),
                }))) {
                    Some(place) => *place,
                    None => {
                        missing = true;
                        obligation.place
                    }
                },
            );
        (!missing).then_some((model_places, residual))
    }

    /// A delay `d > 0` after which the model clocks `model + d` (under
    /// `caps`) and the obligation clocks together are in the target key
    /// `target_model` and `target`: the first, in time order, of the
    /// midpoints between the delays that bring some model or obligation clock
    /// to an integer and those delays themselves, then one unit past the last.
    pub(crate) fn delay_into(
        &self,
        model: &[Rational],
        caps: &[u64],
        target_model: &[ClockPlace],
        target: &Value,
    ) -> Option<Rational> {
        let mut found = Vec::new();
        self.residual.obligations(&mut found);
        let mut clocks: Vec<(Rational, u64)> =
            model.iter().cloned().zip(caps.iter().copied()).collect();
        for obligation in &found {
            clocks.push((obligation.tag.clone(), self.cap_of(obligation)?));
        }
        let mut breaks: Vec<Rational> = Vec::new();
        for (value, cap) in &clocks {
            let top = cap.checked_sub(1)?;
            let mut integer = u64::try_from(floor(value) + 1).ok()?;
            while integer <= top {
                let delay = whole(integer).sub(value);
                if !breaks.contains(&delay) {
                    breaks.push(delay);
                }
                integer += 1;
            }
        }
        breaks.sort_by(|left, right| left.partial_cmp(right).unwrap_or(std::cmp::Ordering::Equal));
        let two = whole(2);
        let mut candidates: Vec<Rational> = Vec::new();
        let mut before = whole(0);
        for point in &breaks {
            candidates.push(before.add(point).div(&two)?);
            candidates.push(point.clone());
            before = point.clone();
        }
        candidates.push(before.add(&whole(1)));
        let wanted = jcs(target);
        candidates.into_iter().find(|delay| {
            let moved: Vec<Rational> = model.iter().map(|value| value.add(delay)).collect();
            self.delayed(&moved, caps, delay)
                .is_some_and(|(places, residual)| {
                    places == target_model && encode_bytes(&residual) == wanted
                })
        })
    }

    /// Thread the run through a step of `elapsed` that reached the key
    /// `post_model`, `post` with the model clocks at `model`: every
    /// obligation the key holds is one that was pending, moved by `elapsed`,
    /// or one a position of the step started (clock 0). `None` when the key
    /// names no such assignment, or when two assignments with different
    /// clock values fit it: the run then has no one exact continuation.
    pub(crate) fn after_step(
        &mut self,
        elapsed: &Rational,
        model: &[Rational],
        caps: &[u64],
        post_model: &[ClockPlace],
        post: &Value,
    ) -> Option<()> {
        let classes: Vec<u32> = post_model
            .iter()
            .map(|place| match place {
                ClockPlace::Open { class, .. } => *class,
                ClockPlace::Integer(_) | ClockPlace::Saturated => 0,
            })
            .collect();
        let reached = read_key(&self.formula, post, &classes).ok()?;
        let mut held = Vec::new();
        self.residual.obligations(&mut held);
        let mut wanted = Vec::new();
        reached.obligations(&mut wanted);
        // Each obligation of the key: the clock values it can take.
        let mut options: Vec<Vec<Rational>> = Vec::with_capacity(wanted.len());
        let mut wanted_caps = Vec::with_capacity(wanted.len());
        for obligation in &wanted {
            let cap = self.cap_of(obligation)?;
            let mut values = vec![whole(0)];
            for earlier in &held {
                if earlier.kind == obligation.kind && earlier.occurrence == obligation.occurrence {
                    let value = earlier.tag.add(elapsed);
                    if !values.contains(&value) {
                        values.push(value);
                    }
                }
            }
            values.retain(|value| {
                let integer = floor(value);
                u64::try_from(integer).ok() == Some(obligation.place.integer)
                    && (obligation.place.class == 0)
                        == (value.sub(&whole(obligation.place.integer)) == whole(0))
            });
            options.push(values);
            wanted_caps.push(cap);
        }
        let mut expected = post_model.to_vec();
        expected.extend(wanted.iter().map(|obligation| {
            if obligation.place.class == 0 {
                ClockPlace::Integer(obligation.place.integer)
            } else {
                ClockPlace::Open {
                    integer: obligation.place.integer,
                    class: obligation.place.class,
                }
            }
        }));
        let mut all_caps = caps.to_vec();
        all_caps.extend(&wanted_caps);
        let mut fits: Option<Vec<Rational>> = None;
        let mut choice = vec![0_usize; options.len()];
        if options.iter().any(Vec::is_empty) {
            return None;
        }
        loop {
            let mut values = model.to_vec();
            values.extend(
                choice
                    .iter()
                    .zip(&options)
                    .map(|(at, values)| values[*at].clone()),
            );
            if exact_places(&values, &all_caps).is_some_and(|places| places == expected) {
                let assigned = values[model.len()..].to_vec();
                match &fits {
                    Some(earlier) if *earlier != assigned => return None,
                    _ => fits = Some(assigned),
                }
            }
            // The next assignment, odometer order.
            let mut digit = 0;
            loop {
                if digit == choice.len() {
                    let assigned = fits?;
                    let mut next = assigned.into_iter();
                    self.residual =
                        retag(reached, &mut |_| next.next().unwrap_or_else(|| whole(0)));
                    return Some(());
                }
                choice[digit] += 1;
                if choice[digit] < options[digit].len() {
                    break;
                }
                choice[digit] = 0;
                digit += 1;
            }
        }
    }
}

#[cfg(test)]
mod stack_tests;

#[cfg(test)]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    fn fixture(name: &str) -> Option<Value> {
        let path = format!("{}/../testdata/timed/{name}", env!("CARGO_MANIFEST_DIR"));
        let text = std::fs::read_to_string(path).ok()?;
        Some(serde_json::from_str(&text).expect("the fixture is JSON"))
    }

    fn window(value: &Value) -> Window {
        let ends = value.as_array().expect("an interval");
        Window::closed(
            ends[0].as_u64().expect("a lower end"),
            ends[1].as_u64().expect("an upper end"),
        )
    }

    /// The fixtures' formula notation as a [`Source`].
    fn source(value: &Value, clocked: &[usize]) -> Source {
        let boxed = |member: &str| Box::new(source(&value[member], clocked));
        let pair = |member: &str| {
            let operands = value[member].as_array().expect("two operands");
            (
                Box::new(source(&operands[0], clocked)),
                Box::new(source(&operands[1], clocked)),
            )
        };
        if let Some(atom) = value.get("atom") {
            let atom = usize::try_from(atom.as_u64().expect("an atom")).expect("fits");
            return Source::Atom {
                atom,
                clocked: clocked.contains(&atom),
            };
        }
        if let Some(constant) = value.get("const") {
            return Source::Constant(constant.as_bool().expect("a constant"));
        }
        if value.get("not").is_some() {
            return Source::Not(boxed("not"));
        }
        for connective in ["and", "or", "implies"] {
            if value.get(connective).is_some() {
                let (left, right) = pair(connective);
                return match connective {
                    "and" => Source::And(left, right),
                    "or" => Source::Or(left, right),
                    _ => Source::Implies(left, right),
                };
            }
        }
        let interval = window(&value["interval"]);
        match value["op"].as_str().expect("an operator") {
            "eventually" => Source::Eventually(interval, boxed("body")),
            "always" => Source::Always(interval, boxed("body")),
            "until" => Source::Until(interval, boxed("left"), boxed("right")),
            other => panic!("unknown operator {other}"),
        }
    }

    /// A residual in the wire grammar, read without any normal-form check.
    fn lenient(value: &Value) -> Residual<()> {
        let members = value.as_array().expect("a residual");
        let head = members[0].as_str().expect("a head");
        let operands = || members[1..].iter().map(lenient).collect();
        match head {
            "accept" => Residual::Accept,
            "reject" => Residual::Reject,
            "and" => Residual::And(Operands(operands())),
            "or" => Residual::Or(Operands(operands())),
            kind => {
                let number = |index: usize| {
                    members[index]
                        .as_str()
                        .expect("a decimal")
                        .parse::<u64>()
                        .expect("a number")
                };
                Residual::Pending(Obligation {
                    kind: Kind::of(kind).expect("a kind"),
                    occurrence: number(1),
                    place: Place {
                        integer: number(2),
                        class: u32::try_from(number(3)).expect("fits"),
                    },
                    tag: (),
                })
            }
        }
    }

    fn model_places(classes: &Value) -> Vec<ClockPlace> {
        classes
            .as_array()
            .expect("model classes")
            .iter()
            .map(|class| match class.as_u64().expect("a class") {
                0 => ClockPlace::Integer(0),
                class => ClockPlace::Open {
                    integer: 0,
                    class: u32::try_from(class).expect("fits"),
                },
            })
            .collect()
    }

    fn classes_of(model: &[ClockPlace]) -> Vec<u64> {
        model
            .iter()
            .map(|place| match place {
                ClockPlace::Open { class, .. } => u64::from(*class),
                _ => 0,
            })
            .collect()
    }

    fn formula_named(fixture: &Value, name: &str) -> Formula {
        Formula::of(&source(&fixture["formulas"][name], &[]))
    }

    fn text(bytes: &[u8]) -> String {
        String::from_utf8(bytes.to_vec()).expect("JCS is UTF-8")
    }

    #[trace("FR-204-AC-21")]
    #[test]
    fn negation_normal_form_keeps_the_pre_order_occurrence() {
        // not ((eventually[0,1] a) until[1,3] (always[2,2] b)), occurrences
        // in pre-order: until 0, eventually 1, always 2.
        let source = Source::Not(Box::new(Source::Until(
            Window::closed(1, 3),
            Box::new(Source::Eventually(
                Window::closed(0, 1),
                Box::new(Source::Atom {
                    atom: 0,
                    clocked: false,
                }),
            )),
            Box::new(Source::Always(
                Window::closed(2, 2),
                Box::new(Source::Atom {
                    atom: 1,
                    clocked: false,
                }),
            )),
        )));
        let formula = Formula::of(&source);
        let kinds: Vec<Kind> = formula.operators.iter().map(|op| op.kind).collect();
        assert_eq!(kinds, [Kind::Release, Kind::Always, Kind::Eventually]);
        assert!(
            !formula.in_fragment(),
            "an interval operator in a left operand"
        );
        assert_eq!(formula.horizon(), 5);
        // `implies` keeps its operands' order: always 0 then eventually 1.
        let implies = Formula::of(&Source::Implies(
            Box::new(Source::Always(
                Window::closed(0, 1),
                Box::new(Source::Constant(true)),
            )),
            Box::new(Source::Eventually(
                Window::closed(0, 1),
                Box::new(Source::Constant(true)),
            )),
        ));
        let kinds: Vec<Kind> = implies.operators.iter().map(|op| op.kind).collect();
        assert_eq!(kinds, [Kind::Eventually, Kind::Eventually]);
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_producer_encodes_the_hand_byte_vectors() {
        let Some(fixture) = fixture("window_residual_bytes.json") else {
            return;
        };
        for entry in fixture["encode"].as_array().expect("encode vectors") {
            let name = entry["name"].as_str().expect("a name");
            let formula = formula_named(&fixture, entry["formula"].as_str().expect("a formula"));
            let mut model = model_places(&entry["model_classes"]);
            let normal = normalize(&mut model, lenient(&entry["input"]));
            let bytes = encode_bytes(&normal);
            assert_eq!(
                text(&bytes),
                entry["bytes"].as_str().expect("bytes"),
                "{name}"
            );
            let after: Vec<u64> = entry["model_classes_after"]
                .as_array()
                .expect("classes after")
                .iter()
                .map(|class| class.as_u64().expect("a class"))
                .collect();
            assert_eq!(classes_of(&model), after, "{name}: model classes");
            // The bytes are a normal member the reader accepts unchanged.
            let wire: Value = serde_json::from_slice(&bytes).expect("JSON");
            let after: Vec<u32> = after
                .into_iter()
                .map(|class| u32::try_from(class).expect("fits"))
                .collect();
            let read = read_key(&formula, &wire, &after)
                .unwrap_or_else(|refusal| panic!("{name}: refused {refusal:?}"));
            assert_eq!(encode_bytes(&read), bytes, "{name}: round trip");
        }
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_producer_reader_refuses_every_non_normal_member() {
        let Some(fixture) = fixture("window_residual_bytes.json") else {
            return;
        };
        for entry in fixture["refuse"].as_array().expect("refuse vectors") {
            let name = entry["name"].as_str().expect("a name");
            let formula = formula_named(&fixture, entry["formula"].as_str().expect("a formula"));
            let classes: Vec<u32> = entry["model_classes"]
                .as_array()
                .expect("classes")
                .iter()
                .map(|class| u32::try_from(class.as_u64().expect("a class")).expect("fits"))
                .collect();
            let wire: Value =
                serde_json::from_str(entry["wire"].as_str().expect("wire")).expect("JSON");
            let expected = match entry["reason"].as_str().expect("a reason") {
                "order" => KeyRefusal::Order,
                "constant operand" => KeyRefusal::ConstantOperand,
                "arity" => KeyRefusal::Arity,
                "nested connective" => KeyRefusal::NestedConnective,
                "class gap" => KeyRefusal::ClassGap,
                "decimal" => KeyRefusal::Decimal,
                "kind" => KeyRefusal::Kind,
                "occurrence" => KeyRefusal::Occurrence,
                "expired" => KeyRefusal::Expired,
                "shape" => KeyRefusal::Shape,
                other => panic!("unknown reason {other}"),
            };
            assert_eq!(
                read_key(&formula, &wire, &classes).err(),
                Some(expected),
                "{name}"
            );
        }
    }

    /// An exact time stamp `n` or `n/d` as `(numerator, denominator)`.
    fn time(value: &Value) -> (u64, u64) {
        let text = value.as_str().expect("a time");
        match text.split_once('/') {
            Some((n, d)) => (n.parse().expect("n"), d.parse().expect("d")),
            None => (text.parse().expect("n"), 1),
        }
    }

    fn lcm(a: u64, b: u64) -> u64 {
        let gcd = |mut a: u64, mut b: u64| {
            while b != 0 {
                (a, b) = (b, a % b);
            }
            a
        };
        a / gcd(a, b) * b
    }

    /// The places of the elapsed times `fine` (in units of `1/scale`), ranked
    /// together.
    fn places_of(fine: &[u64], scale: u64) -> BTreeMap<u64, Place> {
        let fractions: BTreeSet<u64> = fine
            .iter()
            .map(|elapsed| elapsed % scale)
            .filter(|fraction| *fraction > 0)
            .collect();
        let rank: BTreeMap<u64, u32> = fractions.into_iter().zip(1_u32..).collect();
        fine.iter()
            .map(|elapsed| {
                let fraction = elapsed % scale;
                (
                    *elapsed,
                    Place {
                        integer: elapsed / scale,
                        class: if fraction == 0 { 0 } else { rank[&fraction] },
                    },
                )
            })
            .collect()
    }

    /// Run one word: `S` at position 0, then for each later position the
    /// delay (every obligation clock placed from its start time, which the tag
    /// carries) and the read; then the end. The value and any `residual_after`
    /// bytes are checked.
    fn run_word(word: &Value) {
        let name = word["name"].as_str().expect("a name");
        let formula = Formula::of(&source(&word["formula"], &[]));
        let positions = word["positions"].as_array().expect("positions");
        let scale = positions
            .iter()
            .map(|position| time(&position["time"]).1)
            .fold(1, lcm);
        let fine = |position: &Value| {
            let (n, d) = time(&position["time"]);
            n * (scale / d)
        };
        let letter_at = |position: &Value| {
            let atoms: Vec<bool> = position["atoms"]
                .as_array()
                .expect("atoms")
                .iter()
                .map(|atom| atom.as_bool().expect("a truth"))
                .collect();
            move |atom: usize| atoms[atom]
        };
        let expect_after = |index: usize, residual: &Residual<u64>| {
            if let Some(bytes) = word["residual_after"][index.to_string()].as_str() {
                assert_eq!(
                    text(&encode_bytes(residual)),
                    bytes,
                    "{name}: after {index}"
                );
            }
        };
        let mut model: Vec<ClockPlace> = Vec::new();
        let mut now = fine(&positions[0]);
        let mut residual = initial(&formula, &mut model, &letter_at(&positions[0]), &now);
        expect_after(0, &residual);
        let delay_to = |residual: Residual<u64>, at: u64| {
            let mut found = Vec::new();
            residual.obligations(&mut found);
            let elapsed: Vec<u64> = found.iter().map(|obligation| at - obligation.tag).collect();
            let placed = places_of(&elapsed, scale);
            advance(&formula, &mut Vec::new(), residual, &mut |obligation| {
                placed[&(at - obligation.tag)]
            })
        };
        for (index, position) in positions.iter().enumerate().skip(1) {
            let at = fine(position);
            if at > now {
                residual = delay_to(residual, at);
                now = at;
            }
            residual = read(&formula, &mut model, residual, &letter_at(position), &now);
            expect_after(index, &residual);
        }
        let value = match word["end"].as_str().expect("an end") {
            "diverges" => {
                let past = now + scale * (formula.horizon() + 1);
                delay_to(residual, past)
                    .decided()
                    .unwrap_or_else(|| panic!("{name}: undecided past the horizon"))
            }
            "time-lock" => time_lock_value(&residual),
            other => panic!("unknown end {other}"),
        };
        assert_eq!(
            u64::from(value),
            word["value"].as_u64().expect("a value"),
            "{name}"
        );
    }

    #[trace("FR-196-AC-19", "FR-204-AC-21")]
    #[test]
    fn the_producer_monitor_gives_every_hand_word_its_pointwise_value() {
        let Some(fixture) = fixture("window_words.json") else {
            return;
        };
        for word in fixture["words"].as_array().expect("words") {
            run_word(word);
        }
    }

    fn place(text: &str) -> ClockPlace {
        match text.as_bytes()[0] {
            b's' => ClockPlace::Saturated,
            b'i' => ClockPlace::Integer(text[1..].parse().expect("an integer")),
            _ => {
                let (integer, class) = text[1..].split_once('.').expect("oN.K");
                ClockPlace::Open {
                    integer: integer.parse().expect("an integer"),
                    class: class.parse().expect("a class"),
                }
            }
        }
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_producer_tail_search_decides_every_hand_tail() {
        let Some(fixture) = fixture("window_words.json") else {
            return;
        };
        for tail in fixture["tails"].as_array().expect("tails") {
            let name = tail["name"].as_str().expect("a name");
            let clocked: Vec<usize> = tail["clocked"]
                .as_array()
                .expect("clocked")
                .iter()
                .map(|atom| usize::try_from(atom.as_u64().expect("an atom")).expect("fits"))
                .collect();
            let formula = Formula::of(&source(&tail["formula"], &clocked));
            let clocks = tail["model"].as_array().expect("model");
            let caps: Vec<u64> = clocks
                .iter()
                .map(|clock| clock["cap"].as_u64().expect("a cap"))
                .collect();
            let model: Vec<ClockPlace> = clocks
                .iter()
                .map(|clock| place(clock["place"].as_str().expect("a place")))
                .collect();
            let letter: Vec<bool> = tail["letter"]
                .as_array()
                .expect("a letter")
                .iter()
                .map(|atom| atom.as_bool().expect("a truth"))
                .collect();
            let wire: Value =
                serde_json::from_str(tail["residual"].as_str().expect("a residual")).expect("JSON");
            let classes: Vec<u32> = model
                .iter()
                .map(|place| match place {
                    ClockPlace::Open { class, .. } => *class,
                    _ => 0,
                })
                .collect();
            let residual = read_key(&formula, &wire, &classes)
                .unwrap_or_else(|refusal| panic!("{name}: {refusal:?}"));
            let optimization = match tail["optimization"].as_str().expect("an optimization") {
                "minimum" => Optimization::Minimum,
                _ => Optimization::Maximum,
            };
            let outcome = tail_value(
                &formula,
                &caps,
                &model,
                &residual,
                &|atom, _| letter[atom],
                optimization,
                tail["limit"].as_u64().expect("a limit"),
            )
            .unwrap_or_else(|| panic!("{name}: the region is valid"));
            let expect = &tail["expect"];
            if expect == "limit" {
                assert!(
                    matches!(outcome, TailOutcome::Limit { .. }),
                    "{name}: {outcome:?}"
                );
                continue;
            }
            let TailOutcome::Decided {
                value,
                layer,
                stop,
                count,
            } = outcome
            else {
                panic!("{name}: {outcome:?}");
            };
            assert_eq!(
                u64::from(value),
                expect["value"].as_u64().expect("v"),
                "{name}"
            );
            assert_eq!(layer, expect["layer"].as_u64().expect("layer"), "{name}");
            let stop_name = match stop {
                TailStop::Target => "a",
                TailStop::Exhausted => "b",
                TailStop::Bound => "c",
            };
            assert_eq!(stop_name, expect["stop"].as_str().expect("stop"), "{name}");
            if let Some(expected) = expect["count"].as_u64() {
                assert_eq!(count, expected, "{name}: tail count");
            }
        }
    }

    /// FR-922: the clock count holds one clock per distinct obligation.
    #[trace("FR-204-AC-21")]
    #[test]
    fn the_clock_count_holds_the_obligation_clocks() {
        let formula = Formula::of(&Source::Always(
            Window::closed(0, 4),
            Box::new(Source::Eventually(
                Window::closed(2, 2),
                Box::new(Source::Atom {
                    atom: 0,
                    clocked: false,
                }),
            )),
        ));
        let mut model = vec![ClockPlace::Integer(0)];
        let residual = initial(&formula, &mut model, &|_| false, &());
        assert_eq!(
            text(&encode_bytes(&residual)),
            "[\"and\",[\"always\",\"0\",\"0\",\"0\"],[\"eventually\",\"1\",\"0\",\"0\"]]"
        );
        assert_eq!(clock_count(1, &residual), 3);
        assert_eq!(
            monitor_key(&residual),
            json!([
                "window",
                [
                    "and",
                    ["always", "0", "0", "0"],
                    ["eventually", "1", "0", "0"]
                ]
            ])
        );
    }
}
