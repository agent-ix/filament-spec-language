// SPDX-License-Identifier: AGPL-3.0-or-later
//! The checker's own FR-196 timed window monitor (FR-921 item 7): the
//! `["window",residual]` member it rebuilds and reads, and the value of a
//! tail-entry state ("Idle tail of a timed window monitor").
//!
//! Written from FR-196 "Timed window monitor key", FR-204 "Form shapes" and
//! FSpec FR-416 "Pointwise meaning" alone. It shares no function with the
//! producer's monitor in `fsl-engine-probabilistic` and calls none (FR-1051): the
//! negation normal form, the reading of a position, the delay, the normal
//! form with its JCS order, the encoder, the reader and the tail search are
//! all this file's. Only the wire type [`ClockPlace`] and the checker's own
//! [`CheckerRegion`] are used. The hand vectors in
//! `testdata/timed/window_residual_bytes.json` and `window_words.json` pin
//! the bytes and values.
//!
//! An obligation's clock is measured in scaled units and placed like a
//! model clock: whole units and a fraction rank among all nonzero fractions
//! of the key (0 for none). It is never saturated: once past its upper end
//! the obligation is a constant.

use core::{convert::Infallible, fmt, marker::PhantomData};
use filament_exact::{Integer, Rational};
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;
use std::collections::{BTreeMap, BTreeSet};

use serde_json::Value;

use super::region::CheckerRegion;
use crate::probability_certificate::{ProbabilityCheck, ProbabilityDocumentError};
use crate::ClockPlace;

/// The four operator kinds of negation normal form, by wire name.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum OpKind {
    Eventually,
    Always,
    Until,
    Release,
}

impl OpKind {
    const ALL: [(Self, &'static str); 4] = [
        (Self::Eventually, "eventually"),
        (Self::Always, "always"),
        (Self::Until, "until"),
        (Self::Release, "release"),
    ];

    fn wire(self) -> &'static str {
        Self::ALL
            .iter()
            .find(|(kind, _)| *kind == self)
            .map_or("", |(_, name)| name)
    }

    fn from_wire(name: &str) -> Option<Self> {
        Self::ALL
            .iter()
            .find(|(_, wire)| *wire == name)
            .map(|(kind, _)| *kind)
    }

    /// The constant an expired obligation of this kind becomes: `always`
    /// and `release` were never broken, `eventually` and `until` never met.
    fn on_expiry(self) -> bool {
        matches!(self, Self::Always | Self::Release)
    }
}

/// An interval of scaled units with its end inclusion.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) struct Span {
    pub(super) from: u64,
    pub(super) from_included: bool,
    pub(super) to: u64,
    pub(super) to_included: bool,
}

impl Span {
    /// `[from, to]`.
    #[cfg(test)]
    pub(super) fn closed(from: u64, to: u64) -> Self {
        Self {
            from,
            from_included: true,
            to,
            to_included: true,
        }
    }

    /// Whether elapsed time `(whole, rank)` lies in the span. With a rank
    /// above 0 the time is strictly between `whole` and `whole + 1`.
    fn holds(self, whole: u64, rank: u32) -> bool {
        let open = rank > 0;
        let after_from = match (self.from_included, whole.cmp(&self.from)) {
            (_, std::cmp::Ordering::Greater) => true,
            (true, std::cmp::Ordering::Equal) => true,
            (false, std::cmp::Ordering::Equal) => open,
            (_, std::cmp::Ordering::Less) => false,
        };
        let before_to = match (self.to_included, whole.cmp(&self.to)) {
            (_, std::cmp::Ordering::Less) => true,
            (true, std::cmp::Ordering::Equal) => !open,
            _ => false,
        };
        after_from && before_to
    }

    /// Whether elapsed time `(whole, rank)` is beyond every point of the
    /// span.
    fn behind(self, whole: u64, rank: u32) -> bool {
        match whole.cmp(&self.to) {
            std::cmp::Ordering::Greater => true,
            std::cmp::Ordering::Equal => !self.to_included || rank > 0,
            std::cmp::Ordering::Less => false,
        }
    }
}

/// A claim formula as written, for the checker to put in negation normal
/// form itself. B7 builds it from the checked formula's nodes.
pub(super) enum Written {
    Truth(bool),
    /// A state predicate; `reads_clock` when it holds a clock atom.
    Predicate {
        index: usize,
        reads_clock: bool,
    },
    Not(Box<Written>),
    And(Box<Written>, Box<Written>),
    Or(Box<Written>, Box<Written>),
    Implies(Box<Written>, Box<Written>),
    Eventually(Span, Box<Written>),
    Always(Span, Box<Written>),
    Until(Span, Box<Written>, Box<Written>),
}

/// A node of the checker's negation normal form arena.
#[derive(Clone, Debug)]
enum Node {
    Truth(bool),
    Predicate {
        index: usize,
        positive: bool,
        reads_clock: bool,
    },
    Both(usize, usize),
    Either(usize, usize),
    /// An interval operator: its occurrence number.
    Interval(u64),
}

/// One interval operator of the normal form.
#[derive(Clone, Debug)]
struct Interval {
    kind: OpKind,
    span: Span,
    /// The node read on entering the window: the operand, or the right
    /// operand of `until` and `release`.
    target: usize,
    /// The left operand of `until` and `release`.
    guard: Option<usize>,
}

/// The checker's negation normal form of a claim formula.
#[derive(Clone, Debug)]
pub(super) struct Clause {
    nodes: Vec<Node>,
    top: usize,
    /// By occurrence.
    intervals: Vec<Interval>,
}

impl Clause {
    /// Build the normal form: walk `written` in pre-order, numbering each
    /// interval operator as it is entered, and carry the polarity down.
    #[implements("FR-204-AC-21")]
    pub(super) fn new(written: &Written) -> Self {
        let mut clause = Self {
            nodes: Vec::new(),
            top: 0,
            intervals: Vec::new(),
        };
        clause.top = clause.lower(written, true);
        clause
    }

    fn push(&mut self, node: Node) -> usize {
        self.nodes.push(node);
        self.nodes.len() - 1
    }

    #[implements("FR-204-AC-21")]
    fn lower(&mut self, written: &Written, positive: bool) -> usize {
        enum Task<'a> {
            Visit(&'a Written, bool),
            Binary(bool),
            Interval {
                number: usize,
                kind: OpKind,
                guarded: bool,
            },
        }
        let mut pending = vec![Task::Visit(written, positive)];
        let mut results = Vec::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Visit(written, positive) => match written {
                    Written::Truth(value) => {
                        results.push(self.push(Node::Truth(*value == positive)))
                    }
                    Written::Predicate { index, reads_clock } => {
                        results.push(self.push(Node::Predicate {
                            index: *index,
                            positive,
                            reads_clock: *reads_clock,
                        }))
                    }
                    Written::Not(inner) => pending.push(Task::Visit(inner, !positive)),
                    Written::And(a, b) | Written::Or(a, b) | Written::Implies(a, b) => {
                        let implies = matches!(written, Written::Implies(..));
                        let both = if implies {
                            !positive
                        } else {
                            matches!(written, Written::And(..)) == positive
                        };
                        pending.push(Task::Binary(both));
                        pending.push(Task::Visit(b, positive));
                        pending.push(Task::Visit(a, if implies { !positive } else { positive }));
                    }
                    Written::Eventually(span, inner) | Written::Always(span, inner) => {
                        let number = self.intervals.len();
                        self.intervals.push(Interval {
                            kind: OpKind::Eventually,
                            span: *span,
                            target: 0,
                            guard: None,
                        });
                        let kind = if matches!(written, Written::Eventually(..)) == positive {
                            OpKind::Eventually
                        } else {
                            OpKind::Always
                        };
                        pending.push(Task::Interval {
                            number,
                            kind,
                            guarded: false,
                        });
                        pending.push(Task::Visit(inner, positive));
                    }
                    Written::Until(span, left, right) => {
                        let number = self.intervals.len();
                        let kind = if positive {
                            OpKind::Until
                        } else {
                            OpKind::Release
                        };
                        self.intervals.push(Interval {
                            kind,
                            span: *span,
                            target: 0,
                            guard: None,
                        });
                        pending.push(Task::Interval {
                            number,
                            kind,
                            guarded: true,
                        });
                        pending.push(Task::Visit(right, positive));
                        pending.push(Task::Visit(left, positive));
                    }
                },
                Task::Binary(both) => {
                    let b = results.pop().expect("right node was lowered");
                    let a = results.pop().expect("left node was lowered");
                    results.push(self.push(if both {
                        Node::Both(a, b)
                    } else {
                        Node::Either(a, b)
                    }));
                }
                Task::Interval {
                    number,
                    kind,
                    guarded,
                } => {
                    let target = results.pop().expect("interval target was lowered");
                    if guarded {
                        self.intervals[number].guard =
                            Some(results.pop().expect("interval guard was lowered"));
                    }
                    self.intervals[number].kind = kind;
                    self.intervals[number].target = target;
                    results.push(self.push(Node::Interval(number as u64)));
                }
            }
        }
        results.pop().expect("written root was lowered")
    }

    fn interval(&self, occurrence: u64) -> Option<&Interval> {
        self.intervals.get(usize::try_from(occurrence).ok()?)
    }

    fn reaches(&self, node: usize, test: &dyn Fn(&Node) -> bool) -> bool {
        let mut stack = vec![node];
        while let Some(at) = stack.pop() {
            let current = &self.nodes[at];
            if test(current) {
                return true;
            }
            match current {
                Node::Both(a, b) | Node::Either(a, b) => stack.extend([*a, *b]),
                Node::Interval(number) => {
                    let interval = &self.intervals[*number as usize];
                    stack.push(interval.target);
                    stack.extend(interval.guard);
                }
                Node::Truth(_) | Node::Predicate { .. } => {}
            }
        }
        false
    }

    /// FR-196 "Fragment F".
    pub(super) fn in_fragment(&self) -> bool {
        let clock = |node: &Node| {
            matches!(
                node,
                Node::Predicate {
                    reads_clock: true,
                    ..
                }
            )
        };
        let interval = |node: &Node| matches!(node, Node::Interval(_));
        !self.reaches(self.top, &clock)
            && self
                .intervals
                .iter()
                .all(|op| op.guard.is_none_or(|guard| !self.reaches(guard, &interval)))
    }

    /// FR-196's `H`.
    #[implements("FR-196-AC-19")]
    fn horizon_of(&self, node: usize) -> u64 {
        enum Task {
            Visit(usize),
            Combine { count: usize, upper: u64 },
        }
        let mut pending = vec![Task::Visit(node)];
        let mut results: Vec<u64> = Vec::new();
        while let Some(task) = pending.pop() {
            match task {
                Task::Visit(at) => match &self.nodes[at] {
                    Node::Truth(_) | Node::Predicate { .. } => results.push(0),
                    Node::Both(a, b) | Node::Either(a, b) => {
                        pending.extend([
                            Task::Combine { count: 2, upper: 0 },
                            Task::Visit(*b),
                            Task::Visit(*a),
                        ]);
                    }
                    Node::Interval(number) => {
                        let interval = &self.intervals[*number as usize];
                        pending.push(Task::Combine {
                            count: 1 + usize::from(interval.guard.is_some()),
                            upper: interval.span.to,
                        });
                        pending.push(Task::Visit(interval.target));
                        if let Some(guard) = interval.guard {
                            pending.push(Task::Visit(guard));
                        }
                    }
                },
                Task::Combine { count, upper } => {
                    let below = results.drain(results.len() - count..).max().unwrap_or(0);
                    results.push(upper.saturating_add(below));
                }
            }
        }
        results.pop().expect("horizon root was folded")
    }

    /// FR-196's `H` of the whole formula, in base units.
    pub(super) fn horizon(&self) -> u64 {
        self.horizon_of(self.top)
    }
}

/// A pending obligation: its kind, occurrence and clock, with a `mark` the
/// monitor carries and never reads (the word tests keep the start time, the
/// symbolic walk the exact age of its clock).
#[derive(Clone, Debug, Eq, PartialEq)]
pub(super) struct Due<M> {
    pub(super) kind: OpKind,
    pub(super) occurrence: u64,
    pub(super) whole: u64,
    pub(super) rank: u32,
    pub(super) mark: M,
}

/// What is still owed (FR-196 "Residual").
pub(super) enum Owed<M> {
    Met,
    Broken,
    Wait(Due<M>),
    All(Vec<Owed<M>>),
    Any(Vec<Owed<M>>),
}

impl Drop for Written {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        drop_children(self, |node, out| {
            let mut take = |child: &mut Box<Written>| {
                out.push(core::mem::replace(&mut **child, Written::Truth(false)));
            };
            match node {
                Written::Not(child) | Written::Eventually(_, child) | Written::Always(_, child) => {
                    take(child)
                }
                Written::And(a, b)
                | Written::Or(a, b)
                | Written::Implies(a, b)
                | Written::Until(_, a, b) => {
                    take(a);
                    take(b);
                }
                Written::Truth(_) | Written::Predicate { .. } => {}
            }
        });
    }
}

impl<M> Drop for Owed<M> {
    #[implements("FR-356-AC-14")]
    fn drop(&mut self) {
        drop_children(self, |node, out| match node {
            Self::All(items) | Self::Any(items) => out.extend(items.drain(..).rev()),
            Self::Met | Self::Broken | Self::Wait(_) => {}
        });
    }
}

struct OwedFold<'a, M, R, L, B> {
    leaf: L,
    branch: B,
    marker: PhantomData<(&'a M, R)>,
}

impl<'a, M: 'a, R, L, B> Fold for OwedFold<'a, M, R, L, B>
where
    L: FnMut(&'a Owed<M>) -> R,
    B: FnMut(bool, Vec<R>) -> R,
{
    type Node = &'a Owed<M>;
    type Frame = bool;
    type Out = Option<R>;
    type Err = Infallible;

    fn enter(
        &mut self,
        node: Self::Node,
        kids: &mut Kids<'_, '_, Self::Node>,
    ) -> Result<Entered<bool, Option<R>>, Infallible> {
        match node {
            Owed::All(items) | Owed::Any(items) => {
                kids.extend(items.iter());
                Ok(Entered::Open(matches!(node, Owed::All(_))))
            }
            leaf => Ok(Entered::Done(Some((self.leaf)(leaf)))),
        }
    }

    fn exit(&mut self, all: bool, kids: &mut [Option<R>]) -> Result<Option<R>, Infallible> {
        let children = kids
            .iter_mut()
            .map(|child| child.take().expect("owed child was folded"))
            .collect();
        Ok(Some((self.branch)(all, children)))
    }
}

fn fold_owed<'a, M, R>(
    root: &'a Owed<M>,
    leaf: impl FnMut(&'a Owed<M>) -> R,
    branch: impl FnMut(bool, Vec<R>) -> R,
) -> R {
    let Ok(out) = fold(
        &mut OwedFold {
            leaf,
            branch,
            marker: PhantomData,
        },
        root,
    );
    out.expect("owed root was folded")
}

impl<M: Clone> Clone for Owed<M> {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        fold_owed(
            self,
            |leaf| match leaf {
                Self::Met => Self::Met,
                Self::Broken => Self::Broken,
                Self::Wait(due) => Self::Wait(due.clone()),
                Self::All(_) | Self::Any(_) => unreachable!("only leaves reach the leaf callback"),
            },
            |all, children| {
                if all {
                    Self::All(children)
                } else {
                    Self::Any(children)
                }
            },
        )
    }
}

impl<M: PartialEq> PartialEq for Owed<M> {
    #[implements("FR-356-AC-14")]
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some((left, right)) = pending.pop() {
            match (left, right) {
                (Self::Met, Self::Met) | (Self::Broken, Self::Broken) => {}
                (Self::Wait(a), Self::Wait(b)) => {
                    if a != b {
                        return false;
                    }
                }
                (Self::All(a), Self::All(b)) | (Self::Any(a), Self::Any(b)) => {
                    if a.len() != b.len() {
                        return false;
                    }
                    pending.extend(a.iter().zip(b).rev());
                }
                _ => return false,
            }
        }
        true
    }
}
impl<M: Eq> Eq for Owed<M> {}

impl<M: fmt::Debug> fmt::Debug for Owed<M> {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |node| match node {
            Self::Met => DebugNode::unit("Met"),
            Self::Broken => DebugNode::unit("Broken"),
            Self::Wait(due) => DebugNode::tuple("Wait", [DebugField::Value(due)]),
            Self::All(items) | Self::Any(items) => DebugNode::tuple(
                if matches!(node, Self::All(_)) {
                    "All"
                } else {
                    "Any"
                },
                [DebugField::Nodes(items.iter().collect())],
            ),
        })
    }
}

struct CopyWritten<'a>(PhantomData<&'a Written>);
impl<'a> Fold for CopyWritten<'a> {
    type Node = &'a Written;
    type Frame = &'a Written;
    type Out = Option<Written>;
    type Err = Infallible;

    fn enter(
        &mut self,
        node: &'a Written,
        kids: &mut Kids<'_, '_, &'a Written>,
    ) -> Result<Entered<&'a Written, Option<Written>>, Infallible> {
        match node {
            Written::Not(child) | Written::Eventually(_, child) | Written::Always(_, child) => {
                kids.push(child)
            }
            Written::And(a, b)
            | Written::Or(a, b)
            | Written::Implies(a, b)
            | Written::Until(_, a, b) => {
                kids.push(a);
                kids.push(b);
            }
            Written::Truth(_) | Written::Predicate { .. } => {}
        }
        Ok(Entered::Open(node))
    }

    fn exit(
        &mut self,
        node: &'a Written,
        kids: &mut [Option<Written>],
    ) -> Result<Option<Written>, Infallible> {
        let mut children = kids.iter_mut();
        let mut next = || {
            Box::new(
                children
                    .next()
                    .and_then(Option::take)
                    .expect("written child was folded"),
            )
        };
        Ok(Some(match node {
            Written::Truth(value) => Written::Truth(*value),
            Written::Predicate { index, reads_clock } => Written::Predicate {
                index: *index,
                reads_clock: *reads_clock,
            },
            Written::Not(_) => Written::Not(next()),
            Written::And(..) => Written::And(next(), next()),
            Written::Or(..) => Written::Or(next(), next()),
            Written::Implies(..) => Written::Implies(next(), next()),
            Written::Eventually(span, _) => Written::Eventually(*span, next()),
            Written::Always(span, _) => Written::Always(*span, next()),
            Written::Until(span, ..) => Written::Until(*span, next(), next()),
        }))
    }
}

impl Clone for Written {
    #[implements("FR-356-AC-14")]
    fn clone(&self) -> Self {
        let Ok(out) = fold(&mut CopyWritten(PhantomData), self);
        out.expect("written root was folded")
    }
}

impl fmt::Debug for Written {
    #[implements("FR-356-AC-14")]
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |node| match node {
            Self::Truth(value) => DebugNode::tuple("Truth", [DebugField::Value(value)]),
            Self::Predicate { index, reads_clock } => DebugNode::record(
                "Predicate",
                [
                    ("index", DebugField::Value(index)),
                    ("reads_clock", DebugField::Value(reads_clock)),
                ],
            ),
            Self::Not(child) => DebugNode::tuple("Not", [DebugField::Node(&**child)]),
            Self::And(a, b) | Self::Or(a, b) | Self::Implies(a, b) => DebugNode::tuple(
                match node {
                    Self::And(..) => "And",
                    Self::Or(..) => "Or",
                    _ => "Implies",
                },
                [DebugField::Node(&**a), DebugField::Node(&**b)],
            ),
            Self::Eventually(span, child) | Self::Always(span, child) => DebugNode::tuple(
                if matches!(node, Self::Eventually(..)) {
                    "Eventually"
                } else {
                    "Always"
                },
                [DebugField::Value(span), DebugField::Node(&**child)],
            ),
            Self::Until(span, a, b) => DebugNode::tuple(
                "Until",
                [
                    DebugField::Value(span),
                    DebugField::Node(&**a),
                    DebugField::Node(&**b),
                ],
            ),
        })
    }
}

impl<M: Clone> Owed<M> {
    fn truth(value: bool) -> Self {
        if value {
            Self::Met
        } else {
            Self::Broken
        }
    }

    /// `Some` for `["accept"]` and `["reject"]`.
    pub(super) fn settled(&self) -> Option<bool> {
        match self {
            Self::Met => Some(true),
            Self::Broken => Some(false),
            _ => None,
        }
    }

    fn dues(&self) -> Vec<&Due<M>> {
        let mut out = Vec::new();
        let mut stack = vec![self];
        while let Some(owed) = stack.pop() {
            match owed {
                Self::Wait(due) => out.push(due),
                Self::All(items) | Self::Any(items) => stack.extend(items),
                Self::Met | Self::Broken => {}
            }
        }
        out
    }

    #[implements("FR-204-AC-21")]
    fn each_due(&self, change: &mut dyn FnMut(&Due<M>) -> Self) -> Self {
        fold_owed(
            self,
            |leaf| match leaf {
                Self::Wait(due) => change(due),
                Self::All(_) | Self::Any(_) => unreachable!("only leaves reach the leaf callback"),
                settled => settled.clone(),
            },
            |all, children| {
                if all {
                    Self::All(children)
                } else {
                    Self::Any(children)
                }
            },
        )
    }
}

// --- The key member: text, bytes, normal form -----------------------------

#[implements("FR-356-AC-14")]
fn member<M>(owed: &Owed<M>) -> Value {
    let text = |words: &[&str]| Value::Array(words.iter().map(|word| Value::from(*word)).collect());
    fold_owed(
        owed,
        |leaf| match leaf {
            Owed::Met => text(&["accept"]),
            Owed::Broken => text(&["reject"]),
            Owed::Wait(due) => text(&[
                due.kind.wire(),
                &due.occurrence.to_string(),
                &due.whole.to_string(),
                &due.rank.to_string(),
            ]),
            Owed::All(_) | Owed::Any(_) => unreachable!("only leaves reach the leaf callback"),
        },
        |all, children| {
            Value::Array(
                std::iter::once(Value::from(if all { "and" } else { "or" }))
                    .chain(children)
                    .collect(),
            )
        },
    )
}

fn bytes_of(value: &Value) -> Vec<u8> {
    crate::probability_certificate::canonical_json(value)
        .expect("a residual member is a small JSON array of strings")
}

/// The residual's member and its RFC 8785 JCS bytes.
pub(super) fn write_member<M>(owed: &Owed<M>) -> (Value, Vec<u8>) {
    let value = member(owed);
    let bytes = bytes_of(&value);
    (value, bytes)
}

/// Fold, flatten, drop repeats and order by bytes, bottom up: the operands
/// of a connective go into a map keyed by their bytes, which both sorts and
/// deduplicates them.
#[implements("FR-196-AC-19")]
fn tidy<M: Clone>(owed: &Owed<M>) -> Owed<M> {
    fold_owed(owed, Clone::clone, |all, mut pending| {
        let mut kept: BTreeMap<Vec<u8>, Owed<M>> = BTreeMap::new();
        while let Some(mut item) = pending.pop() {
            match (&mut item, all) {
                // `and` with reject, `or` with accept: decided.
                (Owed::Broken, true) => return Owed::Broken,
                (Owed::Met, false) => return Owed::Met,
                // The neutral constant leaves.
                (Owed::Met, true) | (Owed::Broken, false) => {}
                (Owed::All(inner), true) | (Owed::Any(inner), false) => pending.append(inner),
                _ => {
                    let (value, bytes) = write_member(&item);
                    filament_canonical::drop_value(value);
                    kept.entry(bytes).or_insert(item);
                }
            }
        }
        let mut items: Vec<Owed<M>> = kept.into_values().collect();
        match items.len() {
            0 => Owed::truth(all),
            1 => items.remove(0),
            _ if all => Owed::All(items),
            _ => Owed::Any(items),
        }
    })
}

/// Give the fraction ranks of `model` and of every obligation the ranks
/// `1..=K` in their order, with no gap.
fn renumber<M: Clone>(model: &mut [ClockPlace], owed: &Owed<M>) -> Owed<M> {
    let mut ranks: Vec<u32> = owed.dues().iter().map(|due| due.rank).collect();
    ranks.extend(model.iter().filter_map(|place| match place {
        ClockPlace::Open { class, .. } => Some(*class),
        _ => None,
    }));
    ranks.retain(|rank| *rank > 0);
    ranks.sort_unstable();
    ranks.dedup();
    let new_rank = |old: u32| -> u32 {
        if old == 0 {
            0
        } else {
            ranks
                .iter()
                .position(|rank| *rank == old)
                .map_or(0, |at| at as u32 + 1)
        }
    };
    for place in model.iter_mut() {
        if let ClockPlace::Open { class, .. } = place {
            *class = new_rank(*class);
        }
    }
    owed.each_due(&mut |due| {
        Owed::Wait(Due {
            rank: new_rank(due.rank),
            ..due.clone()
        })
    })
}

/// The FR-196 normal form, the model clocks' ranks compacted together with
/// the obligations' before the operands are put in byte order.
#[implements("FR-196-AC-19")]
pub(super) fn settle_form<M: Clone>(model: &mut [ClockPlace], owed: &Owed<M>) -> Owed<M> {
    let tidied = tidy(owed);
    tidy(&renumber(model, &tidied))
}

// --- Reading positions ----------------------------------------------------

/// `S` of a node at a position with predicate values `truth`; obligations it
/// creates start at elapsed 0 with `mark` and are read at once.
#[implements("FR-204-AC-21")]
fn enter<M: Clone>(
    clause: &Clause,
    node: usize,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    progress(clause, Progress::Enter(node), truth, mark)
}

/// `R` of one obligation at a position.
#[implements("FR-204-AC-21")]
fn observe<M: Clone>(
    clause: &Clause,
    due: &Due<M>,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    progress(
        clause,
        Progress::Observe(DueInput::Borrowed(due)),
        truth,
        mark,
    )
}

enum DueInput<'a, M> {
    Borrowed(&'a Due<M>),
    Owned(Due<M>),
}

enum Progress<'a, M> {
    Enter(usize),
    Observe(DueInput<'a, M>),
    Ready(Owed<M>),
    Binary(bool),
    Observed {
        kind: OpKind,
        itself: Owed<M>,
        _input: DueInput<'a, M>,
    },
}

#[implements("FR-204-AC-21")]
fn progress<M: Clone>(
    clause: &Clause,
    root: Progress<'_, M>,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    let mut pending = vec![root];
    let mut results = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            Progress::Ready(value) => results.push(value),
            Progress::Enter(at) => match &clause.nodes[at] {
                Node::Truth(value) => results.push(Owed::truth(*value)),
                Node::Predicate {
                    index, positive, ..
                } => results.push(Owed::truth(truth(*index) == *positive)),
                Node::Both(a, b) | Node::Either(a, b) => {
                    pending.push(Progress::Binary(matches!(clause.nodes[at], Node::Both(..))));
                    pending.push(Progress::Enter(*b));
                    pending.push(Progress::Enter(*a));
                }
                Node::Interval(number) => pending.push(Progress::Observe(DueInput::Owned(Due {
                    kind: clause.intervals[*number as usize].kind,
                    occurrence: *number,
                    whole: 0,
                    rank: 0,
                    mark: mark.clone(),
                }))),
            },
            Progress::Binary(all) => {
                let b = results.pop().expect("right progression was evaluated");
                let a = results.pop().expect("left progression was evaluated");
                results.push(if all {
                    Owed::All(vec![a, b])
                } else {
                    Owed::Any(vec![a, b])
                });
            }
            Progress::Observe(input) => {
                let due = match &input {
                    DueInput::Borrowed(due) => *due,
                    DueInput::Owned(due) => due,
                };
                let Some(interval) = clause.interval(due.occurrence) else {
                    results.push(Owed::Wait(due.clone()));
                    continue;
                };
                let inside = interval.span.holds(due.whole, due.rank);
                let itself = Owed::Wait(due.clone());
                let kind = interval.kind;
                pending.push(Progress::Observed {
                    kind,
                    itself,
                    _input: input,
                });
                if matches!(kind, OpKind::Until | OpKind::Release) {
                    pending.push(
                        interval
                            .guard
                            .map_or(Progress::Ready(Owed::Met), Progress::Enter),
                    );
                }
                pending.push(if inside {
                    Progress::Enter(interval.target)
                } else {
                    Progress::Ready(Owed::truth(matches!(
                        kind,
                        OpKind::Always | OpKind::Release
                    )))
                });
            }
            Progress::Observed {
                kind,
                itself,
                _input,
            } => {
                let guard = if matches!(kind, OpKind::Until | OpKind::Release) {
                    Some(results.pop().expect("guard progression was evaluated"))
                } else {
                    None
                };
                let target = results.pop().expect("target progression was evaluated");
                results.push(match kind {
                    OpKind::Eventually => Owed::Any(vec![target, itself]),
                    OpKind::Always => Owed::All(vec![target, itself]),
                    OpKind::Until => Owed::Any(vec![
                        target,
                        Owed::All(vec![guard.expect("until has a guard result"), itself]),
                    ]),
                    OpKind::Release => Owed::All(vec![
                        target,
                        Owed::Any(vec![guard.expect("release has a guard result"), itself]),
                    ]),
                });
            }
        }
    }
    results.pop().expect("progression root was evaluated")
}

/// The residual at position zero: `S` of the whole formula.
#[implements("FR-204-AC-21")]
pub(super) fn at_origin<M: Clone>(
    clause: &Clause,
    model: &mut [ClockPlace],
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    settle_form(model, &enter(clause, clause.top, truth, mark))
}

/// One later position: every obligation present is read once.
#[implements("FR-204-AC-21")]
pub(super) fn at_position<M: Clone>(
    clause: &Clause,
    model: &mut [ClockPlace],
    owed: &Owed<M>,
    truth: &dyn Fn(usize) -> bool,
    mark: &M,
) -> Owed<M> {
    let read = owed.each_due(&mut |due| observe(clause, due, truth, mark));
    settle_form(model, &read)
}

/// Move each obligation clock to `(whole, rank)` as `place` gives it; an
/// obligation now behind its span becomes its constant.
#[implements("FR-204-AC-21")]
pub(super) fn elapse<M: Clone>(
    clause: &Clause,
    model: &mut [ClockPlace],
    owed: &Owed<M>,
    place: &mut dyn FnMut(&Due<M>) -> (u64, u32),
) -> Owed<M> {
    let moved = owed.each_due(&mut |due| {
        let (whole, rank) = place(due);
        match clause.interval(due.occurrence) {
            Some(interval) if interval.span.behind(whole, rank) => {
                Owed::truth(interval.kind.on_expiry())
            }
            _ => Owed::Wait(Due {
                whole,
                rank,
                ..due.clone()
            }),
        }
    });
    settle_form(model, &moved)
}

/// One step of positive delay on the checker's region of the model clocks
/// and the obligation clocks together, then expiry.
#[implements("FR-204-AC-21")]
pub(super) fn after_delay<M: Clone>(
    clause: &Clause,
    model_caps: &[u64],
    model: &[ClockPlace],
    owed: &Owed<M>,
) -> Option<(Vec<ClockPlace>, Owed<M>)> {
    // One region clock per distinct (whole, rank, cap) of the obligations.
    let mut extra: Vec<(u64, u32, u64)> = Vec::new();
    for due in owed.dues() {
        let cap = clause.interval(due.occurrence)?.span.to.checked_add(1)?;
        let entry = (due.whole, due.rank, cap);
        if !extra.contains(&entry) {
            extra.push(entry);
        }
    }
    let mut caps = model_caps.to_vec();
    let mut places = model.to_vec();
    for (whole, rank, cap) in &extra {
        caps.push(*cap);
        places.push(if *rank == 0 {
            ClockPlace::Integer(*whole)
        } else {
            ClockPlace::Open {
                integer: *whole,
                class: *rank,
            }
        });
    }
    let next = CheckerRegion::from_places(&caps, &places)?
        .successor()
        .places();
    // FR-920 "Keys": a model clock past its largest constant `cap - 1` is
    // saturated whatever its fraction; the region's successor passes through
    // the open interval below the cap first.
    let mut new_model: Vec<ClockPlace> = next[..model.len()]
        .iter()
        .zip(model_caps)
        .map(|(place, cap)| match place {
            ClockPlace::Open { integer, .. } if integer.saturating_add(1) >= *cap => {
                ClockPlace::Saturated
            }
            other => *other,
        })
        .collect();
    let owed = elapse(clause, &mut new_model, owed, &mut |due| {
        let cap = clause
            .interval(due.occurrence)
            .map_or(0, |interval| interval.span.to + 1);
        let at = extra
            .iter()
            .position(|entry| *entry == (due.whole, due.rank, cap));
        match at.map(|at| next[model.len() + at]) {
            Some(ClockPlace::Integer(whole)) => (whole, 0),
            Some(ClockPlace::Open { integer, class }) => (integer, class),
            // Saturated: one past the upper end.
            Some(ClockPlace::Saturated) => (cap, 0),
            None => (due.whole, due.rank),
        }
    });
    Some((new_model, owed))
}

/// The residual's value where the run ends at a time-lock: a pending
/// `eventually` or `until` is never met, a pending `always` or `release`
/// holds (FSpec FR-416 "How claims read a time-lock").
#[implements("FR-204-AC-21")]
pub(super) fn at_time_lock<M: Clone>(owed: &Owed<M>) -> bool {
    let mut pending = vec![(std::slice::from_ref(owed).iter(), true)];
    let mut value = true;
    while let Some((items, all)) = pending.last_mut() {
        let Some(item) = items.next() else {
            pending.pop();
            if let Some((parent, parent_all)) = pending.last_mut() {
                if value != *parent_all {
                    *parent = [].iter();
                } else {
                    value = *parent_all;
                }
            }
            continue;
        };
        match item {
            Owed::All(children) | Owed::Any(children) => {
                value = matches!(item, Owed::All(_));
                pending.push((children.iter(), value));
            }
            leaf => {
                value = match leaf {
                    Owed::Met => true,
                    Owed::Broken => false,
                    Owed::Wait(due) => due.kind.on_expiry(),
                    _ => unreachable!(),
                };
                if value != *all {
                    *items = [].iter();
                }
            }
        }
    }
    value
}

// --- The reader -----------------------------------------------------------

/// Why the checker refuses a `["window",residual]` member.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum WindowKeyError {
    NotAMember,
    WrongLength,
    NotADecimal,
    WrongKind,
    NoSuchOccurrence,
    PastItsWindow,
    ConstantInsideConnective,
    SameConnectiveInside,
    OutOfOrder,
    RanksWithGap,
    /// The product key around the member is not a region key with a
    /// `["window",residual]` monitor and no claim clock.
    NotAWindowKey,
}

fn number<N: std::str::FromStr>(value: &Value) -> Result<N, WindowKeyError> {
    match value.as_str() {
        Some("0") => "0".parse().map_err(|_| WindowKeyError::NotADecimal),
        Some(text)
            if !text.is_empty()
                && !text.starts_with('0')
                && text.chars().all(|c| c.is_ascii_digit()) =>
        {
            text.parse().map_err(|_| WindowKeyError::NotADecimal)
        }
        _ => Err(WindowKeyError::NotADecimal),
    }
}

#[implements("FR-196-AC-19")]
fn parse(clause: &Clause, value: &Value) -> Result<Owed<()>, WindowKeyError> {
    struct Frame<'a> {
        items: std::slice::Iter<'a, Value>,
        all: bool,
        parts: Vec<Owed<()>>,
        last: Option<Vec<u8>>,
        child: &'a Value,
    }
    let mut pending: Vec<Frame<'_>> = Vec::new();
    let mut current = value;
    loop {
        let Some(items) = current.as_array() else {
            return Err(WindowKeyError::NotAMember);
        };
        let Some(head) = items.first().and_then(Value::as_str) else {
            return Err(WindowKeyError::NotAMember);
        };
        if (head == "accept" || head == "reject") && items.len() != 1 {
            return Err(WindowKeyError::WrongLength);
        }
        if head == "and" || head == "or" {
            if items.len() < 3 {
                return Err(WindowKeyError::WrongLength);
            }
            let all = head == "and";
            let mut children = items[1..].iter();
            let child = children
                .next()
                .expect("a connective has at least two children");
            pending.push(Frame {
                items: children,
                all,
                parts: Vec::new(),
                last: None,
                child,
            });
            current = child;
            continue;
        }
        let mut part = if head == "accept" || head == "reject" {
            Owed::truth(head == "accept")
        } else {
            parse_due(clause, items, head)?
        };
        loop {
            let Some(frame) = pending.last_mut() else {
                return Ok(part);
            };
            if part.settled().is_some() {
                return Err(WindowKeyError::ConstantInsideConnective);
            }
            if matches!(
                (&part, frame.all),
                (Owed::All(_), true) | (Owed::Any(_), false)
            ) {
                return Err(WindowKeyError::SameConnectiveInside);
            }
            let bytes = bytes_of(frame.child);
            if frame.last.as_ref().is_some_and(|last| bytes <= *last) {
                return Err(WindowKeyError::OutOfOrder);
            }
            frame.last = Some(bytes);
            frame.parts.push(part);
            if let Some(child) = frame.items.next() {
                frame.child = child;
                current = child;
                break;
            }
            let frame = pending.pop().expect("the connective frame is present");
            part = if frame.all {
                Owed::All(frame.parts)
            } else {
                Owed::Any(frame.parts)
            };
        }
    }
}

#[implements("FR-196-AC-19")]
fn parse_due(clause: &Clause, items: &[Value], head: &str) -> Result<Owed<()>, WindowKeyError> {
    if items.len() != 4 {
        return Err(WindowKeyError::WrongLength);
    }
    let kind = OpKind::from_wire(head).ok_or(WindowKeyError::WrongKind)?;
    let occurrence: u64 = number(&items[1])?;
    let whole: u64 = number(&items[2])?;
    let rank: u32 = number(&items[3])?;
    let interval = clause
        .interval(occurrence)
        .ok_or(WindowKeyError::NoSuchOccurrence)?;
    if interval.kind != kind {
        return Err(WindowKeyError::WrongKind);
    }
    if interval.span.behind(whole, rank) {
        return Err(WindowKeyError::PastItsWindow);
    }
    Ok(Owed::Wait(Due {
        kind,
        occurrence,
        whole,
        rank,
        mark: (),
    }))
}

/// Read a residual member of a key whose model clocks have the fraction
/// ranks `model_ranks` (0 for an integer or saturated clock). The member
/// must be in normal form for `clause`, and the model and obligation ranks
/// together must be `1..=K`; no spelling is repaired.
pub(super) fn read_window_member(
    clause: &Clause,
    value: &Value,
    model_ranks: &[u32],
) -> Result<Owed<()>, WindowKeyError> {
    let owed = parse(clause, value)?;
    let mut ranks: Vec<u32> = owed.dues().iter().map(|due| due.rank).collect();
    ranks.extend_from_slice(model_ranks);
    ranks.retain(|rank| *rank != 0);
    ranks.sort_unstable();
    ranks.dedup();
    for (at, rank) in ranks.iter().enumerate() {
        if *rank as usize != at + 1 {
            return Err(WindowKeyError::RanksWithGap);
        }
    }
    Ok(owed)
}

/// Read the `["window",residual]` member of a document's product key for
/// the claim `clause`: the fraction ranks of the key's model clocks, then
/// [`read_window_member`] over them. A window claim's key is a region key
/// whose monitor is the window member and which carries no claim clock: the
/// obligations hold every clock the claim adds (FR-920 "Keys").
pub(super) fn read_window_key(clause: &Clause, key: &[u8]) -> Result<Owed<()>, WindowKeyError> {
    let shape = WindowKeyError::NotAWindowKey;
    let root: Value = serde_json::from_slice(key).map_err(|_| shape)?;
    let root = crate::MonitorMember::from(root);
    let monitor = root.get(5).and_then(Value::as_array).ok_or(shape)?;
    let [tag, residual] = monitor.as_slice() else {
        return Err(shape);
    };
    if tag.as_str() != Some("window") {
        return Err(shape);
    }
    let region = root.get(4).and_then(|model| model.get(1)).ok_or(shape)?;
    if region.get(0).and_then(Value::as_str) != Some("region")
        || !region.get(5).is_some_and(Value::is_null)
    {
        return Err(shape);
    }
    let mut model_ranks = Vec::new();
    for clock in region.get(4).and_then(Value::as_array).ok_or(shape)? {
        let fraction = clock.get(3).ok_or(shape)?;
        model_ranks.push(number::<u32>(fraction)?);
    }
    read_window_member(clause, residual, &model_ranks)
}

// --- The symbolic walk -----------------------------------------------------
//
// The region route keeps an obligation's clock as its exact age in the
// model's time unit, beside the model clocks' exact values (FR-922-AC-10).
// The places and the fraction ranks are derived from the ages, jointly with
// the model clocks, whenever a key or a delay needs them; no grid bounds the
// number of classes. A region's representative uses one more tick a unit than
// the region has fraction classes.

/// The exact age of an obligation clock, in the model's time unit. An age is
/// admitted once into the check's storage and shared by every residual that
/// carries it, so a residual copies its obligations without copying ages.
pub(super) type Age = filament_exact::StorageBox<Rational>;

/// `value` admitted as an obligation age.
///
/// # Errors
///
/// The check's stop record when the storage bound is reached.
pub(super) fn held(
    meter: &ProbabilityCheck<'_>,
    value: Rational,
) -> Result<Age, ProbabilityDocumentError> {
    filament_exact::StorageBox::admitted(value, meter.bounds(), meter.storage())
        .map_err(|stop| meter.stop_error(stop))
}

/// The cap of an obligation's clock: one past the upper end of its span.
fn cap_of(clause: &Clause, due: &Due<Age>) -> Option<u64> {
    clause.interval(due.occurrence)?.span.to.checked_add(1)
}

/// The places of the model clocks `model` (values in the time unit, each below
/// its region cap in `caps` or saturated) and the residual with every
/// obligation placed from its age: the fraction ranks are taken over the
/// unsaturated model clocks and the obligations together, an obligation past
/// its window is its constant, and the result is in normal form. `base` is the
/// ticks a time unit of the plain LCD grid the places count in.
///
/// # Errors
///
/// The check's stop record when exact arithmetic reaches a bound.
/// Clock places and the obligations they leave owed, when the clause races.
pub(super) type Placed = Option<(Vec<ClockPlace>, Owed<Age>)>;

/// Model clock values and the obligations they leave owed, when the places lift.
pub(super) type Lifted = Option<(Vec<Rational>, Owed<Age>)>;

#[implements("FR-920-AC-2", "FR-196-AC-19")]
pub(super) fn place(
    clause: &Clause,
    model: &[Rational],
    caps: &[u64],
    base: u64,
    owed: &Owed<Age>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Placed, ProbabilityDocumentError> {
    let Some(coordinates) = race_clocks(clause, owed) else {
        return Ok(None);
    };
    let mut values = Vec::new();
    values
        .try_reserve_exact(model.len().saturating_add(coordinates.len()))
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for value in model {
        values.push(meter.copy(value)?);
    }
    let mut all_caps = caps.to_vec();
    for (age, cap) in &coordinates {
        values.push(meter.copy(age)?);
        all_caps.push(*cap);
    }
    let Some(region) = CheckerRegion::from_valuation(&values, &all_caps, base, meter)? else {
        return Ok(None);
    };
    let places = region.places();
    let (model_places, due_places) = places.split_at(model.len());
    let mut model_places = model_places.to_vec();
    let owed = elapse(clause, &mut model_places, owed, &mut |due| {
        let cap = cap_of(clause, due).unwrap_or(0);
        let at = coordinates
            .iter()
            .position(|(age, held)| *age == due.mark && *held == cap);
        match at.and_then(|at| due_places.get(at)) {
            Some(ClockPlace::Integer(whole)) => (*whole, 0),
            Some(ClockPlace::Open { integer, class }) => (*integer, *class),
            // Saturated: past the upper end.
            _ => (cap, 0),
        }
    });
    Ok(Some((model_places, owed)))
}

/// The exact values of places in the representative of their region: the
/// ticks a unit are one more than the fraction classes, so a class `k` is `k`
/// of that many parts above its integer. The model clocks come first, in the
/// order of `places`, with their `caps`; each obligation then carries the age
/// its own place gives, its places already compacted with the model's.
///
/// # Errors
///
/// The check's stop record when exact arithmetic reaches a bound.
#[implements("FR-920-AC-2", "FR-922-AC-10")]
pub(super) fn lift(
    places: &[ClockPlace],
    caps: &[u64],
    base: u64,
    owed: &Owed<Age>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Lifted, ProbabilityDocumentError> {
    let classes = places
        .iter()
        .filter_map(|place| match place {
            ClockPlace::Open { class, .. } => Some(*class),
            _ => None,
        })
        .chain(owed.dues().iter().map(|due| due.rank))
        .max()
        .unwrap_or(0);
    // u64 wholes times at most u32::MAX+1 parts, plus a rank, fit i128.
    let parts = u128::from(classes) + 1;
    let Ok(denominator) = i128::try_from(parts * u128::from(base)) else {
        return Ok(None);
    };
    let denominator = Integer::from(denominator);
    let value = |whole: u64, rank: u32| -> Result<Option<Rational>, ProbabilityDocumentError> {
        let Ok(numerator) = i128::try_from(u128::from(whole) * parts + u128::from(rank)) else {
            return Ok(None);
        };
        if denominator.is_zero() {
            return Ok(None);
        }
        meter
            .ratio(&Integer::from(numerator), &denominator)
            .map(Some)
    };
    let mut model = Vec::new();
    model
        .try_reserve_exact(places.len())
        .map_err(|_| ProbabilityDocumentError::Malformed)?;
    for (place, cap) in places.iter().zip(caps) {
        let point = match place {
            ClockPlace::Integer(whole) => value(*whole, 0)?,
            ClockPlace::Open { integer, class } => value(*integer, *class)?,
            ClockPlace::Saturated => value(*cap, 0)?,
        };
        let Some(point) = point else {
            return Ok(None);
        };
        model.push(point);
    }
    let mut lifted = true;
    let mut failure = None;
    let owed = owed.each_due(&mut |due| {
        let mark = match value(due.whole, due.rank) {
            Ok(Some(mark)) => held(meter, mark),
            Ok(None) => {
                lifted = false;
                return Owed::Wait(due.clone());
            }
            Err(error) => Err(error),
        };
        match mark {
            Ok(mark) => Owed::Wait(Due {
                mark,
                ..due.clone()
            }),
            Err(error) => {
                failure.get_or_insert(error);
                Owed::Wait(due.clone())
            }
        }
    });
    if let Some(error) = failure {
        return Err(error);
    }
    Ok(lifted.then_some((model, owed)))
}

/// Every obligation's age advanced by `by`.
///
/// # Errors
///
/// The check's stop record when exact arithmetic reaches a bound.
pub(super) fn aged(
    owed: &Owed<Age>,
    by: &Rational,
    meter: &ProbabilityCheck<'_>,
) -> Result<Owed<Age>, ProbabilityDocumentError> {
    let mut failure = None;
    let aged = owed.each_due(&mut |due| match meter
        .add(&due.mark, by)
        .and_then(|mark| held(meter, mark))
    {
        Ok(mark) => Owed::Wait(Due {
            mark,
            ..due.clone()
        }),
        Err(error) => {
            failure.get_or_insert(error);
            Owed::Wait(due.clone())
        }
    });
    match failure {
        Some(error) => Err(error),
        None => Ok(aged),
    }
}

/// Distinct obligation clock coordinates in canonical operand order, with
/// each obligation's own comparison cap. Equal ages with different expiry
/// bounds remain distinct dimensions of the race region.
#[implements("FR-204-AC-21")]
pub(super) fn race_clocks(clause: &Clause, owed: &Owed<Age>) -> Option<Vec<(Age, u64)>> {
    let mut pending = vec![owed];
    let mut clocks: Vec<(Age, u64)> = Vec::new();
    while let Some(node) = pending.pop() {
        match node {
            Owed::Wait(due) => {
                let coordinate = (due.mark.clone(), cap_of(clause, due)?);
                if !clocks.contains(&coordinate) {
                    clocks.push(coordinate);
                }
            }
            Owed::All(operands) | Owed::Any(operands) => pending.extend(operands.iter().rev()),
            Owed::Met | Owed::Broken => {}
        }
    }
    Some(clocks)
}

/// Clock places of a validated residual, in canonical operand order.
pub(super) fn race_places<M: Clone>(
    clause: &Clause,
    owed: &Owed<M>,
) -> Option<Vec<(ClockPlace, u64)>> {
    let mut pending = vec![owed];
    let mut clocks = Vec::new();
    while let Some(node) = pending.pop() {
        match node {
            Owed::Wait(due) => {
                let cap = clause.interval(due.occurrence)?.span.to.checked_add(1)?;
                let place = if due.rank == 0 {
                    ClockPlace::Integer(due.whole)
                } else {
                    ClockPlace::Open {
                        integer: due.whole,
                        class: due.rank,
                    }
                };
                if !clocks.contains(&(place, cap)) {
                    clocks.push((place, cap));
                }
            }
            Owed::All(operands) | Owed::Any(operands) => pending.extend(operands.iter().rev()),
            Owed::Met | Owed::Broken => {}
        }
    }
    Some(clocks)
}

/// The model clock values, their caps and the clock base a race cell is read against.
pub(super) struct RaceClocks<'a> {
    pub(super) model: &'a [Rational],
    pub(super) caps: &'a [u64],
    pub(super) base: u64,
}

/// Reconstruct the monitor at one selected symbolic race cell: each
/// obligation takes the age `after` gives its coordinate in `before`, and
/// those past their window expire before the landed position is read.
#[implements("FR-204-AC-21")]
pub(super) fn at_race_clocks(
    clause: &Clause,
    owed: &Owed<Age>,
    before: &[(Age, u64)],
    after: &[Age],
    clocks: RaceClocks<'_>,
    meter: &ProbabilityCheck<'_>,
) -> Result<Option<Owed<Age>>, ProbabilityDocumentError> {
    let RaceClocks { model, caps, base } = clocks;
    if before.len() != after.len() {
        return Ok(None);
    }
    let mut complete = true;
    let mapped = owed.each_due(&mut |due| {
        let next = cap_of(clause, due)
            .and_then(|cap| {
                before
                    .iter()
                    .position(|(age, held)| *age == due.mark && *held == cap)
            })
            .and_then(|index| after.get(index))
            .cloned();
        if let Some(mark) = next {
            Owed::Wait(Due {
                mark,
                ..due.clone()
            })
        } else {
            complete = false;
            Owed::Wait(due.clone())
        }
    });
    if !complete {
        return Ok(None);
    }
    Ok(place(clause, model, caps, base, &mapped, meter)?.map(|(_, placed)| placed))
}

/// The residual without its marks.
#[implements("FR-204-AC-21")]
pub(super) fn forget<M: Clone>(owed: &Owed<M>) -> Owed<()> {
    fold_owed(
        owed,
        |leaf| match leaf {
            Owed::Met => Owed::Met,
            Owed::Broken => Owed::Broken,
            Owed::Wait(due) => Owed::Wait(Due {
                kind: due.kind,
                occurrence: due.occurrence,
                whole: due.whole,
                rank: due.rank,
                mark: (),
            }),
            Owed::All(_) | Owed::Any(_) => unreachable!("only leaves reach the leaf callback"),
        },
        |all, children| {
            if all {
                Owed::All(children)
            } else {
                Owed::Any(children)
            }
        },
    )
}

// --- The idle tail --------------------------------------------------------

/// The extremum the item's own optimization asks for.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum Extremum {
    Minimum,
    Maximum,
}

/// How a tail search ended.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(super) enum TailEnd {
    /// The value, the layer `k` that decided it, which of (a), (b), (c), and
    /// the tail count of item 6.
    Value {
        accepts: bool,
        layer: u64,
        rule: char,
        states: u64,
    },
    /// (d): more than the limit's states were counted.
    OverLimit { states: u64 },
}

/// One state of a tail search, keyed by its bytes.
#[derive(Clone)]
struct Idle {
    delayed: bool,
    model: Vec<ClockPlace>,
    owed: Owed<()>,
}

fn idle_bytes(idle: &Idle) -> Vec<u8> {
    let clocks: Vec<Value> = idle
        .model
        .iter()
        .map(|place| match place {
            ClockPlace::Integer(whole) => Value::from(format!("i{whole}")),
            ClockPlace::Open { integer, class } => Value::from(format!("o{integer}.{class}")),
            ClockPlace::Saturated => Value::from("s"),
        })
        .collect();
    let tag = if idle.delayed {
        "idle-delayed"
    } else {
        "idle-ready"
    };
    let value = Value::Array(vec![
        Value::from(tag),
        Value::Array(clocks),
        member(&idle.owed),
    ]);
    let bytes = bytes_of(&value);
    filament_canonical::drop_value(value);
    bytes
}

/// The tail truth of a node at `q`'s letter (FR-196 item 3).
#[implements("FR-196-AC-19")]
fn tail_truth_of(clause: &Clause, node: usize, truth: &dyn Fn(usize) -> bool) -> Option<bool> {
    enum Task {
        Visit(usize),
        Binary(bool),
        Interval(OpKind),
    }
    let mut pending = vec![Task::Visit(node)];
    let mut results = Vec::new();
    while let Some(task) = pending.pop() {
        match task {
            Task::Visit(at) => match &clause.nodes[at] {
                Node::Truth(value) => results.push(Some(*value)),
                Node::Predicate {
                    reads_clock: true, ..
                } => results.push(None),
                Node::Predicate {
                    index, positive, ..
                } => results.push(Some(truth(*index) == *positive)),
                Node::Both(a, b) | Node::Either(a, b) => {
                    pending.extend([
                        Task::Binary(matches!(clause.nodes[at], Node::Both(..))),
                        Task::Visit(*b),
                        Task::Visit(*a),
                    ]);
                }
                Node::Interval(number) => {
                    let interval = &clause.intervals[*number as usize];
                    pending.extend([Task::Interval(interval.kind), Task::Visit(interval.target)]);
                }
            },
            Task::Binary(all) => {
                let b = results.pop().expect("right tail truth was evaluated");
                let a = results.pop().expect("left tail truth was evaluated");
                results.push(if a == Some(!all) || b == Some(!all) {
                    Some(!all)
                } else if a == Some(all) && b == Some(all) {
                    Some(all)
                } else {
                    None
                });
            }
            Task::Interval(kind) => {
                let target = results.pop().expect("target tail truth was evaluated");
                results.push(match (kind, target) {
                    (OpKind::Eventually | OpKind::Until, Some(false)) => Some(false),
                    (OpKind::Always | OpKind::Release, Some(true)) => Some(true),
                    _ => None,
                });
            }
        }
    }
    results.pop().expect("tail truth root was evaluated")
}

/// `K` of item 5 (c), saturating.
fn layer_bound(clause: &Clause, obligations: u64) -> u64 {
    let n = clause.intervals.len() as u64;
    let depth = (n + 1).saturating_mul(clause.horizon().saturating_add(1));
    let mut total: u64 = 0;
    let mut term: u64 = 1;
    for d in 0..=depth {
        total = total.saturating_add(term);
        if total == u64::MAX || n == 0 {
            break;
        }
        if n == 1 {
            total = total.saturating_add(depth - d);
            break;
        }
        term = term.saturating_mul(n);
    }
    total.saturating_mul(obligations.saturating_add(2))
}

/// The value of the tail-entry state of `q` for the item's own `extremum`:
/// fold `q`'s residual, then search the idle-tail states layer by layer
/// (FR-196 items 2 to 6), counting at most `limit` states.
///
/// `truth(index, model)` is a predicate's value at `q`'s discrete state with
/// the model clocks at `model`.
#[implements("FR-196-AC-19")]
pub(super) fn idle_tail_value(
    clause: &Clause,
    model_caps: &[u64],
    model: &[ClockPlace],
    owed: &Owed<()>,
    truth: &dyn Fn(usize, &[ClockPlace]) -> bool,
    extremum: Extremum,
    limit: u64,
) -> Option<TailEnd> {
    let goal = extremum == Extremum::Maximum;
    let at_q = |index: usize| truth(index, model);
    let folded = owed.each_due(&mut |due| {
        let Some(interval) = clause.interval(due.occurrence) else {
            return Owed::Wait(due.clone());
        };
        match (interval.kind, tail_truth_of(clause, interval.target, &at_q)) {
            (OpKind::Eventually | OpKind::Until, Some(false)) => Owed::Broken,
            (OpKind::Always | OpKind::Release, Some(true)) => Owed::Met,
            _ => Owed::Wait(due.clone()),
        }
    });
    let mut start_model = model.to_vec();
    let folded = settle_form(&mut start_model, &folded);
    let bound = layer_bound(clause, folded.dues().len() as u64);
    let bounded = clause.in_fragment();
    let mut known: BTreeSet<Vec<u8>> = BTreeSet::new();
    let mut frontier: BTreeMap<Vec<u8>, Idle> = BTreeMap::new();
    let first = Idle {
        delayed: false,
        model: start_model,
        owed: folded,
    };
    frontier.insert(idle_bytes(&first), first);
    let mut layer: u64 = 0;
    loop {
        // Complete the layer under delays.
        let mut layer_states: BTreeMap<Vec<u8>, Idle> = BTreeMap::new();
        let mut work: Vec<(Vec<u8>, Idle)> = frontier.into_iter().collect();
        while let Some((bytes, idle)) = work.pop() {
            if !known.insert(bytes.clone()) {
                continue;
            }
            if known.len() as u64 > limit {
                return Some(TailEnd::OverLimit {
                    states: known.len() as u64,
                });
            }
            if idle.owed.settled().is_none() {
                let open = idle
                    .model
                    .iter()
                    .all(|place| !matches!(place, ClockPlace::Integer(_)))
                    && idle.owed.dues().iter().all(|due| due.rank > 0);
                if open {
                    let stay = Idle {
                        delayed: true,
                        ..idle.clone()
                    };
                    work.push((idle_bytes(&stay), stay));
                }
                let (model_after, owed_after) =
                    after_delay(clause, model_caps, &idle.model, &idle.owed)?;
                let moved = Idle {
                    delayed: true,
                    model: model_after,
                    owed: owed_after,
                };
                work.push((idle_bytes(&moved), moved));
            }
            layer_states.insert(bytes, idle);
        }
        let states = known.len() as u64;
        if layer_states
            .values()
            .any(|idle| idle.owed.settled() == Some(goal))
        {
            return Some(TailEnd::Value {
                accepts: goal,
                layer,
                rule: 'a',
                states,
            });
        }
        if bounded && layer >= bound {
            return Some(TailEnd::Value {
                accepts: !goal,
                layer,
                rule: 'c',
                states,
            });
        }
        frontier = BTreeMap::new();
        for idle in layer_states.values() {
            if !idle.delayed || idle.owed.settled().is_some() {
                continue;
            }
            let mut stutter_model = idle.model.clone();
            let places = idle.model.clone();
            let letter = |index: usize| truth(index, &places);
            let owed = at_position(clause, &mut stutter_model, &idle.owed, &letter, &());
            let read = Idle {
                delayed: false,
                model: stutter_model,
                owed,
            };
            let bytes = idle_bytes(&read);
            if !known.contains(&bytes) {
                frontier.insert(bytes, read);
            }
        }
        if frontier.is_empty() {
            return Some(TailEnd::Value {
                accepts: !goal,
                layer,
                rule: 'b',
                states,
            });
        }
        layer += 1;
    }
}

#[cfg(test)]
mod stack_tests;

#[cfg(test)]
mod tests {
    //! Each test reads the hand vectors itself; none uses the producer.

    use super::*;
    use crate::probability_certificate::region_key::NativeRegionKey;
    use fsl_replay_base::test_support::prelude::*;
    use ix_trace_rs::trace;

    fn with_check<T>(body: impl FnOnce(&ProbabilityCheck<'_>) -> T) -> T {
        let limits = crate::probability_certificate::document::tests::limits();
        let fixture = FixtureContext::new();
        let bounds = crate::probability_certificate::ProbabilityBounds::new(
            &limits,
            fixture.bounds().cancel(),
        );
        let check = ProbabilityCheck::start(&bounds);
        body(&check)
    }

    #[test]
    #[trace("FR-204-AC-21")]
    fn race_clocks_keep_distinct_expiry_caps_and_expire_at_the_selected_region() {
        let clause = Clause::new(&Written::And(
            Box::new(Written::Eventually(
                Span::closed(0, 1),
                Box::new(Written::Predicate {
                    index: 0,
                    reads_clock: false,
                }),
            )),
            Box::new(Written::Always(
                Span::closed(0, 3),
                Box::new(Written::Predicate {
                    index: 1,
                    reads_clock: false,
                }),
            )),
        ));
        let owed = at_origin(&clause, &mut [], &|index| index == 1, &age(0, 1));
        let clocks = race_clocks(&clause, &owed).expect("pending interval clocks");
        assert_eq!(clocks, vec![(age(0, 1), 4), (age(0, 1), 2)]);
        let at = |ages: &[Age]| {
            with_check(|check| {
                at_race_clocks(
                    &clause,
                    &owed,
                    &clocks,
                    ages,
                    RaceClocks {
                        model: &[],
                        caps: &[],
                        base: 1,
                    },
                    check,
                )
            })
        };
        let pending = at(&[age(2, 3), age(2, 3)])
            .expect("the race clocks are admitted")
            .expect("inside both intervals");
        assert_eq!(pending.settled(), None);
        let expired = at(&[age(2, 1), age(2, 1)])
            .expect("the race clocks are admitted")
            .expect("after the first expiry");
        assert_eq!(expired.settled(), Some(false));
        assert!(at(&[age(2, 1)])
            .expect("the race clocks are admitted")
            .is_none());
    }

    fn age(numerator: u64, denominator: u64) -> Age {
        with_check(|check| {
            let value = check
                .ratio(&Integer::from(numerator), &Integer::from(denominator))
                .expect("an age");
            held(check, value).expect("the age is admitted")
        })
    }

    fn load(file: &str) -> Option<Value> {
        let text = std::fs::read_to_string(format!(
            "{}/../testdata/timed/{file}",
            env!("CARGO_MANIFEST_DIR")
        ))
        .ok()?;
        Some(serde_json::from_str(&text).expect("hand vectors are JSON"))
    }

    fn written(value: &Value, clocked: &[u64]) -> Written {
        let sub = |key: &str| Box::new(written(&value[key], clocked));
        let two = |key: &str| {
            let pair = value[key].as_array().expect("a pair");
            (
                Box::new(written(&pair[0], clocked)),
                Box::new(written(&pair[1], clocked)),
            )
        };
        let object = value.as_object().expect("a formula object");
        if let Some(index) = object.get("atom").and_then(Value::as_u64) {
            return Written::Predicate {
                index: index as usize,
                reads_clock: clocked.contains(&index),
            };
        }
        if let Some(truth) = object.get("const").and_then(Value::as_bool) {
            return Written::Truth(truth);
        }
        if object.contains_key("not") {
            return Written::Not(sub("not"));
        }
        if object.contains_key("and") {
            let (a, b) = two("and");
            return Written::And(a, b);
        }
        if object.contains_key("or") {
            let (a, b) = two("or");
            return Written::Or(a, b);
        }
        if object.contains_key("implies") {
            let (a, b) = two("implies");
            return Written::Implies(a, b);
        }
        let ends = value["interval"].as_array().expect("an interval");
        let span = Span::closed(
            ends[0].as_u64().expect("from"),
            ends[1].as_u64().expect("to"),
        );
        match value["op"].as_str() {
            Some("eventually") => Written::Eventually(span, sub("body")),
            Some("always") => Written::Always(span, sub("body")),
            Some("until") => Written::Until(span, sub("left"), sub("right")),
            other => panic!("operator {other:?}"),
        }
    }

    /// The test's own reading of a residual in the wire grammar, accepting
    /// any spelling.
    fn loose(value: &Value) -> Owed<()> {
        let items = value.as_array().expect("an array");
        let parts = || items[1..].iter().map(loose).collect();
        match items[0].as_str().expect("a head") {
            "accept" => Owed::Met,
            "reject" => Owed::Broken,
            "and" => Owed::All(parts()),
            "or" => Owed::Any(parts()),
            kind => {
                let n = |at: usize| {
                    items[at]
                        .as_str()
                        .expect("a string")
                        .parse::<u64>()
                        .expect("a number")
                };
                Owed::Wait(Due {
                    kind: OpKind::from_wire(kind).expect("a kind"),
                    occurrence: n(1),
                    whole: n(2),
                    rank: n(3) as u32,
                    mark: (),
                })
            }
        }
    }

    fn ranks(value: &Value) -> Vec<u32> {
        value
            .as_array()
            .expect("ranks")
            .iter()
            .map(|rank| rank.as_u64().expect("a rank") as u32)
            .collect()
    }

    fn model_of(ranks: &[u32]) -> Vec<ClockPlace> {
        ranks
            .iter()
            .map(|rank| {
                if *rank == 0 {
                    ClockPlace::Integer(0)
                } else {
                    ClockPlace::Open {
                        integer: 0,
                        class: *rank,
                    }
                }
            })
            .collect()
    }

    fn ranks_of(model: &[ClockPlace]) -> Vec<u32> {
        model
            .iter()
            .map(|place| match place {
                ClockPlace::Open { class, .. } => *class,
                _ => 0,
            })
            .collect()
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_checker_writes_the_hand_byte_vectors() {
        let Some(vectors) = load("window_residual_bytes.json") else {
            return;
        };
        for vector in vectors["encode"].as_array().expect("encode") {
            let name = vector["name"].as_str().unwrap_or("?");
            let clause = Clause::new(&written(
                &vectors["formulas"][vector["formula"].as_str().expect("a formula")],
                &[],
            ));
            let mut model = model_of(&ranks(&vector["model_classes"]));
            let settled = settle_form(&mut model, &loose(&vector["input"]));
            let (_, bytes) = write_member(&settled);
            assert_eq!(
                std::str::from_utf8(&bytes).expect("UTF-8"),
                vector["bytes"].as_str().expect("bytes"),
                "{name}"
            );
            let after = ranks(&vector["model_classes_after"]);
            assert_eq!(ranks_of(&model), after, "{name}");
            let wire: Value = serde_json::from_slice(&bytes).expect("JSON");
            let read = read_window_member(&clause, &wire, &after)
                .unwrap_or_else(|error| panic!("{name}: {error:?}"));
            assert_eq!(write_member(&read).1, bytes, "{name}");
        }
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_checker_refuses_every_hand_non_normal_member() {
        let Some(vectors) = load("window_residual_bytes.json") else {
            return;
        };
        for vector in vectors["refuse"].as_array().expect("refuse") {
            let name = vector["name"].as_str().unwrap_or("?");
            let clause = Clause::new(&written(
                &vectors["formulas"][vector["formula"].as_str().expect("a formula")],
                &[],
            ));
            let wire: Value =
                serde_json::from_str(vector["wire"].as_str().expect("wire")).expect("JSON");
            let error = read_window_member(&clause, &wire, &ranks(&vector["model_classes"]))
                .err()
                .unwrap_or_else(|| panic!("{name}: accepted"));
            let reason = match error {
                WindowKeyError::NotAMember => "shape",
                WindowKeyError::WrongLength => "arity",
                WindowKeyError::NotADecimal => "decimal",
                WindowKeyError::WrongKind => "kind",
                WindowKeyError::NoSuchOccurrence => "occurrence",
                WindowKeyError::PastItsWindow => "expired",
                WindowKeyError::ConstantInsideConnective => "constant operand",
                WindowKeyError::SameConnectiveInside => "nested connective",
                WindowKeyError::OutOfOrder => "order",
                WindowKeyError::RanksWithGap => "class gap",
                WindowKeyError::NotAWindowKey => "key",
            };
            assert_eq!(
                reason,
                vector["reason"].as_str().expect("a reason"),
                "{name}"
            );
        }
    }

    /// Exact time stamps as `(numerator, denominator)`.
    fn stamp(text: &str) -> (u64, u64) {
        text.split_once('/').map_or_else(
            || (text.parse().expect("n"), 1),
            |(n, d)| (n.parse().expect("n"), d.parse().expect("d")),
        )
    }

    /// Run a hand word on the checker's monitor. Each obligation's mark is its
    /// start time in `1/unit` steps; before each read every clock is placed
    /// from its exact elapsed time, the ranks taken over the clocks present.
    fn replay_word(word: &Value) {
        let name = word["name"].as_str().unwrap_or("?");
        let clause = Clause::new(&written(&word["formula"], &[]));
        let positions = word["positions"].as_array().expect("positions");
        // A common multiple of the denominators: every time stamp is then a
        // whole number of `1/unit` steps.
        let mut unit: u64 = 1;
        for position in positions {
            let (_, d) = stamp(position["time"].as_str().expect("a time"));
            if !unit.is_multiple_of(d) {
                unit *= d;
            }
        }
        let at = |position: &Value| {
            let (n, d) = stamp(position["time"].as_str().expect("a time"));
            n * unit / d
        };
        let truths = |position: &Value| -> Vec<bool> {
            position["atoms"]
                .as_array()
                .expect("atoms")
                .iter()
                .map(|atom| atom.as_bool().expect("a truth"))
                .collect()
        };
        let pass_time = |owed: &Owed<u64>, now: u64| -> Owed<u64> {
            let elapsed: Vec<u64> = owed.dues().iter().map(|due| now - due.mark).collect();
            let mut fractions: Vec<u64> = elapsed
                .iter()
                .map(|e| e % unit)
                .filter(|f| *f > 0)
                .collect();
            fractions.sort_unstable();
            fractions.dedup();
            elapse(&clause, &mut [], owed, &mut |due| {
                let e = now - due.mark;
                let rank = if e.is_multiple_of(unit) {
                    0
                } else {
                    fractions
                        .iter()
                        .position(|f| *f == e % unit)
                        .expect("present") as u32
                        + 1
                };
                (e / unit, rank)
            })
        };
        let check_after = |index: usize, owed: &Owed<u64>| {
            if let Some(expected) = word["residual_after"][index.to_string()].as_str() {
                let (_, bytes) = write_member(owed);
                assert_eq!(
                    std::str::from_utf8(&bytes).expect("UTF-8"),
                    expected,
                    "{name} {index}"
                );
            }
        };
        let mut now = at(&positions[0]);
        let first = truths(&positions[0]);
        let mut owed = at_origin(&clause, &mut [], &|i| first[i], &now);
        check_after(0, &owed);
        for (index, position) in positions.iter().enumerate().skip(1) {
            let then = at(position);
            if then != now {
                owed = pass_time(&owed, then);
                now = then;
            }
            let letter = truths(position);
            owed = at_position(&clause, &mut [], &owed, &|i| letter[i], &now);
            check_after(index, &owed);
        }
        let value = if word["end"] == "time-lock" {
            at_time_lock(&owed)
        } else {
            pass_time(&owed, now + unit * (clause.horizon() + 1))
                .settled()
                .unwrap_or_else(|| panic!("{name}: still pending past the horizon"))
        };
        assert_eq!(value, word["value"] == 1, "{name}");
    }

    #[trace("FR-196-AC-19", "FR-204-AC-21")]
    #[test]
    fn the_checker_monitor_reads_every_hand_word_pointwise() {
        let Some(vectors) = load("window_words.json") else {
            return;
        };
        for word in vectors["words"].as_array().expect("words") {
            replay_word(word);
        }
    }

    fn clock_place(text: &str) -> ClockPlace {
        if text == "s" {
            return ClockPlace::Saturated;
        }
        let rest = &text[1..];
        if text.starts_with('i') {
            ClockPlace::Integer(rest.parse().expect("whole"))
        } else {
            let (whole, rank) = rest.split_once('.').expect("oN.K");
            ClockPlace::Open {
                integer: whole.parse().expect("whole"),
                class: rank.parse().expect("rank"),
            }
        }
    }

    #[trace("FR-196-AC-19")]
    #[test]
    fn the_checker_tail_search_gives_every_hand_tail() {
        let Some(vectors) = load("window_words.json") else {
            return;
        };
        for case in vectors["tails"].as_array().expect("tails") {
            let name = case["name"].as_str().unwrap_or("?");
            let clocked: Vec<u64> = case["clocked"]
                .as_array()
                .expect("clocked")
                .iter()
                .map(|atom| atom.as_u64().expect("an atom"))
                .collect();
            let clause = Clause::new(&written(&case["formula"], &clocked));
            let caps: Vec<u64> = case["model"]
                .as_array()
                .expect("model")
                .iter()
                .map(|clock| clock["cap"].as_u64().expect("cap"))
                .collect();
            let model: Vec<ClockPlace> = case["model"]
                .as_array()
                .expect("model")
                .iter()
                .map(|clock| clock_place(clock["place"].as_str().expect("place")))
                .collect();
            let letter: Vec<bool> = case["letter"]
                .as_array()
                .expect("letter")
                .iter()
                .map(|atom| atom.as_bool().expect("a truth"))
                .collect();
            let wire: Value =
                serde_json::from_str(case["residual"].as_str().expect("residual")).expect("JSON");
            let owed = read_window_member(&clause, &wire, &ranks_of(&model))
                .unwrap_or_else(|error| panic!("{name}: {error:?}"));
            let extremum = if case["optimization"] == "minimum" {
                Extremum::Minimum
            } else {
                Extremum::Maximum
            };
            let end = idle_tail_value(
                &clause,
                &caps,
                &model,
                &owed,
                &|index, _| letter[index],
                extremum,
                case["limit"].as_u64().expect("limit"),
            )
            .unwrap_or_else(|| panic!("{name}: no region"));
            let expect = &case["expect"];
            match end {
                TailEnd::OverLimit { .. } => assert_eq!(expect, "limit", "{name}"),
                TailEnd::Value {
                    accepts,
                    layer,
                    rule,
                    states,
                } => {
                    assert_eq!(Value::from(u64::from(accepts)), expect["value"], "{name}");
                    assert_eq!(Value::from(layer), expect["layer"], "{name}");
                    assert_eq!(Value::from(rule.to_string()), expect["stop"], "{name}");
                    if !expect["count"].is_null() {
                        assert_eq!(Value::from(states), expect["count"], "{name}");
                    }
                }
            }
        }
    }

    /// FR-204's `Step`, `always[0 ms, 0 ms] eventually[2 ms, 2 ms]
    /// holds(not c.late)`: only position 0 is stamped 0, and no position is
    /// stamped 2 (the step is at 3), so the value is 0. Aged by exact delays
    /// with no read inside them, the residual rejects once the `eventually`
    /// clock passes 2; a reading of the 2 ms instant (`late` false there)
    /// would wrongly accept.
    #[trace("FR-204-AC-21")]
    #[test]
    fn the_symbolic_walk_reads_no_position_inside_a_delay() {
        let clause = Clause::new(&Written::Always(
            Span::closed(0, 0),
            Box::new(Written::Eventually(
                Span::closed(2, 2),
                Box::new(Written::Not(Box::new(Written::Predicate {
                    index: 0,
                    reads_clock: false,
                }))),
            )),
        ));
        let late = |value: bool| move |_: usize| value;
        let later = |owed: &Owed<Age>, by: Age| {
            with_check(|check| {
                let aged = aged(owed, &by, check).expect("the obligation ages");
                place(&clause, &[], &[], 1, &aged, check)
                    .expect("the obligation is placed")
                    .expect("the interval is mapped")
                    .1
            })
        };
        let origin = at_origin(&clause, &mut [], &late(false), &age(0, 1));
        assert_eq!(
            write_member(&origin).1,
            br#"["and",["always","0","0","0"],["eventually","1","0","0"]]"#.to_vec()
        );
        let owed = later(&origin, age(2, 1));
        assert_eq!(
            write_member(&owed).1,
            br#"["eventually","1","2","0"]"#.to_vec(),
            "at 2 ms the obligation is pending, and the delay read nothing"
        );
        assert_eq!(
            at_position(&clause, &mut [], &owed, &late(false), &age(0, 1)).settled(),
            Some(true),
            "a position at 2 ms with `late` false would meet it"
        );
        let past = later(&owed, age(1, 3));
        assert_eq!(past.settled(), Some(false), "past 2 ms it rejects");
        // The step at 3 ms reads `late` true: still rejected.
        let at_step = later(&past, age(2, 3));
        assert_eq!(
            at_position(&clause, &mut [], &at_step, &late(true), &age(0, 1)).settled(),
            Some(false)
        );
    }

    /// FR-920 "Keys": obligation fractions rank together with the model
    /// clocks'. A model clock at 2/3 and an `eventually` obligation at 1/3:
    /// the obligation holds class 1 and the model clock class 2; a saturated
    /// clock has none. The representative then has three parts a unit.
    #[trace("FR-196-AC-19", "FR-922-AC-10")]
    #[test]
    fn the_symbolic_walk_ranks_obligation_and_model_fractions_together() {
        let clause = Clause::new(&Written::Eventually(
            Span::closed(1, 2),
            Box::new(Written::Predicate {
                index: 0,
                reads_clock: false,
            }),
        ));
        let origin = at_origin(&clause, &mut [], &|_| false, &age(0, 1));
        let later =
            with_check(|check| aged(&origin, &age(1, 3), check).expect("the obligation ages"));
        let model_ages = [age(2, 3), age(3, 1)];
        let model = model_ages.map(|value| value.as_ref().fixture_copy());
        let caps = [3, 3];
        let (places, owed) = with_check(|check| {
            place(&clause, &model, &caps, 1, &later, check)
                .expect("the obligation is placed")
                .expect("the interval is mapped")
        });
        assert_eq!(
            places,
            vec![
                ClockPlace::Open {
                    integer: 0,
                    class: 2
                },
                ClockPlace::Saturated
            ]
        );
        assert_eq!(
            write_member(&owed).1,
            br#"["eventually","0","0","1"]"#.to_vec()
        );
        let (values, lifted) = with_check(|check| {
            lift(&places, &caps, 1, &owed, check)
                .expect("the places lift")
                .expect("the places are representable")
        });
        assert_eq!(
            values,
            vec![
                age(2, 3).as_ref().fixture_copy(),
                age(3, 1).as_ref().fixture_copy()
            ]
        );
        assert_eq!(race_clocks(&clause, &lifted), Some(vec![(age(1, 3), 3)]));
    }

    /// FR-922-AC-10: no class count is refused. A model clock and an
    /// obligation at each of twenty distinct fractions are placed with twenty
    /// classes, and the representative of the region holds them again.
    #[trace("FR-922-AC-10")]
    #[test]
    fn the_symbolic_walk_places_any_number_of_fraction_classes() {
        let clause = Clause::new(&Written::Eventually(
            Span::closed(0, 3),
            Box::new(Written::Predicate {
                index: 0,
                reads_clock: false,
            }),
        ));
        let origin = at_origin(&clause, &mut [], &|_| false, &age(0, 1));
        let model_ages: Vec<Age> = (1..=20).map(|k| age(k, 21)).collect();
        let model: Vec<Rational> = model_ages
            .iter()
            .map(|value| value.as_ref().fixture_copy())
            .collect();
        let caps = vec![5; 20];
        let (places, owed) = with_check(|check| {
            let aged = aged(&origin, &age(1, 2), check).expect("the obligation ages");
            place(&clause, &model, &caps, 1, &aged, check)
                .expect("the obligation is placed")
                .expect("the interval is mapped")
        });
        assert_eq!(ranks_of(&places).iter().max(), Some(&21));
        let (values, _) = with_check(|check| {
            lift(&places, &caps, 1, &owed, check)
                .expect("the places lift")
                .expect("the places are representable")
        });
        assert_eq!(values[0], age(1, 22).as_ref().fixture_copy());
        assert_eq!(values[19], age(21, 22).as_ref().fixture_copy());
        assert_eq!(owed.dues()[0].rank, 11);
    }

    fn window_key(model_class: u32, claim: bool, monitor: Value) -> Vec<u8> {
        let place = if model_class == 0 {
            ClockPlace::Integer(0)
        } else {
            ClockPlace::Open {
                integer: 0,
                class: model_class,
            }
        };
        crate::RegionKey {
            binding: None,
            discrete: serde_json::json!([]),
            unit: serde_json::json!(["unit", "ms"]),
            scale: 1,
            clocks: vec![crate::RegionClock {
                identity: serde_json::json!(["Step", "x", ["s", "object"]]),
                cap: 4,
                place,
            }],
            claim_clocks: if claim {
                vec![crate::ClaimClock::Deadline {
                    limit: 2,
                    place: ClockPlace::Integer(0),
                }]
            } else {
                Vec::new()
            },
            tail: crate::DigitalTail::Running,
            monitor: Some(monitor.into()),
            accumulator: None,
            pending: None,
            corner: None,
        }
        .encode()
        .expect("the shared encoder writes it")
        .as_bytes()
        .to_vec()
    }

    /// The checker reads a document's window key itself: the model clock
    /// classes and the obligation classes together must be `1..=K`, which the
    /// shared region key encoder does not check under a window monitor
    /// (FND-010). Each tampered member breaks one rule and is refused.
    #[trace("FR-196-AC-19")]
    #[test]
    fn the_checker_refuses_tampered_window_keys() {
        let clause = Clause::new(&Written::Always(
            Span::closed(0, 4),
            Box::new(Written::Eventually(
                Span::closed(2, 2),
                Box::new(Written::Predicate {
                    index: 0,
                    reads_clock: false,
                }),
            )),
        ));
        let window = |member: Value| serde_json::json!(["window", member]);
        let ok = window(serde_json::json!([
            "and",
            ["always", "0", "1", "1"],
            ["eventually", "1", "0", "1"]
        ]));
        assert!(read_window_key(&clause, &window_key(2, false, ok.clone())).is_ok());
        let refused = |model: u32, claim: bool, monitor: Value| {
            read_window_key(&clause, &window_key(model, claim, monitor.clone()))
                .err()
                .unwrap_or_else(|| panic!("accepted {monitor}"))
        };
        // Joint classes {1, 3}: the model clock holds 3 over an obligation 1.
        assert_eq!(refused(3, false, ok.clone()), WindowKeyError::RanksWithGap);
        // Classes {2} alone: no class 1.
        assert_eq!(
            refused(
                0,
                false,
                window(serde_json::json!(["eventually", "1", "0", "2"]))
            ),
            WindowKeyError::RanksWithGap
        );
        assert_eq!(
            refused(
                2,
                false,
                window(serde_json::json!([
                    "and",
                    ["eventually", "1", "0", "1"],
                    ["always", "0", "1", "1"]
                ]))
            ),
            WindowKeyError::OutOfOrder
        );
        assert_eq!(
            refused(
                2,
                false,
                window(serde_json::json!([
                    "and",
                    ["always", "0", "1", "1"],
                    ["always", "0", "1", "1"]
                ]))
            ),
            WindowKeyError::OutOfOrder,
            "a repeated operand"
        );
        assert_eq!(
            refused(
                2,
                false,
                window(serde_json::json!([
                    "and",
                    ["accept"],
                    ["eventually", "1", "0", "1"]
                ]))
            ),
            WindowKeyError::ConstantInsideConnective
        );
        assert_eq!(
            refused(
                2,
                false,
                window(serde_json::json!([
                    "and",
                    ["eventually", "0", "1", "1"],
                    ["eventually", "1", "0", "1"]
                ]))
            ),
            WindowKeyError::WrongKind,
            "occurrence 0 is an always"
        );
        assert_eq!(
            refused(
                0,
                false,
                window(serde_json::json!(["eventually", "1", "2", "1"]))
            ),
            WindowKeyError::PastItsWindow
        );
        assert_eq!(
            refused(0, true, window(serde_json::json!(["accept"]))),
            WindowKeyError::NotAWindowKey,
            "a window key carries no claim clock"
        );
        assert_eq!(
            refused(
                0,
                false,
                serde_json::json!(["deadline", "eventually", "pending"])
            ),
            WindowKeyError::NotAWindowKey
        );
    }
}
