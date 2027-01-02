// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-338's `["safety", branches]` state algebra (ADR-018 LA-2, §12): the
//! typed elementary configuration `[obligations, past, windows, acceptance]`,
//! its canonical sorted-set writer, and the reader that admits an imported
//! state against the checked formula it must resolve in.
//!
//! Every set is written sorted by complete canonical element octets and
//! without duplicates, so the key is a function of the facts alone and never
//! of the order a subset construction or a window insertion produced them. A
//! reader refuses an unsorted or duplicated set rather than repairing it.
//! Operand paths and operand vectors are ordered vectors and are never
//! sorted.

use std::collections::BTreeMap;

use filament_canonical::{Limits, Node, NodeRef};
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
use ix_trace_rs::implements;

use super::key::{ascending, canonical, decimal, decimal_wide, exactly, KeyRefusal, SubjectKind};
use super::key_history_buchi::{
    HistoryAssertion, HistoryAssertionOwner, HistoryDebt, HistoryMembership,
};
use crate::Enc;

/// The most operand paths a formula shape indexes: a shared checked node at
/// several paths is several occurrences, and the count is bounded.
const MAX_PATHS: usize = 1 << 16;

/// The polarity of a signed occurrence.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Polarity {
    /// `"positive"`.
    Positive,
    /// `"negative"`: the occurrence's dual.
    Negative,
}

impl Polarity {
    const fn as_str(self) -> &'static str {
        match self {
            Self::Positive => "positive",
            Self::Negative => "negative",
        }
    }
}

/// A signed occurrence `[o, s]`: an operand path from the checked formula's
/// root (the root is `[]`) and the polarity applied to the whole subformula.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Occurrence {
    /// The operand path: child positions in checked operand order.
    pub path: Vec<u64>,
    /// The polarity.
    pub polarity: Polarity,
}

impl Occurrence {
    /// The occurrence at `path` with `polarity`.
    pub fn new(path: Vec<u64>, polarity: Polarity) -> Self {
        Self { path, polarity }
    }

    pub(super) fn enc(&self) -> Vec<Enc> {
        vec![path_enc(&self.path), Enc::text(self.polarity.as_str())]
    }
}

/// An obligation of an elementary configuration.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Obligation {
    /// `[o,s]`: an unbounded or current subformula.
    Current(Occurrence),
    /// `[o,s,lower,upper]`: an open interval obligation, in remaining
    /// offsets; `upper` is `None` for `"open"`.
    Interval {
        /// The signed occurrence.
        occurrence: Occurrence,
        /// The remaining lower offset.
        lower: u64,
        /// The remaining upper offset, or `None` when open.
        upper: Option<u64>,
    },
}

impl Obligation {
    pub(super) fn occurrence(&self) -> &Occurrence {
        match self {
            Self::Current(occurrence) | Self::Interval { occurrence, .. } => occurrence,
        }
    }

    pub(super) fn enc(&self) -> Enc {
        match self {
            Self::Current(occurrence) => Enc::Array(occurrence.enc()),
            Self::Interval {
                occurrence,
                lower,
                upper,
            } => {
                let mut members = occurrence.enc();
                members.push(number_enc(*lower));
                members.push(upper.map_or_else(|| Enc::text("open"), number_enc));
                Enc::Array(members)
            }
        }
    }
}

/// A `windows` entry: the canonical storage of one signed future interval
/// occurrence's open obligations.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum Window {
    /// `[o,s,"deadline",d]`: the earliest remaining deadline of a lower-zero
    /// `F`/`U` with no interval in an operand.
    Deadline(Occurrence, u64),
    /// `[o,s,"extent",d]`: the furthest required remaining position of the
    /// same shape for `G`/`R`.
    Extent(Occurrence, u64),
    /// `[o,s,"offsets",pairs]`: the set of `[lower,upper]` remaining offsets
    /// of every other finite interval shape.
    Offsets(Occurrence, Vec<(u64, u64)>),
    /// `[o,s,"shift",d]`: an `[a,open]` occurrence before its lower shift
    /// completes.
    Shift(Occurrence, u64),
}

impl Window {
    /// Merge another counter for this signed occurrence when their shapes
    /// have a single normal form. Separate shifts retain separate offsets.
    pub(super) fn merge(&mut self, other: &Self) -> bool {
        if self.occurrence() != other.occurrence() {
            return false;
        }
        match (self, other) {
            (Self::Deadline(_, kept), Self::Deadline(_, new)) => *kept = (*kept).min(*new),
            (Self::Extent(_, kept), Self::Extent(_, new)) => *kept = (*kept).max(*new),
            (Self::Offsets(_, kept), Self::Offsets(_, new)) => kept.extend(new.iter().copied()),
            _ => return false,
        }
        true
    }

    pub(super) fn occurrence(&self) -> &Occurrence {
        match self {
            Self::Deadline(occurrence, _)
            | Self::Extent(occurrence, _)
            | Self::Offsets(occurrence, _)
            | Self::Shift(occurrence, _) => occurrence,
        }
    }

    pub(super) fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let (occurrence, kind, payload) = match self {
            Self::Deadline(occurrence, remaining) => {
                (occurrence, "deadline", number_enc(*remaining))
            }
            Self::Extent(occurrence, remaining) => (occurrence, "extent", number_enc(*remaining)),
            Self::Shift(occurrence, remaining) => (occurrence, "shift", number_enc(*remaining)),
            Self::Offsets(occurrence, pairs) => {
                let pairs = pairs
                    .iter()
                    .map(|(lower, upper)| Enc::Array(vec![number_enc(*lower), number_enc(*upper)]))
                    .collect();
                (occurrence, "offsets", sorted_set(pairs, max_bytes)?)
            }
        };
        let mut members = occurrence.enc();
        members.push(Enc::text(kind));
        members.push(payload);
        Ok(Enc::Array(members))
    }
}

/// The past operator a memory entry tracks.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum PastOperator {
    /// `once`.
    Once,
    /// `historically`.
    Historically,
    /// `since`.
    Since,
    /// `triggered`.
    Triggered,
}

impl PastOperator {
    /// Whether `[false_result, true_result]` is a composition of the
    /// operator's one-position updates (`z or A`, `z and A`,
    /// `B or (A and z)`, `B and (A or z)`): once yields the identity or
    /// constant true, historically the identity or constant false, since and
    /// triggered all three; none yields a negation.
    const fn composes(self, transform: [bool; 2]) -> bool {
        !matches!(
            (self, transform),
            (_, [true, false]) | (Self::Once, [false, false]) | (Self::Historically, [true, true])
        )
    }

    /// The operator's operand count.
    const fn arity(self) -> usize {
        match self {
            Self::Once | Self::Historically => 1,
            Self::Since | Self::Triggered => 2,
        }
    }

    /// The tag of the unbounded flag form.
    const fn flag(self) -> &'static str {
        match self {
            Self::Once => "once",
            Self::Historically => "historically",
            Self::Since => "since",
            Self::Triggered => "triggered",
        }
    }

    /// The tag of the lower-zero finite age form.
    const fn age(self) -> &'static str {
        match self {
            Self::Once => "last-true",
            Self::Historically => "last-false",
            Self::Since => "since-age",
            Self::Triggered => "triggered-age",
        }
    }
}

/// One operand of a `history` or `shift-history` entry: its path and the set
/// of its true offsets.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct HistoryOperand {
    /// The operand's occurrence path.
    pub path: Vec<u64>,
    /// The offsets, from the next position, at which the operand was true.
    pub offsets: Vec<u64>,
}

impl HistoryOperand {
    fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let offsets = self.offsets.iter().map(|offset| number_enc(*offset));
        Ok(Enc::Array(vec![
            path_enc(&self.path),
            sorted_set(offsets.collect(), max_bytes)?,
        ]))
    }
}

/// One bucket `[distance, transform]` of a `distance-history` entry: the
/// operator's update over the chronological positions at that counted
/// distance, as a function of the incoming truth.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub struct DistanceBucket {
    /// The counted distance from the next position.
    pub distance: u64,
    /// `[false_result, true_result]`: the update for an incoming false and
    /// an incoming true.
    pub transform: [bool; 2],
}

impl DistanceBucket {
    fn enc(self) -> Enc {
        Enc::Array(vec![
            number_enc(self.distance),
            Enc::Array(self.transform.map(Enc::Bool).to_vec()),
        ])
    }
}

/// A `past` entry: the previous-position memory of one past occurrence.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum PastMemory {
    /// `[o,"once",seen_true]` and its three siblings: the Boolean flag of an
    /// unbounded past operator.
    Flag {
        /// The occurrence path.
        path: Vec<u64>,
        /// The operator.
        operator: PastOperator,
        /// The flag.
        value: bool,
    },
    /// `[o,"last-true",age]` and its three siblings: the age counter of a
    /// finite lower-zero past operator, saturated at `b+1`.
    Age {
        /// The occurrence path.
        path: Vec<u64>,
        /// The operator.
        operator: PastOperator,
        /// The counted distance since the tracked truth, saturated at `b+1`.
        age: u128,
    },
    /// `[o,"history",operands]`: the true offsets `1..b` of every operand of
    /// another finite past interval.
    History {
        /// The occurrence path.
        path: Vec<u64>,
        /// One entry per operand, in operand order.
        operands: Vec<HistoryOperand>,
    },
    /// `[o,"shift-history",operands,tail]`: the true offsets `1..a` of every
    /// operand of a past `[a,open]`, and the older-positions flag.
    ShiftHistory {
        /// The occurrence path.
        path: Vec<u64>,
        /// One entry per operand, in operand order.
        operands: Vec<HistoryOperand>,
        /// The unbounded recurrence's result over the positions before the
        /// retained window.
        tail: bool,
    },
    /// `[o,"distance-history",buckets,tail]`: a protocol subject's general
    /// finite past window or shifted open one, as one transform per counted
    /// distance `0..=b` (or `0..=a`).
    DistanceHistory {
        /// The occurrence path.
        path: Vec<u64>,
        /// One bucket per distance holding a position.
        buckets: Vec<DistanceBucket>,
        /// `None` (written `null`) for a finite window; for an open shift,
        /// the recurrence's result over all positions older than the buckets.
        tail: Option<bool>,
    },
}

impl PastMemory {
    fn path(&self) -> &[u64] {
        match self {
            Self::Flag { path, .. }
            | Self::Age { path, .. }
            | Self::History { path, .. }
            | Self::ShiftHistory { path, .. }
            | Self::DistanceHistory { path, .. } => path,
        }
    }

    fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let operands = |operands: &[HistoryOperand]| -> Result<Enc, KeyRefusal> {
            Ok(Enc::Array(
                operands
                    .iter()
                    .map(|operand| operand.enc(max_bytes))
                    .collect::<Result<_, _>>()?,
            ))
        };
        let members = match self {
            Self::Flag {
                path,
                operator,
                value,
            } => vec![
                path_enc(path),
                Enc::text(operator.flag()),
                Enc::Bool(*value),
            ],
            Self::Age {
                path,
                operator,
                age,
            } => vec![
                path_enc(path),
                Enc::text(operator.age()),
                Enc::text(age.to_string()),
            ],
            Self::History {
                path,
                operands: held,
            } => vec![path_enc(path), Enc::text("history"), operands(held)?],
            Self::ShiftHistory {
                path,
                operands: held,
                tail,
            } => vec![
                path_enc(path),
                Enc::text("shift-history"),
                operands(held)?,
                Enc::Bool(*tail),
            ],
            Self::DistanceHistory {
                path,
                buckets,
                tail,
            } => vec![
                path_enc(path),
                Enc::text("distance-history"),
                sorted_set(
                    buckets.iter().map(|bucket| bucket.enc()).collect(),
                    max_bytes,
                )?,
                tail.map_or(Enc::Null, Enc::Bool),
            ],
        };
        Ok(Enc::Array(members))
    }
}

/// One elementary configuration `[obligations, past, windows, acceptance]`
/// of a safety state. The empty configuration is true. Each set may be given
/// in any order: [`SafetyStates::key`](super::SafetyStates::key) writes it sorted.
#[derive(Clone, Debug, Default, Eq, Hash, PartialEq)]
pub struct Configuration {
    /// The conjunction of obligations.
    pub obligations: Vec<Obligation>,
    /// The previous-position memory of every past occurrence.
    pub past: Vec<PastMemory>,
    /// One entry per signed future interval occurrence with an open
    /// obligation.
    pub windows: Vec<Window>,
    /// The least-fixed-point occurrences whose acceptance set this
    /// configuration belongs to.
    pub acceptance: Vec<Occurrence>,
}

impl Configuration {
    /// Encode this configuration's canonical normal form.
    pub fn enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let obligations = self.obligations.iter().map(Obligation::enc).collect();
        let past = self
            .past
            .iter()
            .map(|entry| entry.enc(max_bytes))
            .collect::<Result<_, _>>()?;
        let windows = self
            .windows
            .iter()
            .map(|entry| entry.enc(max_bytes))
            .collect::<Result<_, _>>()?;
        let acceptance = self
            .acceptance
            .iter()
            .map(|entry| Enc::Array(entry.enc()))
            .collect();
        Ok(Enc::Array(vec![
            sorted_set(obligations, max_bytes)?,
            sorted_set(past, max_bytes)?,
            sorted_set(windows, max_bytes)?,
            sorted_set(acceptance, max_bytes)?,
        ]))
    }
}

/// `["safety", branches]` for `branches` written as a sorted duplicate-free
/// set, each configuration with its own sets sorted.
pub fn safety_enc(branches: &[Configuration], max_bytes: u64) -> Result<Enc, KeyRefusal> {
    let branches = normal(branches, max_bytes)?
        .iter()
        .map(|branch| branch.enc(max_bytes))
        .collect::<Result<_, _>>()?;
    Ok(Enc::Array(vec![
        Enc::text("safety"),
        sorted_set(branches, max_bytes)?,
    ]))
}

/// A decimal-string unsigned integer.
fn number_enc(value: u64) -> Enc {
    Enc::text(value.to_string())
}

fn path_enc(path: &[u64]) -> Enc {
    Enc::Array(path.iter().map(|step| number_enc(*step)).collect())
}

/// `items` as an array sorted by complete canonical octets, without
/// duplicates.
#[implements("FR-259-AC-7")]
pub fn sorted_set(items: Vec<Enc>, max_bytes: u64) -> Result<Enc, KeyRefusal> {
    let mut keyed = Vec::with_capacity(items.len());
    for item in items {
        let octets = filament_canonical::to_vec(&item, Limits::new(max_bytes))
            .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))?;
        keyed.push((octets, item));
    }
    keyed.sort_by(|left, right| left.0.cmp(&right.0));
    keyed.dedup_by(|left, right| left.0 == right.0);
    Ok(Enc::Array(
        keyed.into_iter().map(|(_, item)| item).collect(),
    ))
}

/// A temporal operator of the checked formula.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Op {
    Eventually,
    Always,
    Until,
    Release,
    Past(PastOperator),
}

/// A real operator interval: `[0,*]` is the unbounded operator and is
/// recorded as no interval.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Bounds {
    lower: u64,
    upper: Option<u64>,
}

/// One occurrence of the checked formula.
#[derive(Clone, Debug)]
struct Shaped {
    op: Option<Op>,
    interval: Option<Bounds>,
    /// Whether a non-temporal Boolean connective can remain a current
    /// tableau obligation until its operands are expanded.
    boolean_compound: bool,
    /// Whether an operand's subtree holds an interval operator.
    nested_interval: bool,
    /// Whether an operand contains any temporal operator.
    temporal_operand: bool,
    /// Whether the occurrence is read at positive and at negative polarity
    /// from a positive root.
    positive: bool,
    negative: bool,
}

/// The checked formula as the operand paths FR-338 resolves members in.
#[derive(Clone, Debug)]
pub struct FormulaShape {
    nodes: BTreeMap<Vec<u64>, Shaped>,
}

/// How a past occurrence's interval selects its memory form.
enum PastClass {
    Unbounded,
    Age(u64),
    History(u64),
    Shift(u64),
}

impl FormulaShape {
    pub(super) fn needs_history_form(&self, subject: SubjectKind) -> bool {
        self.nodes.iter().any(|(path, node)| {
            node.is_future()
                && (self.nearest_past(path).is_some()
                    || node.interval.is_some_and(|bounds| {
                        (bounds.lower != 0
                            && (bounds.upper.is_none() || subject == SubjectKind::Protocol))
                            || (bounds.lower == 0
                                && bounds.upper.is_some()
                                && node.temporal_operand)
                    }))
        })
    }

    fn nearest_past(&self, path: &[u64]) -> Option<usize> {
        (0..path.len()).rev().find(|&end| {
            self.get(&path[..end])
                .is_some_and(|node| matches!(node.op, Some(Op::Past(_))))
        })
    }

    pub(super) fn permits_history_fact(
        &self,
        past: &Occurrence,
        operand: u64,
        future: &Occurrence,
        acceptance: bool,
    ) -> bool {
        let Some(past_node) = self.get(&past.path) else {
            return false;
        };
        if !matches!(past_node.op, Some(Op::Past(_)))
            || !past_node.reached(past.polarity)
            || self.nearest_past(&future.path) != Some(past.path.len())
            || !future.path.starts_with(&past.path)
            || future.path.get(past.path.len()) != Some(&operand)
        {
            return false;
        }
        self.get(&future.path).is_some_and(|node| {
            node.is_future()
                && (!acceptance || node.least_fixed_point(future.polarity) == Some(true))
        })
    }

    /// Remove NNF aliases that name Boolean connectives rather than the
    /// source temporal operator carried by a capture-reading activation.
    /// The generic translation keeps its historical projection unchanged.
    #[implements("FR-338-AC-27")]
    pub fn capture_configuration(&self, branch: &Configuration) -> Configuration {
        let future = |occurrence: &Occurrence| {
            self.get(&occurrence.path)
                .is_some_and(|node| node.is_future() && node.reached(occurrence.polarity))
        };
        let mut projected = branch.clone();
        projected
            .obligations
            .retain(|obligation| future(obligation.occurrence()));
        projected.windows.retain(|window| match window {
            Window::Shift(occurrence, _) => {
                future(occurrence)
                    && self.get(&occurrence.path).is_some_and(|node| {
                        node.interval.is_some_and(|bounds| bounds.upper.is_none())
                    })
            }
            _ => true,
        });
        projected
    }

    /// The shape of `formula`, or `None` when it holds a timed interval or
    /// more occurrences than the path bound.
    pub fn of(formula: &CheckedFormula, root: Polarity) -> Option<Self> {
        struct Entry {
            path: Vec<u64>,
            node: usize,
            parent: Option<usize>,
            signs: (bool, bool),
        }
        let nodes = formula.nodes();
        let mut entries = vec![Entry {
            path: Vec::new(),
            node: formula.root().index(),
            parent: None,
            signs: (root == Polarity::Positive, root == Polarity::Negative),
        }];
        let mut next = 0_usize;
        while next < entries.len() {
            let (path, node, signs) = {
                let entry = entries.get(next)?;
                (entry.path.clone(), entry.node, entry.signs)
            };
            let parent = nodes.get(node)?;
            for (position, child) in parent.operands().enumerate() {
                // `not` and an implication's antecedent dualize the operand.
                let flips = matches!(parent, FormulaNode::Not(_))
                    || (position == 0 && matches!(parent, FormulaNode::Implies(..)));
                if entries.len() >= MAX_PATHS {
                    return None;
                }
                let mut child_path = path.clone();
                child_path.push(u64::try_from(position).ok()?);
                entries.push(Entry {
                    path: child_path,
                    node: child.index(),
                    parent: Some(next),
                    signs: if flips { (signs.1, signs.0) } else { signs },
                });
            }
            next += 1;
        }
        let mut shaped = Vec::with_capacity(entries.len());
        for entry in &entries {
            let mut node = shape_of(nodes.get(entry.node)?)?;
            node.positive = entry.signs.0;
            node.negative = entry.signs.1;
            shaped.push(node);
        }
        // An operand precedes no operator in the breadth-first order, so one
        // reverse pass folds every subtree.
        let mut holds_interval: Vec<bool> =
            shaped.iter().map(|node| node.interval.is_some()).collect();
        for index in (0..entries.len()).rev() {
            let reaches = *holds_interval.get(index)?;
            if let Some(parent) = entries.get(index)?.parent {
                if reaches {
                    *holds_interval.get_mut(parent)? = true;
                    shaped.get_mut(parent)?.nested_interval = true;
                }
                let operand = shaped.get(index)?;
                if operand.op.is_some() || operand.temporal_operand {
                    shaped.get_mut(parent)?.temporal_operand = true;
                }
            }
        }
        Some(Self {
            nodes: entries
                .into_iter()
                .map(|entry| entry.path)
                .zip(shaped)
                .collect(),
        })
    }

    /// Whether the formula (read at a positive root) has an unbounded
    /// `eventually` or `until` after dualization: ADR-018 IV-4's outside of
    /// the safety fragment, so a TP-4 form. `[a,open]` counts.
    pub fn is_liveness(&self) -> bool {
        self.nodes.values().any(|node| {
            [Polarity::Positive, Polarity::Negative]
                .into_iter()
                .any(|polarity| {
                    node.reached(polarity)
                        && node.least_fixed_point(polarity) == Some(true)
                        && node.interval.is_none_or(|bounds| bounds.upper.is_none())
                })
        })
    }

    fn get(&self, path: &[u64]) -> Option<&Shaped> {
        self.nodes.get(path)
    }
}

fn shape_of(node: &FormulaNode) -> Option<Shaped> {
    let (op, interval) = match node {
        FormulaNode::Unary {
            operator, interval, ..
        } => (
            Some(match operator {
                UnaryTemporal::Eventually => Op::Eventually,
                UnaryTemporal::Always => Op::Always,
                UnaryTemporal::Once => Op::Past(PastOperator::Once),
                UnaryTemporal::Historically => Op::Past(PastOperator::Historically),
            }),
            interval,
        ),
        FormulaNode::Binary {
            operator, interval, ..
        } => (
            Some(match operator {
                BinaryTemporal::Until => Op::Until,
                BinaryTemporal::Release => Op::Release,
                BinaryTemporal::Since => Op::Past(PastOperator::Since),
                BinaryTemporal::Triggered => Op::Past(PastOperator::Triggered),
            }),
            interval,
        ),
        _ => (None, &None),
    };
    let interval = match interval {
        None => None,
        Some(CheckedInterval::Timed(_)) => return None,
        Some(CheckedInterval::Steps(steps)) => {
            let upper = match steps.upper() {
                TemporalUpper::Finite(upper) => Some(upper),
                TemporalUpper::Open => None,
            };
            (steps.lower() != 0 || upper.is_some()).then_some(Bounds {
                lower: steps.lower(),
                upper,
            })
        }
    };
    Some(Shaped {
        op,
        interval,
        boolean_compound: matches!(
            node,
            FormulaNode::Not(_)
                | FormulaNode::And(..)
                | FormulaNode::Or(..)
                | FormulaNode::Implies(..)
        ),
        nested_interval: false,
        temporal_operand: false,
        positive: false,
        negative: false,
    })
}

impl Shaped {
    /// Whether the occurrence is read at `polarity`.
    fn reached(&self, polarity: Polarity) -> bool {
        match polarity {
            Polarity::Positive => self.positive,
            Polarity::Negative => self.negative,
        }
    }

    /// Whether the occurrence is a future temporal operator.
    fn is_future(&self) -> bool {
        matches!(
            self.op,
            Some(Op::Eventually | Op::Always | Op::Until | Op::Release)
        )
    }

    fn past_class(&self) -> Option<(PastOperator, PastClass)> {
        let Some(Op::Past(operator)) = self.op else {
            return None;
        };
        let class = match self.interval {
            None => PastClass::Unbounded,
            Some(Bounds {
                lower: 0,
                upper: Some(bound),
            }) => PastClass::Age(bound),
            Some(Bounds {
                upper: Some(bound), ..
            }) => PastClass::History(bound),
            Some(Bounds { lower, upper: None }) => PastClass::Shift(lower),
        };
        Some((operator, class))
    }

    /// Whether the signed occurrence is, after dualization, an `F`/`U`
    /// (a least-fixed-point operator) rather than a `G`/`R`; `None` for a
    /// non-future node.
    fn least_fixed_point(&self, polarity: Polarity) -> Option<bool> {
        let eventual = match self.op? {
            Op::Eventually | Op::Until => true,
            Op::Always | Op::Release => false,
            Op::Past(_) => return None,
        };
        Some(eventual == (polarity == Polarity::Positive))
    }
}

// --- the reader -----------------------------------------------------------

/// The elements of an array.
fn members<'d>(node: NodeRef<'d>) -> Result<Vec<NodeRef<'d>>, KeyRefusal> {
    match node.node() {
        Node::Array(items) => Ok(items.collect()),
        _ => Err(KeyRefusal::Members),
    }
}

fn string<'d>(node: NodeRef<'d>) -> Result<&'d str, KeyRefusal> {
    match node.node() {
        Node::String(text) => Ok(text),
        _ => Err(KeyRefusal::Members),
    }
}

fn boolean(node: NodeRef<'_>) -> Result<bool, KeyRefusal> {
    match node.node() {
        Node::Bool(value) => Ok(value),
        _ => Err(KeyRefusal::Members),
    }
}

fn path(node: NodeRef<'_>) -> Result<Vec<u64>, KeyRefusal> {
    members(node)?
        .into_iter()
        .map(|step| decimal(string(step)?))
        .collect()
}

#[ix_trace_rs::string_edge]
fn polarity(node: NodeRef<'_>) -> Result<Polarity, KeyRefusal> {
    match string(node)? {
        "positive" => Ok(Polarity::Positive),
        "negative" => Ok(Polarity::Negative),
        _ => Err(KeyRefusal::Members),
    }
}

/// A set read in order: strictly ascending by complete canonical octets.
fn set<'d, T>(
    node: NodeRef<'d>,
    max_bytes: u64,
    mut read: impl FnMut(NodeRef<'d>) -> Result<T, KeyRefusal>,
) -> Result<Vec<T>, KeyRefusal> {
    let mut previous: Option<Vec<u8>> = None;
    let mut out = Vec::new();
    for element in members(node)? {
        ascending(&mut previous, canonical(element, max_bytes)?)?;
        out.push(read(element)?);
    }
    Ok(out)
}

/// Whether two configurations differ at most in their obligations.
///
/// The facts are compared as the canonical sets they encode to, so the order
/// they were given in does not matter.
#[implements("FR-259-AC-7")]
fn same_facts(
    left: &Configuration,
    right: &Configuration,
    max_bytes: u64,
) -> Result<bool, KeyRefusal> {
    let facts = |branch: &Configuration| -> Result<Vec<u8>, KeyRefusal> {
        let mut enc = branch.enc(max_bytes)?;
        let Enc::Array(members) = &mut enc else {
            return Err(KeyRefusal::Encoding);
        };
        members.remove(0);
        filament_canonical::to_vec(&enc, Limits::new(max_bytes))
            .map_err(|error| KeyRefusal::canonical_error(&error, max_bytes))
    };
    Ok(facts(left)? == facts(right)?)
}

/// The branches of a state in FR-338's normal form: the windows of one
/// occurrence merged to the one retained counter (the earliest deadline, the
/// furthest extent, the union of offsets), and every branch an obligation-free
/// branch subsumes removed.
pub fn normal(
    branches: &[Configuration],
    max_bytes: u64,
) -> Result<Vec<Configuration>, KeyRefusal> {
    let merged: Vec<Configuration> = branches
        .iter()
        .map(|branch| {
            let mut windows: Vec<Window> = Vec::new();
            for window in &branch.windows {
                if !windows.iter_mut().any(|held| held.merge(window)) {
                    windows.push(window.clone());
                }
            }
            Configuration {
                windows,
                ..branch.clone()
            }
        })
        .collect();
    let mut kept = Vec::with_capacity(merged.len());
    for branch in &merged {
        let mut subsumed = false;
        if !branch.obligations.is_empty() {
            for free in merged.iter().filter(|other| other.obligations.is_empty()) {
                subsumed |= same_facts(free, branch, max_bytes)?;
            }
        }
        if !subsumed {
            kept.push(branch.clone());
        }
    }
    Ok(kept)
}

/// The reader of one safety state over one formula shape.
pub struct Reader<'s> {
    /// Formula shape used to resolve each imported occurrence.
    pub shape: &'s FormulaShape,
    /// Maximum canonical bytes accepted for one key.
    pub max_bytes: u64,
    /// Subject form selecting the past-window and acceptance-state algebra.
    pub subject: SubjectKind,
    /// Whether TP-4 tableau states can retain an unexpanded Boolean subformula.
    pub boolean_obligations: bool,
}

impl Reader<'_> {
    /// The configurations of a `["safety", branches]` state's `branches`.
    pub fn branches(&self, branches: NodeRef<'_>) -> Result<Vec<Configuration>, KeyRefusal> {
        let parsed = set(branches, self.max_bytes, |branch| {
            self.configuration(branch)
        })?;
        for free in parsed.iter().filter(|free| free.obligations.is_empty()) {
            for other in parsed.iter().filter(|other| !other.obligations.is_empty()) {
                if same_facts(free, other, self.max_bytes)? {
                    return Err(KeyRefusal::NonNormal);
                }
            }
        }
        Ok(parsed)
    }

    fn occurrence<'a>(
        &'a self,
        path_node: NodeRef<'_>,
        polarity_node: NodeRef<'_>,
    ) -> Result<(Occurrence, &'a Shaped), KeyRefusal> {
        let path = path(path_node)?;
        let polarity = polarity(polarity_node)?;
        let node = self.shape.get(&path).ok_or(KeyRefusal::Unresolved)?;
        Ok((Occurrence { path, polarity }, node))
    }

    /// Admit one configuration against the checked formula shape.
    pub fn configuration(&self, branch: NodeRef<'_>) -> Result<Configuration, KeyRefusal> {
        self.read_configuration(branch, false, false)
    }

    pub(super) fn buchi_configuration(
        &self,
        branch: NodeRef<'_>,
        extended: bool,
    ) -> Result<Configuration, KeyRefusal> {
        self.read_configuration(branch, extended, true)
    }

    fn read_configuration(
        &self,
        branch: NodeRef<'_>,
        extended: bool,
        buchi: bool,
    ) -> Result<Configuration, KeyRefusal> {
        let [obligations, past, windows, acceptance] =
            exactly(members(branch)?.into_iter()).ok_or(KeyRefusal::Members)?;
        let configuration = Configuration {
            obligations: set(obligations, self.max_bytes, |entry| self.obligation(entry))?,
            past: set(past, self.max_bytes, |entry| self.past(entry))?,
            windows: set(windows, self.max_bytes, |entry| {
                self.window(entry, extended)
            })?,
            acceptance: set(acceptance, self.max_bytes, |entry| self.accepted(entry))?,
        };
        self.coherent(&configuration, extended, buchi)?;
        Ok(configuration)
    }

    /// The cross-member rules of one configuration: one window per signed
    /// occurrence, no interval debt stored in both obligations and windows,
    /// and past memory for exactly the formula's past occurrences.
    fn coherent(
        &self,
        configuration: &Configuration,
        extended: bool,
        buchi: bool,
    ) -> Result<(), KeyRefusal> {
        let mut windowed: Vec<&Occurrence> = Vec::new();
        for window in &configuration.windows {
            if extended && matches!(window, Window::Shift(..)) {
                continue;
            }
            if windowed.contains(&window.occurrence()) {
                return Err(KeyRefusal::Members);
            }
            windowed.push(window.occurrence());
        }
        for obligation in &configuration.obligations {
            let stored = match obligation {
                Obligation::Interval { .. } => true,
                // A completed shift's unbounded obligation replaces its
                // `shift` entry, so both together name one debt twice.
                Obligation::Current(occurrence) => self
                    .shape
                    .get(&occurrence.path)
                    .is_some_and(|node| node.interval.is_some()),
            };
            if stored && windowed.contains(&obligation.occurrence()) {
                return Err(KeyRefusal::Members);
            }
        }
        self.membership(configuration, extended, buchi)?;
        let mut held: Vec<&[u64]> = configuration.past.iter().map(PastMemory::path).collect();
        held.sort_unstable();
        if held.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(KeyRefusal::Members);
        }
        let expected: Vec<&Vec<u64>> = self
            .shape
            .nodes
            .iter()
            .filter(|(_, node)| matches!(node.op, Some(Op::Past(_))))
            .map(|(path, _)| path)
            .collect();
        // The shape's paths are ordered; so is `held` after sorting.
        if expected.len() != held.len()
            || expected
                .iter()
                .zip(&held)
                .any(|(expected, held)| expected.as_slice() != *held)
        {
            return Err(KeyRefusal::Unresolved);
        }
        Ok(())
    }

    /// Whether the occurrence has a least-fixed-point acceptance set on this
    /// subject: an unbounded `F`/`U`, an open-upper `F`/`U[a,open]` (member
    /// only once its shift completes: while a `shift` window is pending it is
    /// carried), or on a protocol subject a finite one too.
    fn has_acceptance(&self, node: &Shaped) -> bool {
        match node.interval {
            None => true,
            Some(bounds) => bounds.upper.is_none() || self.subject == SubjectKind::Protocol,
        }
    }

    /// A branch belongs to a least-fixed-point occurrence's acceptance set
    /// exactly when that occurrence is not carried from this position.
    #[implements("FR-338-AC-23")]
    fn membership(
        &self,
        configuration: &Configuration,
        extended: bool,
        buchi: bool,
    ) -> Result<(), KeyRefusal> {
        for (path, node) in &self.shape.nodes {
            if !self.has_acceptance(node) || (extended && self.shape.nearest_past(path).is_some()) {
                continue;
            }
            for polarity in [Polarity::Positive, Polarity::Negative] {
                if node.least_fixed_point(polarity) != Some(true) || !node.reached(polarity) {
                    continue;
                }
                let signed = Occurrence {
                    path: path.clone(),
                    polarity,
                };
                // A finite debt (protocol subjects) is carried as a window or
                // an interval obligation; an unbounded one as a current
                // obligation.
                let carried = configuration
                    .obligations
                    .iter()
                    .any(|obligation| *obligation.occurrence() == signed)
                    || configuration
                        .windows
                        .iter()
                        .any(|window| *window.occurrence() == signed);
                let member = configuration.acceptance.contains(&signed);
                if (!member && !carried) || (!buchi && member && carried) {
                    return Err(KeyRefusal::NonNormal);
                }
            }
        }
        Ok(())
    }

    pub(super) fn history_assertions(
        &self,
        node: NodeRef<'_>,
    ) -> Result<Vec<HistoryAssertion>, KeyRefusal> {
        set(node, self.max_bytes, |entry| {
            let [owner, debt] = exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let owner = self.history_owner(owner)?;
            let fields = members(debt)?;
            let debt = if fields.get(2).is_some_and(|tag| {
                matches!(
                    tag.node(),
                    Node::String("deadline" | "extent" | "offsets" | "shift")
                )
            }) {
                HistoryDebt::Window(self.window(debt, true)?)
            } else {
                HistoryDebt::Obligation(self.obligation(debt)?)
            };
            if !self.shape.permits_history_fact(
                &owner.past,
                owner.operand,
                debt.occurrence(),
                false,
            ) {
                return Err(KeyRefusal::Unresolved);
            }
            Ok(HistoryAssertion { owner, debt })
        })
    }

    pub(super) fn history_membership(
        &self,
        node: NodeRef<'_>,
    ) -> Result<Vec<HistoryMembership>, KeyRefusal> {
        set(node, self.max_bytes, |entry| {
            let [owner, member] =
                exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let owner = self.history_owner(owner)?;
            let [path, sign] = exactly(members(member)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let (occurrence, shaped) = self.occurrence(path, sign)?;
            if !self.has_acceptance(shaped)
                || !self
                    .shape
                    .permits_history_fact(&owner.past, owner.operand, &occurrence, true)
            {
                return Err(KeyRefusal::Unresolved);
            }
            Ok(HistoryMembership { owner, occurrence })
        })
    }

    fn history_owner(&self, owner: NodeRef<'_>) -> Result<HistoryAssertionOwner, KeyRefusal> {
        let [path, sign, operand] =
            exactly(members(owner)?.into_iter()).ok_or(KeyRefusal::Members)?;
        let (past, shaped) = self.occurrence(path, sign)?;
        let operand = decimal(string(operand)?)?;
        if !matches!(shaped.op, Some(Op::Past(_))) || operand > 1 {
            return Err(KeyRefusal::Unresolved);
        }
        Ok(HistoryAssertionOwner { past, operand })
    }

    /// `[o,s]` or `[o,s,lower,upper]`.
    #[ix_trace_rs::string_edge]
    fn obligation(&self, entry: NodeRef<'_>) -> Result<Obligation, KeyRefusal> {
        let items = members(entry)?;
        match items.as_slice() {
            [path, polarity] => {
                let (occurrence, node) = self.occurrence(*path, *polarity)?;
                // FR-338 carries any unbounded/current subformula, including
                // Boolean operands that the tableau has not expanded yet.
                // An open-upper future interval's completed shift is its
                // unbounded obligation (`[o,s]`); finite interval debt and
                // past operators use their own forms.
                let unbounded = node.interval.is_none_or(|bounds| bounds.upper.is_none());
                if !unbounded
                    || (node.op.is_some() && !node.is_future())
                    || (node.op.is_none() && (!self.boolean_obligations || !node.boolean_compound))
                {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(Obligation::Current(occurrence))
            }
            [path, polarity, lower, upper] => {
                let (occurrence, node) = self.occurrence(*path, *polarity)?;
                let lower = decimal(string(*lower)?)?;
                let upper = match string(*upper)? {
                    "open" => None,
                    text => Some(decimal(text)?),
                };
                let (Some(checked), Some(Op::Eventually | Op::Always | Op::Until | Op::Release)) =
                    (node.interval, node.op)
                else {
                    return Err(KeyRefusal::Unresolved);
                };
                let ordered = upper.is_none_or(|upper| lower <= upper);
                // Spec ruling R-1 pending: whether this form is reachable at
                // all; the conservative reading admits only a remaining
                // interval inside the checked one.
                let within = lower <= checked.lower
                    && match (upper, checked.upper) {
                        (None, None) => true,
                        (Some(upper), Some(bound)) => upper <= bound,
                        (Some(_), None) | (None, Some(_)) => false,
                    };
                if !ordered || !within || (lower == 0 && upper.is_none()) {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(Obligation::Interval {
                    occurrence,
                    lower,
                    upper,
                })
            }
            _ => Err(KeyRefusal::Members),
        }
    }

    /// `[o,s]` of a least-fixed-point occurrence.
    fn accepted(&self, entry: NodeRef<'_>) -> Result<Occurrence, KeyRefusal> {
        let [path, polarity] = exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
        let (occurrence, node) = self.occurrence(path, polarity)?;
        if node.least_fixed_point(occurrence.polarity) == Some(true)
            && self.has_acceptance(node)
            && node.reached(occurrence.polarity)
        {
            Ok(occurrence)
        } else {
            Err(KeyRefusal::Unresolved)
        }
    }

    /// `[o,s,kind,payload]`.
    #[ix_trace_rs::string_edge]
    fn window(&self, entry: NodeRef<'_>, extended: bool) -> Result<Window, KeyRefusal> {
        let [path, polarity, kind, payload] =
            exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
        let (occurrence, node) = self.occurrence(path, polarity)?;
        let kind = string(kind)?;
        let Some(checked) = node.interval else {
            return Err(KeyRefusal::Unresolved);
        };
        let eventual = node.least_fixed_point(occurrence.polarity);
        let nested = if extended {
            node.temporal_operand
        } else {
            node.nested_interval
        };
        let common = checked.lower == 0 && !nested;
        match (kind, checked.upper) {
            ("deadline" | "extent", Some(upper)) => {
                let wants_deadline = kind == "deadline";
                let remaining = decimal(string(payload)?)?;
                if eventual != Some(wants_deadline) || !common || remaining > upper {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(if wants_deadline {
                    Window::Deadline(occurrence, remaining)
                } else {
                    Window::Extent(occurrence, remaining)
                })
            }
            ("offsets", Some(upper)) => {
                let pairs = set(payload, self.max_bytes, |pair| {
                    let [lower, high] =
                        exactly(members(pair)?.into_iter()).ok_or(KeyRefusal::Members)?;
                    let lower = decimal(string(lower)?)?;
                    let high = decimal(string(high)?)?;
                    Ok((lower, high))
                })?;
                let inside = |(lower, high): &(u64, u64)| {
                    lower <= high && *high <= upper && *lower <= checked.lower
                };
                if common || eventual.is_none() || pairs.is_empty() || !pairs.iter().all(inside) {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(Window::Offsets(occurrence, pairs))
            }
            ("shift", None) => {
                let remaining = decimal(string(payload)?)?;
                if eventual.is_none() || remaining == 0 || remaining > checked.lower {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(Window::Shift(occurrence, remaining))
            }
            _ => Err(KeyRefusal::Unresolved),
        }
    }

    /// One `past` entry.
    #[ix_trace_rs::string_edge]
    fn past(&self, entry: NodeRef<'_>) -> Result<PastMemory, KeyRefusal> {
        let items = members(entry)?;
        let [path_node, tag, rest @ ..] = items.as_slice() else {
            return Err(KeyRefusal::Members);
        };
        let held = path(*path_node)?;
        let node = self.shape.get(&held).ok_or(KeyRefusal::Unresolved)?;
        let (operator, class) = node.past_class().ok_or(KeyRefusal::Unresolved)?;
        let tag = string(*tag)?;
        let flags = [
            PastOperator::Once,
            PastOperator::Historically,
            PastOperator::Since,
            PastOperator::Triggered,
        ];
        let by_flag = flags.iter().find(|candidate| candidate.flag() == tag);
        let by_age = flags.iter().find(|candidate| candidate.age() == tag);
        let expected = match tag {
            "shift-history" | "distance-history" => 2,
            "history" => 1,
            _ if by_flag.is_some() || by_age.is_some() => 1,
            _ => return Err(KeyRefusal::Unresolved),
        };
        if rest.len() != expected {
            return Err(KeyRefusal::Members);
        }
        match (class, rest) {
            (PastClass::Unbounded, [value]) if by_flag == Some(&operator) => Ok(PastMemory::Flag {
                path: held,
                operator,
                value: boolean(*value)?,
            }),
            (PastClass::Age(bound), [age]) if by_age == Some(&operator) => {
                let age = decimal_wide(string(*age)?)?;
                if age > u128::from(bound) + 1 {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(PastMemory::Age {
                    path: held,
                    operator,
                    age,
                })
            }
            (PastClass::History(bound), [operands])
                if tag == "history" && self.subject == SubjectKind::Ordinary =>
            {
                Ok(PastMemory::History {
                    operands: self.operands(*operands, &held, operator, bound)?,
                    path: held,
                })
            }
            (PastClass::History(bound), [buckets, tail])
                if tag == "distance-history" && self.subject == SubjectKind::Protocol =>
            {
                if !matches!(tail.node(), Node::Null) {
                    return Err(KeyRefusal::Unresolved);
                }
                Ok(PastMemory::DistanceHistory {
                    buckets: self.buckets(*buckets, bound, operator)?,
                    tail: None,
                    path: held,
                })
            }
            (PastClass::Shift(shift), [buckets, tail])
                if tag == "distance-history" && self.subject == SubjectKind::Protocol =>
            {
                Ok(PastMemory::DistanceHistory {
                    buckets: self.buckets(*buckets, shift, operator)?,
                    tail: Some(boolean(*tail)?),
                    path: held,
                })
            }
            (PastClass::Shift(shift), [operands, tail])
                if tag == "shift-history" && self.subject == SubjectKind::Ordinary =>
            {
                Ok(PastMemory::ShiftHistory {
                    operands: self.operands(*operands, &held, operator, shift)?,
                    tail: boolean(*tail)?,
                    path: held,
                })
            }
            _ => Err(KeyRefusal::Unresolved),
        }
    }

    /// The buckets of a `distance-history` entry: one `[distance,
    /// [false_result,true_result]]` per counted distance in `0..=bound`, each
    /// a transform `operator` can compose.
    fn buckets(
        &self,
        node: NodeRef<'_>,
        bound: u64,
        operator: PastOperator,
    ) -> Result<Vec<DistanceBucket>, KeyRefusal> {
        let buckets = set(node, self.max_bytes, |bucket| {
            let [distance, transform] =
                exactly(members(bucket)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let distance = decimal(string(distance)?)?;
            if distance > bound {
                return Err(KeyRefusal::Unresolved);
            }
            let [false_result, true_result] =
                exactly(members(transform)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let transform = [boolean(false_result)?, boolean(true_result)?];
            // A transform is a composition of the operator's one-position
            // update; one it cannot produce is not a reachable state.
            if !operator.composes(transform) {
                return Err(KeyRefusal::Unresolved);
            }
            Ok(DistanceBucket {
                distance,
                transform,
            })
        })?;
        // One bucket per distance: two would name one position set twice.
        let mut distances: Vec<u64> = buckets.iter().map(|bucket| bucket.distance).collect();
        distances.sort_unstable();
        if distances.windows(2).any(|pair| pair[0] == pair[1]) {
            return Err(KeyRefusal::Members);
        }
        Ok(buckets)
    }

    /// The operand vector of a history entry: one `[operand_path,
    /// true_offsets]` per operand, in operand order, offsets in `1..=bound`.
    fn operands(
        &self,
        node: NodeRef<'_>,
        owner: &[u64],
        operator: PastOperator,
        bound: u64,
    ) -> Result<Vec<HistoryOperand>, KeyRefusal> {
        let items = members(node)?;
        if items.len() != operator.arity() {
            return Err(KeyRefusal::Members);
        }
        let mut operands = Vec::with_capacity(items.len());
        for (position, item) in items.into_iter().enumerate() {
            let [operand, offsets] =
                exactly(members(item)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let operand = path(operand)?;
            let mut expected = owner.to_vec();
            expected.push(u64::try_from(position).map_err(|_| KeyRefusal::Unresolved)?);
            if operand != expected {
                return Err(KeyRefusal::Unresolved);
            }
            let offsets = set(offsets, self.max_bytes, |offset| {
                let offset = decimal(string(offset)?)?;
                if (1..=bound).contains(&offset) {
                    Ok(offset)
                } else {
                    Err(KeyRefusal::Unresolved)
                }
            })?;
            operands.push(HistoryOperand {
                path: operand,
                offsets,
            });
        }
        Ok(operands)
    }
}
