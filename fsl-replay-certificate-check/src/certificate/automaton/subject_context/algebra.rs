// SPDX-License-Identifier: AGPL-3.0-or-later
//! Checker-owned formula-aware state algebra and admission (FR-338).

use super::context::{ascending, canonical, decimal, decimal_wide, exactly, text};
use filament_canonical::{Limits, Node, NodeRef};
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, UnaryTemporal,
};
use filament_semantic_value::bound::TemporalUpper;
pub(super) use fsl_eval::automaton::{
    Configuration, DistanceBucket, HistoryAssertion, HistoryAssertionOwner, HistoryDebt,
    HistoryMembership, HistoryOperand, KeyRefusal, Obligation, Occurrence, PastMemory, PastOperator,
    Polarity, SubjectKind, Window,
};
use ix_trace_rs::implements;
use serde_json::Value as Enc;
use std::collections::{BTreeMap, HashSet};
const MAX_PATHS: usize = 1 << 16;

pub(super) trait PolarityOps {
    fn checker_as_str(self) -> &'static str;
}
impl PolarityOps for Polarity {
    fn checker_as_str(self) -> &'static str {
        match self {
            Self::Positive => "positive",
            Self::Negative => "negative",
        }
    }
}

pub(super) trait OccurrenceOps {
    fn checker_enc(&self) -> Vec<Enc>;
}
impl OccurrenceOps for Occurrence {
    fn checker_enc(&self) -> Vec<Enc> {
        vec![path_enc(&self.path), text(self.polarity.checker_as_str())]
    }
}

pub(super) fn history_owner_enc(owner: &HistoryAssertionOwner) -> Enc {
    let mut fields = owner.past.checker_enc();
    fields.push(number_enc(owner.operand));
    Enc::Array(fields)
}

#[derive(Clone, Debug)]
pub(super) enum BuchiAcceptance {
    Activation,
    Root(Occurrence),
    History(HistoryMembership),
}

impl BuchiAcceptance {
    fn identity(&self) -> Enc {
        match self {
            Self::Activation => Enc::Array(vec![text("activation")]),
            Self::Root(occurrence) => Enc::Array(occurrence.checker_enc()),
            Self::History(member) => Enc::Array(vec![
                history_owner_enc(&member.owner),
                Enc::Array(member.occurrence.checker_enc()),
            ]),
        }
    }
}

pub(super) trait ObligationOps {
    fn checker_occurrence(&self) -> &Occurrence;
    fn checker_enc(&self) -> Enc;
}
impl ObligationOps for Obligation {
    fn checker_occurrence(&self) -> &Occurrence {
        match self {
            Self::Current(occurrence) | Self::Interval { occurrence, .. } => occurrence,
        }
    }

    fn checker_enc(&self) -> Enc {
        match self {
            Self::Current(occurrence) => Enc::Array(occurrence.checker_enc()),
            Self::Interval {
                occurrence,
                lower,
                upper,
            } => {
                let mut members = occurrence.checker_enc();
                members.push(number_enc(*lower));
                members.push(upper.map_or_else(|| text("open"), number_enc));
                Enc::Array(members)
            }
        }
    }
}

pub(super) trait WindowOps {
    fn checker_occurrence(&self) -> &Occurrence;
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal>;
}
impl WindowOps for Window {
    fn checker_occurrence(&self) -> &Occurrence {
        match self {
            Self::Deadline(occurrence, _)
            | Self::Extent(occurrence, _)
            | Self::Offsets(occurrence, _)
            | Self::Shift(occurrence, _) => occurrence,
        }
    }

    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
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
        let mut members = occurrence.checker_enc();
        members.push(text(kind));
        members.push(payload);
        Ok(Enc::Array(members))
    }
}

pub(super) trait PastOperatorOps {
    fn checker_composes(self, transform: [bool; 2]) -> bool;
    fn checker_arity(self) -> usize;
    fn checker_flag(self) -> &'static str;
    fn checker_age(self) -> &'static str;
}
impl PastOperatorOps for PastOperator {
    /// Whether `[false_result, true_result]` is a composition of the
    /// operator's one-position updates (`z or A`, `z and A`,
    /// `B or (A and z)`, `B and (A or z)`): once yields the identity or
    /// constant true, historically the identity or constant false, since and
    /// triggered all three; none yields a negation.
    fn checker_composes(self, transform: [bool; 2]) -> bool {
        !matches!(
            (self, transform),
            (_, [true, false]) | (Self::Once, [false, false]) | (Self::Historically, [true, true])
        )
    }

    /// The operator's operand count.
    fn checker_arity(self) -> usize {
        match self {
            Self::Once | Self::Historically => 1,
            Self::Since | Self::Triggered => 2,
        }
    }

    /// The tag of the unbounded flag form.
    fn checker_flag(self) -> &'static str {
        match self {
            Self::Once => "once",
            Self::Historically => "historically",
            Self::Since => "since",
            Self::Triggered => "triggered",
        }
    }

    /// The tag of the lower-zero finite age form.
    fn checker_age(self) -> &'static str {
        match self {
            Self::Once => "last-true",
            Self::Historically => "last-false",
            Self::Since => "since-age",
            Self::Triggered => "triggered-age",
        }
    }
}

pub(super) trait HistoryOperandOps {
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal>;
}
impl HistoryOperandOps for HistoryOperand {
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let offsets = self.offsets.iter().map(|offset| number_enc(*offset));
        Ok(Enc::Array(vec![
            path_enc(&self.path),
            sorted_set(offsets.collect(), max_bytes)?,
        ]))
    }
}

pub(super) trait DistanceBucketOps {
    fn checker_enc(self) -> Enc;
}
impl DistanceBucketOps for DistanceBucket {
    fn checker_enc(self) -> Enc {
        Enc::Array(vec![
            number_enc(self.distance),
            Enc::Array(self.transform.map(Enc::Bool).to_vec()),
        ])
    }
}

pub(super) trait PastMemoryOps {
    fn checker_path(&self) -> &[u64];
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal>;
}
impl PastMemoryOps for PastMemory {
    fn checker_path(&self) -> &[u64] {
        match self {
            Self::Flag { path, .. }
            | Self::Age { path, .. }
            | Self::History { path, .. }
            | Self::ShiftHistory { path, .. }
            | Self::DistanceHistory { path, .. } => path,
        }
    }

    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let operands = |operands: &[HistoryOperand]| -> Result<Enc, KeyRefusal> {
            Ok(Enc::Array(
                operands
                    .iter()
                    .map(|operand| operand.checker_enc(max_bytes))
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
                text(operator.checker_flag()),
                Enc::Bool(*value),
            ],
            Self::Age {
                path,
                operator,
                age,
            } => vec![
                path_enc(path),
                text(operator.checker_age()),
                text(age.to_string()),
            ],
            Self::History {
                path,
                operands: held,
            } => vec![path_enc(path), text("history"), operands(held)?],
            Self::ShiftHistory {
                path,
                operands: held,
                tail,
            } => vec![
                path_enc(path),
                text("shift-history"),
                operands(held)?,
                Enc::Bool(*tail),
            ],
            Self::DistanceHistory {
                path,
                buckets,
                tail,
            } => vec![
                path_enc(path),
                text("distance-history"),
                sorted_set(
                    buckets.iter().map(|bucket| bucket.checker_enc()).collect(),
                    max_bytes,
                )?,
                tail.map_or(Enc::Null, Enc::Bool),
            ],
        };
        Ok(Enc::Array(members))
    }
}

pub(super) trait ConfigurationOps {
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal>;
}
impl ConfigurationOps for Configuration {
    #[implements("FR-338-AC-4", "FR-338-AC-7")]
    fn checker_enc(&self, max_bytes: u64) -> Result<Enc, KeyRefusal> {
        let obligations = self
            .obligations
            .iter()
            .map(Obligation::checker_enc)
            .collect();
        let past = self
            .past
            .iter()
            .map(|entry| entry.checker_enc(max_bytes))
            .collect::<Result<_, _>>()?;
        let windows = self
            .windows
            .iter()
            .map(|entry| entry.checker_enc(max_bytes))
            .collect::<Result<_, _>>()?;
        let acceptance = self
            .acceptance
            .iter()
            .map(|entry| Enc::Array(entry.checker_enc()))
            .collect();
        Ok(Enc::Array(vec![
            sorted_set(obligations, max_bytes)?,
            sorted_set(past, max_bytes)?,
            sorted_set(windows, max_bytes)?,
            sorted_set(acceptance, max_bytes)?,
        ]))
    }
}
#[implements("FR-338-AC-4", "FR-338-AC-7")]
pub(super) fn safety_enc(branches: &[Configuration], max_bytes: u64) -> Result<Enc, KeyRefusal> {
    let branches = normal(branches, max_bytes)?
        .iter()
        .map(|branch| branch.checker_enc(max_bytes))
        .collect::<Result<_, _>>()?;
    Ok(Enc::Array(vec![
        text("safety"),
        sorted_set(branches, max_bytes)?,
    ]))
}

/// A decimal-string unsigned integer.
fn number_enc(value: u64) -> Enc {
    text(value.to_string())
}

fn path_enc(path: &[u64]) -> Enc {
    Enc::Array(path.iter().map(|step| number_enc(*step)).collect())
}

/// `items` as an array sorted by complete canonical octets, without
/// duplicates.
#[implements("FR-259-AC-7")]
pub(super) fn sorted_set(items: Vec<Enc>, max_bytes: u64) -> Result<Enc, KeyRefusal> {
    let mut keyed = Vec::with_capacity(items.len());
    for item in items {
        let octets = filament_canonical::to_vec(&item, Limits::new(max_bytes))
            .map_err(|error| super::context::canonical_error(&error, max_bytes))?;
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
    temporal_operand: bool,
    /// Whether the occurrence is read at positive and at negative polarity
    /// from a positive root.
    positive: bool,
    negative: bool,
}

/// The checked formula as the operand paths FR-338 resolves members in.
#[derive(Clone, Debug)]
pub(super) struct FormulaShape {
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
            node.is_future() && (self.nearest_past(path).is_some()
                || node.interval.is_some_and(|window| {
                    (window.lower != 0 && (window.upper.is_none() || subject == SubjectKind::Protocol))
                        || (window.lower == 0 && window.upper.is_some() && node.temporal_operand)
                }))
        })
    }

    fn nearest_past<'path>(&self, path: &'path [u64]) -> Option<&'path [u64]> {
        (0..path.len()).rev().find_map(|end| {
            let candidate = &path[..end];
            self.get(candidate)
                .is_some_and(|node| matches!(node.op, Some(Op::Past(_))))
                .then_some(candidate)
        })
    }

    /// Derive FR-339's acceptance indices from the checked occurrence tree.
    /// A past operand may assert either sign at its anchor.
    #[implements("FR-338-AC-7")]
    pub(super) fn history_catalog(
        &self,
        activation: bool,
        subject: SubjectKind,
        max_bytes: u64,
    ) -> Result<Vec<BuchiAcceptance>, KeyRefusal> {
        let mut keyed = Vec::new();
        let mut add = |set: BuchiAcceptance| {
            let identity = filament_canonical::to_vec(&set.identity(), Limits::new(max_bytes))
                .map_err(|error| super::context::canonical_error(&error, max_bytes))?;
            keyed.push((identity, set));
            Ok::<_, KeyRefusal>(())
        };
        if activation {
            add(BuchiAcceptance::Activation)?;
        }
        for (path, node) in &self.nodes {
            if node.interval.is_some_and(|window| window.upper.is_some())
                && subject == SubjectKind::Ordinary
            {
                continue;
            }
            let owner = self.nearest_past(path).and_then(|parent| {
                let past = self.get(parent)?;
                let polarity = if past.reached(Polarity::Positive) {
                    Polarity::Positive
                } else {
                    Polarity::Negative
                };
                Some(HistoryAssertionOwner {
                    past: Occurrence::new(parent.to_vec(), polarity),
                    operand: *path.get(parent.len())?,
                })
            });
            for polarity in [Polarity::Positive, Polarity::Negative] {
                if node.least_fixed_point(polarity) != Some(true) {
                    continue;
                }
                let occurrence = Occurrence::new(path.clone(), polarity);
                if let Some(owner) = &owner {
                    add(BuchiAcceptance::History(HistoryMembership {
                        owner: owner.clone(),
                        occurrence,
                    }))?;
                } else if node.reached(polarity) {
                    add(BuchiAcceptance::Root(occurrence))?;
                }
            }
        }
        keyed.sort_unstable_by(|left, right| left.0.cmp(&right.0));
        Ok(keyed.into_iter().map(|(_, set)| set).collect())
    }

    /// The shape of `formula`, or `None` when it holds a timed interval or
    /// more occurrences than the path bound.
    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    pub(super) fn of(formula: &CheckedFormula, root: Polarity) -> Option<Self> {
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
        let mut holds_temporal: Vec<bool> = shaped.iter().map(|node| node.op.is_some()).collect();
        for index in (0..entries.len()).rev() {
            let reaches = *holds_interval.get(index)?;
            let temporal = *holds_temporal.get(index)?;
            if let Some(parent) = entries.get(index)?.parent {
                if reaches {
                    *holds_interval.get_mut(parent)? = true;
                    shaped.get_mut(parent)?.nested_interval = true;
                }
                if temporal {
                    *holds_temporal.get_mut(parent)? = true;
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
    pub(super) fn is_liveness(&self) -> bool {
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

    /// A lowered core can also be named by its Boolean source aliases.
    /// Capture obligations name only the actual future occurrence.
    #[implements("FR-338-AC-27")]
    pub(super) fn capture_future(&self, occurrence: &Occurrence) -> bool {
        self.get(&occurrence.path).is_some_and(Shaped::is_future)
    }

    #[implements("FR-338-AC-27")]
    pub(super) fn capture_shift(&self, occurrence: &Occurrence) -> bool {
        self.get(&occurrence.path).is_some_and(|node| {
            node.is_future() && node.interval.is_some_and(|bounds| bounds.upper.is_none())
        })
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
        let mut enc = branch.checker_enc(max_bytes)?;
        let Enc::Array(members) = &mut enc else {
            return Err(KeyRefusal::Encoding);
        };
        members.remove(0);
        filament_canonical::to_vec(&enc, Limits::new(max_bytes))
            .map_err(|error| super::context::canonical_error(&error, max_bytes))
    };
    Ok(facts(left)? == facts(right)?)
}

/// The branches of a state in FR-338's normal form: the windows of one
/// occurrence merged to the one retained counter (the earliest deadline, the
/// furthest extent, the union of offsets), and every branch an obligation-free
/// branch subsumes removed.
#[implements("FR-338-AC-4", "FR-338-AC-7")]
pub(super) fn normal(
    branches: &[Configuration],
    max_bytes: u64,
) -> Result<Vec<Configuration>, KeyRefusal> {
    let merged: Vec<Configuration> = branches
        .iter()
        .map(|branch| {
            let mut windows: Vec<Window> = Vec::new();
            for window in &branch.windows {
                let held = windows.iter_mut().find(|held| {
                    std::mem::discriminant(*held) == std::mem::discriminant(window)
                        && held.checker_occurrence() == window.checker_occurrence()
                });
                match (held, window) {
                    (Some(Window::Deadline(_, kept)), Window::Deadline(_, new)) => {
                        *kept = (*kept).min(*new);
                    }
                    (Some(Window::Extent(_, kept)), Window::Extent(_, new)) => {
                        *kept = (*kept).max(*new);
                    }
                    (Some(Window::Offsets(_, kept)), Window::Offsets(_, new)) => {
                        kept.extend(new.iter().copied());
                    }
                    _ => windows.push(window.clone()),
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
pub(super) struct Reader<'s> {
    pub(super) shape: &'s FormulaShape,
    pub(super) max_bytes: u64,
    /// FR-338 selects the past-window and acceptance forms by the subject.
    pub(super) subject: SubjectKind,
    /// TP-4 tableau states can retain an unexpanded Boolean subformula.
    pub(super) boolean_obligations: bool,
}

impl Reader<'_> {
    /// The configurations of a `["safety", branches]` state's `branches`.
    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    pub(super) fn branches(&self, branches: NodeRef<'_>) -> Result<Vec<Configuration>, KeyRefusal> {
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

    fn checker_occurrence<'a>(
        &'a self,
        path_node: NodeRef<'_>,
        polarity_node: NodeRef<'_>,
    ) -> Result<(Occurrence, &'a Shaped), KeyRefusal> {
        let path = path(path_node)?;
        let polarity = polarity(polarity_node)?;
        let node = self.shape.get(&path).ok_or(KeyRefusal::Unresolved)?;
        Ok((Occurrence { path, polarity }, node))
    }

    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    pub(super) fn configuration(&self, branch: NodeRef<'_>) -> Result<Configuration, KeyRefusal> {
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
            windows: set(windows, self.max_bytes, |entry| self.window(entry, extended))?,
            acceptance: set(acceptance, self.max_bytes, |entry| self.accepted(entry))?,
        };
        self.coherent(&configuration, extended, buchi)?;
        Ok(configuration)
    }

    /// The cross-member rules of one configuration: one window per signed
    /// occurrence, no interval debt stored in both obligations and windows,
    /// and past memory for exactly the formula's past occurrences.
    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    fn coherent(&self, configuration: &Configuration, extended: bool, buchi: bool) -> Result<(), KeyRefusal> {
        let mut windowed: Vec<&Occurrence> = Vec::new();
        for window in &configuration.windows {
            if extended && matches!(window, Window::Shift(..)) {
                // This form stores each distinct pending shift, including
                // alongside the completed shift's unbounded continuation.
                continue;
            }
            if windowed.contains(&window.checker_occurrence()) {
                return Err(KeyRefusal::Members);
            }
            windowed.push(window.checker_occurrence());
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
            if stored && windowed.contains(&obligation.checker_occurrence()) {
                return Err(KeyRefusal::Members);
            }
        }
        self.membership(configuration, extended, buchi)?;
        let mut held: Vec<&[u64]> = configuration
            .past
            .iter()
            .map(PastMemory::checker_path)
            .collect();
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
    #[implements("FR-338-AC-5", "FR-338-AC-7")]
    fn membership(&self, configuration: &Configuration, extended: bool, buchi: bool) -> Result<(), KeyRefusal> {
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
                    .any(|obligation| *obligation.checker_occurrence() == signed)
                    || configuration
                        .windows
                        .iter()
                        .any(|window| *window.checker_occurrence() == signed);
                let member = configuration.acceptance.contains(&signed);
                if (!member && !carried) || (!buchi && member && carried) {
                    return Err(KeyRefusal::NonNormal);
                }
            }
        }
        Ok(())
    }

    /// `[o,s]` or `[o,s,lower,upper]`.
    #[ix_trace_rs::string_edge]
    fn obligation(&self, entry: NodeRef<'_>) -> Result<Obligation, KeyRefusal> {
        let items = members(entry)?;
        match items.as_slice() {
            [path, polarity] => {
                let (occurrence, node) = self.checker_occurrence(*path, *polarity)?;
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
                let (occurrence, node) = self.checker_occurrence(*path, *polarity)?;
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
                // A remaining interval stays inside the checked interval.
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
        let (occurrence, node) = self.checker_occurrence(path, polarity)?;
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
        let (occurrence, node) = self.checker_occurrence(path, polarity)?;
        let kind = string(kind)?;
        let Some(checked) = node.interval else {
            return Err(KeyRefusal::Unresolved);
        };
        let eventual = node.least_fixed_point(occurrence.polarity);
        let nested = if extended { node.temporal_operand } else { node.nested_interval };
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

    pub(super) fn history_assertions(
        &self,
        node: NodeRef<'_>,
    ) -> Result<Vec<HistoryAssertion>, KeyRefusal> {
        let mut windowed = HashSet::new();
        set(node, self.max_bytes, |entry| {
            let [owner, debt] = exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let owner = self.history_owner(owner)?;
            let fields = members(debt)?;
            let is_window = fields.get(2).is_some_and(|tag| {
                matches!(tag.node(), Node::String("deadline" | "extent" | "offsets" | "shift"))
            });
            let debt = if is_window {
                let window = self.window(debt, true)?;
                let occurrence = window.checker_occurrence();
                self.check_history_path(&owner, occurrence)?;
                if !matches!(window, Window::Shift(..))
                    && !windowed.insert((owner.clone(), occurrence.clone()))
                {
                    return Err(KeyRefusal::NonNormal);
                }
                HistoryDebt::Window(window)
            } else {
                let obligation = self.obligation(debt)?;
                self.check_history_path(&owner, obligation.checker_occurrence())?;
                HistoryDebt::Obligation(obligation)
            };
            Ok(HistoryAssertion { owner, debt })
        })
    }

    pub(super) fn history_acceptance(
        &self,
        node: NodeRef<'_>,
    ) -> Result<Vec<HistoryMembership>, KeyRefusal> {
        set(node, self.max_bytes, |entry| {
            let [owner, signed] = exactly(members(entry)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let owner = self.history_owner(owner)?;
            let [path, polarity] = exactly(members(signed)?.into_iter()).ok_or(KeyRefusal::Members)?;
            let (occurrence, node) = self.checker_occurrence(path, polarity)?;
            self.check_history_path(&owner, &occurrence)?;
            if node.least_fixed_point(occurrence.polarity) != Some(true) || !self.has_acceptance(node) {
                return Err(KeyRefusal::Unresolved);
            }
            Ok(HistoryMembership { owner, occurrence })
        })
    }

    fn history_owner(&self, value: NodeRef<'_>) -> Result<HistoryAssertionOwner, KeyRefusal> {
        let [path, sign, operand] = exactly(members(value)?.into_iter()).ok_or(KeyRefusal::Members)?;
        let (past, node) = self.checker_occurrence(path, sign)?;
        let operand = decimal(string(operand)?)?;
        if !matches!(node.op, Some(Op::Past(_))) || !node.reached(past.polarity) || operand > 1 {
            return Err(KeyRefusal::Unresolved);
        }
        Ok(HistoryAssertionOwner { past, operand })
    }

    fn check_history_path(
        &self,
        owner: &HistoryAssertionOwner,
        occurrence: &Occurrence,
    ) -> Result<(), KeyRefusal> {
        if self.shape.nearest_past(&occurrence.path) == Some(owner.past.path.as_slice())
            && occurrence.path.get(owner.past.path.len()) == Some(&owner.operand)
            && self.shape.get(&occurrence.path).is_some_and(Shaped::is_future)
        {
            Ok(())
        } else {
            Err(KeyRefusal::Unresolved)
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
        let by_flag = flags
            .iter()
            .find(|candidate| candidate.checker_flag() == tag);
        let by_age = flags
            .iter()
            .find(|candidate| candidate.checker_age() == tag);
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
            if !operator.checker_composes(transform) {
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
        if items.len() != operator.checker_arity() {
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
