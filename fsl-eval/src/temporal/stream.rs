// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-820: the TemporalTrace evaluator in streaming form. A [`ClauseStream`]
//! reads a finite trace one position at a time and answers, after any
//! position, the outcome [`evaluate`](super::evaluate) gives over the trace of
//! every position read so far, under the clause's closed (bounded profile) or
//! prefix (infinite-trace profile) reading.
//!
//! **Cells.** When position `m` is read, every node of the plan gets its cell
//! there: its value at `m` as far as the positions read decide it, a residual
//! over the positions still to come. A residual is Kleene's three values, a
//! `not`, an `and` or an `or` of residuals, or a future scan at the frontier
//! with its window shifted (formula progression). Reading the next position
//! progresses each residual: every future scan at the frontier is expanded
//! into its operands' cells there and the scan one position on.
//!
//! **Past operators** carry their operands' cells: a closed window keeps the
//! cells of its last `upper + 1` positions, an open one keeps the cells of the
//! last `lower` positions and one running value over everything older
//! (`once` folds `or`, `since` folds `w or (g and acc)`). A closed past window
//! reads positions before the origin, where every atom is false (FSpec
//! FR-092): the stream starts that many positions before 0, as far as the
//! formula's left floor makes a difference, and a window reaching further
//! reads its oldest cell, which equals every older one.
//!
//! **Activations.** Each activation's residual is progressed with the rest;
//! activations whose residuals are equal are one class, kept at its least
//! position, so a clause whose obligations repeat holds one residual for all
//! of them. A residual that reaches a value is dropped, a `false` one
//! keeping its position as the violation.
//!
//! **The reading of a prefix.** The batch run reads the trace's positions
//! followed by a sentinel whose atoms are `false` (closed) or unknown
//! (prefix). [`ClauseStream::outcome`] progresses a copy of the state over
//! the sentinel for the formula's past reach plus one positions, after which
//! every node's value is the same at every later position (ADR-018 SM-8), so
//! a future scan still open reads its operand's value there.
//!
//! Each read and each node visit is one dispatch of the
//! caller's execution context, so the work of one position is bounded by the plan and
//! the residuals the activations hold, not by the positions already read.

use crate::context::EvalContext;
use std::collections::VecDeque;

use filament_checked::model::temporal::{Activation, CheckedTemporalClause, FormulaNodeId, TemporalProfile};
use filament_semantic_value::fairness::FairnessConstraint;
use filament_walk::drop_children;
use fsl_foundation::stop_record::StopRecord;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

use super::engine::{PositionReader, PositionStop, Stop, Tri};
use super::letters::TemporalLetters;
use super::outcome::{
    InsufficientDataEvaluation, TemporalOutcome, TemporalRefusal, UndefinedEvaluation,
};
use super::plan::{fault, slot, Base, Direction, Node, Plan, Scan, Window};
use super::position::TemporalPosition;
use super::window::{WindowLimitReached, WindowRefusal};

/// A node's value at a position as far as the positions read decide it.
///
/// A residual is as deep as the formula's nesting, so its `Drop`, `Clone`,
/// `PartialEq` and `Debug` walk it from a heap stack (ADR-030 D-1.2).
enum Res {
    Tri(Tri),
    Not(Box<Res>),
    And(Vec<Res>),
    Or(Vec<Res>),
    /// The future scan `node` at the frontier, its window starting `lower`
    /// positions after it and ending `upper` after it (`None`: open).
    Scan {
        node: usize,
        lower: u64,
        upper: Option<u64>,
    },
}

/// The operator of a residual that has operands.
#[derive(Clone, Copy)]
enum Junction {
    Not,
    And,
    Or,
}

/// A placeholder left where a residual was moved out: `Res` has a `Drop`,
/// so its parts move out by replacement, not by destructuring.
const MOVED: Res = Res::Tri(Tri::False);

fn take(res: &mut Res) -> Res {
    std::mem::replace(res, MOVED)
}

impl Drop for Res {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |res, out| match res {
            Res::Not(inner) => out.push(take(inner)),
            Res::And(parts) | Res::Or(parts) => out.append(parts),
            Res::Tri(_) | Res::Scan { .. } => {}
        });
    }
}

/// [`Clone`] of a residual, one heap-stack frame per open node.
struct CloneRes<'r>(std::marker::PhantomData<&'r Res>);

impl<'r> Fold for CloneRes<'r> {
    type Node = &'r Res;
    type Frame = Junction;
    type Out = Res;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        res: &'r Res,
        kids: &mut Kids<'_, '_, &'r Res>,
    ) -> Result<Entered<Junction, Res>, Self::Err> {
        Ok(match res {
            Res::Tri(value) => Entered::Done(Res::Tri(*value)),
            Res::Scan { node, lower, upper } => Entered::Done(Res::Scan {
                node: *node,
                lower: *lower,
                upper: *upper,
            }),
            Res::Not(inner) => {
                kids.push(inner);
                Entered::Open(Junction::Not)
            }
            Res::And(parts) => {
                kids.extend(parts);
                Entered::Open(Junction::And)
            }
            Res::Or(parts) => {
                kids.extend(parts);
                Entered::Open(Junction::Or)
            }
        })
    }

    fn exit(&mut self, junction: Junction, kids: &mut [Res]) -> Result<Res, Self::Err> {
        Ok(match junction {
            Junction::Not => Res::Not(Box::new(kids.first_mut().map_or(MOVED, take))),
            Junction::And => Res::And(kids.iter_mut().map(take).collect()),
            Junction::Or => Res::Or(kids.iter_mut().map(take).collect()),
        })
    }
}

impl Clone for Res {
    fn clone(&self) -> Self {
        let Ok(copy) = fold(&mut CloneRes(std::marker::PhantomData), self);
        copy
    }
}

impl PartialEq for Res {
    fn eq(&self, other: &Self) -> bool {
        let mut pending = vec![(self, other)];
        while let Some(pair) = pending.pop() {
            match pair {
                (Res::Tri(left), Res::Tri(right)) if left == right => {}
                (Res::Not(left), Res::Not(right)) => pending.push((left, right)),
                (Res::And(left), Res::And(right)) | (Res::Or(left), Res::Or(right))
                    if left.len() == right.len() =>
                {
                    pending.extend(left.iter().zip(right));
                }
                (
                    Res::Scan {
                        node: left_node,
                        lower: left_lower,
                        upper: left_upper,
                    },
                    Res::Scan {
                        node: right_node,
                        lower: right_lower,
                        upper: right_upper,
                    },
                ) if (left_node, left_lower, left_upper)
                    == (right_node, right_lower, right_upper) => {}
                _ => return false,
            }
        }
        true
    }
}

impl Eq for Res {}

impl std::fmt::Debug for Res {
    /// The derived form, `Not(And([Tri(True), Scan { .. }]))`, written from
    /// a heap stack.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        debug_tree(f, self, |res| match res {
            Res::Tri(value) => DebugNode::tuple("Tri", [DebugField::Value(value)]),
            Res::Not(inner) => DebugNode::tuple("Not", [DebugField::Node(&**inner)]),
            Res::And(parts) => DebugNode::tuple("And", [DebugField::Nodes(parts.iter().collect())]),
            Res::Or(parts) => DebugNode::tuple("Or", [DebugField::Nodes(parts.iter().collect())]),
            Res::Scan { node, lower, upper } => DebugNode::record(
                "Scan",
                [
                    ("node", DebugField::Value(node)),
                    ("lower", DebugField::Value(lower)),
                    ("upper", DebugField::Value(upper)),
                ],
            ),
        })
    }
}

fn not(mut res: Res) -> Res {
    match &mut res {
        Res::Tri(value) => Res::Tri(value.negate()),
        Res::Not(inner) => take(inner),
        _ => Res::Not(Box::new(res)),
    }
}

/// The conjunction (`conj`) or disjunction of `parts`: nested joins of the
/// same kind are flattened, the unit is dropped, the absorbing value
/// absorbs, one unknown is kept and equal parts are kept once.
fn join(conj: bool, parts: impl IntoIterator<Item = Res>) -> Res {
    let (unit, zero) = if conj {
        (Tri::True, Tri::False)
    } else {
        (Tri::False, Tri::True)
    };
    let mut items: Vec<Res> = Vec::new();
    let mut unknown = false;
    for mut part in parts {
        let nested = match &mut part {
            Res::And(inner) if conj => std::mem::take(inner),
            Res::Or(inner) if !conj => std::mem::take(inner),
            _ => vec![part],
        };
        for item in nested {
            match item {
                Res::Tri(value) if value == zero => return Res::Tri(zero),
                Res::Tri(value) if value == unit => {}
                Res::Tri(_) => unknown = true,
                other => {
                    if !items.contains(&other) {
                        items.push(other);
                    }
                }
            }
        }
    }
    if unknown {
        if items.is_empty() {
            return Res::Tri(Tri::Unknown);
        }
        items.insert(0, Res::Tri(Tri::Unknown));
    }
    match items.len() {
        0 => Res::Tri(unit),
        1 if !unknown => items.pop().unwrap_or(Res::Tri(unit)),
        _ if conj => Res::And(items),
        _ => Res::Or(items),
    }
}

/// What a past scan carries from one position to the next.
#[derive(Clone, Debug)]
enum Carry {
    None,
    /// A closed window: the operand cells of its last `upper + 1` positions,
    /// newest last, operands negated for a dual.
    Window {
        witness: VecDeque<Res>,
        guard: VecDeque<Res>,
    },
    /// An open window `[lower, *]`: the operand cells of the last `lower`
    /// positions and the value over every older position from 0.
    Running {
        witness: VecDeque<Res>,
        guard: VecDeque<Res>,
        value: Option<Res>,
    },
}

/// One class of open activations: their least position and their common
/// residual.
#[derive(Clone, Debug)]
struct Open {
    first: u64,
    res: Res,
}

/// How the trace past its positions reads.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Reading {
    /// FR-327's pointwise root over actual event positions.
    ObservedRoot,
    /// A bounded profile's false extension (FSpec FR-090).
    Closed,
    /// An infinite-trace prefix (FR-328).
    Prefix,
}

/// Why a position could not be read; the stream is unchanged.
#[derive(Debug)]
pub enum StreamStop {
    /// An authored population bound denied advancing the stream.
    PopulationRefused {
        /// The position that did not enter the stream.
        at: TemporalPosition,
        /// The original cardinality refusal.
        refusal: filament_exact::Refusal,
    },
    /// The stream is unchanged after this original physical allocation failure.
    NativeConstruction(Box<crate::simulation::model::ClauseOutcome>),
    /// The execution context stopped at a bound or the caller cancelled.
    Incomplete(Box<StopRecord>),
    /// Sharing the terminal source stopped and the stream did not advance.
    FamilyRetention {
        /// The unshared cause from the attempted step.
        original: Box<crate::semantic_incomplete::SemanticIncomplete>,
        /// The original kernel stop.
        stop: filament_exact::Stop,
        /// The route's portable stop record when one exists.
        record: Option<Box<StopRecord>>,
    },
}

/// The outcome a read that stopped fixes for every longer prefix.
#[derive(Clone, Debug)]
enum Ended {
    FamilyIncomplete(fsl_foundation::semantic_incomplete::SharedSemanticIncomplete),
    WindowLimit(WindowLimitReached),
    Window(WindowRefusal),
    Encoding(fsl_foundation::diagnostic::EncodingRefusal),
    Fault(filament_semantic_value::catalog::InternalFault),
}

/// FR-820: a clause's evaluation carried from one position to the next.
#[derive(Clone, Debug)]
pub struct ClauseStream {
    plan: Plan,
    reading: Reading,
    /// Whether a false activation is a violation: a prefix refutes only a
    /// safety formula, and a bad prefix of any other formula is pending
    /// (FR-328).
    refutes: bool,
    activation: Activation,
    /// The positions an `on origin` bounded clause reads.
    read: Option<u64>,
    fairness: Option<FairnessConstraint>,
    /// The sentinel positions [`Self::outcome`] reads.
    tail: u64,
    cells: Vec<Res>,
    carries: Vec<Carry>,
    /// The real positions read.
    len: u64,
    opens: Vec<Open>,
    /// The monitor needs each activation position, even when several have
    /// equal residuals. The ordinary batch-equivalent report keeps `opens`.
    monitor_opens: Option<Vec<Open>>,
    monitor_breaches: Vec<u64>,
    /// The least activation that is false for good.
    violated: Option<u64>,
    /// Whether an activation read unknown for good or was skipped short of
    /// data.
    unknown: bool,
    /// Whether a guard read true at some position.
    admitted: bool,
    stopped: Option<u64>,
    undefined: Option<UndefinedEvaluation>,
    refused: Option<TemporalPosition>,
    insufficient: Option<InsufficientDataEvaluation>,
    ended: Option<Ended>,
}

/// A count of positions as `u64`.
fn count(value: u128) -> Result<u64, TemporalRefusal> {
    u64::try_from(value).map_err(|_| TemporalRefusal::Fault(fault("stream-reach-in-u64")))
}

impl ClauseStream {
    /// Open the stream of `clause` over a finite trace, reading the
    /// positions before the origin a closed past window reads.
    ///
    /// # Errors
    ///
    /// A profile the position evaluator does not read (finite-window,
    /// timed), as [`evaluate`](super::evaluate) refuses it, or an
    /// incomplete reading of the positions before the origin.
    pub fn open(
        clause: &CheckedTemporalClause,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<Self, StreamStop>, TemporalRefusal> {
        let profile = clause.profile();
        let reading = match profile {
            TemporalProfile::EventPositionFalseExtension if observed_root_atom(clause).is_some() => {
                Reading::ObservedRoot
            }
            TemporalProfile::EventPositionFalseExtension
            | TemporalProfile::FixedSampleFalseExtension => Reading::Closed,
            TemporalProfile::InfiniteTrace => Reading::Prefix,
            TemporalProfile::TimestampedEventFiniteWindow => {
                return Err(TemporalRefusal::TraceCarriesNoStamps { profile })
            }
            TemporalProfile::Timed => return Err(TemporalRefusal::ProfileNotEvaluated { profile }),
        };
        let plan = Plan::new(clause.formula()).map_err(TemporalRefusal::Fault)?;
        let refutes =
            reading != Reading::Prefix || plan.is_safety().map_err(TemporalRefusal::Fault)?;
        let reach = plan.past_reach(1, None).map_err(TemporalRefusal::Fault)?;
        let tail =
            count(slot(&reach, plan.root).map_err(TemporalRefusal::Fault)?)?.saturating_add(1);
        let mut before = 0_u64;
        let mut carries = Vec::with_capacity(plan.nodes.len());
        for node in &plan.nodes {
            carries.push(match node {
                Node::Scan(scan) if scan.base.direction() == Direction::Past => match scan.window {
                    Window::Closed { .. } => {
                        let floor = |operand: usize| slot(&plan.left_floor, operand);
                        let mut reach = floor(scan.witness).map_err(TemporalRefusal::Fault)?;
                        if let Some(guard) = scan.guard {
                            reach = reach.max(floor(guard).map_err(TemporalRefusal::Fault)?);
                        }
                        before = before.max(count(reach)?);
                        Carry::Window {
                            witness: VecDeque::new(),
                            guard: VecDeque::new(),
                        }
                    }
                    Window::From { .. } => Carry::Running {
                        witness: VecDeque::new(),
                        guard: VecDeque::new(),
                        value: None,
                    },
                },
                Node::Constant(_)
                | Node::Atom
                | Node::Not(_)
                | Node::And(..)
                | Node::Or(..)
                | Node::Implies(..)
                | Node::Scan(_) => Carry::None,
            });
        }
        let read = match (clause.activation(), clause.horizon()) {
            (Activation::Origin, Some(horizon)) => Some(horizon.saturating_add(1)),
            _ => None,
        };
        let fairness = match profile {
            TemporalProfile::InfiniteTrace => clause.fairness().first().cloned(),
            _ => None,
        };
        let mut stream = Self {
            cells: vec![Res::Tri(Tri::False); plan.nodes.len()],
            plan,
            reading,
            refutes,
            activation: clause.activation(),
            read,
            fairness,
            tail,
            carries,
            len: 0,
            opens: Vec::new(),
            monitor_opens: None,
            monitor_breaches: Vec::new(),
            violated: None,
            unknown: false,
            admitted: false,
            stopped: None,
            undefined: None,
            refused: None,
            insufficient: None,
            ended: None,
        };
        // Positions before the origin read every atom false (FSpec FR-092).
        let before = i128::from(before);
        for position in -before..0 {
            if let Err(stop) = stream.step(position, |_| Tri::False, ctx) {
                return match stop {
                    Stop::NativeConstruction(outcome) => {
                        Ok(Err(StreamStop::NativeConstruction(outcome)))
                    }
                    Stop::Incomplete(incomplete) => Ok(Err(StreamStop::Incomplete(incomplete))),
                    other => Err(refusal(other)),
                };
            }
        }
        Ok(Ok(stream))
    }

    /// The real positions read.
    pub fn len(&self) -> u64 {
        self.len
    }

    /// Whether no real position has been read.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// The number of residuals the stream holds: one per open activation
    /// class and one per carried past-window cell.
    pub fn held(&self) -> u64 {
        let carried: usize = self
            .carries
            .iter()
            .map(|carry| match carry {
                Carry::None => 0,
                Carry::Window { witness, guard } => witness.len() + guard.len(),
                Carry::Running {
                    witness,
                    guard,
                    value,
                } => witness.len() + guard.len() + usize::from(value.is_some()),
            })
            .sum();
        let monitor = self.monitor_opens.as_ref().map_or(0, Vec::len);
        u64::try_from(carried + self.opens.len() + monitor).unwrap_or(u64::MAX)
    }

    /// Track each `on each` activation or the operands of an origin `always`.
    /// The monitor enables this before supplying the first observation.
    #[implements("FR-820-AC-9", "FSpec-FR-114-AC-6", "FSpec-FR-114-AC-7")]
    pub fn track_breaches(&mut self) {
        if matches!(self.activation, Activation::Each { .. }) || self.origin_always().is_some() {
            self.monitor_opens.get_or_insert_with(Vec::new);
        }
    }

    /// Whether this stream retains independently reportable monitor activations.
    pub fn tracks_breaches(&self) -> bool {
        self.monitor_opens.is_some()
    }

    fn origin_always(&self) -> Option<Scan> {
        match (self.activation, self.plan.nodes.get(self.plan.root)) {
            (Activation::Origin, Some(Node::Scan(scan)))
                if scan.base == Base::Eventually && scan.dual =>
            {
                Some(*scan)
            }
            _ => None,
        }
    }

    /// Take the newly definite violated positions in trace order.
    #[implements("FR-820-AC-9")]
    pub fn take_breaches(&mut self) -> Vec<u64> {
        let mut found = std::mem::take(&mut self.monitor_breaches);
        found.sort_unstable();
        found
    }

    /// Whether a tracked origin window has admitted and decided all operands.
    pub fn breach_tracking_finished(&self) -> bool {
        self.origin_always().is_some_and(|scan| {
            matches!(scan.window, Window::Closed { upper, .. } if self.len > upper)
                && self.monitor_opens.as_ref().is_some_and(Vec::is_empty)
        })
    }

    /// Decide the remaining breach activations under the profile's false
    /// extension without consuming or closing the carried stream.
    ///
    /// # Errors
    /// The evaluator may stop before completing the closed reading.
    #[implements("FR-820-AC-9", "FSpec-FR-114-AC-7")]
    pub fn finish_breaches(&self, ctx: &mut EvalContext<'_>) -> Result<Vec<u64>, TemporalRefusal> {
        if self.reading != Reading::Closed
            || self.ended.is_some()
            || self.monitor_opens.as_ref().is_none_or(Vec::is_empty)
        {
            return Ok(Vec::new());
        }
        let mut tail = self.clone();
        let stopped = |stop| match stop {
            Stop::Incomplete(record) => TemporalRefusal::Stopped(record),
            other => refusal(other),
        };
        for offset in 0..i128::from(self.tail) {
            tail.step(i128::from(self.len) + offset, |_| Tri::False, ctx)
                .map_err(stopped)?;
        }
        let values = tail.stationary().map_err(refusal)?;
        let mut breaches = Vec::new();
        for open in tail.monitor_opens.iter().flatten() {
            super::visit::visit(ctx).map_err(TemporalRefusal::Stopped)?;
            if evaluate(&open.res, &tail.plan, &values).map_err(refusal)? == Tri::False {
                breaches.push(open.first);
            }
        }
        Ok(breaches)
    }

    /// Read the next position of the trace, which `source` holds at `at`.
    ///
    /// # Errors
    ///
    /// [`StreamStop::Incomplete`] when the execution context stops; the stream is then
    /// unchanged.
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub fn push<L: TemporalLetters>(
        &mut self,
        clause: &CheckedTemporalClause,
        source: &mut L,
        at: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), StreamStop> {
        let mut next = self.clone();
        match next.advance(clause, source, at, ctx) {
            Ok(()) => {
                *self = next;
                Ok(())
            }
            Err(Stop::NativeConstruction(outcome)) => Err(StreamStop::NativeConstruction(outcome)),
            Err(Stop::PopulationRefused(at, refusal)) => {
                Err(StreamStop::PopulationRefused { at, refusal })
            }
            Err(Stop::Incomplete(incomplete)) => Err(StreamStop::Incomplete(incomplete)),
            Err(Stop::FamilyIncomplete(cause)) => {
                let shared =
                    fsl_foundation::semantic_incomplete::RetainedSemanticIncomplete::admit(
                        cause,
                        ctx.bounds(),
                        ctx.builder(),
                    )
                    .map_err(|(original, stop)| {
                        let record = ctx.portable_stop(stop.clone(), None).ok();
                        StreamStop::FamilyRetention {
                            original,
                            stop,
                            record,
                        }
                    })?;
                self.ended = Some(Ended::FamilyIncomplete(shared));
                self.len = self.len.saturating_add(1);
                Ok(())
            }
            Err(stop) => {
                self.ended = Some(match stop {
                    Stop::NativeConstruction(outcome) => {
                        return Err(StreamStop::NativeConstruction(outcome))
                    }
                    Stop::PopulationRefused(at, refusal) => {
                        return Err(StreamStop::PopulationRefused { at, refusal })
                    }
                    Stop::WindowLimit(limit) => Ended::WindowLimit(limit),
                    Stop::Window(refusal) => Ended::Window(refusal),
                    Stop::Encoding(error) => Ended::Encoding(error),
                    Stop::Fault(internal) => Ended::Fault(internal),
                    Stop::Incomplete(_) | Stop::ConditionRefused(_) | Stop::FamilyIncomplete(_) => {
                        Ended::Fault(fault("stream-read-stops-at-a-reading"))
                    }
                });
                self.len = self.len.saturating_add(1);
                Ok(())
            }
        }
    }

    pub(super) fn advance<L: TemporalLetters>(
        &mut self,
        clause: &CheckedTemporalClause,
        source: &mut L,
        at: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Stop> {
        let index = self.len;
        self.len = index.saturating_add(1);
        if self.ended.is_some() {
            return Ok(());
        }
        let reads = (self.stopped.is_none() || self.monitor_opens.is_some())
            && self.read.is_none_or(|read| index < read);
        let guarded = matches!(self.activation, Activation::Each { guarded: true });
        let letter = if reads {
            let reader = PositionReader {
                formula: clause.formula(),
                atoms: &self.plan.atoms,
                guarded,
                captured: clause.capture_site(),
                deferred: &[],
            };
            reader
                .read(source, at, TemporalPosition::new(index), ctx)
                .map_err(|stop| match stop {
                    Stop::PopulationRefused(_, refusal) => {
                        Stop::PopulationRefused(TemporalPosition::new(index), refusal)
                    }
                    stop => stop,
                })?
        } else {
            super::engine::PositionLetter::default()
        };
        if self.insufficient.is_none() {
            self.insufficient = letter.insufficient.clone();
        }
        self.admitted |= letter.when == Some(true);
        match &letter.stop {
            None => {}
            Some(PositionStop::Undefined(undefined))
                if self.stopped.is_none()
                    && (self.reading != Reading::ObservedRoot || self.violated.is_none()) => {
                self.stopped = Some(index);
                self.undefined = Some(undefined.clone());
            }
            Some(PositionStop::Refused(position))
                if self.stopped.is_none()
                    && (self.reading != Reading::ObservedRoot || self.violated.is_none()) => {
                self.stopped = Some(index);
                self.refused = Some(*position);
            }
            Some(PositionStop::PopulationRefused(at, refusal)) => {
                return Err(Stop::PopulationRefused(*at, refusal.clone()));
            }
            Some(PositionStop::Undefined(_) | PositionStop::Refused(_)) => {}
        }
        // From the first stopped position on, every atom reads unknown, as
        // does a position an `on origin` bounded clause does not read.
        let known = reads && letter.stop.is_none();
        if self.reading == Reading::ObservedRoot {
            if known && !letter.short && matches!(letter.atoms.as_slice(), [(_, Tri::False)]) {
                if self.stopped.is_none() {
                    self.violated.get_or_insert(index);
                }
                if self.monitor_opens.is_some() {
                    self.monitor_breaches.push(index);
                }
            }
            return Ok(());
        }
        let atoms = &letter.atoms;
        let position = i128::from(index);
        self.step(
            position,
            |node| match known {
                true => atoms
                    .iter()
                    .find(|(atom, _)| *atom == node)
                    .map_or(Tri::Unknown, |(_, value)| *value),
                false => Tri::Unknown,
            },
            ctx,
        )?;
        self.settle_opens()?;
        self.track_position(index, letter.when, letter.short || letter.stop.is_some())?;
        let activates = self.stopped.is_none()
            && self.violated.is_none()
            && match self.activation {
                Activation::Origin => index == 0,
                Activation::Each { guarded: false } => true,
                Activation::Each { guarded: true } => letter.when == Some(true),
            };
        if activates {
            if letter.short {
                self.unknown = true;
            } else {
                let res = slot_res(&self.cells, self.plan.root)?;
                self.opens.push(Open { first: index, res });
                self.settle_opens()?;
            }
        }
        Ok(())
    }

    fn track_position(&mut self, index: u64, when: Option<bool>, unread: bool) -> Result<(), Stop> {
        let Some(mut opens) = self.monitor_opens.take() else {
            return Ok(());
        };
        let node = match self.activation {
            Activation::Each { guarded } if !guarded || when == Some(true) => Some(self.plan.root),
            Activation::Origin => self.origin_always().and_then(|scan| match scan.window {
                Window::Closed { lower, upper } if (lower..=upper).contains(&index) => {
                    Some(scan.witness)
                }
                Window::From { lower } if index >= lower => Some(scan.witness),
                _ => None,
            }),
            Activation::Each { .. } => None,
        };
        if let Some(node) = node.filter(|_| !unread) {
            opens.push(Open {
                first: index,
                res: slot_res(&self.cells, node)?,
            });
        }
        opens.retain(|open| match open.res {
            Res::Tri(Tri::False) => {
                self.monitor_breaches.push(open.first);
                false
            }
            Res::Tri(Tri::True | Tri::Unknown) => false,
            _ => true,
        });
        self.monitor_opens = Some(opens);
        Ok(())
    }

    /// Drop the activations whose residual reached a value, keep the least
    /// false one, and merge the classes whose residuals are equal.
    fn settle_opens(&mut self) -> Result<(), Stop> {
        let opens = std::mem::take(&mut self.opens);
        for open in opens {
            match open.res {
                Res::Tri(Tri::True) => {}
                Res::Tri(Tri::False) if self.refutes => {
                    self.violated = Some(self.violated.map_or(open.first, |at| at.min(open.first)));
                }
                Res::Tri(Tri::False | Tri::Unknown) => self.unknown = true,
                res => {
                    if !self.opens.iter().any(|kept| kept.res == res) {
                        self.opens.push(Open {
                            first: open.first,
                            res,
                        });
                    }
                }
            }
        }
        if let Some(at) = self.violated {
            self.opens.retain(|open| open.first < at);
        }
        Ok(())
    }

    /// Give every node its cell at `position`, whose atoms read `atom`, and
    /// progress every carried residual and open activation past it.
    fn step(
        &mut self,
        position: i128,
        atom: impl Fn(usize) -> Tri,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Stop> {
        for index in (0..self.plan.nodes.len()).rev() {
            super::visit::visit(ctx)?;
            let cell = match slot(&self.plan.nodes, index)? {
                Node::Constant(value) => Res::Tri(Tri::of(value)),
                Node::Atom => Res::Tri(atom(index)),
                Node::Not(operand) => not(slot_res(&self.cells, operand)?),
                Node::And(left, right) => join(
                    true,
                    [slot_res(&self.cells, left)?, slot_res(&self.cells, right)?],
                ),
                Node::Or(left, right) => join(
                    false,
                    [slot_res(&self.cells, left)?, slot_res(&self.cells, right)?],
                ),
                Node::Implies(left, right) => join(
                    false,
                    [
                        not(slot_res(&self.cells, left)?),
                        slot_res(&self.cells, right)?,
                    ],
                ),
                Node::Scan(scan) => match (scan.base.direction(), scan.window) {
                    (Direction::Future, Window::Closed { lower, upper }) => {
                        self.expand(index, scan, lower, Some(upper))?
                    }
                    (Direction::Future, Window::From { lower }) => {
                        self.expand(index, scan, lower, None)?
                    }
                    (Direction::Past, _) => self.past(index, scan, position, ctx)?,
                },
            };
            *self
                .cells
                .get_mut(index)
                .ok_or_else(|| fault("plan-index-in-arena"))? = cell;
        }
        let mut opens = std::mem::take(&mut self.opens);
        for open in &mut opens {
            super::visit::visit(ctx)?;
            let res = std::mem::replace(&mut open.res, Res::Tri(Tri::False));
            open.res = self.progress(res)?;
        }
        self.opens = opens;
        if let Some(mut monitor) = self.monitor_opens.take() {
            for open in &mut monitor {
                super::visit::visit(ctx)?;
                open.res = self.progress(take(&mut open.res))?;
            }
            self.monitor_opens = Some(monitor);
        }
        Ok(())
    }

    /// The future scan `node` at the newest position with its window
    /// `[lower, upper]` after it, from its operands' cells there.
    fn expand(&self, node: usize, scan: Scan, lower: u64, upper: Option<u64>) -> Result<Res, Stop> {
        if lower > 0 {
            return Ok(Res::Scan {
                node,
                lower: lower - 1,
                upper: upper.map(|upper| upper.saturating_sub(1)),
            });
        }
        let rest = match upper {
            Some(0) => None,
            Some(upper) => Some(Res::Scan {
                node,
                lower: 0,
                upper: Some(upper - 1),
            }),
            None => Some(Res::Scan {
                node,
                lower: 0,
                upper: None,
            }),
        };
        let witness = slot_res(&self.cells, scan.witness)?;
        let Some(rest) = rest else {
            return Ok(witness);
        };
        Ok(match (scan.base, scan.dual, scan.guard) {
            (Base::Eventually, dual, _) => join(dual, [witness, rest]),
            (Base::Until, dual, Some(guard)) => {
                let guard = slot_res(&self.cells, guard)?;
                join(dual, [witness, join(!dual, [guard, rest])])
            }
            (Base::Until, _, None) | (Base::Once | Base::Since, ..) => {
                return Err(fault("future-scan-shape").into())
            }
        })
    }

    /// Progress `res` past the newest position: each future scan at the
    /// frontier is expanded there. The residual is walked from a heap stack.
    fn progress(&self, res: Res) -> Result<Res, Stop> {
        fold(&mut Progress { stream: self }, res)
    }

    /// The past scan `node` at `position`: progress what it carries, take in
    /// its operands' cells there and read its window.
    fn past(
        &mut self,
        node: usize,
        scan: Scan,
        position: i128,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Res, Stop> {
        let operand = |cells: &[Res], index: usize| -> Result<Res, Stop> {
            let cell = slot_res(cells, index)?;
            Ok(if scan.dual { not(cell) } else { cell })
        };
        let witness_cell = operand(&self.cells, scan.witness)?;
        let guard_cell = match scan.guard {
            Some(guard) => Some(operand(&self.cells, guard)?),
            None => None,
        };
        let mut carry = std::mem::replace(
            self.carries
                .get_mut(node)
                .ok_or_else(|| fault("plan-index-in-arena"))?,
            Carry::None,
        );
        let since = scan.base == Base::Since;
        let base = match (&mut carry, scan.window) {
            (Carry::Window { witness, guard }, Window::Closed { lower, upper }) => {
                self.progress_all(witness, ctx)?;
                self.progress_all(guard, ctx)?;
                witness.push_back(witness_cell);
                if let Some(cell) = guard_cell {
                    guard.push_back(cell);
                }
                let keep = usize::try_from(upper.saturating_add(1)).unwrap_or(usize::MAX);
                while witness.len() > keep {
                    witness.pop_front();
                }
                while guard.len() > keep {
                    guard.pop_front();
                }
                let newest = witness.len().saturating_sub(1);
                let lower = usize::try_from(lower).unwrap_or(usize::MAX);
                let upper = usize::try_from(upper).unwrap_or(usize::MAX);
                // A window wholly before the oldest cell reads the oldest,
                // which every older position equals.
                let offsets = if lower > newest {
                    newest..=newest
                } else {
                    lower..=upper.min(newest)
                };
                let at = |cells: &VecDeque<Res>, offset: usize| {
                    cells
                        .get(newest - offset)
                        .cloned()
                        .ok_or_else(|| Stop::from(fault("past-window-cell")))
                };
                if since {
                    let mut acc = Res::Tri(Tri::False);
                    let mut held = Res::Tri(Tri::True);
                    for offset in offsets {
                        let witness_at = at(witness, offset)?;
                        acc = join(false, [acc, join(true, [witness_at, held.clone()])]);
                        held = join(true, [held, at(guard, offset)?]);
                    }
                    acc
                } else {
                    let mut parts = Vec::new();
                    for offset in offsets {
                        parts.push(at(witness, offset)?);
                    }
                    join(false, parts)
                }
            }
            (
                Carry::Running {
                    witness,
                    guard,
                    value,
                },
                Window::From { lower },
            ) => {
                self.progress_all(witness, ctx)?;
                self.progress_all(guard, ctx)?;
                if let Some(held) = value.take() {
                    *value = Some(self.progress(held)?);
                }
                witness.push_back(witness_cell);
                if let Some(cell) = guard_cell {
                    guard.push_back(cell);
                }
                let lower = usize::try_from(lower).unwrap_or(usize::MAX);
                while witness.len() > lower {
                    let oldest = position
                        - i128::try_from(witness.len() - 1)
                            .map_err(|_| Stop::from(fault("past-window-in-i128")))?;
                    let witness_at = witness
                        .pop_front()
                        .ok_or_else(|| Stop::from(fault("past-window-cell")))?;
                    let guard_at = if since {
                        Some(
                            guard
                                .pop_front()
                                .ok_or_else(|| Stop::from(fault("past-window-cell")))?,
                        )
                    } else {
                        None
                    };
                    // An open past window reads only the positions that
                    // exist (FSpec FR-092, FR-327-AC-14).
                    if oldest < 0 {
                        continue;
                    }
                    let older = value.take().unwrap_or(Res::Tri(Tri::False));
                    *value = Some(match guard_at {
                        Some(guard_at) => join(false, [witness_at, join(true, [guard_at, older])]),
                        None => join(false, [older, witness_at]),
                    });
                }
                value.clone().unwrap_or(Res::Tri(Tri::False))
            }
            (Carry::None | Carry::Window { .. } | Carry::Running { .. }, _) => {
                return Err(fault("past-scan-carries-its-window").into())
            }
        };
        *self
            .carries
            .get_mut(node)
            .ok_or_else(|| fault("plan-index-in-arena"))? = carry;
        Ok(if scan.dual { not(base) } else { base })
    }

    fn progress_all(
        &self,
        cells: &mut VecDeque<Res>,
        ctx: &mut EvalContext<'_>,
    ) -> Result<(), Stop> {
        for cell in cells.iter_mut() {
            super::visit::visit(ctx)?;
            let res = std::mem::replace(cell, Res::Tri(Tri::False));
            *cell = self.progress(res)?;
        }
        Ok(())
    }

    /// FR-327, FR-328: the outcome of the clause over every position read,
    /// as [`evaluate`](super::evaluate) gives it over that trace.
    ///
    /// # Errors
    ///
    /// The refusal the batch run gives over the same trace.
    pub fn outcome(
        &mut self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<super::outcome::TemporalOutcomeView, TemporalRefusal> {
        if let Some(Ended::FamilyIncomplete(cause)) = self.ended.as_ref() {
            return Ok(super::outcome::TemporalOutcomeView::FamilyIncomplete(
                std::sync::Arc::clone(cause),
            ));
        }
        match self.reading_outcome(ctx) {
            Ok(Ok(outcome)) => Ok(super::outcome::TemporalOutcomeView::Owned(outcome)),
            Ok(Err(refusal)) => Err(refusal),
            Err(Stop::Incomplete(incomplete)) => Ok(super::outcome::TemporalOutcomeView::Owned(
                TemporalOutcome::Incomplete(incomplete),
            )),
            Err(other) => Err(refusal(other)),
        }
    }

    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    pub(super) fn reading_outcome(
        &self,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Result<TemporalOutcome, TemporalRefusal>, Stop> {
        if self.len == 0 {
            return Ok(Err(TemporalRefusal::EmptyTrace));
        }
        if let Some(constraint) = &self.fairness {
            return Ok(Ok(TemporalOutcome::MissingFairnessPremise {
                constraint: constraint.clone(),
            }));
        }
        match &self.ended {
            None => {}
            Some(Ended::FamilyIncomplete(_)) => {
                return Err(Stop::Fault(fault(
                    "terminal-family-incomplete-outcome-not-consumed",
                )))
            }
            Some(Ended::WindowLimit(limit)) => {
                return Ok(Ok(TemporalOutcome::WindowLimitReached(*limit)))
            }
            Some(Ended::Window(window)) => return Ok(Err(TemporalRefusal::Window(*window))),
            Some(Ended::Encoding(error)) => {
                return Ok(Err(TemporalRefusal::Encoding(error.clone())))
            }
            Some(Ended::Fault(internal)) => {
                return Ok(Err(TemporalRefusal::Fault(internal.clone())))
            }
        }
        let mut violated = self.violated;
        let mut every_true = !self.unknown;
        if self.reading != Reading::ObservedRoot && !self.opens.is_empty() {
            let sentinel = match self.reading {
                Reading::Closed => Tri::False,
                Reading::Prefix => Tri::Unknown,
                Reading::ObservedRoot => return Err(Stop::Fault(fault("observed-root-has-no-tail"))),
            };
            let mut tail = self.clone();
            let start = i128::from(self.len);
            for offset in 0..i128::from(self.tail) {
                tail.step(start + offset, |_| sentinel, ctx)?;
            }
            let values = tail.stationary()?;
            for open in &tail.opens {
                match evaluate(&open.res, &tail.plan, &values)? {
                    Tri::True => {}
                    Tri::False if self.refutes => {
                        violated = Some(violated.map_or(open.first, |at| at.min(open.first)));
                    }
                    Tri::False | Tri::Unknown => every_true = false,
                }
            }
        }
        if let Some(at) = violated {
            return Ok(Ok(TemporalOutcome::Violated {
                at: TemporalPosition::new(if self.reading == Reading::ObservedRoot { 0 } else { at }),
            }));
        }
        if let Some(undefined) = &self.undefined {
            return Ok(Ok(TemporalOutcome::Undefined(undefined.clone())));
        }
        if let Some(at) = self.refused {
            return Ok(Err(TemporalRefusal::ConditionRefused { at }));
        }
        if let Some(insufficient) = &self.insufficient {
            return Ok(Ok(TemporalOutcome::InsufficientData(insufficient.clone())));
        }
        Ok(match self.reading {
            // A good prefix: the one activation is true whatever the unknown
            // positions hold. An `on each` clause activates again at every
            // unknown position, so it settles no holds from a prefix.
            Reading::Prefix if every_true && matches!(self.activation, Activation::Origin) => {
                Ok(TemporalOutcome::Holds)
            }
            Reading::Prefix => Ok(TemporalOutcome::Pending),
            Reading::Closed | Reading::ObservedRoot if every_true => Ok(TemporalOutcome::Holds),
            Reading::ObservedRoot => Ok(TemporalOutcome::Pending),
            Reading::Closed => Err(TemporalRefusal::Fault(fault("definite-trace-read-unknown"))),
        })
    }

    /// Each node's value at every position past the newest, once the
    /// sentinel has been read for the formula's past reach: its cell there,
    /// a future scan still open reading its witness's value.
    fn stationary(&self) -> Result<Vec<Tri>, Stop> {
        let mut values = vec![Tri::False; self.plan.nodes.len()];
        for index in (0..self.plan.nodes.len()).rev() {
            let value = evaluate(&slot_res(&self.cells, index)?, &self.plan, &values)?;
            *values
                .get_mut(index)
                .ok_or_else(|| fault("plan-index-in-arena"))? = value;
        }
        Ok(values)
    }
}

mod state;

impl ClauseStream {
    /// The stream's state form, canonical JSON bytes read back by
    /// [`Self::from_state`]; `None` for a stream that a window refusal, an
    /// incomplete family result or an encoding refusal ended, which the state
    /// form does not carry. A
    /// stop's undefined reading and refused condition are not written: the
    /// caller holds the position that stopped and reads it again
    /// ([`ClauseStream::reread_stop`]).
    pub fn to_state(&self) -> Option<Vec<u8>> {
        if matches!(
            self.ended,
            Some(Ended::Window(_) | Ended::FamilyIncomplete(_) | Ended::Encoding(_))
        ) {
            return None;
        }
        Some(state::encode(self))
    }

    /// The stream of `clause` [`Self::to_state`] wrote as `state`.
    /// Returns `Ok(None)` when `state` is not a state form of this clause's stream.
    ///
    /// # Errors
    ///
    /// The original [`StreamStop`] if opening the stream stops.
    pub fn from_state(
        clause: &CheckedTemporalClause,
        state: &[u8],
        ctx: &mut EvalContext<'_>,
    ) -> Result<Option<Self>, StreamStop> {
        let Some(carried) = state::decode(state) else {
            return Ok(None);
        };
        let Ok(opened) = Self::open(clause, ctx) else {
            return Ok(None);
        };
        let mut stream = opened?;
        if carried.cells.len() != stream.cells.len()
            || carried.carries.len() != stream.carries.len()
            || (stream.reading == Reading::ObservedRoot
                && (!carried.opens.is_empty()
                    || carried.monitor_opens.as_ref().is_some_and(|opens| !opens.is_empty())
                    || carried.violated.is_some_and(|at| at >= carried.len)
                    || carried.stopped.is_some_and(|at| at >= carried.len)
                    || matches!((carried.violated, carried.stopped), (Some(at), Some(stop)) if at >= stop)))
        {
            return Ok(None);
        }
        stream.cells = carried.cells;
        stream.carries = carried.carries;
        stream.len = carried.len;
        stream.opens = carried.opens;
        stream.monitor_opens = carried.monitor_opens;
        stream.violated = carried.violated;
        stream.unknown = carried.unknown;
        stream.admitted = carried.admitted;
        stream.stopped = carried.stopped;
        stream.insufficient = match carried.insufficient {
            Some((at, atom, count, min_count)) => {
                let Some(atom) = clause.formula().node_id(atom) else {
                    return Ok(None);
                };
                Some(InsufficientDataEvaluation {
                    at: TemporalPosition::new(at),
                    atom,
                    data: super::window::InsufficientData { count, min_count },
                })
            }
            None => None,
        };
        if let Some((limit, value, position)) = carried.window_limit {
            stream.ended = Some(Ended::WindowLimit(WindowLimitReached {
                limit,
                value,
                setting: super::window::MAX_WINDOW_VALUES_SETTING,
                position: TemporalPosition::new(position),
            }));
        }
        if carried.failed {
            stream.ended = Some(Ended::Fault(fault("stream-read-failed")));
        }
        Ok(Some(stream))
    }

    /// Whether the stream reads a closed trace of a guarded `on each` clause
    /// whose every guard so far read false, so that a holding outcome has no
    /// activation behind it.
    pub fn inactive(&self) -> bool {
        self.reading == Reading::Closed
            && matches!(self.activation, Activation::Each { guarded: true })
            && !self.admitted
    }

    /// The position at which the reading stopped, when it did.
    pub fn stopped(&self) -> Option<u64> {
        self.stopped
    }

    /// The least activation that is false for good, when one is.
    pub fn violated(&self) -> Option<u64> {
        self.violated
    }

    /// Whether an activation is still open: once one is false for good, an
    /// open one is an earlier activation a longer trace may still violate.
    pub fn has_open(&self) -> bool {
        !self.opens.is_empty()
    }

    /// FR-820: the first position the decisive descent of a violation over
    /// this trace, or any longer one, can read. A violation is at the least
    /// open activation or the least one false for good, and its descent reads
    /// no further back than the formula's past reach; a past window open to
    /// the origin reads back to position 0. With no activation yet, the next
    /// one is at the trace's end.
    pub fn descent_floor(&self) -> u64 {
        let to_origin = self.plan.nodes.iter().any(|node| {
            matches!(node, Node::Scan(scan)
                if scan.base.direction() == Direction::Past
                    && matches!(scan.window, Window::From { .. }))
        });
        if to_origin {
            return 0;
        }
        let least = self
            .opens
            .iter()
            .map(|open| open.first)
            .chain(self.violated)
            .min()
            .unwrap_or(self.len);
        least.saturating_sub(self.tail)
    }

    /// Read the position at which the reading stopped again from `source`,
    /// which holds it at `at`, and restore what that reading recorded: its
    /// undefined reading or the condition refused there. A stream whose
    /// reading did not stop is unchanged.
    pub fn reread_stop<L: TemporalLetters>(
        &mut self,
        clause: &CheckedTemporalClause,
        source: &mut L,
        at: TemporalPosition,
        ctx: &mut EvalContext<'_>,
    ) {
        let Some(index) = self.stopped else {
            return;
        };
        let reader = PositionReader {
            formula: clause.formula(),
            atoms: &self.plan.atoms,
            guarded: matches!(self.activation, Activation::Each { guarded: true }),
            captured: clause.capture_site(),
            deferred: &[],
        };
        if let Ok(letter) = reader.read(source, at, TemporalPosition::new(index), ctx) {
            match letter.stop {
                Some(PositionStop::Undefined(undefined)) => self.undefined = Some(undefined),
                Some(PositionStop::Refused(position)) => self.refused = Some(position),
                Some(PositionStop::PopulationRefused(..)) | None => {}
            }
        }
    }

    /// Restore what the stopped position's reading recorded, read again by
    /// the caller: its undefined reading or the condition refused there.
    pub fn restore_stop(
        &mut self,
        undefined: Option<UndefinedEvaluation>,
        refused: Option<TemporalPosition>,
    ) {
        self.undefined = undefined;
        self.refused = refused;
    }
}

/// The direct atom of an admitted event-position observed root.
pub fn observed_root_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    if clause.profile() != TemporalProfile::EventPositionFalseExtension {
        return None;
    }
    sampled_origin_always_atom(clause)
}

/// The original checked atom of the open-safety sampled residual class.
///
/// The caller still selects the admitted sampled finite monitor route and
/// excludes request-level progress and cutoff before using this atom.
pub fn sampled_open_safety_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    if clause.profile() != TemporalProfile::InfiniteTrace || !clause.fairness().is_empty() {
        return None;
    }
    sampled_origin_always_atom(clause)
}

fn sampled_origin_always_atom(clause: &CheckedTemporalClause) -> Option<FormulaNodeId> {
    if clause.activation() != Activation::Origin
        || !clause.captures().is_empty()
        || !matches!(clause.over().1, filament_exact::ValueType::Composite(_))
    {
        return None;
    }
    fsl_semantics::check::bare_always_holds(clause.formula())
}

/// Read the actual observations of a finite observed root and return the
/// actual position of its first false reading alongside the origin outcome.
#[implements("FR-327-AC-16")]
pub fn evaluate_observed_root<L: TemporalLetters>(
    clause: &CheckedTemporalClause,
    len: u64,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> (Result<TemporalOutcome, TemporalRefusal>, Option<u64>) {
    let result = (|| {
        let mut stream = match ClauseStream::open(clause, ctx)? {
            Ok(stream) if stream.reading == Reading::ObservedRoot => stream,
            _ => return Err(TemporalRefusal::Fault(fault("observed-root-required"))),
        };
        for index in 0..len {
            if let Err(stop) = stream.advance(clause, letters, TemporalPosition::new(index), ctx) {
                let outcome = match stop {
                    Stop::Incomplete(record) => Ok(TemporalOutcome::Incomplete(record)),
                    Stop::FamilyIncomplete(cause) => Ok(TemporalOutcome::FamilyIncomplete(cause)),
                    Stop::WindowLimit(limit) => Ok(TemporalOutcome::WindowLimitReached(limit)),
                    other => Err(refusal(other)),
                };
                return Ok((outcome, None));
            }
            if stream.stopped.is_some() || stream.violated.is_some() {
                break;
            }
        }
        let outcome = match stream.reading_outcome(ctx) {
            Ok(outcome) => outcome,
            Err(Stop::Incomplete(record)) => Ok(TemporalOutcome::Incomplete(record)),
            Err(other) => Err(refusal(other)),
        };
        Ok((outcome, stream.violated))
    })();
    match result {
        Ok(outcome) => outcome,
        Err(error) => (Err(error), None),
    }
}

/// [`ClauseStream::progress`]: operands are progressed in order and joined
/// after the last one, as `not` and `join` did on the way back up.
struct Progress<'s> {
    stream: &'s ClauseStream,
}

impl Fold for Progress<'_> {
    type Node = Res;
    type Frame = Junction;
    type Out = Res;
    type Err = Stop;

    fn enter(
        &mut self,
        mut res: Res,
        kids: &mut Kids<'_, '_, Res>,
    ) -> Result<Entered<Junction, Res>, Stop> {
        Ok(match &mut res {
            Res::Tri(value) => Entered::Done(Res::Tri(*value)),
            Res::Not(inner) => {
                kids.push(take(inner));
                Entered::Open(Junction::Not)
            }
            Res::And(parts) => {
                kids.extend(std::mem::take(parts));
                Entered::Open(Junction::And)
            }
            Res::Or(parts) => {
                kids.extend(std::mem::take(parts));
                Entered::Open(Junction::Or)
            }
            Res::Scan { node, lower, upper } => {
                let (node, lower, upper) = (*node, *lower, *upper);
                Entered::Done(match slot(&self.stream.plan.nodes, node)? {
                    Node::Scan(scan) => self.stream.expand(node, scan, lower, upper)?,
                    Node::Constant(_)
                    | Node::Atom
                    | Node::Not(_)
                    | Node::And(..)
                    | Node::Or(..)
                    | Node::Implies(..) => return Err(fault("residual-scan-is-a-scan").into()),
                })
            }
        })
    }

    fn exit(&mut self, junction: Junction, kids: &mut [Res]) -> Result<Res, Stop> {
        Ok(match junction {
            Junction::Not => not(kids.first_mut().map_or(MOVED, take)),
            Junction::And => join(true, kids.iter_mut().map(take)),
            Junction::Or => join(false, kids.iter_mut().map(take)),
        })
    }
}

/// [`evaluate`]: operands are read in order and folded after the last one.
struct Stationary<'v> {
    plan: &'v Plan,
    values: &'v [Tri],
}

impl<'v> Fold for Stationary<'v> {
    type Node = &'v Res;
    type Frame = Junction;
    type Out = Tri;
    type Err = Stop;

    fn enter(
        &mut self,
        res: &'v Res,
        kids: &mut Kids<'_, '_, &'v Res>,
    ) -> Result<Entered<Junction, Tri>, Stop> {
        Ok(match res {
            Res::Tri(value) => Entered::Done(*value),
            Res::Not(inner) => {
                kids.push(inner);
                Entered::Open(Junction::Not)
            }
            Res::And(parts) => {
                kids.extend(parts);
                Entered::Open(Junction::And)
            }
            Res::Or(parts) => {
                kids.extend(parts);
                Entered::Open(Junction::Or)
            }
            // Over a tail whose every position reads alike, a scan whose window
            // is not empty reads its witness: `until` and `release` too, their
            // window's first position needing no guard.
            Res::Scan { node, .. } => Entered::Done(match slot(&self.plan.nodes, *node)? {
                Node::Scan(scan) => *self
                    .values
                    .get(scan.witness)
                    .ok_or_else(|| fault("plan-index-in-arena"))?,
                Node::Constant(_)
                | Node::Atom
                | Node::Not(_)
                | Node::And(..)
                | Node::Or(..)
                | Node::Implies(..) => return Err(fault("residual-scan-is-a-scan").into()),
            }),
        })
    }

    fn exit(&mut self, junction: Junction, kids: &mut [Tri]) -> Result<Tri, Stop> {
        Ok(match junction {
            Junction::Not => kids.first().map_or(Tri::False, |value| value.negate()),
            Junction::And => kids.iter().fold(Tri::True, |value, part| value.and(*part)),
            Junction::Or => kids.iter().fold(Tri::False, |value, part| value.or(*part)),
        })
    }
}

/// The value of `res` where every node reads its stationary `values`.
fn evaluate(res: &Res, plan: &Plan, values: &[Tri]) -> Result<Tri, Stop> {
    fold(&mut Stationary { plan, values }, res)
}

fn slot_res(cells: &[Res], index: usize) -> Result<Res, Stop> {
    cells
        .get(index)
        .cloned()
        .ok_or_else(|| fault("plan-index-in-arena").into())
}

#[implements("FR-259-AC-6", "FR-259-AC-7")]
pub(super) fn refusal(stop: Stop) -> TemporalRefusal {
    match stop {
        Stop::NativeConstruction(outcome) => TemporalRefusal::NativeConstruction(outcome),
        Stop::ConditionRefused(at) => TemporalRefusal::ConditionRefused { at },
        Stop::PopulationRefused(at, refusal) => TemporalRefusal::PopulationRefused { at, refusal },
        Stop::Window(refusal) => TemporalRefusal::Window(refusal),
        Stop::Encoding(error) => TemporalRefusal::Encoding(error),
        Stop::Fault(internal) => TemporalRefusal::Fault(internal),
        Stop::Incomplete(_) | Stop::FamilyIncomplete(_) | Stop::WindowLimit(_) => {
            TemporalRefusal::Fault(fault("stream-stop-is-a-refusal"))
        }
    }
}

#[cfg(test)]
mod tests {
    use ix_trace_rs::trace;

    use super::*;

    /// A stream over the empty plan, holding `cells`; the state form reads
    /// no plan.
    fn holding(cells: Vec<Res>) -> ClauseStream {
        ClauseStream {
            plan: Plan {
                nodes: Vec::new(),
                root: 0,
                atoms: Vec::new(),
                left_floor: Vec::new(),
            },
            reading: Reading::Closed,
            refutes: true,
            activation: Activation::Origin,
            read: None,
            fairness: None,
            tail: 0,
            cells,
            carries: Vec::new(),
            len: 3,
            opens: Vec::new(),
            monitor_opens: None,
            monitor_breaches: Vec::new(),
            violated: None,
            unknown: false,
            admitted: true,
            stopped: None,
            undefined: None,
            refused: None,
            insufficient: None,
            ended: None,
        }
    }

    /// `Not` nested `depth` deep over an unknown.
    fn nots(depth: usize) -> Res {
        let mut res = Res::Tri(Tri::Unknown);
        for _ in 0..depth {
            res = Res::Not(Box::new(res));
        }
        res
    }

    /// A residual 100,000 `Not` deep checkpoints on a 512 KiB stack.
    #[test]
    fn a_deep_residual_checkpoints_on_a_small_stack() {
        let worker = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let stream = holding(vec![nots(100_000)]);
                let state = stream.to_state();
                drop(stream);
                state.is_some()
            })
            .expect("spawn a 512 KiB thread");
        assert!(worker.join().expect("to_state does not overflow"));
    }

    /// A residual of every shape, `depth` levels deep.
    fn mixed(depth: usize) -> Res {
        let mut res = Res::Tri(Tri::True);
        for level in 0..depth {
            res = match level % 4 {
                0 => Res::Not(Box::new(res)),
                1 => Res::And(vec![
                    Res::Tri(Tri::Unknown),
                    res,
                    Res::Scan {
                        node: level,
                        lower: 1,
                        upper: None,
                    },
                ]),
                2 => Res::Or(vec![
                    res,
                    Res::Scan {
                        node: level,
                        lower: 0,
                        upper: Some(3),
                    },
                    Res::Tri(Tri::False),
                ]),
                _ => Res::Or(vec![res]),
            };
        }
        res
    }

    /// A stream holding a residual of every shape in every carrier.
    fn full(depth: usize) -> ClauseStream {
        let mut stream = holding(vec![mixed(depth), Res::Tri(Tri::False)]);
        stream.carries = vec![
            Carry::None,
            Carry::Window {
                witness: VecDeque::from([mixed(3), Res::Tri(Tri::Unknown)]),
                guard: VecDeque::new(),
            },
            Carry::Running {
                witness: VecDeque::from([mixed(5)]),
                guard: VecDeque::from([mixed(2)]),
                value: Some(mixed(6)),
            },
            Carry::Running {
                witness: VecDeque::new(),
                guard: VecDeque::new(),
                value: None,
            },
        ];
        stream.opens = vec![Open {
            first: 2,
            res: mixed(7),
        }];
        stream.violated = Some(1);
        stream.stopped = Some(2);
        stream.ended = Some(Ended::WindowLimit(WindowLimitReached {
            limit: 5,
            value: 9,
            setting: super::super::window::MAX_WINDOW_VALUES_SETTING,
            position: TemporalPosition::new(4),
        }));
        stream
    }

    /// A stream whose read ended in a cause the state form does not carry has
    /// no state form: saved without it, the resumed stream would read on as
    /// if that position had been applied.
    #[trace("FR-820-AC-3")]
    #[test]
    fn a_stream_ended_by_an_unencoded_cause_has_no_state_form() {
        let mut stream = holding(vec![Res::Tri(Tri::True)]);
        stream.ended = Some(Ended::Encoding(
            fsl_foundation::diagnostic::EncodingRefusal::NoEncoding("x".to_owned()),
        ));
        assert!(stream.to_state().is_none());
    }

    /// The 40-deep state form is the bytes the derived serde encoding wrote.
    #[test]
    fn the_state_form_of_a_40_deep_residual_is_the_bytes_it_always_was() {
        let state = full(40).to_state().expect("a state");
        assert_eq!(
            String::from_utf8(state).expect("UTF-8"),
            include_str!("stream/state_golden.json")
        );
    }

    /// A state form of every shape reads back to the stream that wrote it.
    #[trace("FR-820-AC-3", "TC-2320")]
    #[test]
    fn the_state_form_reads_back_to_the_stream_that_wrote_it() {
        let stream = full(40);
        let state = stream.to_state().expect("a state");
        let carried = state::decode(&state).expect("a state form");
        assert_eq!(carried.cells, stream.cells);
        assert_eq!(carried.opens.len(), 1);
        assert_eq!(carried.opens[0].res, stream.opens[0].res);
        assert_eq!(carried.carries.len(), 4);
        assert_eq!(carried.window_limit, Some((5, 9, 4)));
        assert_eq!((carried.violated, carried.stopped), (Some(1), Some(2)));
        assert!(carried.admitted && !carried.failed && !carried.unknown);
    }

    /// A residual 100,000 deep reads back on a 512 KiB stack.
    #[test]
    fn a_deep_residual_reads_back_on_a_small_stack() {
        let worker = std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(|| {
                let stream = holding(vec![nots(100_000)]);
                let state = stream.to_state().expect("a state");
                drop(stream);
                let carried = state::decode(&state).expect("a state form");
                let mut depth = 0_usize;
                let mut cell = carried.cells.last().expect("one cell");
                while let Res::Not(inner) = cell {
                    depth += 1;
                    cell = inner;
                }
                depth
            })
            .expect("spawn a 512 KiB thread");
        assert_eq!(worker.join().expect("no overflow"), 100_000);
    }

    /// A state form that is not exactly this stream's is refused.
    #[test]
    fn a_malformed_state_form_is_refused() {
        let state = String::from_utf8(full(3).to_state().expect("a state")).expect("UTF-8");
        for bad in [
            state.replacen("\"len\":3", "\"len\":-1", 1),
            state.replacen("\"len\":3,", "\"len\":3,\"extra\":0,", 1),
            state.replacen("\"Not\"", "\"Nope\"", 1),
            state.replacen("\"Unknown\"", "\"Maybe\"", 1),
            state.replace("\"failed\":false,", ""),
            "[]".to_owned(),
            "{".to_owned(),
        ] {
            assert!(state::decode(bad.as_bytes()).is_none(), "{bad}");
        }
    }

    /// Counts above 2^53 are written exactly, as the derived encoding wrote
    /// them, and read back.
    #[trace("FR-820-AC-3", "TC-2320")]
    #[test]
    fn counts_above_two_to_the_53_are_written_exactly() {
        let big = u64::MAX - 1;
        let mut stream = holding(vec![Res::Scan {
            node: 2,
            lower: u64::MAX,
            upper: Some(big),
        }]);
        stream.len = u64::MAX;
        stream.violated = Some(big);
        stream.opens = vec![Open {
            first: 1 << 60,
            res: Res::Tri(Tri::False),
        }];
        let state = stream.to_state().expect("a state");
        assert_eq!(
            String::from_utf8(state.clone()).expect("UTF-8"),
            concat!(
                r#"{"admitted":true,"carries":[],"cells":[{"Scan":{"lower":18446744073709551615,"#,
                r#""node":2,"upper":18446744073709551614}}],"failed":false,"insufficient":null,"#,
                r#""len":18446744073709551615,"opens":[{"first":1152921504606846976,"#,
                r#""res":{"Tri":"False"}}],"stopped":null,"unknown":false,"#,
                r#""violated":18446744073709551614,"window_limit":null}"#
            )
        );
        let carried = state::decode(&state).expect("a state form");
        assert_eq!(carried.cells, stream.cells);
        assert_eq!(carried.len, u64::MAX);
        assert_eq!(carried.violated, Some(big));
        assert_eq!(carried.opens[0].first, 1 << 60);
    }
}

#[cfg(test)]
mod walk_tests {
    use std::collections::{BTreeMap, BTreeSet};

    use filament_checked::construct;
    use filament_checked::model::temporal::{
        Activation, CaptureSite, FormulaNode, FormulaNodeId, TemporalProfile, UnaryTemporal,
    };
    use filament_exact::{NodeKey, PathSegment, ValueType};
    use ix_trace_rs::trace;

    use super::{evaluate, fault, join, not, slot, take, ClauseStream, Node, Plan, Res, Stop, Tri};

    const DEPTH: usize = 100_000;

    #[test]
    fn sampled_open_safety_admits_only_the_original_direct_atom() {
        use filament_checked::model::temporal::CheckedInterval;
        use filament_semantic_value::bound::{TemporalInterval, TemporalUpper};

        use super::{observed_root_atom, sampled_open_safety_atom};

        let bounds = crate::temporal::testing::bounds();
        crate::temporal::testing::with_context(&bounds, |ctx| {
            let key = NodeKey::construct(
                "fixture".to_owned(),
                vec![PathSegment::Text("c".into())],
                0,
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("a key");
            let id = FormulaNodeId::from_arena_index;
            let make = |profile, activation, interval, nested| {
                let mut nodes = vec![
                    FormulaNode::Unary {
                        operator: UnaryTemporal::Always,
                        interval,
                        operand: id(1),
                    },
                    FormulaNode::Holds,
                ];
                if nested {
                    nodes[1] = FormulaNode::Not(id(2));
                    nodes.push(FormulaNode::Holds);
                }
                construct::checked_temporal_clause(
                    "Safety".into(),
                    profile,
                    ("c".into(), ValueType::Composite(key.clone())),
                    "events".into(),
                    key.clone(),
                    None,
                    construct::checked_formula(nodes, id(0)),
                    activation,
                    matches!(activation, Activation::Each { .. })
                        .then(|| ("old".into(), ValueType::Composite(key.clone()))),
                    Vec::new(),
                    Vec::new(),
                    Vec::new(),
                    construct::temporal_claim(
                        BTreeMap::new(),
                        false,
                        Vec::new(),
                        BTreeSet::new(),
                        false,
                    ),
                    CaptureSite::Never,
                    Default::default(),
                    None,
                    false,
                    ctx.bounds(),
                    ctx.builder(),
                )
                .expect("a clause")
            };
            let infinite = TemporalProfile::InfiniteTrace;
            let origin = Activation::Origin;
            let open = make(infinite, origin, None, false);
            assert_eq!(sampled_open_safety_atom(&open), Some(id(1)));
            let bounded = CheckedInterval::Steps(
                TemporalInterval::new(0, TemporalUpper::Finite(2)).unwrap(),
            );
            for wrong in [
                make(infinite, Activation::Each { guarded: false }, None, false),
                make(infinite, origin, Some(bounded), false),
                make(infinite, origin, None, true),
            ] {
                assert_eq!(sampled_open_safety_atom(&wrong), None);
            }
            let finite = make(TemporalProfile::EventPositionFalseExtension, origin, None, false);
            assert_eq!(sampled_open_safety_atom(&finite), None);
            assert_eq!(observed_root_atom(&finite), Some(id(1)));
        });
    }

    fn on_small_stack<T: Send + 'static>(run: impl FnOnce() -> T + Send + 'static) -> T {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("spawns")
            .join()
            .expect("no overflow on a 512 KiB stack")
    }

    /// The stream of `eventually holds(..)` before any position: its scan is
    /// node 0 and its atom node 1.
    fn eventually_stream() -> ClauseStream {
        let id = FormulaNodeId::from_arena_index;
        let formula = construct::checked_formula(
            vec![
                FormulaNode::Unary {
                    operator: UnaryTemporal::Eventually,
                    interval: None,
                    operand: id(1),
                },
                FormulaNode::Holds,
            ],
            id(0),
        );
        crate::temporal::testing::with_context(&crate::temporal::testing::bounds(), |ctx| {
            let key = NodeKey::construct(
                "fixture".to_owned(),
                vec![PathSegment::Text("c".into())],
                0,
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("a key");
            let clause = construct::checked_temporal_clause(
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
                construct::temporal_claim(
                    BTreeMap::new(),
                    false,
                    Vec::new(),
                    BTreeSet::new(),
                    false,
                ),
                CaptureSite::Never,
                Default::default(),
                None,
                false,
                ctx.bounds(),
                ctx.builder(),
            )
            .expect("a clause");
            ClauseStream::open(&clause, ctx)
                .expect("a position profile")
                .expect("an unlimited ctx")
        })
    }

    fn scan() -> Res {
        Res::Scan {
            node: 0,
            lower: 0,
            upper: None,
        }
    }

    /// A conjunction holding a disjunction holding a conjunction, `depth`
    /// levels, each with the scan beside the next level.
    fn alternating(depth: usize) -> Res {
        alternating_levels(scan(), 0..depth)
    }

    /// The levels `levels` over `base`, each with the scan beside the level
    /// below: an even level is a disjunction, an odd one a conjunction.
    fn alternating_levels(base: Res, levels: std::ops::Range<usize>) -> Res {
        let mut res = base;
        for level in levels {
            res = if level % 2 == 0 {
                Res::Or(vec![scan(), res])
            } else {
                Res::And(vec![scan(), res])
            };
        }
        res
    }

    /// TC-902: a residual 100,000 levels deep progresses (every scan
    /// expanded, every level joined again) and evaluates on a 512 KiB stack.
    #[trace("FR-820-AC-1", "TC-902")]
    #[test]
    fn a_deep_residual_progresses_and_evaluates_on_a_small_stack() {
        on_small_stack(|| {
            let stream = eventually_stream();
            let deep = alternating_levels(Res::Tri(Tri::Unknown), 0..DEPTH);
            // The atom's cell is false, so each scan progresses to itself;
            // joining the innermost disjunction again puts its unknown first.
            let progressed = stream
                .progress(deep.clone())
                .unwrap_or_else(|_| panic!("the plan reads"));
            assert!(
                progressed
                    == alternating_levels(Res::Or(vec![Res::Tri(Tri::Unknown), scan()]), 1..DEPTH)
            );
            // A scan reads its witness's stationary value.
            let witness_true = [Tri::Unknown, Tri::True];
            let witness_false = [Tri::Unknown, Tri::False];
            assert_eq!(
                evaluate(&deep, &stream.plan, &witness_true)
                    .unwrap_or_else(|_| panic!("the plan reads")),
                Tri::True
            );
            assert_eq!(
                evaluate(&deep, &stream.plan, &witness_false)
                    .unwrap_or_else(|_| panic!("the plan reads")),
                Tri::False
            );
        });
    }

    /// TC-902: clone, comparison and `Debug` of a 100,000-deep residual run on
    /// a 512 KiB stack; a difference at the bottom is found, and the `Debug`
    /// text is the derived form.
    #[trace("FR-820-AC-1", "TC-902")]
    #[test]
    fn a_deep_residual_clones_compares_and_formats_on_a_small_stack() {
        assert_eq!(
            format!(
                "{:?}",
                Res::Not(Box::new(Res::And(vec![Res::Tri(Tri::True), scan()])))
            ),
            "Not(And([Tri(True), Scan { node: 0, lower: 0, upper: None }]))"
        );
        assert_eq!(format!("{:?}", Res::Or(Vec::new())), "Or([])");
        on_small_stack(|| {
            let deep = alternating(DEPTH);
            let copy = deep.clone();
            assert!(copy == deep);
            let mut other = Res::Tri(Tri::Unknown);
            for level in 0..DEPTH {
                other = if level % 2 == 0 {
                    Res::Or(vec![scan(), other])
                } else {
                    Res::And(vec![scan(), other])
                };
            }
            assert!(other != deep);
            let text = format!("{deep:?}");
            assert!(text.starts_with("And([Scan { node: 0, lower: 0, upper: None }, Or(["));
            assert!(text.ends_with("])"));
        });
    }

    /// FR-356-AC-8 (TC-902): a 1,000,000-deep residual drops on a 512 KiB
    /// stack.
    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_deep_residual_drops_on_a_small_stack() {
        on_small_stack(|| {
            let mut res = scan();
            for level in 0..1_000_000 {
                res = if level % 3 == 0 {
                    Res::Not(Box::new(res))
                } else {
                    Res::And(vec![Res::Tri(Tri::Unknown), res])
                };
            }
            drop(res);
        });
    }

    /// The recursive [`ClauseStream::progress`] body replaced, kept as its
    /// oracle; `expand`, `not` and `join` are the stream's own, which hold
    /// no walk.
    fn progress_recursive(stream: &ClauseStream, mut res: Res) -> Result<Res, Stop> {
        Ok(match &mut res {
            Res::Tri(value) => Res::Tri(*value),
            Res::Not(inner) => not(progress_recursive(stream, take(inner))?),
            Res::And(parts) => join(
                true,
                std::mem::take(parts)
                    .into_iter()
                    .map(|part| progress_recursive(stream, part))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Res::Or(parts) => join(
                false,
                std::mem::take(parts)
                    .into_iter()
                    .map(|part| progress_recursive(stream, part))
                    .collect::<Result<Vec<_>, _>>()?,
            ),
            Res::Scan { node, lower, upper } => match slot(&stream.plan.nodes, *node)? {
                Node::Scan(scan) => stream.expand(*node, scan, *lower, *upper)?,
                Node::Constant(_)
                | Node::Atom
                | Node::Not(_)
                | Node::And(..)
                | Node::Or(..)
                | Node::Implies(..) => return Err(fault("residual-scan-is-a-scan").into()),
            },
        })
    }

    /// The recursive [`evaluate`] body replaced, kept as its oracle.
    fn evaluate_recursive(res: &Res, plan: &Plan, values: &[Tri]) -> Result<Tri, Stop> {
        Ok(match res {
            Res::Tri(value) => *value,
            Res::Not(inner) => evaluate_recursive(inner, plan, values)?.negate(),
            Res::And(parts) => {
                let mut value = Tri::True;
                for part in parts {
                    value = value.and(evaluate_recursive(part, plan, values)?);
                }
                value
            }
            Res::Or(parts) => {
                let mut value = Tri::False;
                for part in parts {
                    value = value.or(evaluate_recursive(part, plan, values)?);
                }
                value
            }
            Res::Scan { node, .. } => match slot(&plan.nodes, *node)? {
                Node::Scan(scan) => *values
                    .get(scan.witness)
                    .ok_or_else(|| fault("plan-index-in-arena"))?,
                Node::Constant(_)
                | Node::Atom
                | Node::Not(_)
                | Node::And(..)
                | Node::Or(..)
                | Node::Implies(..) => return Err(fault("residual-scan-is-a-scan").into()),
            },
        })
    }

    /// A stop as text: the fault it names, or its kind.
    fn stop_text(stop: Stop) -> String {
        match stop {
            Stop::NativeConstruction(outcome) => format!("{outcome:?}"),
            Stop::Encoding(error) => format!("{error:?}"),
            Stop::Fault(fault) => format!("{fault:?}"),
            Stop::Incomplete(_) => "incomplete".to_owned(),
            Stop::FamilyIncomplete(_) => "family-semantic-incomplete".to_owned(),
            Stop::ConditionRefused(_) => "condition-refused".to_owned(),
            Stop::PopulationRefused(..) => "population-refused".to_owned(),
            Stop::WindowLimit(_) => "window-limit".to_owned(),
            Stop::Window(_) => "window".to_owned(),
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: usize) -> usize {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            usize::try_from(self.0 % u64::try_from(bound).expect("bound fits")).expect("fits")
        }
    }

    fn tri(rng: &mut Rng) -> Tri {
        [Tri::True, Tri::False, Tri::Unknown][rng.below(3)]
    }

    /// A random residual of at most `depth` levels over the eventually
    /// stream's plan: its scan (node 0), and now and then its atom (node 1)
    /// or a node the plan does not hold, which the walks refuse.
    fn random_res(rng: &mut Rng, depth: usize) -> Res {
        let choice = if depth == 0 {
            rng.below(2)
        } else {
            rng.below(6)
        };
        let parts = |rng: &mut Rng| {
            (0..rng.below(4))
                .map(|_| random_res(rng, depth - 1))
                .collect::<Vec<_>>()
        };
        match choice {
            0 => Res::Tri(tri(rng)),
            1 => Res::Scan {
                node: match rng.below(30) {
                    0 => 1,
                    1 => 7,
                    _ => 0,
                },
                lower: u64::try_from(rng.below(3)).expect("small"),
                upper: [None, Some(0), Some(1), Some(2)][rng.below(4)],
            },
            2 => Res::Not(Box::new(random_res(rng, depth - 1))),
            3 | 4 => Res::And(parts(rng)),
            _ => Res::Or(parts(rng)),
        }
    }

    /// Progressing and evaluating a residual on the heap stack equal the
    /// recursive bodies on random residuals: the same residual or value,
    /// and the same fault for a scan the plan does not hold or a witness
    /// with no stationary value.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn progress_and_evaluate_match_the_recursive_bodies() {
        let stream = eventually_stream();
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let (mut progressed, mut evaluated, mut refused) = (0, 0, 0);
        for _ in 0..4000 {
            let depth = 1 + rng.below(5);
            let res = random_res(&mut rng, depth);
            match (
                stream.progress(res.clone()),
                progress_recursive(&stream, res.clone()),
            ) {
                (Ok(walked), Ok(expected)) => {
                    assert!(walked == expected, "{walked:?} against {expected:?}");
                    progressed += 1;
                }
                (Err(walked), Err(expected)) => {
                    assert_eq!(stop_text(walked), stop_text(expected));
                    refused += 1;
                }
                (walked, expected) => panic!(
                    "walk ok {} against recursion ok {}",
                    walked.is_ok(),
                    expected.is_ok()
                ),
            }
            // One value per plan node, or too few for the scan's witness.
            let values: Vec<Tri> = (0..1 + rng.below(2) + usize::from(rng.below(8) != 0))
                .map(|_| tri(&mut rng))
                .collect();
            match (
                evaluate(&res, &stream.plan, &values),
                evaluate_recursive(&res, &stream.plan, &values),
            ) {
                (Ok(walked), Ok(expected)) => {
                    assert_eq!(walked, expected);
                    evaluated += 1;
                }
                (Err(walked), Err(expected)) => {
                    assert_eq!(stop_text(walked), stop_text(expected));
                    refused += 1;
                }
                (walked, expected) => panic!(
                    "walk ok {} against recursion ok {}",
                    walked.is_ok(),
                    expected.is_ok()
                ),
            }
        }
        assert!(progressed > 1000, "the generator progresses: {progressed}");
        assert!(evaluated > 1000, "the generator evaluates: {evaluated}");
        assert!(refused > 500, "the generator exercises refusals: {refused}");
    }

    /// The derived `Debug` of a residual, kept as the hand form's oracle.
    #[allow(
        dead_code,
        reason = "the fields are read only through the derived Debug"
    )]
    #[derive(Debug)]
    enum Derived {
        Tri(Tri),
        Not(Box<Derived>),
        And(Vec<Derived>),
        Or(Vec<Derived>),
        Scan {
            node: usize,
            lower: u64,
            upper: Option<u64>,
        },
    }

    fn derived(res: &Res) -> Derived {
        match res {
            Res::Tri(value) => Derived::Tri(*value),
            Res::Not(inner) => Derived::Not(Box::new(derived(inner))),
            Res::And(parts) => Derived::And(parts.iter().map(derived).collect()),
            Res::Or(parts) => Derived::Or(parts.iter().map(derived).collect()),
            Res::Scan { node, lower, upper } => Derived::Scan {
                node: *node,
                lower: *lower,
                upper: *upper,
            },
        }
    }

    /// The hand `Debug` writes the derived text in the plain, alternate and
    /// hexadecimal forms on random residuals.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn debug_writes_the_derived_form_in_every_form() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        for _ in 0..500 {
            let depth = 1 + rng.below(4);
            let mut res = random_res(&mut rng, depth);
            if let Res::Scan { lower, .. } = &mut res {
                *lower += 250;
            }
            let mirror = derived(&res);
            assert_eq!(format!("{res:?}"), format!("{mirror:?}"));
            assert_eq!(format!("{res:#?}"), format!("{mirror:#?}"));
            assert_eq!(format!("{res:x?}"), format!("{mirror:x?}"));
        }
    }
}
