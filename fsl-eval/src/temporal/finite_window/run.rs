// SPDX-License-Identifier: AGPL-3.0-or-later
//! The finite-window evaluator (FR-501): demand each activation's node
//! visits, beginning a dispatch of the step counter and reading the letters, then lift the formula
//! over the possibility sets and classify the result.

use crate::context::EvalContext;
use ix_trace_rs::implements;
use std::collections::{BTreeMap, HashMap, HashSet, VecDeque};

use crate::temporal::facts::ClauseFacts;
use filament_checked::model::temporal::{Activation, CaptureSite, FormulaNodeId, TemporalProfile};
use filament_semantic_value::catalog::InternalFault;
use fsl_foundation::stop_record::StopRecord;

use super::identity::{Block, IdentityStream, Reading};
use super::lift::{cell_key, CellKey};
use super::lift::{Candidate, Cell, Lifter, Part, Poss, ScanFrame, Variant};
use super::outcome::{
    Assessment, Basis, IndeterminateReason, Premises, SupportPair, Valuation, WindowEvaluation,
    WindowVerdict,
};
use super::trace::{covers, LowerBoundary, TimestampedTrace};
use crate::temporal::ledger::ProgressClosure;
use crate::temporal::letters::{
    AtomReading, CaptureReading, LetterStop, TemporalLetters, UndefinedCause,
};
use crate::temporal::outcome::{TemporalRefusal, UndefinedEvaluation};
use crate::temporal::plan::{fault, slot, Base, Direction, Node, Plan, Window};
use crate::temporal::position::TemporalPosition;
use crate::temporal::window::WindowLimitReached;

/// One finite-window visit, classified for the stage-owned FR-523 counts.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WindowVisit {
    /// A temporal operator node visited at its activation.
    Step,
    /// One position scanned by an operator node.
    Scan,
    /// One atomic `holds` read at an observed position.
    Lookup,
    /// One atomic `holds` read at a silent sample (FR-504), which is no
    /// observation and no evaluated position visit.
    SilentLookup,
    /// A temporal operator node visited at a silent sample.
    SilentStep,
    /// One silent sample scanned by an operator node.
    SilentScan,
}

/// Admission to the temporal evidence call's discrete visit bounds (FR-523).
/// A visit is admitted before the diagnostic dispatch begins.
pub trait WindowVisitAdmission {
    /// Admit one window visit.
    ///
    /// # Errors
    ///
    /// The stop record that ends the evaluation; a refused visit is not
    /// performed.
    fn admit_visit(&mut self, visit: WindowVisit) -> Result<(), Box<StopRecord>>;

    /// Admit one aggregate window read against the call's counters.
    ///
    /// # Errors
    ///
    /// The stop record of the counter that refused it.
    fn aggregate_window_visit(&mut self) -> Result<(), Box<StopRecord>>;
}

/// A bounded scratch projection of one successfully settled native scan.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct FiniteWindowProbe {
    /// Bits of true, eligible positions in native canonical position order.
    pub true_positions: u32,
    /// The independently settled native Boolean verdict.
    pub native_holds: bool,
}

/// Why a run stopped before it finished every activation.
enum Stop {
    Incomplete(Box<StopRecord>),
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    WindowLimit(WindowLimitReached),
    /// An `on each` guard that is undefined at a position.
    GuardUndefined(UndefinedEvaluation),
    Undefined(UndefinedEvaluation, Option<FormulaNodeId>),
    /// A `holds` condition, an `on each` guard or a capture was refused at
    /// this position (FR-327 "Refused condition").
    /// The atom class for a refused `holds` condition, or `None` for an
    /// `on each` guard or a capture.
    ConditionRefused(
        TemporalPosition,
        Option<usize>,
        Option<filament_exact::Refusal>,
    ),
    Refused(TemporalRefusal),
}

impl Stop {
    /// The stop of a letter that failed at `at`: its refusal is the refused
    /// condition at `at`.
    fn at(stop: LetterStop, at: TemporalPosition, atom_class: Option<usize>) -> Self {
        match stop {
            LetterStop::Refused => Self::ConditionRefused(at, atom_class, None),
            LetterStop::PopulationRefused { refusal, .. } => {
                Self::ConditionRefused(at, None, Some(refusal))
            }
            other => other.into(),
        }
    }
}

impl From<Box<StopRecord>> for Stop {
    fn from(record: Box<StopRecord>) -> Self {
        Self::Incomplete(record)
    }
}

impl From<InternalFault> for Stop {
    fn from(internal: InternalFault) -> Self {
        Self::Refused(TemporalRefusal::Fault(internal))
    }
}

impl From<LetterStop> for Stop {
    #[implements("FR-259-AC-6", "FR-259-AC-7")]
    fn from(stop: LetterStop) -> Self {
        match stop {
            LetterStop::PopulationRefused { at, refusal } => {
                Self::Refused(TemporalRefusal::PopulationRefused { at, refusal })
            }
            LetterStop::NativeConstruction(outcome) => {
                Self::Refused(TemporalRefusal::NativeConstruction(outcome))
            }
            LetterStop::Incomplete(incomplete) => Self::Incomplete(incomplete),
            LetterStop::FamilyIncomplete(cause) => Self::FamilyIncomplete(cause),
            LetterStop::WindowLimit(limit) => Self::WindowLimit(limit),
            LetterStop::Window(refusal) => Self::Refused(TemporalRefusal::Window(refusal)),
            LetterStop::Encoding(error) => Self::Refused(TemporalRefusal::Encoding(error)),
            LetterStop::Fault(internal) => Self::Refused(TemporalRefusal::Fault(internal)),
            // Every read of a letter goes through `Stop::at`, which knows
            // the position the refusal is returned at.
            LetterStop::Refused => Self::Refused(TemporalRefusal::Fault(fault(
                "refused-condition-has-its-position",
            ))),
        }
    }
}

/// How an activation ended.
#[derive(Clone, Debug, Eq, PartialEq)]
enum Ending {
    True,
    False,
    Pending { deadline: u64 },
    Indeterminate(IndeterminateReason),
}

pub(super) struct Finished {
    pub(super) anchor: usize,
    result: Ending,
    closure: Vec<(usize, usize)>,
    pub(super) established: bool,
    poss: Poss,
    /// The length of the run's journal when the activation ended.
    pub(super) journal: usize,
}

/// An activation summarized once no later position can change it (FR-820):
/// its result and its decision support.
#[derive(Clone, Debug)]
pub(super) struct Summary {
    anchor: usize,
    result: Ending,
    support: Vec<SupportPair>,
}

/// Exact successful support, grouped into disjoint contiguous ranges per
/// atom. A long run reading the same successful atom at consecutive
/// positions keeps one interval and expands only if it reports Holds.
#[derive(Clone, Debug, Default, serde::Deserialize, serde::Serialize)]
#[serde(transparent)]
pub(super) struct HeldSupport(std::collections::BTreeMap<usize, Vec<(u64, u64)>>);

impl HeldSupport {
    pub(super) fn is_empty(&self) -> bool {
        self.0.is_empty()
    }

    fn extend(&mut self, support: impl IntoIterator<Item = SupportPair>) {
        for pair in support {
            let position = pair.position.index();
            let ranges = self.0.entry(pair.atom.index()).or_default();
            let index = ranges.partition_point(|&(_, end)| end.saturating_add(1) < position);
            let Some((start, end)) = ranges.get_mut(index) else {
                ranges.push((position, position));
                continue;
            };
            if position.saturating_add(1) < *start {
                ranges.insert(index, (position, position));
                continue;
            }
            *start = (*start).min(position);
            *end = (*end).max(position);
            let end = *end;
            if let Some(&(next, next_end)) = ranges.get(index + 1) {
                if next <= end.saturating_add(1) {
                    ranges[index].1 = next_end.max(end);
                    ranges.remove(index + 1);
                }
            }
        }
    }

    fn pairs(&self) -> impl Iterator<Item = SupportPair> + '_ {
        self.0.iter().flat_map(|(&atom, ranges)| {
            ranges.iter().flat_map(move |&(start, end)| {
                (start..=end).map(move |position| SupportPair {
                    position: TemporalPosition::new(position),
                    atom: FormulaNodeId::from_arena_index(atom),
                })
            })
        })
    }

    fn len(&self) -> usize {
        self.0.values().flatten().fold(0, |count, &(start, end)| {
            let positions = end.saturating_sub(start).saturating_add(1);
            count.saturating_add(usize::try_from(positions).unwrap_or(usize::MAX))
        })
    }

    pub(super) fn fits(&self, positions: usize) -> bool {
        let positions = u64::try_from(positions).unwrap_or(u64::MAX);
        self.0.values().all(|ranges| {
            !ranges.is_empty()
                && ranges.iter().all(|(start, end)| start <= end && *end < positions)
                && ranges
                    .windows(2)
                    .all(|pair| pair[0].1.saturating_add(1) < pair[1].0)
        })
    }
}

/// What the activations before the evaluated ones contributed: nothing for a
/// batch run, the summarized activations of a carried state (FR-820).
#[derive(Clone, Debug, Default)]
pub(super) struct Prior {
    /// The first activation that ended false.
    first_false: Option<Summary>,
    /// The first activation that ended open, before any false one.
    first_open: Option<Summary>,
    /// The union of the decision supports of the true activations, before
    /// any false or open one.
    holds: HeldSupport,
    /// Whether any activation was summarized: a guard admitted it.
    activated: bool,
}

impl Prior {
    pub(super) fn quiet_support(&self) -> Option<(bool, HeldSupport)> {
        (self.first_false.is_none() && self.first_open.is_none())
            .then(|| (self.activated, self.holds.clone()))
    }

    pub(super) fn from_quiet_support(activated: bool, holds: HeldSupport) -> Self {
        Self { activated, holds, ..Self::default() }
    }

    /// Add the activation `finished`, which no later position changes.
    pub(super) fn summarize<L: TemporalLetters>(
        &mut self,
        run: &Run<'_, '_, L>,
        finished: &Finished,
    ) -> Result<(), InternalFault> {
        self.activated = true;
        if self.first_false.is_some() {
            return Ok(());
        }
        let summary = || -> Result<Summary, InternalFault> {
            Ok(Summary {
                anchor: finished.anchor,
                result: finished.result.clone(),
                support: run.support(finished)?,
            })
        };
        match finished.result {
            Ending::False => {
                self.first_false = Some(summary()?);
                self.first_open = None;
                self.holds = HeldSupport::default();
            }
            Ending::Pending { .. } | Ending::Indeterminate(_) => {
                if self.first_open.is_none() {
                    self.first_open = Some(summary()?);
                }
            }
            Ending::True => {
                if self.first_open.is_none() {
                    self.holds.extend(run.support(finished)?);
                }
            }
        }
        Ok(())
    }

    /// The position identities the summaries cite.
    pub(super) fn cited(&self) -> usize {
        let support = |summary: &Option<Summary>| summary.as_ref().map_or(0, |s| s.support.len());
        support(&self.first_false) + support(&self.first_open) + self.holds.len()
    }
}

/// One change to the run's readings, with the value it replaced, so a
/// carried state can put back the readings as they stood after its last
/// summarized activation.
#[derive(Clone, Debug)]
pub(super) enum Entry {
    Cell(CellKey, Option<Cell>),
    Undefined(CellKey, Option<UndefinedCause>),
}

/// What ended the activations early, if anything did.
#[derive(Debug)]
pub(super) enum Tail {
    Done,
    GuardUndefined(UndefinedEvaluation),
    Undefined(UndefinedEvaluation, Option<FormulaNodeId>),
    Incomplete(Box<StopRecord>),
    FamilyIncomplete(Box<crate::semantic_incomplete::SemanticIncomplete>),
    WindowLimit(WindowLimitReached),
}

pub(super) struct Run<'a, 'c, L: TemporalLetters> {
    clause: &'a ClauseFacts,
    trace: &'a TimestampedTrace,
    /// The absolute index of the trace's first position.
    base: usize,
    /// The activation anchors the run evaluates.
    anchors: Anchors,
    /// An origin `always` reads its original captures at each operand.
    monitor_origin: bool,
    /// Every change to `cells` and `undefined`, in order.
    pub(super) journal: Vec<Entry>,
    /// A refused condition was masked by an earlier false activation.
    masked_refusal: bool,
    /// The anchor of the activation being evaluated.
    pub(super) current: usize,
    plan: Plan,
    /// Each node's future reach, in ticks: the greatest sum of the upper
    /// bounds of future operators along a nesting path below it.
    reach: Vec<i128>,
    stamps: Vec<i128>,
    /// Point stamps ordered by tick, usable as a position index.
    exact_points: bool,
    margin: i128,
    watermark: i128,
    letters: &'a mut L,
    ctx: &'a mut EvalContext<'c>,
    /// The caller's own visit admission, when it has one.
    units: Option<&'a mut dyn WindowVisitAdmission>,
    /// The visits made, by node, position and, for an atom that reads a
    /// capture, the activation.
    visited: HashSet<(usize, usize, Option<usize>)>,
    /// Which atom classes read a capture (FR-860).
    captured: Vec<bool>,
    /// The atom each node stands for: nodes whose conditions are the same
    /// atom share one valuation at a position (FSpec FR-160).
    classes: Vec<usize>,
    /// The valuations read.
    cells: HashMap<CellKey, Cell>,
    undefined: BTreeMap<CellKey, UndefinedCause>,
    /// The aggregate valuations whose window is not asserted complete
    /// (FR-194-AC-16): each is a missing valuation with reason
    /// `IncompleteInput`, never read.
    incomplete: HashSet<CellKey>,
    frames: HashMap<(usize, usize), ScanFrame>,
    /// The `temporal.visit` visits admitted so far.
    visits: u64,
}

/// Evaluate `clause`, selected under
/// `filament.temporal.timestamped-event.finite-window/v1`, over the timestamped
/// `trace` (FR-501).
///
/// A definite `Holds` or `Violated` is returned whenever the window is
/// closed and the evidence through it is complete, or a decisive witness or
/// counterexample every admissible continuation preserves exists;
/// `Pending` and `Indeterminate` only for an obligation that is genuinely
/// unresolved. The visit count depends on the trace and its progress, not on
/// the valuations.
///
/// # Errors
///
/// A [`TemporalRefusal`] for a clause under another profile, equal stamps of
/// positions that take part in an order-sensitive operator without a
/// comparable order key, or a letter that fails.
pub fn evaluate_finite_window<L: TemporalLetters>(
    clause: &ClauseFacts,
    trace: &TimestampedTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
) -> Result<WindowEvaluation, TemporalRefusal> {
    run_window(clause, trace, letters, ctx, None, None, false)
}

pub(in crate::temporal) fn evaluate_finite_window_with_probe<L: TemporalLetters>(
    clause: &ClauseFacts,
    trace: &TimestampedTrace,
    letters: &mut L,
    ctx: &mut EvalContext<'_>,
    checked_holds: bool,
) -> Result<WindowEvaluation, TemporalRefusal> {
    run_window(clause, trace, letters, ctx, None, None, checked_holds)
}

/// [`evaluate_finite_window`] for the one activation anchored at the
/// admitted position `anchor` (an `on each` clause activates once per
/// instance, FR-516), with each visit admitted through `units` before the
/// diagnostic dispatch begins (FR-523). An `on origin` clause
/// activates at position 0 whatever `anchor` names.
///
/// # Errors
///
/// As [`evaluate_finite_window`].
pub fn evaluate_finite_window_at<L: TemporalLetters>(
    clause: &ClauseFacts,
    trace: &TimestampedTrace,
    anchor: usize,
    letters: &mut L,
    units: &mut dyn WindowVisitAdmission,
    ctx: &mut EvalContext<'_>,
) -> Result<WindowEvaluation, TemporalRefusal> {
    run_window(
        clause,
        trace,
        letters,
        ctx,
        Some(units),
        Some(anchor),
        false,
    )
}

fn run_window<'a, 'c, L: TemporalLetters>(
    clause: &'a ClauseFacts,
    trace: &'a TimestampedTrace,
    letters: &'a mut L,
    ctx: &'a mut EvalContext<'c>,
    units: Option<&'a mut dyn WindowVisitAdmission>,
    only: Option<usize>,
    checked_holds: bool,
) -> Result<WindowEvaluation, TemporalRefusal> {
    let anchors = anchors(clause, trace, only);
    let identity = IdentityStream::default();
    let mut run = Run::new(clause, trace, letters, ctx, units, anchors, Seed::default())?;
    let prior = Prior::default();
    let (done, tail) = run.drive(&prior)?;
    let probe = if checked_holds && matches!(tail, Tail::Done) {
        run.probe(&done)
    } else {
        None
    };
    let evaluation = run
        .settle(&prior, &done, tail, &identity)
        .map_err(TemporalRefusal::Fault)?;
    if let (Some(true_positions), Some(capture)) = (probe, run.ctx.finite_window_probe()) {
        let native_holds = match evaluation.verdict {
            WindowVerdict::Holds => Some(true),
            WindowVerdict::Violated { .. } => Some(false),
            _ => None,
        };
        capture.set(native_holds.map(|native_holds| FiniteWindowProbe {
            true_positions,
            native_holds,
        }));
    }
    Ok(evaluation)
}

/// The activation anchors of `clause` over the whole of `trace`: position 0
/// for an `on origin` clause, every observation for an `on each` one (silent
/// samples are no observation, FR-504), or the one `only` names.
pub(super) fn anchors(
    clause: &ClauseFacts,
    trace: &TimestampedTrace,
    only: Option<usize>,
) -> Anchors {
    match (clause.activation(), only) {
        (Activation::Origin, _) => Anchors {
            range: 0..1,
            guarded: false,
            every: false,
        },
        // An anchored run is one instance's single activation: its guard is
        // the instance's, established when the instance was created.
        (Activation::Each { .. }, Some(anchor)) => Anchors {
            range: anchor..anchor.saturating_add(1),
            guarded: false,
            every: false,
        },
        (Activation::Each { guarded }, None) => Anchors {
            range: 0..trace.observed,
            guarded,
            every: true,
        },
    }
}

/// The activations a run evaluates, and whether each reads its `on each`
/// guard first.
#[derive(Clone, Debug)]
pub(super) struct Anchors {
    pub(super) range: std::ops::Range<usize>,
    pub(super) guarded: bool,
    /// The run is a whole `on each` clause: its truth also covers the
    /// activations that later positions start.
    pub(super) every: bool,
}

/// The readings a run starts from: none for a batch run, those of the
/// summarized activations for a carried state (FR-820).
#[derive(Clone, Debug, Default)]
pub(super) struct Seed {
    pub(super) cells: HashMap<CellKey, Cell>,
    pub(super) undefined: BTreeMap<CellKey, UndefinedCause>,
}

/// Independent breach readings of activations that can still reach a result.
/// The primary window evaluation retains its own verdict and decision support.
#[derive(Clone, Debug, Default, serde::Deserialize, serde::Serialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct MonitorWindows {
    next: usize,
    open: Vec<usize>,
    undefined_positions: std::collections::BTreeSet<u64>,
    finished: bool,
    position_base: usize,
}

pub(crate) enum WindowBreach {
    False(u64),
    Undefined(UndefinedEvaluation, Option<FormulaNodeId>, bool),
}

pub(crate) enum WindowBreachReading {
    Found(Vec<WindowBreach>),
    Stopped(Box<WindowEvaluation>),
}

impl MonitorWindows {
    pub(crate) fn finished(&self) -> bool {
        self.finished
    }

    pub(crate) fn position_base(&self) -> usize {
        self.position_base
    }

    pub(crate) fn fits(&self, positions: usize) -> bool {
        self.next <= positions
            && self.position_base <= self.next
            && self.open.windows(2).all(|pair| pair[0] < pair[1])
            && self.open.last().is_none_or(|last| *last < self.next)
            && self
                .undefined_positions
                .last()
                .is_none_or(|last| usize::try_from(*last).is_ok_and(|at| at < positions))
    }

    #[implements("FR-643-AC-21", "FSpec-FR-114-AC-6", "FSpec-FR-114-AC-7")]
    pub(crate) fn check<L: TemporalLetters>(
        &mut self,
        clause: &ClauseFacts,
        trace: &TimestampedTrace,
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
        stable_prefix: Option<usize>,
    ) -> Result<WindowBreachReading, TemporalRefusal> {
        let whole = anchors(clause, trace, None);
        let plan = clause.formula().plan().map_err(TemporalRefusal::Fault)?;
        let scan = match slot(&plan.nodes, plan.root).map_err(TemporalRefusal::Fault)? {
            Node::Scan(scan) if !whole.every && scan.base == Base::Eventually && scan.dual => {
                Some(scan)
            }
            _ if whole.every => None,
            _ => return Ok(WindowBreachReading::Found(Vec::new())),
        };
        let closed = trace.asserted.scope == fsl_foundation::progress::ProgressClosure::Closed;
        let origin_complete = scan.is_some_and(|scan| {
            matches!(scan.window,
            Window::Closed { upper, .. } if trace.asserted.watermark.inclusive()
                >= i128::from(trace.first) + i128::from(upper) + trace.margin())
        });
        // A speculative point-window append cannot resolve an old pending
        // activation. Keep it for actual progress and scan only the suffix.
        let stable = stable_prefix == Some(self.next);
        let revisit = if stable {
            &[][..]
        } else {
            self.open.as_slice()
        };
        let needed = revisit.first().copied().unwrap_or(self.next);
        if needed >= trace.observed {
            self.finished = closed || origin_complete;
            return Ok(WindowBreachReading::Found(Vec::new()));
        }
        let prior = trace
            .position_at(needed)
            .ok_or_else(|| TemporalRefusal::Fault(fault("monitor-activation-is-retained")))?;
        let back =
            super::carried::span(plan, trace.margin(), false).map_err(TemporalRefusal::Fault)?;
        let low = i128::from(prior.stamp).saturating_sub(back);
        let drop = trace
            .positions
            .partition_point(|position| i128::from(position.stamp) < low);
        let trace = TimestampedTrace {
            positions: trace.positions[drop..].to_vec(),
            origin: Vec::new(),
            progress: trace.progress,
            asserted: trace.asserted,
            observed: trace.observed,
            clock: trace.clock.clone(),
            clause_identity: trace.clause_identity.clone(),
            base: trace.base.saturating_add(drop),
            first: trace.first,
            last_observed: trace.last_observed,
            intervals: Vec::new(),
            lateness: super::trace::Lateness::default(),
        };
        let mut run = Run::new(clause, &trace, letters, ctx, None, whole, Seed::default())?;
        if let Some(scan) = scan {
            run.plan.root = scan.witness;
            run.monitor_origin = true;
        }
        let mut found = Vec::new();
        let mut open = if stable {
            self.open.clone()
        } else {
            Vec::new()
        };
        for anchor in revisit.iter().copied().chain(self.next..trace.observed) {
            if let Some(scan) = scan {
                let Window::Closed { lower, upper } = scan.window else {
                    return Err(TemporalRefusal::Fault(fault(
                        "finite-window-interval-is-bounded",
                    )));
                };
                let origin = trace.clock.cover.extent(trace.first);
                let member = run.extent(anchor).map_err(TemporalRefusal::Fault)?;
                match super::cover::Extent::eligible(
                    origin,
                    member,
                    anchor == 0,
                    true,
                    lower,
                    upper,
                ) {
                    super::cover::Containment::True => {}
                    _ => continue,
                }
            }
            run.anchors.range = anchor..anchor.saturating_add(1);
            let (done, tail) = run.drive(&Prior::default())?;
            match tail {
                Tail::Done => {
                    for activation in done {
                        match activation.result {
                            Ending::False => found.push(WindowBreach::False(
                                u64::try_from(anchor).unwrap_or(u64::MAX),
                            )),
                            Ending::Pending { .. } | Ending::Indeterminate(_)
                                if !activation.established =>
                            {
                                open.push(anchor)
                            }
                            _ => {}
                        }
                    }
                }
                Tail::GuardUndefined(value) => {
                    if self.undefined_positions.insert(value.at.index()) {
                        found.push(WindowBreach::Undefined(value, None, true));
                    }
                }
                Tail::Undefined(value, atom) => {
                    if self.undefined_positions.insert(value.at.index()) {
                        found.push(WindowBreach::Undefined(value, atom, false));
                    }
                }
                tail @ (Tail::Incomplete(_) | Tail::FamilyIncomplete(_) | Tail::WindowLimit(_)) => {
                    let stopped = run
                        .settle(&Prior::default(), &[], tail, &IdentityStream::default())
                        .map_err(TemporalRefusal::Fault)?;
                    return Ok(WindowBreachReading::Stopped(Box::new(stopped)));
                }
            }
        }
        self.open = open;
        self.next = trace.observed;
        self.finished = closed || (origin_complete && self.open.is_empty());
        let oldest = self
            .open
            .first()
            .copied()
            .unwrap_or(self.next.saturating_sub(1));
        if stable && oldest < trace.base {
            // The oldest pending anchor still pins the same retention floor.
            // It predates the suffix lent to this reading.
            return Ok(WindowBreachReading::Found(found));
        }
        let lower = run
            .stamp(oldest)
            .map_err(TemporalRefusal::Fault)?
            .saturating_sub(back);
        let floor = trace.base.saturating_add(
            trace
                .positions
                .partition_point(|p| i128::from(p.stamp) < lower),
        );
        self.undefined_positions
            .retain(|at| usize::try_from(*at).is_ok_and(|position| position >= floor));
        self.position_base = floor;
        Ok(WindowBreachReading::Found(found))
    }
}

impl<'a, 'c, L: TemporalLetters> Run<'a, 'c, L> {
    /// A run of `clause` over `trace` evaluating the activations at
    /// `anchors`, from the readings `seed`.
    ///
    /// # Errors
    ///
    /// A clause under another profile, or a fault.
    pub(super) fn new(
        clause: &'a ClauseFacts,
        trace: &'a TimestampedTrace,
        letters: &'a mut L,
        ctx: &'a mut EvalContext<'c>,
        units: Option<&'a mut dyn WindowVisitAdmission>,
        anchors: Anchors,
        seed: Seed,
    ) -> Result<Self, TemporalRefusal> {
        if !matches!(
            clause.profile(),
            TemporalProfile::TimestampedEventFiniteWindow
                | TemporalProfile::EventPositionFalseExtension
                | TemporalProfile::FixedSampleFalseExtension
        ) {
            return Err(TemporalRefusal::NotFiniteWindowProfile {
                profile: clause.profile(),
            });
        }
        let plan = clause
            .formula()
            .plan()
            .map_err(TemporalRefusal::Fault)?
            .clone();
        let reach = reaches(&plan).map_err(TemporalRefusal::Fault)?;
        let classes = (0..plan.nodes.len())
            .map(|index| {
                let atom = matches!(plan.nodes.get(index), Some(Node::Atom));
                match clause.formula().node_id(index) {
                    Some(id) if atom => letters.atom_class(id),
                    _ => index,
                }
            })
            .collect::<Vec<usize>>();
        let captured = (0..plan.nodes.len())
            .map(|index| {
                matches!(plan.nodes.get(index), Some(Node::Atom))
                    && clause
                        .formula()
                        .node_id(index)
                        .is_some_and(|id| letters.reads_captures(id))
            })
            .collect();
        let stamps: Vec<_> = trace
            .positions
            .iter()
            .map(|position| i128::from(position.stamp))
            .collect();
        let exact_points = trace.clock.cover == super::cover::ClockCover::Exact
            && trace.intervals.iter().all(Option::is_none)
            && stamps.is_sorted();
        Ok(Run {
            captured,
            clause,
            trace,
            base: trace.base,
            current: anchors.range.start,
            anchors,
            monitor_origin: false,
            journal: Vec::new(),
            masked_refusal: false,
            plan,
            reach,
            stamps,
            exact_points,
            margin: trace.margin(),
            watermark: trace.progress.watermark.inclusive(),
            letters,
            ctx,
            units,
            visited: HashSet::new(),
            classes,
            cells: seed.cells,
            undefined: seed.undefined,
            incomplete: HashSet::new(),
            frames: HashMap::new(),
            visits: 0,
        })
    }

    /// Evaluate every activation, in anchor order, after the ones `prior`
    /// summarizes.
    ///
    /// # Errors
    ///
    /// The refusal that ends the run.
    pub(super) fn drive(
        &mut self,
        prior: &Prior,
    ) -> Result<(Vec<Finished>, Tail), TemporalRefusal> {
        let mut done = Vec::new();
        let tail = match self.activations(&mut done) {
            Ok(()) => Tail::Done,
            Err(Stop::Incomplete(incomplete)) => Tail::Incomplete(incomplete),
            Err(Stop::FamilyIncomplete(cause)) => Tail::FamilyIncomplete(cause),
            Err(Stop::WindowLimit(limit)) => Tail::WindowLimit(limit),
            Err(Stop::GuardUndefined(undefined)) => Tail::GuardUndefined(undefined),
            Err(Stop::Undefined(undefined, atom)) => Tail::Undefined(undefined, atom),
            // In evaluation order: an atom undefined at an earlier position, or
            // an activation that ended false before the refused condition, is
            // returned instead of it.
            Err(Stop::ConditionRefused(at, atom_class, population)) => {
                let refused = usize::try_from(at.index()).unwrap_or(usize::MAX);
                // Only an earlier undefined atom or a lower-class atom at the
                // refused position precedes this refusal. `read_atom` can retain
                // lower-class valuations outside the activation's closure, so
                // position alone cannot establish precedence for guards/captures.
                if let Some(((position, class, _), cause)) =
                    self.undefined.iter().find(|((position, class, _), _)| {
                        *position < refused
                            || (*position == refused
                                && atom_class.is_some_and(|refused_class| *class < refused_class))
                    })
                {
                    Tail::Undefined(
                        UndefinedEvaluation {
                            at: position_of(*position).map_err(TemporalRefusal::Fault)?,
                            cause: cause.clone(),
                        },
                        Some(FormulaNodeId::from_arena_index(*class)),
                    )
                } else if prior.first_false.is_some()
                    || done
                        .iter()
                        .any(|activation| activation.result == Ending::False)
                {
                    self.masked_refusal = true;
                    Tail::Done
                } else {
                    return Err(match population {
                        Some(refusal) => TemporalRefusal::PopulationRefused { at, refusal },
                        None => TemporalRefusal::ConditionRefused { at },
                    });
                }
            }
            Err(Stop::Refused(refusal)) => return Err(refusal),
        };
        Ok((done, tail))
    }

    pub(super) fn masked_refusal(&self) -> bool {
        self.masked_refusal
    }
}

/// The future reach of every node.
pub(super) fn reaches(plan: &Plan) -> Result<Vec<i128>, InternalFault> {
    let mut reach = vec![0_i128; plan.nodes.len()];
    for index in (0..plan.nodes.len()).rev() {
        let node = slot(&plan.nodes, index)?;
        let operands: [Option<usize>; 2] = match node {
            Node::Constant(_) | Node::Atom => [None, None],
            Node::Not(operand) => [Some(operand), None],
            Node::And(left, right) | Node::Or(left, right) | Node::Implies(left, right) => {
                [Some(left), Some(right)]
            }
            Node::Scan(scan) => [scan.guard, Some(scan.witness)],
        };
        let mut deepest = 0_i128;
        for operand in operands.into_iter().flatten() {
            if operand <= index {
                return Err(fault("operands-follow-operator"));
            }
            deepest = deepest.max(
                *reach
                    .get(operand)
                    .ok_or_else(|| fault("plan-index-in-arena"))?,
            );
        }
        let own = match node {
            Node::Scan(scan) => match (scan.base.direction(), scan.window) {
                (Direction::Future, Window::Closed { upper, .. }) => i128::from(upper),
                (Direction::Past, Window::Closed { .. }) => 0,
                (_, Window::From { .. }) => return Err(fault("finite-window-interval-is-bounded")),
            },
            Node::Constant(_)
            | Node::Atom
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Implies(..) => 0,
        };
        *reach
            .get_mut(index)
            .ok_or_else(|| fault("plan-index-in-arena"))? = deepest.saturating_add(own);
    }
    Ok(reach)
}

/// How far an activation's window reaches from its anchor tick: the
/// greatest sum of the upper bounds of the clause's past operators along a
/// nesting path, and the same sum of its future operators (FR-501
/// "Established window"). An activation anchored at tick `a` reads instants
/// in `[a - past, a + future]`, which names the anchors a late observation
/// falls in (FR-501 "Late-data cutoff").
///
/// # Errors
///
/// [`TemporalRefusal::Fault`] for a clause whose plan does not form.
pub fn window_reach(clause: &ClauseFacts) -> Result<(u64, u64), TemporalRefusal> {
    let plan = clause.formula().plan().map_err(TemporalRefusal::Fault)?;
    let future = reaches(plan).map_err(TemporalRefusal::Fault)?;
    let past = past_reaches(plan).map_err(TemporalRefusal::Fault)?;
    let at_root = |reach: &[i128]| {
        reach
            .get(plan.root)
            .and_then(|value| u64::try_from(*value).ok())
            .ok_or_else(|| TemporalRefusal::Fault(fault("reach-in-u64")))
    };
    Ok((at_root(&past)?, at_root(&future)?))
}

/// The past reach of every node: [`reaches`] with the roles of past and
/// future operators exchanged.
fn past_reaches(plan: &Plan) -> Result<Vec<i128>, InternalFault> {
    let mut reach = vec![0_i128; plan.nodes.len()];
    for index in (0..plan.nodes.len()).rev() {
        let node = slot(&plan.nodes, index)?;
        let operands: [Option<usize>; 2] = match node {
            Node::Constant(_) | Node::Atom => [None, None],
            Node::Not(operand) => [Some(operand), None],
            Node::And(left, right) | Node::Or(left, right) | Node::Implies(left, right) => {
                [Some(left), Some(right)]
            }
            Node::Scan(scan) => [scan.guard, Some(scan.witness)],
        };
        let mut deepest = 0_i128;
        for operand in operands.into_iter().flatten() {
            deepest = deepest.max(slot(&reach, operand)?);
        }
        let own = match node {
            Node::Scan(scan) => match (scan.base.direction(), scan.window) {
                (Direction::Past, Window::Closed { upper, .. }) => i128::from(upper),
                (Direction::Future, Window::Closed { .. }) => 0,
                (_, Window::From { .. }) => return Err(fault("finite-window-interval-is-bounded")),
            },
            Node::Constant(_)
            | Node::Atom
            | Node::Not(_)
            | Node::And(..)
            | Node::Or(..)
            | Node::Implies(..) => 0,
        };
        *reach
            .get_mut(index)
            .ok_or_else(|| fault("plan-index-in-arena"))? = deepest.saturating_add(own);
    }
    Ok(reach)
}

fn position_of(index: usize) -> Result<TemporalPosition, InternalFault> {
    u64::try_from(index)
        .map(TemporalPosition::new)
        .map_err(|_| fault("position-in-u64"))
}

impl<L: TemporalLetters> Run<'_, '_, L> {
    #[implements("FR-1076-AC-1")]
    fn probe(&self, done: &[Finished]) -> Option<u32> {
        let [activation] = done else { return None };
        let progress = self.trace.asserted;
        if self.clause.profile() != TemporalProfile::TimestampedEventFiniteWindow
            || !matches!(self.clause.activation(), Activation::Origin)
            || self.clause.capture_site() != CaptureSite::Never
            || activation.anchor != 0
            || !activation.established
            || self.base != 0
            || !self.exact_points
            || self.trace.observed != self.trace.positions.len()
            || self.trace.observed > u32::BITS as usize
            || progress.lower_boundary != LowerBoundary::AuthoritativeOrigin
            || progress.scope != ProgressClosure::Closed
            || progress.execution != ProgressClosure::Closed
            || self.trace.lateness.cutoff.is_some()
            || !self.trace.lateness.late.is_empty()
            || !self.trace.lateness.admitted.is_empty()
            || self.trace.lateness.arrivals.iter().any(Option::is_some)
            || !self.undefined.is_empty()
        {
            return None;
        }
        let Node::Scan(scan) = *self.plan.nodes.get(self.plan.root)? else {
            return None;
        };
        if scan.base != Base::Eventually
            || scan.dual
            || scan.guard.is_some()
            || !matches!(scan.window, Window::Closed { .. })
            || !matches!(self.plan.nodes.get(scan.witness), Some(Node::Atom))
        {
            return None;
        }
        let frame = self.frames.get(&(self.plan.root, activation.anchor))?;
        if frame.unestablished || frame.history {
            return None;
        }
        frame.candidates.iter().try_fold(0, |mask, candidate| {
            if !matches!(candidate.part, Part::Sure) || candidate.position >= self.trace.observed {
                return None;
            }
            let key = self.key(candidate.position, self.class(scan.witness));
            match self.cells.get(&key)? {
                Cell::True => {
                    Some(mask | 1_u32.checked_shl(u32::try_from(candidate.position).ok()?)?)
                }
                Cell::False => Some(mask),
                Cell::Missing | Cell::Conflicting => None,
            }
        })
    }

    fn visit(&mut self, visit: WindowVisit) -> Result<(), Stop> {
        if let Some(units) = self.units.as_deref_mut() {
            units.admit_visit(visit)?;
        }
        crate::temporal::visit::visit(self.ctx)?;
        self.visits = self.visits.saturating_add(1);
        Ok(())
    }

    /// The atom class of `node`: itself unless another node is the same atom.
    fn class(&self, node: usize) -> usize {
        self.classes.get(node).copied().unwrap_or(node)
    }

    fn stamp(&self, position: usize) -> Result<i128, InternalFault> {
        let index = position
            .checked_sub(self.base)
            .ok_or_else(|| fault("position-is-held"))?;
        slot(&self.stamps, index)
    }

    /// The stamp of the held `position`.
    pub(super) fn stamp_at(&self, position: usize) -> Result<i128, InternalFault> {
        self.stamp(position)
    }

    /// One past the last position the run reads.
    fn end(&self) -> usize {
        self.base.saturating_add(self.stamps.len())
    }

    /// The positions of exact stamps in the inclusive interval.
    #[implements("FR-501-AC-34")]
    fn point_range(&self, lower: i128, upper: i128) -> std::ops::Range<usize> {
        let start = self.stamps.partition_point(|stamp| *stamp < lower);
        let end = self.stamps.partition_point(|stamp| *stamp <= upper);
        self.base.saturating_add(start)..self.base.saturating_add(end)
    }

    /// The key of `class` at `position` for the activation being evaluated.
    fn key(&self, position: usize, class: usize) -> CellKey {
        cell_key(&self.captured, position, class, self.current)
    }

    /// Set the valuation of `key`, journaling the one it replaces.
    fn set_cell(&mut self, key: CellKey, cell: Cell) {
        let prior = self.cells.insert(key, cell);
        self.journal.push(Entry::Cell(key, prior));
    }

    /// The run's readings as they stood when the journal had `len` entries.
    pub(super) fn seed_at(&self, len: usize) -> Seed {
        let mut seed = Seed {
            cells: self.cells.clone(),
            undefined: self.undefined.clone(),
        };
        for entry in self.journal.iter().skip(len).rev() {
            match entry {
                Entry::Cell(key, Some(cell)) => {
                    seed.cells.insert(*key, *cell);
                }
                Entry::Cell(key, None) => {
                    seed.cells.remove(key);
                }
                Entry::Undefined(key, Some(cause)) => {
                    seed.undefined.insert(*key, cause.clone());
                }
                Entry::Undefined(key, None) => {
                    seed.undefined.remove(key);
                }
            }
        }
        seed
    }

    /// The instants the observation at `position` may lie at.
    fn extent(&self, position: usize) -> Result<super::cover::Extent, InternalFault> {
        position
            .checked_sub(self.base)
            .and_then(|index| self.trace.extent(index))
            .ok_or_else(|| fault("position-in-trace"))
    }

    /// Whether the window of an activation (or sub-instance) at `tick`
    /// reaching `reach` ticks ahead is established (FR-501 "Established
    /// window").
    fn established(&self, tick: i128, reach: i128) -> bool {
        let need = tick.saturating_add(reach).saturating_add(self.margin);
        covers(self.trace.progress.completeness, need)
            && self.watermark >= self.trace.settling(need)
    }

    /// Every activation in position order. `done` receives each activation
    /// that ended before the run stopped.
    fn activations(&mut self, done: &mut Vec<Finished>) -> Result<(), Stop> {
        let guarded = self.anchors.guarded;
        for anchor in self.anchors.range.clone() {
            self.current = anchor;
            let at = position_of(anchor)?;
            super::super::letters::enter_position(self.letters, at, self.ctx)
                .map_err(|stop| Stop::at(stop, at, None))?;
            if guarded {
                match self
                    .letters
                    .activation(at, &mut *self.ctx)
                    .map_err(|stop| Stop::at(stop, at, None))?
                {
                    AtomReading::True => {}
                    AtomReading::False => continue,
                    AtomReading::Undefined(cause) => {
                        return Err(Stop::GuardUndefined(UndefinedEvaluation { at, cause }));
                    }
                }
            }
            let capture_at = match self.clause.capture_site() {
                CaptureSite::Never => None,
                CaptureSite::Origin if anchor == 0 || self.monitor_origin => {
                    Some(TemporalPosition::new(0))
                }
                CaptureSite::Origin => None,
                CaptureSite::Activations => Some(at),
            };
            if let Some(at) = capture_at {
                if let CaptureReading::Undefined { cause, .. } = self
                    .letters
                    .captures(at, &mut *self.ctx)
                    .map_err(|stop| Stop::at(stop, at, None))?
                {
                    return Err(Stop::Undefined(UndefinedEvaluation { at, cause }, None));
                }
                // FR-860: the atoms this activation reads see its captures.
                if self.captured.contains(&true) {
                    self.letters
                        .select_activation(at)
                        .map_err(|stop| Stop::at(stop, at, None))?;
                }
            }
            let closure = self.demand(anchor)?;
            let undefined = self.undefined.iter().find(|(key, _)| {
                closure.iter().any(|(node, at)| {
                    cell_key(&self.captured, *at, self.class(*node), anchor) == **key
                })
            });
            if let Some((&(position, class, _), cause)) = undefined {
                let undefined = UndefinedEvaluation {
                    at: position_of(position)?,
                    cause: cause.clone(),
                };
                // An activation that is false whatever the undefined atoms
                // read is returned instead of them (FR-327 "Undefined
                // evaluation"): the claim fails at the first refuting
                // position.
                // The letter at an undefined atom's position has no value,
                // and none after it is read (ADR-018 UE-1): only a position
                // before it can refute the activation.
                let saved = self.cells.clone();
                for (key, cell) in &mut self.cells {
                    if key.0 >= position {
                        *cell = Cell::Missing;
                    }
                }
                let finished = self.classify(anchor, closure);
                self.cells = saved;
                let finished = finished?;
                if finished.result != Ending::False {
                    return Err(Stop::Undefined(
                        undefined,
                        Some(FormulaNodeId::from_arena_index(class)),
                    ));
                }
                done.push(finished);
                continue;
            }
            done.push(self.classify(anchor, closure)?);
        }
        Ok(())
    }

    /// Visit every node the activation at `anchor` depends on, charging each
    /// temporal visit once; the visits already made by an earlier activation
    /// are not repeated. Returns the dependency closure, operators before
    /// operands.
    fn demand(&mut self, anchor: usize) -> Result<Vec<(usize, usize)>, Stop> {
        let root = (self.plan.root, anchor);
        let mut queue = VecDeque::from([root]);
        let mut seen: HashSet<(usize, usize)> = HashSet::from([root]);
        let mut closure = Vec::new();
        while let Some((node, position)) = queue.pop_front() {
            closure.push((node, position));
            let mut next: Vec<(usize, usize)> = Vec::new();
            match slot(&self.plan.nodes, node)? {
                Node::Constant(_) => {}
                Node::Atom => {
                    let (_, _, own) = self.key(position, self.class(node));
                    if self.visited.insert((node, position, own)) {
                        self.read_atom(node, position)?;
                    }
                }
                Node::Not(operand) => next.push((operand, position)),
                Node::And(left, right) | Node::Or(left, right) | Node::Implies(left, right) => {
                    next.push((left, position));
                    next.push((right, position));
                }
                Node::Scan(scan) => {
                    if self.visited.insert((node, position, None)) {
                        let frame = self.scan(node, position)?;
                        self.frames.insert((node, position), frame);
                    }
                    let frame = self
                        .frames
                        .get(&(node, position))
                        .ok_or_else(|| fault("scan-frame-visited"))?;
                    for candidate in &frame.candidates {
                        next.push((scan.witness, candidate.position));
                        if let Some(guard) = scan.guard {
                            next.push((guard, candidate.position));
                        }
                    }
                }
            }
            for key in next {
                if seen.insert(key) {
                    queue.push_back(key);
                }
            }
        }
        closure.sort_by_key(|key| std::cmp::Reverse(key.0));
        Ok(closure)
    }

    /// Read the valuation of the atom class `class` at the admitted position
    /// `member`, unless it was read.
    fn read_cell(&mut self, member: usize, class: usize) -> Result<(), Stop> {
        let key = self.key(member, class);
        if self.cells.contains_key(&key) {
            return Ok(());
        }
        let id = self
            .clause
            .formula()
            .node_id(class)
            .ok_or_else(|| fault("atom-has-node-id"))?;
        let at = position_of(member)?;
        if member < self.trace.observed {
            super::super::letters::enter_position(self.letters, at, self.ctx)
                .map_err(|stop| Stop::at(stop, at, Some(class)))?;
        }
        // FR-194-AC-16: a window the completeness does not reach the latest
        // stamp of may still gain a member.
        let unfinished = member < self.trace.observed
            && match self.letters.aggregate_lag(id) {
                Some(lag) => !self.established(self.stamp(member)?.saturating_sub(lag), 0),
                None => false,
            };
        let Run {
            letters,
            ctx,
            units,
            visits,
            ..
        } = self;
        let mut aggregate_visit = |ctx: &mut EvalContext<'_>| {
            if let Some(units) = units.as_deref_mut() {
                units
                    .aggregate_window_visit()
                    .map_err(LetterStop::Incomplete)?;
            }
            crate::temporal::visit::visit(ctx)?;
            *visits = visits.saturating_add(1);
            Ok(())
        };
        let valuation = letters
            .valuation_with_window_visits(id, at, ctx, &mut aggregate_visit)
            .map_err(|stop| Stop::at(stop, at, Some(class)))?;
        let valuation = match valuation {
            // Both possibilities with reason `IncompleteInput`; a window
            // short of `min_count` is then two-valued, never
            // `InsufficientData`. An undefined filter, value or predicate at a
            // present position stays undefined: no continuation removes it.
            Valuation::True
            | Valuation::False
            | Valuation::Undefined(UndefinedCause::InsufficientData(_))
                if unfinished =>
            {
                self.incomplete.insert(key);
                Valuation::Missing
            }
            other => other,
        };
        match valuation {
            Valuation::True => self.set_cell(key, Cell::True),
            Valuation::False => self.set_cell(key, Cell::False),
            Valuation::Missing => self.set_cell(key, Cell::Missing),
            Valuation::Undefined(cause) => {
                self.set_cell(key, Cell::Missing);
                let prior = self.undefined.insert(key, cause);
                self.journal.push(Entry::Undefined(key, prior));
            }
        }
        Ok(())
    }

    /// Read the atom `node` at `position`. Observations that share a stamp
    /// are readings of one instant, so every position of the stamp is read:
    /// when two of them give differing valuations of the atom, it is
    /// `ConflictingValuation` at every position of that stamp (FR-501
    /// "Verdicts"), whatever order they were listed in.
    #[implements("FR-501-AC-34")]
    fn read_atom(&mut self, node: usize, position: usize) -> Result<(), Stop> {
        let silent = position >= self.trace.observed;
        self.visit(if silent {
            WindowVisit::SilentLookup
        } else {
            WindowVisit::Lookup
        })?;
        let class = self.class(node);
        let stamp = self.stamp(position)?;
        let group: Vec<_> = if self.exact_points {
            self.point_range(stamp, stamp).collect()
        } else {
            self.stamps
                .iter()
                .enumerate()
                .filter(|(_, candidate)| **candidate == stamp)
                .map(|(index, _)| self.base.saturating_add(index))
                .collect()
        };
        // The letter at a position is the value of every atom there, read in
        // clause-node order (ADR-018 UE-1): the atoms before `class` are read
        // first, so an undefined one is known when `class` is refused.
        let mut classes: Vec<usize> = (0..self.plan.nodes.len())
            .filter(|index| matches!(self.plan.nodes.get(*index), Some(Node::Atom)))
            .map(|index| self.class(index))
            .filter(|other| *other <= class)
            .collect();
        classes.sort_unstable();
        classes.dedup();
        for member in &group {
            for other in &classes {
                self.read_cell(*member, *other)?;
            }
        }
        let keys: Vec<CellKey> = group
            .iter()
            .map(|member| self.key(*member, class))
            .collect();
        let held = |cell: Option<&Cell>, want: Cell| cell == Some(&want);
        let differ = keys.iter().any(|key| held(self.cells.get(key), Cell::True))
            && keys
                .iter()
                .any(|key| held(self.cells.get(key), Cell::False));
        if differ {
            for key in keys {
                if matches!(self.cells.get(&key), Some(Cell::True | Cell::False)) {
                    self.set_cell(key, Cell::Conflicting);
                }
            }
        }
        Ok(())
    }

    /// One visit of the scan `node` at `position`: scan eligible exact
    /// positions or classify covered positions, and read what a continuation
    /// could still add.
    #[implements("FR-501-AC-34")]
    fn scan(&mut self, node: usize, position: usize) -> Result<ScanFrame, Stop> {
        let silent = position >= self.trace.observed;
        self.visit(if silent {
            WindowVisit::SilentStep
        } else {
            WindowVisit::Step
        })?;
        let Node::Scan(scan) = slot(&self.plan.nodes, node)? else {
            return Err(fault("scan-node").into());
        };
        let Window::Closed { lower, upper } = scan.window else {
            return Err(fault("finite-window-interval-is-bounded").into());
        };
        let forward = scan.base.direction() == Direction::Future;
        let anchor = self.stamp(position)?;
        let range = if self.exact_points {
            let lower = i128::from(lower);
            let upper = i128::from(upper);
            if forward {
                let eligible = self.point_range(anchor + lower, anchor + upper);
                eligible.start.max(position)..eligible.end
            } else {
                let eligible = self.point_range(anchor - upper, anchor - lower);
                eligible.start..eligible.end.min(position.saturating_add(1))
            }
        } else if forward {
            position..self.end()
        } else {
            self.base..position.saturating_add(1)
        };
        let anchor_extent = self.extent(position)?;
        let mut candidates: Vec<Candidate> = Vec::new();
        for offset in 0..range.len() {
            let candidate = if forward {
                range.start + offset
            } else {
                range.end - 1 - offset
            };
            self.visit(if candidate >= self.trace.observed {
                WindowVisit::SilentScan
            } else {
                WindowVisit::Scan
            })?;
            let part = match super::cover::Extent::eligible(
                anchor_extent,
                self.extent(candidate)?,
                candidate == position,
                forward,
                lower,
                upper,
            ) {
                super::cover::Containment::True => Part::Sure,
                super::cover::Containment::Indeterminate => Part::Maybe,
                super::cover::Containment::False => continue,
            };
            candidates.push(Candidate {
                position: candidate,
                part,
            });
        }
        if scan.guard.is_some() {
            self.require_order(&candidates)?;
        }
        let first = i128::from(self.trace.first);
        let (unestablished, history) = if forward {
            let reach = *self
                .reach
                .get(node)
                .ok_or_else(|| fault("plan-index-in-arena"))?;
            (!self.established(anchor, reach), false)
        } else {
            (
                candidates.is_empty()
                    && !covers(
                        self.trace.progress.completeness,
                        anchor - i128::from(lower) + self.margin,
                    ),
                self.trace.progress.lower_boundary == LowerBoundary::HistoryCutoff
                    && anchor - i128::from(upper) - self.margin < first,
            )
        };
        Ok(ScanFrame {
            candidates,
            unestablished,
            history,
        })
    }

    /// FSpec FR-090-AC-4: two positions of equal stamp that both take part in
    /// an order-sensitive operator need a usable order (FR-501): distinct keys
    /// of one order authority. A key repeated within its authority orders
    /// nothing, and the observation identity never breaks the tie. The refusal
    /// names the later position.
    ///
    /// Under a bounded cover, and for an observation with its own interval
    /// stamp, two observations whose intervals overlap are such a pair as
    /// equal stamps are (FR-501 "Bounded cover and interval stamps").
    fn require_order(&self, candidates: &[Candidate]) -> Result<(), Stop> {
        let bounded = matches!(
            self.trace.clock.cover,
            super::cover::ClockCover::Bounded { .. }
        );
        for (index, before) in candidates.iter().enumerate() {
            for after in candidates.iter().skip(index + 1) {
                self.require_pair_order(before, after, bounded)?;
            }
        }
        Ok(())
    }

    /// [`Self::require_order`] for one pair of candidates.
    fn require_pair_order(
        &self,
        before: &Candidate,
        after: &Candidate,
        bounded: bool,
    ) -> Result<(), Stop> {
        let interval = |position: usize| {
            position
                .checked_sub(self.base)
                .is_some_and(|index| self.trace.has_interval(index))
        };
        let uncertain = bounded || interval(before.position) || interval(after.position);
        let tied = if uncertain {
            self.extent(before.position)?.overlaps(
                self.extent(after.position)?,
                super::cover::Domain::of(&self.trace.clock),
            )
        } else {
            self.stamp(before.position)? == self.stamp(after.position)?
        };
        if !tied {
            return Ok(());
        }
        let key = |position: usize| {
            position
                .checked_sub(self.base)
                .and_then(|index| self.trace.positions.get(index))
                .and_then(|p| p.order_key.as_ref())
        };
        let ordered = matches!(
            (key(before.position), key(after.position)),
            (Some(left), Some(right))
                if left.authority == right.authority && left.key != right.key
        );
        if !ordered {
            return Err(Stop::Refused(TemporalRefusal::UnorderedTie {
                position: position_of(before.position.max(after.position))?,
            }));
        }
        Ok(())
    }

    fn lifter(&self, anchor: usize) -> Lifter<'_> {
        Lifter {
            plan: &self.plan,
            classes: &self.classes,
            cells: &self.cells,
            captured: &self.captured,
            anchor,
            frames: &self.frames,
        }
    }

    /// Lift the activation at `anchor` and classify it.
    fn classify(&self, anchor: usize, closure: Vec<(usize, usize)>) -> Result<Finished, Stop> {
        let root = (self.plan.root, anchor);
        let poss = self
            .lifter(anchor)
            .exact(&closure, root, &Variant::default())
            .ok_or_else(|| fault("root-lifts"))?;
        let tick = self.stamp(anchor)?;
        let reach = slot(&self.reach, self.plan.root)?;
        let established = self.established(tick, reach);
        let settles = self
            .trace
            .settling(tick.saturating_add(reach).saturating_add(self.margin));
        // FR-501 "Late-data cutoff": under a cutoff an observation may still
        // arrive on time until `W` covers the window's deadline plus the
        // lateness, so no verdict is reached before then.
        let result = if self.trace.lateness.cutoff.is_some() && self.watermark < settles {
            Ending::Pending {
                deadline: u64::try_from(settles).map_err(|_| fault("deadline-in-u64"))?,
            }
        } else if poss.can_true && !poss.can_false {
            Ending::True
        } else if poss.can_false && !poss.can_true {
            Ending::False
        } else if !poss.can_true && !poss.can_false {
            return Err(Stop::Refused(TemporalRefusal::Fault(fault(
                "possibility-set-is-not-empty",
            ))));
        } else if self.watermark < settles {
            Ending::Pending {
                deadline: u64::try_from(settles).map_err(|_| fault("deadline-in-u64"))?,
            }
        } else {
            Ending::Indeterminate(self.reason(&closure, root)?)
        };
        Ok(Finished {
            anchor,
            result,
            closure,
            established,
            poss,
            journal: self.journal.len(),
        })
    }

    /// Why a closed window's two-valued result stays open: the cause whose
    /// repair would settle it, history first, then completeness, then the
    /// first valuation or straddled bound in position order (FR-501
    /// "Verdicts").
    fn reason(
        &self,
        closure: &[(usize, usize)],
        root: (usize, usize),
    ) -> Result<IndeterminateReason, InternalFault> {
        let anchor = root.1;
        let lifter = self.lifter(anchor);
        let settles = |variant: &Variant| {
            lifter
                .exact(closure, root, variant)
                .is_some_and(Poss::is_singleton)
        };
        let frames = || {
            closure
                .iter()
                .filter_map(|key| self.frames.get(key))
                .collect::<Vec<_>>()
        };
        let any_history = frames().iter().any(|frame| frame.history);
        let any_unestablished = frames().iter().any(|frame| frame.unestablished);
        let repair = |no_history, no_unestablished| Variant {
            no_history,
            no_unestablished,
            ..Variant::default()
        };
        if any_history && settles(&repair(true, false)) {
            return Ok(IndeterminateReason::MissingHistory);
        }
        if any_unestablished && settles(&repair(false, true)) {
            return Ok(IndeterminateReason::IncompleteInput);
        }
        // Valuation sources and straddled positions, in position order.
        let mut cells: Vec<(usize, usize, Cell)> = closure
            .iter()
            .filter(|(node, _)| matches!(self.plan.nodes.get(*node), Some(Node::Atom)))
            .filter_map(|(node, position)| {
                self.cells
                    .get(&cell_key(
                        &self.captured,
                        *position,
                        self.class(*node),
                        anchor,
                    ))
                    .filter(|cell| cell.ambiguous())
                    .map(|cell| (*position, self.class(*node), *cell))
            })
            .collect();
        cells.sort_unstable_by_key(|(position, node, _)| (*position, *node));
        cells.dedup_by_key(|(position, node, _)| (*position, *node));
        let mut straddled: Vec<usize> = frames()
            .iter()
            .flat_map(|frame| frame.candidates.iter())
            .filter(|candidate| candidate.part == Part::Maybe)
            .map(|candidate| candidate.position)
            .collect();
        straddled.sort_unstable();
        straddled.dedup();
        let mut sources: Vec<(usize, Option<(usize, Cell)>)> = cells
            .iter()
            .map(|(position, node, cell)| (*position, Some((*node, *cell))))
            .chain(straddled.iter().map(|position| (*position, None)))
            .collect();
        // Completeness before a valuation (FR-501 "Verdicts"): an aggregate
        // whose window is not asserted complete comes first.
        let unfinished = |position: usize, source: Option<(usize, Cell)>| {
            source.is_some_and(|(node, _)| {
                self.incomplete
                    .contains(&cell_key(&self.captured, position, node, anchor))
            })
        };
        sources.sort_by_key(|(position, source)| {
            (
                !unfinished(*position, *source),
                *position,
                source.map(|(node, _)| node),
            )
        });
        let describe = |position: usize, source: Option<(usize, Cell)>| match source {
            Some((node, Cell::Conflicting)) => {
                let atom = self
                    .clause
                    .formula()
                    .node_id(node)
                    .ok_or_else(|| fault("atom-has-node-id"))?;
                Ok(IndeterminateReason::ConflictingValuation {
                    position: position_of(position)?,
                    atom,
                })
            }
            Some((node, _))
                if self
                    .incomplete
                    .contains(&cell_key(&self.captured, position, node, anchor)) =>
            {
                Ok(IndeterminateReason::IncompleteInput)
            }
            Some((node, _)) => {
                let atom = self
                    .clause
                    .formula()
                    .node_id(node)
                    .ok_or_else(|| fault("atom-has-node-id"))?;
                Ok(IndeterminateReason::MissingValuation {
                    position: position_of(position)?,
                    atom,
                })
            }
            None => Ok(IndeterminateReason::StraddlesBound),
        };
        for (position, source) in &sources {
            let deciding = match source {
                Some((node, _)) => [Poss::TRUE, Poss::FALSE].into_iter().any(|poss| {
                    settles(&Variant {
                        fixed: vec![((*position, *node), poss)],
                        ..Variant::default()
                    })
                }),
                None => [true, false].into_iter().any(|takes_part| {
                    settles(&Variant {
                        settled: Some((*position, takes_part)),
                        ..Variant::default()
                    })
                }),
            };
            if deciding {
                return describe(*position, *source);
            }
        }
        // No single repair settles it: report the first cause present.
        if any_history {
            return Ok(IndeterminateReason::MissingHistory);
        }
        if any_unestablished {
            return Ok(IndeterminateReason::IncompleteInput);
        }
        match sources.first() {
            Some((position, source)) => describe(*position, *source),
            None => Err(fault("two-valued-result-has-a-cause")),
        }
    }

    /// The decision support of `activation`: the `(position, atom)` pairs
    /// whose single valuation, flipped or settled, or whose position, other
    /// than the anchor, removed, changes the lifted result of the activation.
    pub(super) fn support(&self, activation: &Finished) -> Result<Vec<SupportPair>, InternalFault> {
        let lifter = self.lifter(activation.anchor);
        let root = (self.plan.root, activation.anchor);
        let closure = &activation.closure;
        let definite = activation.poss.is_singleton();
        let changes = |variant: &Variant| {
            lifter
                .exact(closure, root, variant)
                .is_some_and(|poss| poss != activation.poss)
        };
        let mut atoms: Vec<(usize, usize)> = closure
            .iter()
            .filter(|(node, _)| matches!(self.plan.nodes.get(*node), Some(Node::Atom)))
            .map(|(node, position)| (*position, *node))
            .collect();
        atoms.sort_unstable();
        atoms.dedup();
        let mut pairs: Vec<(usize, usize)> = Vec::new();
        for &(position, node) in &atoms {
            let key = cell_key(
                &self.captured,
                position,
                self.class(node),
                activation.anchor,
            );
            let Some(cell) = self.cells.get(&key) else {
                continue;
            };
            let perturbed: &[Poss] = match cell {
                Cell::True => &[Poss::FALSE],
                Cell::False => &[Poss::TRUE],
                Cell::Missing | Cell::Conflicting => &[Poss::TRUE, Poss::FALSE],
            };
            let valuation = perturbed.iter().any(|poss| {
                changes(&Variant {
                    fixed: vec![((position, self.class(node)), *poss)],
                    ..Variant::default()
                })
            });
            let removal = definite
                && position != activation.anchor
                && changes(&Variant {
                    removed: Some(position),
                    ..Variant::default()
                });
            if valuation || removal {
                pairs.push((position, node));
            }
        }
        let mut support = Vec::new();
        for (position, node) in pairs {
            support.push(SupportPair {
                position: position_of(position)?,
                atom: self
                    .clause
                    .formula()
                    .node_id(node)
                    .ok_or_else(|| fault("atom-has-node-id"))?,
            });
        }
        Ok(support)
    }

    /// Whether the assertion supplies all positions needed for whole-clause
    /// coverage under this profile.
    #[implements("FR-643-AC-16")]
    fn complete(&self) -> bool {
        // The observations this run holds start at `base`; a carried state
        // that dropped them all keeps the stamp of the last one.
        let held = self.trace.observed.saturating_sub(self.base);
        let last = self
            .stamps
            .iter()
            .take(held)
            .max()
            .copied()
            .or(self.trace.last_observed.map(i128::from));
        // Closed event positions read by false extension. The asserted
        // watermark does not add observations beyond the end of execution.
        if self.clause.profile() == TemporalProfile::EventPositionFalseExtension {
            return self.trace.asserted.execution == ProgressClosure::Closed
                && last.is_some_and(|last| covers(self.trace.asserted.completeness, last));
        }
        let reach = self.reach.get(self.plan.root).copied();
        last.zip(reach).is_some_and(|(last, reach)| {
            covers(
                self.trace.asserted.completeness,
                last.saturating_add(reach).saturating_add(self.margin),
            )
        })
    }

    /// Assemble the verdict and report from the activations `prior`
    /// summarizes, the activations that ended and what stopped the run. The
    /// result identity hashes `identity`'s frozen blocks, then a block for
    /// each position the run holds.
    pub(super) fn settle(
        &self,
        prior: &Prior,
        done: &[Finished],
        tail: Tail,
        identity: &IdentityStream,
    ) -> Result<WindowEvaluation, InternalFault> {
        let first_false = done.iter().find(|a| a.result == Ending::False);
        let first_open = done
            .iter()
            .find(|a| matches!(a.result, Ending::Pending { .. } | Ending::Indeterminate(_)));
        let scope_closed = self.trace.asserted.scope == ProgressClosure::Closed;
        let undefined_atom = match &tail {
            Tail::Undefined(_, atom) => *atom,
            _ => None,
        };
        let (verdict, basis, support) = if let Some(summary) = &prior.first_false {
            (
                WindowVerdict::Violated {
                    at: position_of(summary.anchor)?,
                },
                if scope_closed {
                    Basis::ClosedScope
                } else {
                    Basis::DecisiveCounterexample
                },
                summary.support.clone(),
            )
        } else if let Some(activation) = first_false {
            let basis = if activation.established && scope_closed {
                Basis::ClosedScope
            } else {
                Basis::DecisiveCounterexample
            };
            (
                WindowVerdict::Violated {
                    at: position_of(activation.anchor)?,
                },
                basis,
                self.support(activation)?,
            )
        } else {
            match tail {
                Tail::GuardUndefined(undefined) => (
                    WindowVerdict::Undefined(undefined),
                    Basis::Unavailable,
                    Vec::new(),
                ),
                Tail::Undefined(undefined, _) => (
                    WindowVerdict::Undefined(undefined),
                    Basis::Unavailable,
                    Vec::new(),
                ),
                Tail::Incomplete(incomplete) => (
                    WindowVerdict::Incomplete(incomplete),
                    Basis::Unavailable,
                    Vec::new(),
                ),
                Tail::FamilyIncomplete(cause) => (
                    WindowVerdict::FamilyIncomplete(cause),
                    Basis::Unavailable,
                    Vec::new(),
                ),
                Tail::WindowLimit(limit) => (
                    WindowVerdict::WindowLimitReached(limit),
                    Basis::Unavailable,
                    Vec::new(),
                ),
                Tail::Done => {
                    let open = match (&prior.first_open, first_open) {
                        (Some(summary), _) => {
                            Some((summary.anchor, &summary.result, summary.support.clone()))
                        }
                        (None, Some(activation)) => Some((
                            activation.anchor,
                            &activation.result,
                            self.support(activation)?,
                        )),
                        (None, None) => None,
                    };
                    match open {
                        Some((anchor, result, support)) => {
                            let at = position_of(anchor)?;
                            let (verdict, basis) = match result {
                                Ending::Pending { deadline } => (
                                    if self.clause.profile()
                                        == TemporalProfile::EventPositionFalseExtension
                                    {
                                        WindowVerdict::PendingNextEvent { at }
                                    } else {
                                        WindowVerdict::Pending {
                                            at,
                                            deadline: *deadline,
                                        }
                                    },
                                    Basis::Unsettled,
                                ),
                                Ending::Indeterminate(reason) => (
                                    WindowVerdict::Indeterminate {
                                        at,
                                        reason: reason.clone(),
                                    },
                                    Basis::Unavailable,
                                ),
                                Ending::True | Ending::False => {
                                    return Err(fault("open-activation-is-open"))
                                }
                            };
                            (verdict, basis, support)
                        }
                        None if self.anchors.guarded && !prior.activated && done.is_empty() => {
                            // Every guard read false (FR-044 "Outputs"): no
                            // instance exists, so the clause has no truth.
                            // A closed, complete scope is inactive; any other
                            // scope may still activate and is unknown.
                            if scope_closed && self.complete() {
                                (WindowVerdict::Inactive, Basis::ClosedScope, Vec::new())
                            } else {
                                (
                                    WindowVerdict::ActivationUnknown,
                                    Basis::Unsettled,
                                    Vec::new(),
                                )
                            }
                        }
                        // Every activation seen holds, but a later position
                        // may still start one that does not (FR-501).
                        None if self.anchors.every && !(scope_closed && self.complete()) => (
                            WindowVerdict::ActivationUnknown,
                            Basis::Unsettled,
                            Vec::new(),
                        ),
                        None => {
                            // Every summarized activation is established.
                            let established = done.iter().all(|a| a.established);
                            let basis = if established && scope_closed {
                                Basis::ClosedScope
                            } else {
                                Basis::DecisiveWitness
                            };
                            let mut support: std::collections::BTreeSet<_> =
                                prior.holds.pairs().collect();
                            for activation in done {
                                support.extend(self.support(activation)?);
                            }
                            (WindowVerdict::Holds, basis, support.into_iter().collect())
                        }
                    }
                }
            }
        };
        let assessment = match verdict {
            WindowVerdict::Incomplete(_)
            | WindowVerdict::FamilyIncomplete(_)
            | WindowVerdict::WindowLimitReached(_)
            | WindowVerdict::ActivationIncomplete { .. } => Assessment::Failed,
            WindowVerdict::Holds
            | WindowVerdict::Inactive
            | WindowVerdict::ActivationUnknown
            | WindowVerdict::Violated { .. }
            | WindowVerdict::Pending { .. }
            | WindowVerdict::PendingNextEvent { .. }
            | WindowVerdict::Indeterminate { .. }
            | WindowVerdict::Undefined(_) => Assessment::Completed,
        };
        let progress = self.trace.asserted;
        let readings = self.readings();
        let blocks = self.blocks(&readings, self.base..self.end())?;
        let identity = identity.identity(
            &self.trace.clause_identity,
            self.clause.profile().identity(),
            &self.trace.clock,
            &blocks,
            (&progress, &self.trace.lateness),
            self.ctx.bounds().limits(),
        )?;
        Ok(WindowEvaluation {
            undefined_atom: if matches!(verdict, WindowVerdict::Undefined(_)) {
                undefined_atom
            } else {
                None
            },
            verdict,
            basis,
            support,
            premises: Premises {
                scope: progress.scope,
                execution: progress.execution,
                assessment,
                completeness: progress.completeness,
                watermark: progress.watermark.inclusive(),
                lower_boundary: progress.lower_boundary,
                cover: self.trace.clock.cover,
                unit: self.trace.clock.unit.clone(),
            },
            identity,
            visits: self.visits,
        })
    }

    /// Every valuation the run holds, by position, each position's in atom
    /// class order and then activation order.
    pub(super) fn readings(&self) -> BTreeMap<usize, Vec<Reading>> {
        let mut readings: BTreeMap<usize, Vec<Reading>> = BTreeMap::new();
        for ((position, class, anchor), cell) in &self.cells {
            readings
                .entry(*position)
                .or_default()
                .push((*class, *anchor, *cell));
        }
        for cells in readings.values_mut() {
            cells.sort_unstable_by_key(|(class, anchor, _)| (*class, *anchor));
        }
        readings
    }

    /// The identity blocks of the held positions in `range`, with
    /// `readings`.
    pub(super) fn blocks<'r>(
        &'r self,
        readings: &'r BTreeMap<usize, Vec<Reading>>,
        range: std::ops::Range<usize>,
    ) -> Result<Vec<Block<'r>>, InternalFault> {
        range
            .map(|position| {
                let index = position
                    .checked_sub(self.base)
                    .ok_or_else(|| fault("position-is-held"))?;
                let observation = self
                    .trace
                    .positions
                    .get(index)
                    .ok_or_else(|| fault("position-is-held"))?;
                Ok(Block {
                    observation,
                    interval: self.trace.intervals.get(index).copied().flatten(),
                    arrival: self.trace.lateness.arrivals.get(index).copied().flatten(),
                    readings: readings.get(&position).map_or(&[], Vec::as_slice),
                })
            })
            .collect()
    }

    /// Whether the progress establishes `ahead` ticks after the held
    /// `anchor`, so no later position or progress changes its activation
    /// (FR-820).
    pub(super) fn settled(&self, anchor: usize, ahead: i128) -> Result<bool, InternalFault> {
        let need = self.stamp(anchor)?.saturating_add(ahead);
        Ok(covers(self.trace.progress.completeness, need)
            && self.watermark >= self.trace.settling(need))
    }
}
