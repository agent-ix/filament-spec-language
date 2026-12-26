// SPDX-License-Identifier: AGPL-3.0-or-later
//! What a timed clause's evaluation carries from one call over a growing
//! trace to the next (FR-820), so a monitor step reads the positions its
//! formula can still change and nothing before them.
//!
//! A value the evaluator computes as `True` or `False` at a position is
//! final: a longer trace, or a later `through` boundary, only turns an
//! `Unknown` into a value. The carry keeps the value of every node at each
//! position of the stable prefix, the leading positions at which no stored
//! node is `Unknown`, and a call computes only the positions after it.
//!
//! An unbounded `eventually` or `always` is not stored: its value at a
//! position follows from the last position at which its operand is `True` or
//! `False`, which the carry keeps for the stable prefix.

use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, FormulaNode, UnaryTemporal,
};
use ix_trace_rs::implements;

use super::{
    atom_indices, broken, outcome_of, validate_stamps_from, Evaluator, Stop, TimedTrace, Tri,
    Window,
};
use filament_exact::Rational;

use crate::context::EvalContext;
use crate::temporal::letters::{AtomReading, LetterStop, TemporalLetters};
use crate::temporal::numbers::Numbers;
use crate::temporal::outcome::{TemporalOutcome, TemporalRefusal, UndefinedEvaluation};
use crate::temporal::position::{PositionRefusal, TemporalPosition};

/// The last position at which a node is known `False`, and known `True`.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub(super) struct Last {
    false_at: Option<usize>,
    true_at: Option<usize>,
}

impl Last {
    fn note(&mut self, position: usize, value: Tri) {
        match value {
            Tri::False => self.false_at = Some(position),
            Tri::True => self.true_at = Some(position),
            Tri::Unknown => {}
        }
    }
}

/// An unbounded `eventually` or `always` whose value is read from the last
/// known value of its operand.
#[derive(Clone, Copy, Debug)]
pub(super) struct Derived {
    /// `always` rather than `eventually`.
    always: bool,
    /// The stored node the operator reads.
    operand: usize,
    /// The operand's last known values, over every position read so far.
    last: Last,
}

impl EachCarry {
    /// The positions of the open activations, ascending.
    fn positions(&self) -> Vec<usize> {
        let mut open: Vec<usize> = self
            .open
            .keys()
            .copied()
            .chain(self.reopened.iter().copied())
            .collect();
        open.sort_unstable();
        open
    }
}

impl Derived {
    /// The value at `position`: `eventually` is `True` at and before the last
    /// position its operand is `True`, `always` is `False` at and before the
    /// last position its operand is `False`, and either is otherwise `Unknown`
    /// because the continuation of the trace is unknown.
    pub(super) fn value(&self, position: usize) -> Tri {
        if self.always {
            if self.last.false_at.is_some_and(|last| position <= last) {
                Tri::False
            } else {
                Tri::Unknown
            }
        } else if self.last.true_at.is_some_and(|last| position <= last) {
            Tri::True
        } else {
            Tri::Unknown
        }
    }
}

/// The carried evaluation of one timed clause over one growing trace.
#[derive(Debug, Default)]
pub struct TimedCarry {
    state: State,
    /// The stamps of the trace, kept between calls so a call copies only the
    /// stamps it is given after them.
    stamps: Vec<Rational>,
    stamp_base: usize,
    origin_stamp: Option<Rational>,
    /// The immutable captures fixed by a timed monitor's origin.
    origin_captures: Vec<filament_exact::Value>,
    /// The stamps checked to be non-negative and in order.
    validated: usize,
    /// The first position a new table reads: an activation whose formula
    /// reads no past position starts at its own.
    from: usize,
    /// Whether this is the carry of one activation of an `on each` clause: an
    /// atom with no value at a position it reads decides it there.
    of_activation: bool,
    /// Whether the carry values the operand of the formula's root and not the
    /// root: what one position of an `always` activated at the origin reads.
    of_operand: bool,
    /// The cursor and open activations of an `on each` clause, or of a clause
    /// read for every breach.
    pub(in crate::temporal) each: EachCarry,
    /// The breaches the latest call found, when every breach is read for.
    breaches: Option<Breaches>,
}

/// What one call found of a clause read for every breach (FR-643 "Later
/// breaches").
#[derive(Debug, Default)]
struct Breaches {
    /// The positions violated, in the order decided.
    violated: Vec<u64>,
    /// The first undefined value an open activation read.
    undefined: Option<(u64, UndefinedEvaluation)>,
    /// The undefined position and the activation that read it in the last call.
    reported_undefined: Option<(u64, u64)>,
}

/// Where an `on each` clause has been stepped to, and the activations no
/// position has decided yet.
#[derive(Debug, Default)]
pub(in crate::temporal) struct EachCarry {
    /// The positions stepped.
    pub(in crate::temporal) cursor: usize,
    /// Each open activation's own carried table, by its position.
    pub(in crate::temporal) open: std::collections::BTreeMap<usize, TimedCarry>,
    /// Open activations of a restored state, whose tables are not built yet.
    pub(in crate::temporal) reopened: Vec<usize>,
}

#[derive(Debug, Default)]
enum State {
    /// Nothing carried: the next call evaluates every position.
    #[default]
    Fresh,
    Active(Box<Carried>),
    /// The trace holds an atom the carry does not keep: every call evaluates
    /// every position.
    Disabled,
}

#[derive(Clone, Debug)]
struct Carried {
    /// The value of each node at each position; positions at and after
    /// `stable` are provisional.
    rows: Vec<Vec<Tri>>,
    /// The length of every row.
    len: usize,
    stable: usize,
    /// The positions whose atoms were read.
    atoms: usize,
    /// Per node, its last known values over the stable prefix.
    lasts: Vec<Last>,
    /// Per node, the scan of a future operator over operands that hold no
    /// temporal operator, from the position `scanned_at`.
    scans: Vec<Scan>,
    scanned_at: usize,
}

/// A future operator's scan of its operands from one position, resumed where
/// the earlier calls stopped.
#[derive(Clone, Copy, Debug)]
struct Scan {
    /// The first position not scanned.
    next: usize,
    /// Whether some scanned position is the witness, guarded so far.
    acc: Tri,
    /// Whether the guard holds over every scanned position.
    held: Tri,
    /// Whether a scanned position lies past the window.
    closed: bool,
}

impl Default for Scan {
    fn default() -> Self {
        Self {
            next: 0,
            acc: Tri::False,
            held: Tri::True,
            closed: false,
        }
    }
}

impl Carried {
    fn new(nodes: usize) -> Self {
        Self {
            rows: vec![Vec::new(); nodes],
            len: 0,
            stable: 0,
            atoms: 0,
            lasts: vec![Last::default(); nodes],
            scans: vec![Scan::default(); nodes],
            scanned_at: 0,
        }
    }
}

/// What [`TimedCarry::restore`] puts back.
#[derive(Debug)]
pub struct TimedCarryMark {
    state: Mark,
    validated: usize,
    stamps: usize,
    origin_captures: usize,
    /// The cursor and open activations of a clause read for every breach.
    breaches: Option<(usize, Vec<usize>)>,
}

#[derive(Debug)]
enum Mark {
    Fresh,
    Disabled,
    Active {
        len: usize,
        stable: usize,
        atoms: usize,
        lasts: Vec<Last>,
        scans: Vec<Scan>,
        scanned_at: usize,
    },
}

/// What reading a call's new atoms found.
enum Atoms {
    Read,
    Undefined(UndefinedEvaluation),
    /// A refused population: the carry does not keep why.
    Unsupported,
}

enum Exit {
    Done(Result<TemporalOutcome, TemporalRefusal>),
    /// An atom the carry does not keep: evaluate every position instead.
    Unsupported,
}

impl TimedCarry {
    /// The state a [`Self::restore`] puts back, in time that does not grow
    /// with the trace.
    pub fn mark(&self) -> TimedCarryMark {
        TimedCarryMark {
            state: match &self.state {
                State::Fresh => Mark::Fresh,
                State::Disabled => Mark::Disabled,
                State::Active(carried) => Mark::Active {
                    len: carried.len,
                    stable: carried.stable,
                    atoms: carried.atoms,
                    lasts: carried.lasts.clone(),
                    scans: carried.scans.clone(),
                    scanned_at: carried.scanned_at,
                },
            },
            validated: self.validated,
            stamps: self.stamps.len(),
            origin_captures: self.origin_captures.len(),
            breaches: self
                .breaches
                .is_some()
                .then(|| (self.each.cursor, self.each.positions())),
        }
    }

    /// Read on for every breach of the clause from here (FR-643 "Later
    /// breaches"): the next call reads the trace again from its start, each
    /// violated or undefined activation is noted and dropped, and the call
    /// goes on to the next. The stamps stay held.
    #[implements("FR-643-AC-18")]
    pub fn read_breaches(&mut self) {
        self.state = State::Fresh;
        self.each = EachCarry::default();
        self.breaches = Some(Breaches::default());
    }

    /// [`Self::read_breaches`] for a trace whose first `read` positions have
    /// been read, leaving the activations at `open` undecided.
    #[implements("FR-643-AC-19")]
    pub fn resume_breaches(&mut self, read: usize, open: Vec<usize>) {
        self.read_breaches();
        self.each.cursor = read;
        self.each.reopened = open;
    }

    /// Whether every breach is read for.
    pub fn reads_breaches(&self) -> bool {
        self.breaches.is_some()
    }

    /// The positions of the activations no position has decided yet.
    pub fn open_activations(&self) -> Vec<usize> {
        self.each.positions()
    }

    /// The next absolute position at which another activation can start.
    pub fn activation_cursor(&self) -> usize {
        self.each.cursor
    }

    /// The positions the latest call found violated, ascending; the next call
    /// starts with none.
    pub fn take_violated(&mut self) -> Vec<u64> {
        let mut violated = self
            .breaches
            .as_mut()
            .map(|breaches| std::mem::take(&mut breaches.violated))
            .unwrap_or_default();
        violated.sort_unstable();
        violated
    }

    /// Note the `outcome` that decided the activation at `position` when it is
    /// a breach every one of which is read for; any other is handed back.
    pub(in crate::temporal) fn note_breach(
        &mut self,
        position: usize,
        outcome: TemporalOutcome,
    ) -> Option<TemporalOutcome> {
        let Some(breaches) = self.breaches.as_mut() else {
            return Some(outcome);
        };
        match outcome {
            TemporalOutcome::Violated { .. } => {
                breaches
                    .violated
                    .push(u64::try_from(position).unwrap_or(u64::MAX));
                None
            }
            TemporalOutcome::Undefined(undefined) => {
                if breaches.undefined.as_ref().is_none_or(|(_, held)| undefined.at.index() < held.at.index()) {
                    let activation = u64::try_from(position).unwrap_or(u64::MAX);
                    breaches.undefined = Some((activation, undefined));
                }
                None
            }
            other => Some(other),
        }
    }

    /// The undefined value the call read, once.
    pub(in crate::temporal) fn take_undefined(&mut self) -> Option<UndefinedEvaluation> {
        let breaches = self.breaches.as_mut()?;
        let read = breaches.undefined.take();
        breaches.reported_undefined = read.as_ref().map(|(activation, undefined)| {
            (undefined.at.index(), *activation)
        });
        read.map(|(_, undefined)| undefined)
    }

    /// The absolute position of the activation that read the named undefined value.
    pub fn undefined_activation(&self, at: u64) -> Option<u64> {
        self.breaches.as_ref()?.reported_undefined
            .filter(|(position, _)| *position == at).map(|(_, activation)| activation)
    }

    /// The fixed capture values held independently of the retained stamp suffix.
    pub fn origin_captures(&self) -> &[filament_exact::Value] {
        &self.origin_captures
    }

    /// Restore or return the captures fixed by the original activation.
    pub fn restore_origin_captures(&mut self, captures: Vec<filament_exact::Value>) {
        self.origin_captures = captures;
    }

    pub(in crate::temporal) fn take_origin_captures(&mut self) -> Vec<filament_exact::Value> {
        std::mem::take(&mut self.origin_captures)
    }

    /// The stamps the carry holds: the next call is given the stamps after
    /// them.
    pub fn stamp_count(&self) -> usize {
        self.stamp_base.saturating_add(self.stamps.len())
    }

    /// The absolute index of the first retained stamp.
    pub fn position_base(&self) -> usize {
        self.stamp_base
    }

    /// Recover the retained suffix origin of a monitor checkpoint before its
    /// surviving stamps are copied in.
    pub fn restore_origin(&mut self, base: usize, stamp: Rational) {
        self.stamp_base = base;
        self.origin_stamp = Some(stamp);
    }

    pub(in crate::temporal) fn origin_stamp(&self) -> Option<&Rational> {
        self.origin_stamp.as_ref()
    }

    /// The earliest stamp needed by the active tables, or the next anchor.
    pub fn required_base(&self) -> usize {
        if !self.reads_breaches() {
            return 0;
        }
        if self
            .each
            .open
            .values()
            .any(|activation| matches!(activation.state, State::Disabled))
        {
            return 0;
        }
        let open = self
            .each
            .open
            .values()
            .map(|activation| activation.from)
            .min();
        // A reopened activation has not been inspected for past operators yet.
        if !self.each.reopened.is_empty() {
            return 0;
        }
        open.unwrap_or(self.each.cursor)
    }

    /// Forget committed stamps no currently carried activation can read.
    pub fn forget_before(&mut self, first: usize) {
        let first = first
            .min(self.required_base())
            .min(self.stamp_count().saturating_sub(1));
        let drop = first.saturating_sub(self.stamp_base);
        if drop == 0 {
            return;
        }
        let mut expired = self.stamps.drain(..drop);
        if self.stamp_base == 0 {
            self.origin_stamp = expired.next();
        }
        self.stamp_base = first;
        self.validated = self.validated.saturating_sub(drop);
    }

    /// Forget every stamp and value: the trace the carry followed is gone.
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Put back the state `mark` was taken of. A value computed since is
    /// dropped: it may rest on positions the restored trace no longer has.
    pub fn restore(&mut self, mark: TimedCarryMark) {
        self.validated = mark.validated;
        self.stamps.truncate(mark.stamps);
        self.origin_captures.truncate(mark.origin_captures);
        // A refused call is rare: the next one steps the trace again, or
        // builds the tables of the activations left open again.
        self.each = EachCarry::default();
        self.breaches = mark.breaches.map(|(cursor, open)| {
            self.each.cursor = cursor;
            self.each.reopened = open;
            Breaches::default()
        });
        self.state = match (mark.state, std::mem::take(&mut self.state)) {
            (Mark::Disabled, _) => State::Disabled,
            (
                Mark::Active {
                    len,
                    stable,
                    atoms,
                    lasts,
                    scans,
                    scanned_at,
                },
                State::Active(mut carried),
            ) => {
                for row in &mut carried.rows {
                    row.truncate(len);
                }
                carried.len = len;
                carried.stable = stable;
                carried.atoms = atoms;
                carried.lasts = lasts;
                carried.scans = scans;
                carried.scanned_at = scanned_at;
                State::Active(carried)
            }
            _ => State::Fresh,
        };
    }

    /// The carry of the one activation of `formula` at `position`.
    pub(in crate::temporal) fn activation(formula: &CheckedFormula, position: usize) -> Self {
        let past = formula.nodes().iter().any(|node| {
            matches!(
                node,
                FormulaNode::Unary {
                    operator: UnaryTemporal::Once | UnaryTemporal::Historically,
                    ..
                } | FormulaNode::Binary {
                    operator: BinaryTemporal::Since | BinaryTemporal::Triggered,
                    ..
                }
            )
        });
        Self {
            from: if past { 0 } else { position },
            of_activation: true,
            ..Self::default()
        }
    }

    /// [`Self::activation`] of the operand of `formula`'s root.
    pub(in crate::temporal) fn operand_activation(
        formula: &CheckedFormula,
        position: usize,
    ) -> Self {
        Self {
            of_operand: true,
            ..Self::activation(formula, position)
        }
    }

    /// The node the carry values.
    fn target(&self, formula: &CheckedFormula) -> usize {
        match formula.nodes().get(formula.root().index()) {
            Some(FormulaNode::Unary { operand, .. }) if self.of_operand => operand.index(),
            _ => formula.root().index(),
        }
    }

    /// Whether the carry can serve `trace`: a finite prefix.
    fn serves(&self, trace: &TimedTrace) -> bool {
        trace.looping.is_none() && trace.locked.is_none() && !matches!(self.state, State::Disabled)
    }

    /// Add `new` to the stamps held, check the ones not checked yet, and hand
    /// the stamps to the trace of this call; [`Self::take_back`] returns them.
    /// A refusal leaves the stamps as they were.
    pub(super) fn check_out(
        &mut self,
        new: Vec<Rational>,
        ctx: &EvalContext<'_>,
    ) -> Result<Vec<Rational>, TemporalRefusal> {
        let before = self.stamps.len();
        let allocation = |count: usize| {
            TemporalRefusal::Encoding(fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                requested: count.saturating_mul(std::mem::size_of::<Rational>()),
            })
        };
        self.stamps
            .try_reserve(new.len())
            .map_err(|_| allocation(new.len()))?;
        self.stamps.extend(new);
        let numbers = Numbers::of(ctx);
        let checked = validate_stamps_from(&self.stamps, self.validated, &numbers)
            .map_err(|stop| crate::temporal::visit::refusal(ctx, stop));
        match checked {
            Ok(None) => {
                self.validated = self.stamps.len();
                Ok(std::mem::take(&mut self.stamps))
            }
            Ok(Some(refusal)) => {
                self.stamps.truncate(before);
                Err(refusal)
            }
            Err(refusal) => {
                self.stamps.truncate(before);
                Err(refusal)
            }
        }
    }

    /// Take the stamps of a finished call's trace back, so the next call is
    /// given only the stamps after them.
    pub fn take_back(&mut self, trace: TimedTrace) {
        self.stamps = trace.stamps;
    }

    /// Take the stamps of a refused call's trace back, keeping the first
    /// `count`.
    pub(super) fn take_back_to(&mut self, mut stamps: Vec<Rational>, count: usize) {
        let count = count.saturating_sub(self.stamp_base);
        stamps.truncate(count);
        self.validated = self.validated.min(count);
        self.stamps = stamps;
    }

    /// [`super::evaluate_formula_at`] over a finite trace, reading and valuing
    /// only the positions the earlier calls left open. The letters of the
    /// first `read` positions are read; a later position has a stamp and no
    /// value yet, so it settles only what the stamps alone settle.
    #[implements("FR-820-AC-5")]
    pub(in crate::temporal) fn evaluate<L: TemporalLetters>(
        &mut self,
        formula: &CheckedFormula,
        trace: &TimedTrace,
        (position, read): (TemporalPosition, usize),
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TemporalOutcome, TemporalRefusal> {
        let target = self.target(formula);
        if !self.serves(trace) {
            return super::evaluate_node_at(formula, target, trace, position, letters, ctx);
        }
        let Some(stamps) = self
            .from
            .checked_sub(trace.base)
            .and_then(|from| trace.stamps.get(from..))
        else {
            return Err(PositionRefusal::OutsideTrace { position }.into());
        };
        let len = stamps.len();
        let at = usize::try_from(position.index())
            .ok()
            .and_then(|at| at.checked_sub(self.from))
            .filter(|at| *at < len)
            .ok_or(PositionRefusal::OutsideTrace { position })?;
        // A future-only activation has no table rows before its own position.
        let storage = match super::prepare::reserve_table(formula.nodes().len(), len, ctx) {
            Ok(leases) => leases,
            Err(stop) => return outcome_of(stop),
        };
        let mut carried = match std::mem::take(&mut self.state) {
            State::Active(carried)
                if carried.len <= len && carried.rows.len() == formula.nodes().len() =>
            {
                carried
            }
            _ => Box::new(Carried::new(formula.nodes().len())),
        };
        let of_activation = self.of_activation;
        match Self::evaluate_carried(
            &mut carried,
            formula,
            (stamps, trace.through.as_ref(), self.from, trace.base == 0),
            (
                position,
                at,
                read.saturating_sub(self.from).min(len),
                of_activation,
            ),
            target,
            letters,
            ctx,
        ) {
            Exit::Done(outcome) => {
                self.state = State::Active(carried);
                outcome
            }
            Exit::Unsupported => {
                if trace.base != 0 {
                    return outcome_of(broken("timed-prefix-retained-for-fallback"));
                }
                // The full evaluation reserves its own table.
                drop(storage);
                self.state = State::Disabled;
                super::evaluate_node_at(formula, target, trace, position, letters, ctx)
            }
        }
    }

    fn evaluate_carried<L: TemporalLetters>(
        carried: &mut Carried,
        formula: &CheckedFormula,
        (stamps, through, base, full_prefix): (&[Rational], Option<&Rational>, usize, bool),
        (position, at, read, of_activation): (TemporalPosition, usize, usize, bool),
        target: usize,
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Exit {
        let len = stamps.len();
        for row in &mut carried.rows {
            let more = len.saturating_sub(row.len());
            if row.try_reserve(more).is_err() {
                return Exit::Done(Err(TemporalRefusal::Encoding(
                    fsl_foundation::diagnostic::EncodingRefusal::Allocation {
                        requested: more.saturating_mul(std::mem::size_of::<Tri>()),
                    },
                )));
            }
            row.resize(len, Tri::Unknown);
        }
        carried.len = len;
        match Self::read_new_atoms(carried, formula, (base, read, full_prefix), letters, ctx) {
            Ok(Atoms::Read) => {}
            // An activation is read from its own position in order, so the
            // first atom with no value met here is the one that decides it.
            Ok(Atoms::Undefined(undefined)) if of_activation => {
                return Exit::Done(Ok(TemporalOutcome::Undefined(undefined)));
            }
            Ok(Atoms::Undefined(_) | Atoms::Unsupported) => return Exit::Unsupported,
            Err(stop) => return Exit::Done(outcome_of(stop)),
        }
        if let Some(temporal) = shallow(formula, target) {
            let mut evaluator = Evaluator {
                stamps,
                tail: None,
                trace_through: through,
                ctx,
                values: std::mem::take(&mut carried.rows),
                derived: Vec::new(),
            };
            let solved = Self::scan(
                carried,
                formula,
                target,
                &mut evaluator,
                &temporal,
                (at, read),
            );
            carried.rows = std::mem::take(&mut evaluator.values);
            return Exit::Done(match solved {
                Ok(value) => Ok(outcome(value, position)),
                Err(stop) => outcome_of(stop),
            });
        }
        let derived = derived_nodes(formula);
        let valued = valued_nodes(formula, target);
        let from = carried.stable;
        let mut evaluator = Evaluator {
            stamps,
            tail: None,
            trace_through: through,
            ctx,
            values: std::mem::take(&mut carried.rows),
            derived,
        };
        let solved = Self::solve(&valued, &mut evaluator, &carried.lasts, from)
            .and_then(|()| evaluator.value(target, at));
        carried.rows = std::mem::take(&mut evaluator.values);
        let derived = std::mem::take(&mut evaluator.derived);
        match solved {
            Ok(value) => {
                Self::advance_stable(carried, &valued, &derived, len);
                Exit::Done(Ok(outcome(value, position)))
            }
            Err(stop) => Exit::Done(outcome_of(stop)),
        }
    }

    /// Read the atoms of the positions before `len` not read yet.
    fn read_new_atoms<L: TemporalLetters>(
        carried: &mut Carried,
        formula: &CheckedFormula,
        (base, len, full_prefix): (usize, usize, bool),
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Result<Atoms, Stop> {
        let atoms: Vec<usize> = atom_indices(formula).collect();
        while carried.atoms < len {
            let position = carried.atoms;
            let at = TemporalPosition::new(
                u64::try_from(base.saturating_add(position))
                    .map_err(|_| broken("position-in-u64"))?,
            );
            match crate::temporal::letters::enter_position(letters, at, ctx) {
                Ok(()) => {}
                Err(LetterStop::PopulationRefused { .. }) if full_prefix => {
                    return Ok(Atoms::Unsupported)
                }
                Err(LetterStop::PopulationRefused { at, refusal }) => {
                    return Err(Stop::Refused(TemporalRefusal::PopulationRefused {
                        at,
                        refusal,
                    }));
                }
                Err(LetterStop::Refused) => {
                    return Err(Stop::Refused(TemporalRefusal::ConditionRefused { at }))
                }
                Err(stop) => return Err(stop.into()),
            }
            for atom in &atoms {
                crate::temporal::visit::visit(ctx)?;
                let id = formula
                    .node_id(*atom)
                    .ok_or_else(|| broken("atom-has-node-id"))?;
                let value = match letters.atom(id, at, ctx)? {
                    AtomReading::True => Tri::True,
                    AtomReading::False => Tri::False,
                    AtomReading::Undefined(cause) => {
                        return Ok(Atoms::Undefined(UndefinedEvaluation { at, cause }));
                    }
                };
                let slot = carried
                    .rows
                    .get_mut(*atom)
                    .and_then(|row| row.get_mut(position))
                    .ok_or_else(|| broken("atom-slot-allocated"))?;
                *slot = value;
            }
            carried.atoms += 1;
        }
        Ok(Atoms::Read)
    }

    /// The value at `at` of a formula whose temporal operators, `temporal`,
    /// each read operands that hold none: each operator's scan resumes where
    /// it stopped, so a call reads the positions it has not seen.
    fn scan(
        carried: &mut Carried,
        formula: &CheckedFormula,
        target: usize,
        evaluator: &mut Evaluator<'_, '_>,
        temporal: &[bool],
        (at, read): (usize, usize),
    ) -> Result<Tri, Stop> {
        if carried.scanned_at != at {
            carried.scans.fill(Scan::default());
            carried.scanned_at = at;
        }
        let holds_temporal =
            |index: usize| temporal.get(index).copied().unwrap_or(false);
        let valued = valued_nodes(formula, target);
        // The connectives under the operators, at the positions not valued.
        for (index, node) in valued.iter().copied() {
            if matches!(node, FormulaNode::Holds) || holds_temporal(index) {
                continue;
            }
            for position in carried.stable..read {
                let value = evaluator.node(node, position)?;
                evaluator.set(index, position, value)?;
            }
        }
        carried.stable = carried.stable.max(read);
        for (index, node) in valued {
            if !holds_temporal(index) {
                continue;
            }
            let (window, guard, witness, dual) = match node {
                FormulaNode::Unary {
                    operator,
                    interval,
                    operand,
                } => (
                    Window::of(interval.as_ref())?,
                    None,
                    operand.index(),
                    matches!(operator, UnaryTemporal::Always),
                ),
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right,
                } => (
                    Window::of(interval.as_ref())?,
                    Some(left.index()),
                    right.index(),
                    matches!(operator, BinaryTemporal::Release),
                ),
                // A connective over an operator is valued at `at` only.
                _ => {
                    let value = evaluator.node(node, at)?;
                    evaluator.set(index, at, value)?;
                    continue;
                }
            };
            let slot = carried
                .scans
                .get_mut(index)
                .ok_or_else(|| broken("scan-slot-allocated"))?;
            let value =
                evaluator.resume(slot, (at, read), window, (guard, witness, dual))?;
            evaluator.set(index, at, value)?;
        }
        evaluator.value(target, at)
    }

    /// Value every stored node at the positions from `from`, operands first,
    /// and read each derived node's operand over the same positions.
    fn solve(
        valued: &[(usize, &FormulaNode)],
        evaluator: &mut Evaluator<'_, '_>,
        lasts: &[Last],
        from: usize,
    ) -> Result<(), Stop> {
        let len = evaluator.stamps.len();
        for (index, node) in valued.iter().copied() {
            if matches!(node, FormulaNode::Holds) {
                continue;
            }
            if let Some(Some(derived)) = evaluator.derived.get(index).copied() {
                let mut last = lasts.get(derived.operand).copied().unwrap_or_default();
                let row = evaluator
                    .values
                    .get(derived.operand)
                    .ok_or_else(|| broken("derived-operand-stored"))?;
                for (position, value) in row.iter().enumerate().skip(from).take(len) {
                    last.note(position, *value);
                }
                if let Some(Some(slot)) = evaluator.derived.get_mut(index) {
                    slot.last = last;
                }
                continue;
            }
            if let Some((guard, witness, dual)) = unbounded_future(node) {
                evaluator.backwards(index, (from, len), (guard, witness, dual))?;
                continue;
            }
            for position in from..len {
                let value = evaluator.node(node, position)?;
                evaluator.set(index, position, value)?;
            }
        }
        Ok(())
    }

    /// Move the stable prefix past every position at which no stored node is
    /// `Unknown`, keeping the last known values of the derived nodes'
    /// operands over it.
    fn advance_stable(
        carried: &mut Carried,
        valued: &[(usize, &FormulaNode)],
        derived: &[Option<Derived>],
        len: usize,
    ) {
        let stored: Vec<usize> = valued
            .iter()
            .map(|(index, _)| *index)
            .filter(|index| !matches!(derived.get(*index), Some(Some(_))))
            .collect();
        let mut stable = carried.stable;
        while stable < len
            && stored.iter().all(|index| {
                carried
                    .rows
                    .get(*index)
                    .and_then(|row| row.get(stable))
                    .is_some_and(|value| *value != Tri::Unknown)
            })
        {
            stable += 1;
        }
        for operand in derived.iter().flatten().map(|derived| derived.operand) {
            if let (Some(row), Some(last)) =
                (carried.rows.get(operand), carried.lasts.get_mut(operand))
            {
                for position in carried.stable..stable {
                    if let Some(value) = row.get(position) {
                        last.note(position, *value);
                    }
                }
            }
        }
        carried.stable = stable;
    }
}

/// The operands of an unbounded future operator, and whether it is the dual.
fn unbounded_future(node: &FormulaNode) -> Option<(Option<usize>, usize, bool)> {
    match node {
        FormulaNode::Unary {
            operator: operator @ (UnaryTemporal::Eventually | UnaryTemporal::Always),
            interval: None,
            operand,
        } => Some((
            None,
            operand.index(),
            matches!(operator, UnaryTemporal::Always),
        )),
        FormulaNode::Binary {
            operator: operator @ (BinaryTemporal::Until | BinaryTemporal::Release),
            interval: None,
            left,
            right,
        } => Some((
            Some(left.index()),
            right.index(),
            matches!(operator, BinaryTemporal::Release),
        )),
        _ => None,
    }
}

/// The nodes a reading of the node `target`, the root or its operand, values,
/// operands first: every node but a root above it.
fn valued_nodes(formula: &CheckedFormula, target: usize) -> Vec<(usize, &FormulaNode)> {
    let root = formula.root().index();
    formula
        .nodes()
        .iter()
        .enumerate()
        .rev()
        .filter(|(index, _)| *index != root || root == target)
        .collect()
}

/// Which nodes hold a temporal operator, for a reading of `target` whose
/// temporal operators are all future ones over operands that hold none; `None`
/// for every other.
fn shallow(formula: &CheckedFormula, target: usize) -> Option<Vec<bool>> {
    let mut temporal = vec![false; formula.nodes().len()];
    for (index, node) in valued_nodes(formula, target) {
        let below = |operand: usize| temporal.get(operand).copied().unwrap_or(false);
        let holds = match node {
            FormulaNode::Constant(_) | FormulaNode::Holds | FormulaNode::Aggregate => false,
            FormulaNode::Not(operand) => below(operand.index()),
            FormulaNode::And(left, right)
            | FormulaNode::Or(left, right)
            | FormulaNode::Implies(left, right) => below(left.index()) || below(right.index()),
            FormulaNode::Unary {
                operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                operand,
                ..
            } if !below(operand.index()) => true,
            FormulaNode::Binary {
                operator: BinaryTemporal::Until | BinaryTemporal::Release,
                left,
                right,
                ..
            } if !below(left.index()) && !below(right.index()) => true,
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => return None,
        };
        *temporal.get_mut(index)? = holds;
    }
    Some(temporal)
}

fn outcome(value: Tri, at: TemporalPosition) -> TemporalOutcome {
    match value {
        Tri::False => TemporalOutcome::Violated { at },
        Tri::True => TemporalOutcome::Holds,
        Tri::Unknown => TemporalOutcome::Pending,
    }
}

impl Evaluator<'_, '_> {
    fn set(&mut self, node: usize, position: usize, value: Tri) -> Result<(), Stop> {
        let slot = self
            .values
            .get_mut(node)
            .and_then(|values| values.get_mut(position))
            .ok_or_else(|| broken("node-slot-allocated"))?;
        *slot = value;
        Ok(())
    }

    /// Value the unbounded future operator `node` at the positions
    /// `from..len` in one pass from the last: its value at a position follows
    /// from its operands there and its value at the next, `Unknown` past the
    /// trace.
    fn backwards(
        &mut self,
        node: usize,
        (from, len): (usize, usize),
        (guard, witness, dual): (Option<usize>, usize, bool),
    ) -> Result<(), Stop> {
        let mut next = Tri::Unknown;
        for position in (from..len).rev() {
            self.dispatch()?;
            let held = match guard {
                Some(guard) => self.value(guard, position)?.flip(dual),
                None => Tri::True,
            };
            next = self.value(witness, position)?.flip(dual).max(held.min(next));
            self.set(node, position, next.flip(dual))?;
        }
        Ok(())
    }

    /// The value at `at` of a future operator, its scan resumed from where it
    /// stopped. A position past the first `read` has a stamp and no value: it
    /// can close the window and no more.
    fn resume(
        &mut self,
        scan: &mut Scan,
        (at, read): (usize, usize),
        window: Window<'_>,
        (guard, witness, dual): (Option<usize>, usize, bool),
    ) -> Result<Tri, Stop> {
        let here = self.stamp(at)?;
        let len = self.stamps.len();
        let decided = |scan: &Scan| scan.closed || scan.acc == Tri::True || scan.held == Tri::False;
        let mut position = scan.next.max(at);
        while !decided(scan) && position < len {
            self.dispatch()?;
            let offset = self.difference(position, here, true)?;
            if !self.reaches(window, &offset)? {
                scan.closed = true;
                break;
            }
            if position >= read {
                break;
            }
            if self.within_lower(window, &offset)? {
                let found = self.value(witness, position)?.flip(dual);
                scan.acc = scan.acc.max(found.min(scan.held));
            }
            if let Some(guard) = guard {
                scan.held = scan.held.min(self.value(guard, position)?.flip(dual));
            }
            position += 1;
            scan.next = position;
        }
        if decided(scan) {
            return Ok(scan.acc.flip(dual));
        }
        // What the trace does not show yet: a position without its value, or
        // one after the last.
        let mut open = position < len;
        if !open {
            let last = len
                .checked_sub(1)
                .ok_or_else(|| broken("trace-not-empty"))?;
            let last = self.difference(last, here, true)?;
            let complete = match self.trace_through {
                Some(through) => {
                    let remaining = self.number(|numbers| numbers.sub(through, here))?;
                    self.complete_by(window, &remaining)?
                }
                None => false,
            };
            open = self.reaches(window, &last)? && !complete;
        }
        let acc = if open {
            scan.acc.max(scan.held.min(Tri::Unknown))
        } else {
            scan.acc
        };
        Ok(acc.flip(dual))
    }
}

/// The nodes read from their operand's last known values: an unbounded
/// `eventually` or `always` over a node the evaluator stores.
fn derived_nodes(formula: &CheckedFormula) -> Vec<Option<Derived>> {
    let nodes = formula.nodes();
    nodes
        .iter()
        .map(|node| match node {
            FormulaNode::Unary {
                operator: operator @ (UnaryTemporal::Eventually | UnaryTemporal::Always),
                interval: None,
                operand,
            } if !matches!(
                nodes.get(operand.index()),
                Some(FormulaNode::Unary {
                    operator: UnaryTemporal::Eventually | UnaryTemporal::Always,
                    interval: None,
                    ..
                })
            ) =>
            {
                Some(Derived {
                    always: matches!(operator, UnaryTemporal::Always),
                    operand: operand.index(),
                    last: Last::default(),
                })
            }
            _ => None,
        })
        .collect()
}
