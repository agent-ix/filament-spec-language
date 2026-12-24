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
    CheckedFormula, FormulaNode, UnaryTemporal,
};
use ix_trace_rs::implements;

use super::{
    atom_indices, broken, outcome_of, validate_stamps_from, Evaluator, Stop, TimedTrace, Tri,
};
use filament_exact::Rational;

use crate::context::EvalContext;
use crate::temporal::letters::{AtomReading, LetterStop, TemporalLetters};
use crate::temporal::numbers::Numbers;
use crate::temporal::outcome::{TemporalOutcome, TemporalRefusal};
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
    /// The stamps checked to be non-negative and in order.
    validated: usize,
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
    /// The operand of an unbounded `always` root, whose `False` positions are
    /// the clause's breaches, and the position the root is activated at.
    breach: Option<(usize, usize)>,
    /// The positions below it hold no breach not yet handed out.
    breach_cursor: usize,
}

impl Carried {
    fn new(nodes: usize) -> Self {
        Self {
            rows: vec![Vec::new(); nodes],
            len: 0,
            stable: 0,
            atoms: 0,
            lasts: vec![Last::default(); nodes],
            breach: None,
            breach_cursor: 0,
        }
    }
}

/// What [`TimedCarry::restore`] puts back.
#[derive(Debug)]
pub struct TimedCarryMark(Mark, usize, usize);

#[derive(Debug)]
enum Mark {
    Fresh,
    Disabled,
    Active {
        len: usize,
        stable: usize,
        atoms: usize,
        lasts: Vec<Last>,
        breach_cursor: usize,
    },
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
        TimedCarryMark(
            match &self.state {
                State::Fresh => Mark::Fresh,
                State::Disabled => Mark::Disabled,
                State::Active(carried) => Mark::Active {
                    len: carried.len,
                    stable: carried.stable,
                    atoms: carried.atoms,
                    lasts: carried.lasts.clone(),
                    breach_cursor: carried.breach_cursor,
                },
            },
            self.validated,
            self.stamps.len(),
        )
    }

    /// The stamps the carry holds: the next call is given the stamps after
    /// them.
    pub fn stamp_count(&self) -> usize {
        self.stamps.len()
    }

    /// Forget every stamp and value: the trace the carry followed is gone.
    pub fn reset(&mut self) {
        *self = Self::default();
    }

    /// Put back the state `mark` was taken of. A value computed since is
    /// dropped: it may rest on positions the restored trace no longer has.
    pub fn restore(&mut self, mark: TimedCarryMark) {
        self.validated = mark.1;
        self.stamps.truncate(mark.2);
        self.state = match (mark.0, std::mem::take(&mut self.state)) {
            (Mark::Disabled, _) => State::Disabled,
            (
                Mark::Active {
                    len,
                    stable,
                    atoms,
                    lasts,
                    breach_cursor,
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
                carried.breach_cursor = breach_cursor;
                State::Active(carried)
            }
            _ => State::Fresh,
        };
    }

    /// The next breach of an unbounded `always` root after `floor`: the least
    /// position past `floor` (or past the activation) at which the root's
    /// operand is `False`, once every position before it has a value. A
    /// `False` is final, so the breach never moves. `None` when the root is
    /// not such an `always`, or no breach is known yet.
    #[implements("FR-643-AC-16")]
    pub fn next_breach(&mut self, floor: Option<u64>) -> Option<u64> {
        let State::Active(carried) = &mut self.state else {
            return None;
        };
        let (operand, origin) = carried.breach?;
        let row = carried.rows.get(operand)?;
        let from = floor
            .and_then(|floor| usize::try_from(floor).ok())
            .map_or(origin, |floor| floor.saturating_add(1))
            .max(origin)
            .max(carried.breach_cursor);
        for (position, value) in row.iter().enumerate().take(carried.len).skip(from) {
            match value {
                Tri::False => {
                    carried.breach_cursor = position + 1;
                    return u64::try_from(position).ok();
                }
                Tri::Unknown => {
                    carried.breach_cursor = position;
                    return None;
                }
                Tri::True => {}
            }
        }
        carried.breach_cursor = carried.len.max(carried.breach_cursor);
        None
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
        stamps.truncate(count);
        self.validated = self.validated.min(count);
        self.stamps = stamps;
    }

    /// [`super::evaluate_formula_at`] over a finite trace, reading and valuing
    /// only the positions the earlier calls left open.
    #[implements("FR-820-AC-5")]
    pub(super) fn evaluate<L: TemporalLetters>(
        &mut self,
        formula: &CheckedFormula,
        trace: &TimedTrace,
        position: TemporalPosition,
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Result<TemporalOutcome, TemporalRefusal> {
        if !self.serves(trace) {
            return super::evaluate_formula_at(formula, trace, position, letters, ctx, false);
        }
        let len = trace.stamps.len();
        let at = usize::try_from(position.index())
            .ok()
            .filter(|at| *at < len)
            .ok_or(PositionRefusal::OutsideTrace { position })?;
        // The call is charged for the whole table it reads from, though the rows
        // of the settled prefix are kept and not valued again.
        let storage = match super::prepare::reserve_table(formula.nodes().len(), len, ctx) {
            Ok(leases) => leases,
            Err(stop) => return outcome_of(stop),
        };
        let mut carried = match std::mem::take(&mut self.state) {
            State::Active(carried) if carried.len <= len => carried,
            _ => Box::new(Carried::new(formula.nodes().len())),
        };
        if carried.rows.len() != formula.nodes().len() {
            carried = Box::new(Carried::new(formula.nodes().len()));
        }
        match Self::evaluate_carried(&mut carried, formula, trace, (position, at), letters, ctx) {
            Exit::Done(outcome) => {
                self.state = State::Active(carried);
                outcome
            }
            Exit::Unsupported => {
                // The full evaluation reserves its own table.
                drop(storage);
                self.state = State::Disabled;
                super::evaluate_formula_at(formula, trace, position, letters, ctx, false)
            }
        }
    }

    fn evaluate_carried<L: TemporalLetters>(
        carried: &mut Carried,
        formula: &CheckedFormula,
        trace: &TimedTrace,
        (position, at): (TemporalPosition, usize),
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Exit {
        let len = trace.stamps.len();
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
        carried.breach = match formula.nodes().get(formula.root().index()) {
            Some(FormulaNode::Unary {
                operator: UnaryTemporal::Always,
                interval: None,
                operand,
            }) => Some((operand.index(), at)),
            _ => None,
        };
        match Self::read_new_atoms(carried, formula, len, letters, ctx) {
            Ok(true) => {}
            Ok(false) => return Exit::Unsupported,
            Err(stop) => return Exit::Done(outcome_of(stop)),
        }
        let derived = derived_nodes(formula);
        let from = carried.stable;
        let mut evaluator = Evaluator {
            stamps: trace.stamps.as_slice(),
            tail: None,
            trace_through: trace.through.as_ref(),
            ctx,
            values: std::mem::take(&mut carried.rows),
            derived,
        };
        let solved = Self::solve(formula, &mut evaluator, &carried.lasts, from)
            .and_then(|()| evaluator.value(formula.root().index(), at));
        carried.rows = std::mem::take(&mut evaluator.values);
        let derived = std::mem::take(&mut evaluator.derived);
        match solved {
            Ok(value) => {
                Self::advance_stable(carried, formula, &derived, len);
                Exit::Done(Ok(match value {
                    Tri::False => TemporalOutcome::Violated { at: position },
                    Tri::True => TemporalOutcome::Holds,
                    Tri::Unknown => TemporalOutcome::Pending,
                }))
            }
            Err(stop) => Exit::Done(outcome_of(stop)),
        }
    }

    /// Read the atoms of every position not read yet. `Ok(false)` when an
    /// atom there has no value or the position is refused: the carry keeps
    /// values, not the reasons a value is missing.
    fn read_new_atoms<L: TemporalLetters>(
        carried: &mut Carried,
        formula: &CheckedFormula,
        len: usize,
        letters: &mut L,
        ctx: &mut EvalContext<'_>,
    ) -> Result<bool, Stop> {
        let atoms: Vec<usize> = atom_indices(formula).collect();
        while carried.atoms < len {
            let position = carried.atoms;
            let at = TemporalPosition::new(
                u64::try_from(position).map_err(|_| broken("position-in-u64"))?,
            );
            match crate::temporal::letters::enter_position(letters, at, ctx) {
                Ok(()) => {}
                Err(LetterStop::PopulationRefused { .. }) => return Ok(false),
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
                    AtomReading::Undefined(_) => return Ok(false),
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
        Ok(true)
    }

    /// Value every stored node at the positions from `from`, operands first,
    /// and read each derived node's operand over the same positions.
    fn solve(
        formula: &CheckedFormula,
        evaluator: &mut Evaluator<'_, '_>,
        lasts: &[Last],
        from: usize,
    ) -> Result<(), Stop> {
        let len = evaluator.stamps.len();
        for (index, node) in formula.nodes().iter().enumerate().rev() {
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
            for position in from..len {
                let value = evaluator.node(node, position)?;
                let slot = evaluator
                    .values
                    .get_mut(index)
                    .and_then(|values| values.get_mut(position))
                    .ok_or_else(|| broken("node-slot-allocated"))?;
                *slot = value;
            }
        }
        Ok(())
    }

    /// Move the stable prefix past every position at which no stored node is
    /// `Unknown`, keeping the last known values of the derived nodes'
    /// operands over it.
    fn advance_stable(
        carried: &mut Carried,
        formula: &CheckedFormula,
        derived: &[Option<Derived>],
        len: usize,
    ) {
        let stored: Vec<usize> = (0..formula.nodes().len())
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
