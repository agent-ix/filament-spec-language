// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-242 for a TT-2 `BoundedWindow` clause: a claim automaton read at each
//! position's time stamp (ADR-026 EZ-9). Under a dense source the product
//! reads the stamp from one added horizon clock `h`, reset at position 0 and
//! never again; under a tick source the stamp is the period times the ticks
//! so far (FR-231 "Digital time"), which the automaton state keeps.
//!
//! The clause is read on origin. Each interval operator there is an
//! obligation whose operands are state predicates: `eventually_I φ` is
//! `true until_I φ`, `always_I φ` is `not (true until_I not φ)`, and
//! `p release_I q` is `not (not p until_I not q)`. An obligation is decided
//! as the reference evaluator's future scan decides it, in Kleene logic:
//! at each position with its stamp in `I` the witness, guarded by every
//! earlier `p`, may decide it true; a position past `I`, or a false guard,
//! decides it with what the scan found. An atom outside every interval
//! operator, and a past operator on origin, reads position 0 only. Every
//! atom is read at every position, as the evaluator reads the whole trace:
//! an undefined reading makes the clause undefined there, and one that
//! lacks a window's data makes it unknown and keeps the instance from a
//! `false` verdict. The automaton state is each instance's status of each
//! obligation, and the clause is violated where its value is false.
//!
//! Positions are the subject's steps. A behaviour that stays at a quiescent
//! state reads as the stutter step repeated after positive delays, and
//! under a tick source a terminal state's stutter step is a tick (FR-231),
//! so such a state also takes stutter positions, after which the behaviour
//! is in its idle tail and takes no further step.
//!
//! An interval operator under another temporal operator needs a clock per
//! activation: this automaton refuses such a clause
//! ([`WindowRefusal::NestedWindow`]), and the engine and the checker read
//! it with FR-242's timed claim automaton,
//! [`TimedClaim`](crate::automaton::TimedClaim), instead.
//!
//! The zone search (EN-6, `fsl-engine-zone`) and the zone certificate checker
//! (FR-245, `fsl-replay-certificate-check`) both build this one automaton, so the checker
//! rebuilds what the search read (ADR-018 LA-5).

use std::cmp::Ordering;
use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;

use crate::PlaceConstraint;
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, FormulaNodeId, UnaryTemporal,
};
use filament_exact::{Bounds, Integer, Rational, StorageBudget, StorageLease};
use filament_semantic_value::bound::TimedIntervalError;

use super::timed_claim_funding::{Funding, TimedClaimError};
use crate::policy_budget::Budget;
use filament_semantic_value::bound::TimedInterval;
use filament_walk::drop_children;
use fsl_foundation::walk::{debug_tree, fold, DebugField, DebugNode, Entered, Fold, Kids};
use ix_trace_rs::implements;

/// Why a clause has no TT-2 window automaton.
#[derive(Debug, Eq, PartialEq, thiserror::Error)]
pub enum WindowRefusal {
    /// The clause is not a TT-2 `BoundedWindow` clause, or an operator in it
    /// has no timed interval, or it reads an aggregate.
    #[error("the clause is not a TT-2 bounded window")]
    UnsupportedForm,
    /// An interval operator lies under another temporal operator, which
    /// needs a clock per activation (FR-242).
    #[error("a TT-2 clause nests an interval operator under another")]
    NestedWindow,
    /// A formula node the formula names is not in its arena.
    #[error("the formula names a node outside its arena")]
    FormulaNode,
    /// The FSL bounded-window adapter read broke an invariant.
    #[error("the window automaton broke an invariant: {0:?}")]
    Broken(WindowFault),
    /// A bounded operation of the construction stopped, or the caller
    /// cancelled it.
    #[error("the window construction stopped: {0}")]
    Stopped(#[from] TimedClaimError),
}

/// An invariant of the automaton that a read broke.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WindowFault {
    /// A read named an automaton state the automaton has not reached.
    UnknownState,
    /// A stamp's kind does not fit the source: an absolute stamp under a
    /// tick source, or a relative one under a dense source.
    StampKind,
    /// A read whose atoms never stop, under no state bound, stopped.
    UnboundedReadStopped,
}

/// A boolean combination over a formula's atoms and obligations.
///
/// Its nesting follows the source formula's, so `Drop` walks it from a heap
/// stack.
enum Expr {
    Constant(bool),
    Atom(FormulaNodeId),
    Not(Box<Expr>),
    And(Box<Expr>, Box<Expr>),
    Or(Box<Expr>, Box<Expr>),
    /// An obligation's status, by index.
    Obligation(usize),
}

impl Expr {
    /// Move the expression out of `slot`, leaving a constant behind.
    fn take(slot: &mut Self) -> Self {
        std::mem::replace(slot, Self::Constant(false))
    }
}

impl Drop for Expr {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        drop_children(self, |expr, out| match expr {
            Self::Constant(_) | Self::Atom(_) | Self::Obligation(_) => {}
            Self::Not(inner) => out.push(Self::take(inner)),
            Self::And(left, right) | Self::Or(left, right) => {
                out.push(Self::take(left));
                out.push(Self::take(right));
            }
        });
    }
}

/// The derived form, `Not(And(Atom(FormulaNodeId(0)), Constant(true)))`,
/// written from a heap stack.
impl fmt::Debug for Expr {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        debug_tree(f, self, |expr| match expr {
            Self::Constant(value) => DebugNode::tuple("Constant", [DebugField::Value(value)]),
            Self::Atom(atom) => DebugNode::tuple("Atom", [DebugField::Value(atom)]),
            Self::Obligation(at) => DebugNode::tuple("Obligation", [DebugField::Value(at)]),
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

/// One obligation from origin.
#[derive(Debug)]
enum Obligation {
    /// `left until_I right`.
    Until {
        left: Expr,
        right: Expr,
        interval: Box<TimedInterval>,
    },
    /// A state predicate read at position 0 only: an atom outside every
    /// interval operator, or a past operator on origin.
    Origin(Expr),
}

/// A Kleene truth value, ordered `False < Unknown < True`.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Tri {
    False,
    Unknown,
    True,
}

impl Tri {
    fn of(value: bool) -> Self {
        if value {
            Self::True
        } else {
            Self::False
        }
    }

    fn negate(self) -> Self {
        match self {
            Self::False => Self::True,
            Self::Unknown => Self::Unknown,
            Self::True => Self::False,
        }
    }
}

/// An obligation's status at a position.
#[derive(Clone, Copy, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum Status {
    /// Still open: the scan's value so far and its guard.
    Open { acc: Tri, held: Tri },
    /// Decided.
    Done(Tri),
}

/// One automaton state: whether the behaviour is in its idle tail; under a
/// tick source, the stamp, held at one value past the last interval end;
/// the status of each instance's obligations, instance-major; which
/// instances lacked a window's data; and the first instance whose reading
/// was undefined, if any.
#[derive(Debug)]
pub struct WindowState {
    /// Whether the behaviour is in its idle tail.
    pub tail: bool,
    stamp: Option<Rational>,
    statuses: Vec<Status>,
    insufficient: Vec<bool>,
    undefined: Option<usize>,
}

/// The window monitor's result for an instance at one reached state.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum WindowValue {
    /// The clause's state is false.
    False,
    /// The available prefix has not decided the clause.
    Unknown,
    /// The clause's state is true.
    True,
}

/// An undefined reading: the instance's index, the atom and its cause.
#[derive(Clone, Debug)]
pub struct Undefined<Cause> {
    /// The instance's index.
    pub instance: usize,
    /// The atom read undefined.
    pub atom: FormulaNodeId,
    /// Its cause.
    pub cause: Cause,
}

/// Where a position lies on the time axis.
#[derive(Clone, Copy, Debug)]
pub enum Stamp<'a> {
    /// At this time stamp: a dense source's representative of a piece of
    /// the `h` axis.
    At(&'a Rational),
    /// This much later than the state's own stamp: under a tick source, a
    /// tick step's period, or 0.
    After(&'a Rational),
}

/// What a position reads: its automaton state, or a stop.
pub enum Read<Stop> {
    /// The automaton state.
    State(usize),
    /// The read broke an invariant.
    Fault(WindowFault),
    /// An atom's reading stopped.
    Atom(Stop),
    /// A bounded operation of the read stopped, or the caller cancelled it.
    Stopped(TimedClaimError),
    /// `max_states` automaton states are reached.
    AutomatonStates,
}

/// Why a position's atom gives no reading.
#[derive(Debug, thiserror::Error)]
pub enum WindowAtomStop<Stop> {
    /// The claim has no instance of the index read.
    #[error("window-instance")]
    Instance,
    /// The letters reached no truth value.
    #[error("{0:?}")]
    Letter(Box<Stop>),
}

/// One source-free reading supplied for an atom at a position.
#[derive(Clone, Debug)]
pub enum WindowAtomReading<Cause> {
    /// The atom is true.
    True,
    /// The atom is false.
    False,
    /// The atom lacks required window data and contributes unknown.
    Insufficient,
    /// The atom has an undefined cause owned by the caller.
    Undefined(Cause),
}

/// Convert the caller's atom value into the source-free reading representation.
pub trait IntoWindowAtomReading<Cause> {
    /// Move the caller's reading into this automaton's input vocabulary.
    fn into_window_atom_reading(self) -> WindowAtomReading<Cause>;
}

impl<Cause> IntoWindowAtomReading<Cause> for WindowAtomReading<Cause> {
    fn into_window_atom_reading(self) -> WindowAtomReading<Cause> {
        self
    }
}

impl WindowState {
    /// A copy of this state, its stamp copied under the funding's bounds.
    fn copied(&self, funding: Funding<'_, '_>) -> Result<Self, TimedClaimError> {
        Ok(Self {
            tail: self.tail,
            stamp: self
                .stamp
                .as_ref()
                .map(|stamp| funding.copy_ratio(stamp))
                .transpose()?,
            statuses: funding.copy(&self.statuses)?,
            insufficient: funding.copy(&self.insufficient)?,
            undefined: self.undefined,
        })
    }

    /// The total order that numbers states: tail, stamp, statuses,
    /// insufficient instances, first undefined instance.
    fn order(&self, other: &Self, funding: Funding<'_, '_>) -> Result<Ordering, TimedClaimError> {
        funding.work(1)?;
        let mut order = self.tail.cmp(&other.tail);
        if order.is_eq() {
            order = match (&self.stamp, &other.stamp) {
                (None, None) => Ordering::Equal,
                (None, Some(_)) => Ordering::Less,
                (Some(_), None) => Ordering::Greater,
                (Some(left), Some(right)) => funding.ratio_order(left, right)?,
            };
        }
        if order.is_eq() {
            order = funding.order(&self.statuses, &other.statuses)?;
        }
        if order.is_eq() {
            order = funding.order(&self.insufficient, &other.insufficient)?;
        }
        if order.is_eq() {
            order = self.undefined.cmp(&other.undefined);
        }
        Ok(order)
    }

    /// The bytes this state keeps: itself and the buffers it owns.
    fn retained_bytes(&self) -> usize {
        std::mem::size_of::<Self>()
            .saturating_add(
                self.statuses
                    .capacity()
                    .saturating_mul(std::mem::size_of::<Status>()),
            )
            .saturating_add(self.insufficient.capacity())
    }
}

/// FR-242's TT-2 automaton for one clause, with the states it has reached.
pub struct WindowClaim<Cause> {
    instances: usize,
    /// The clause's value over its obligations.
    root: Expr,
    obligations: Vec<Obligation>,
    /// The formula's atoms, in clause-node order.
    atoms: Vec<FormulaNodeId>,
    /// Every distinct interval end, ascending.
    breakpoints: Vec<Rational>,
    /// Under a tick source, the period; `None` under a dense source.
    period: Option<Rational>,
    states: Vec<WindowState>,
    /// The state numbers in the order of their states.
    by_state: Vec<usize>,
    undefined: Vec<Option<Undefined<Cause>>>,
    max_states: u64,
    /// The storage the obligations and breakpoints are leased from.
    _leases: Vec<StorageLease>,
    /// The storage the reached states are leased from.
    state_leases: Vec<StorageLease>,
}

impl<Cause> WindowClaim<Cause> {
    /// The automaton of `formula` over `instances` instances; `period` is a
    /// tick source's. Its intervals and breakpoints are copied under
    /// `bounds` and leased from `storage`.
    ///
    /// # Errors
    ///
    /// [`WindowRefusal::NestedWindow`] for an interval operator under
    /// another temporal operator; [`WindowRefusal::Stopped`] for a kernel
    /// stop or cancellation.
    pub fn new(
        formula: &CheckedFormula,
        instances: usize,
        period: Option<Rational>,
        max_states: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, WindowRefusal> {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let mut obligations = Vec::new();
        let root = top(formula, formula.root(), &mut obligations, funding)?;
        let mut breakpoints: Vec<Rational> = Vec::new();
        for obligation in &obligations {
            if let Obligation::Until { interval, .. } = obligation {
                for end in [Some(interval.lower()), interval.upper()]
                    .into_iter()
                    .flatten()
                {
                    let end = funding.copy_ratio(end)?;
                    funding.push(&mut breakpoints, end)?;
                }
            }
        }
        funding.sort_unique(&mut breakpoints, |a, b| funding.ratio_order(a, b))?;
        let atoms = formula
            .nodes()
            .iter()
            .enumerate()
            .filter(|(_, node)| matches!(node, FormulaNode::Holds))
            .filter_map(|(index, _)| formula.node_id(index))
            .collect();
        Ok(Self {
            instances,
            root,
            obligations,
            atoms,
            breakpoints,
            period,
            states: Vec::new(),
            by_state: Vec::new(),
            undefined: Vec::new(),
            max_states,
            _leases: funding.take_all(),
            state_leases: Vec::new(),
        })
    }

    /// Every constant the automaton compares `h` with, which joins the
    /// scale and `h`'s `L` and `U`.
    pub fn constants(&self) -> &[Rational] {
        &self.breakpoints
    }

    /// The automaton states reached.
    pub fn state_count(&self) -> usize {
        self.states.len()
    }

    /// Automaton state `q`.
    pub fn state(&self, q: usize) -> Option<&WindowState> {
        self.states.get(q)
    }

    /// The undefined reading that made `q` bad, if any.
    pub fn undefined(&self, q: usize) -> Option<&Undefined<Cause>> {
        self.undefined.get(q).and_then(Option::as_ref)
    }

    /// The index of the first instance for which `q` falsifies the clause:
    /// its value is false and it read every window's data.
    pub fn violated(&self, q: usize) -> Option<usize> {
        let state = self.states.get(q)?;
        (0..self.instances).find(|&at| {
            self.state_value(state, at) == Tri::False
                && !state.insufficient.get(at).copied().unwrap_or(true)
        })
    }

    /// The clause's state for one instance at a reached state.
    pub fn value(&self, q: usize, instance: usize) -> Option<WindowValue> {
        let state = self.states.get(q)?;
        Some(match self.state_value(state, instance) {
            Tri::False => WindowValue::False,
            Tri::Unknown => WindowValue::Unknown,
            Tri::True => WindowValue::True,
        })
    }

    /// The index of the first instance that read a window short of data at
    /// or before `q` (ADR-024 WA-4): the evaluator reports such a trace
    /// `InsufficientData` whatever the clause's value, unless a reading is
    /// undefined.
    pub fn insufficient(&self, q: usize) -> Option<usize> {
        let state = self.states.get(q)?;
        if state.undefined.is_some() {
            return None;
        }
        state.insufficient.iter().position(|&short| short)
    }

    /// Whether every obligation of every instance is decided at `q`, so no
    /// later position changes the clause: FR-242 stops the path there.
    pub fn decided(&self, q: usize) -> bool {
        self.states.get(q).is_some_and(|state| {
            state.undefined.is_some()
                || state
                    .statuses
                    .iter()
                    .all(|status| matches!(status, Status::Done(_)))
        })
    }

    /// The clause's value for instance `at` in `state`; an open obligation
    /// reads unknown.
    fn state_value(&self, state: &WindowState, at: usize) -> Tri {
        let count = self.obligations.len();
        state
            .statuses
            .get(at * count..(at + 1) * count)
            .map_or(Tri::Unknown, |statuses| read_root(&self.root, statuses))
    }

    /// The pieces of the `h` axis on which every obligation decides alike:
    /// each breakpoint, and each open stretch between and around them, as
    /// constraints on the place `h` with a representative time stamp.
    ///
    /// # Errors
    ///
    /// A kernel stop of a bounded operation, or cancellation.
    pub fn pieces(
        &self,
        h: usize,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<(Vec<PlaceConstraint>, Rational)>, TimedClaimError> {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let zero = zero(funding)?;
        let one = whole(1, funding)?;
        let two = whole(2, funding)?;
        let half = |value: &Rational| -> Result<Rational, TimedClaimError> {
            match funding.divide_ratio(value, &two)? {
                Some(half) => Ok(half),
                None => funding.copy_ratio(value),
            }
        };
        let constraint =
            |op: ClockOp, point: &Rational| -> Result<PlaceConstraint, TimedClaimError> {
                Ok(PlaceConstraint::new(h, op, funding.copy_ratio(point)?))
            };
        let mut pieces = Vec::new();
        let mut previous: Option<&Rational> = None;
        for point in &self.breakpoints {
            match previous {
                None if funding.ratio_order(point, &zero)?.is_gt() => {
                    let piece = (vec![constraint(ClockOp::Less, point)?], half(point)?);
                    funding.push(&mut pieces, piece)?;
                }
                None => {}
                Some(low) => {
                    let piece = (
                        vec![
                            constraint(ClockOp::Greater, low)?,
                            constraint(ClockOp::Less, point)?,
                        ],
                        half(&funding.add(low, point)?)?,
                    );
                    funding.push(&mut pieces, piece)?;
                }
            }
            let piece = (
                vec![constraint(ClockOp::Equal, point)?],
                funding.copy_ratio(point)?,
            );
            funding.push(&mut pieces, piece)?;
            previous = Some(point);
        }
        let piece = match previous {
            Some(last) => (
                vec![constraint(ClockOp::Greater, last)?],
                funding.add(last, &one)?,
            ),
            None => (Vec::new(), zero),
        };
        funding.push(&mut pieces, piece)?;
        Ok(pieces)
    }

    /// The state position 0 reads, at time 0.
    pub fn initial<Reading, Stop>(
        &mut self,
        atoms: &mut dyn FnMut(usize, FormulaNodeId) -> Result<Reading, Stop>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Read<Stop>
    where
        Reading: IntoWindowAtomReading<Cause>,
    {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let read = (|| {
            let open = WindowState {
                tail: false,
                stamp: self.period.as_ref().map(|_| zero(funding)).transpose()?,
                statuses: funding.fill(
                    self.obligations.len() * self.instances,
                    Status::Open {
                        acc: Tri::False,
                        held: Tri::True,
                    },
                )?,
                insufficient: funding.fill(self.instances, false)?,
                undefined: None,
            };
            self.position(open, &zero(funding)?, true, false, atoms, funding)
        })();
        self.settle(read, &budget)
    }

    /// The state a position at `stamp` reads from automaton state `from`;
    /// `stutter` for an idle-tail position.
    pub fn step<Reading, Stop>(
        &mut self,
        from: usize,
        stamp: Stamp<'_>,
        stutter: bool,
        atoms: &mut dyn FnMut(usize, FormulaNodeId) -> Result<Reading, Stop>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Read<Stop>
    where
        Reading: IntoWindowAtomReading<Cause>,
    {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let read = (|| {
            let Some(known) = self.states.get(from) else {
                return Ok(Read::Fault(WindowFault::UnknownState));
            };
            let mut previous = known.copied(funding)?;
            let at = match (stamp, &previous.stamp) {
                (Stamp::At(stamp), None) => funding.copy_ratio(stamp)?,
                (Stamp::After(advance), Some(own)) => {
                    let next = funding.add(own, advance)?;
                    // Past the last interval end every stamp reads alike, so
                    // the state keeps one: the last end plus the period.
                    let ceiling = match (self.breakpoints.last(), &self.period) {
                        (Some(last), Some(period)) => Some(funding.add(last, period)?),
                        _ => None,
                    };
                    match ceiling {
                        Some(ceiling) if funding.ratio_order(&next, &ceiling)?.is_gt() => ceiling,
                        _ => next,
                    }
                }
                _ => return Ok(Read::Fault(WindowFault::StampKind)),
            };
            if previous.stamp.is_some() {
                previous.stamp = Some(funding.copy_ratio(&at)?);
            }
            self.position(previous, &at, false, stutter, atoms, funding)
        })();
        self.settle(read, &budget)
    }

    /// Close the admitted observation prefix through `watermark` without
    /// inventing another event position. Open finite-window obligations whose
    /// upper endpoint is covered by the caller's complete watermark settle
    /// with the witnesses and guards already read.
    ///
    /// The caller must only use this transition after the profile's progress
    /// rules establish completeness through the watermark. A watermark alone
    /// does not assert that the input is complete.
    pub fn close_at(
        &mut self,
        from: usize,
        watermark: &Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Read<core::convert::Infallible> {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let read = (|| {
            let Some(known) = self.states.get(from) else {
                return Ok(Read::Fault(WindowFault::UnknownState));
            };
            let mut next = known.copied(funding)?;
            if next.undefined.is_none() {
                let count = self.obligations.len();
                for instance in 0..self.instances {
                    funding.work(1)?;
                    for (index, obligation) in self.obligations.iter().enumerate() {
                        let Obligation::Until { interval, .. } = obligation else {
                            continue;
                        };
                        let Some(upper) = interval.upper() else {
                            continue;
                        };
                        if funding.ratio_order(upper, watermark)?.is_gt() {
                            continue;
                        }
                        let slot = instance * count + index;
                        if let Status::Open { acc, .. } = next.statuses[slot] {
                            next.statuses[slot] = Status::Done(acc);
                        }
                    }
                }
            }
            let position = match funding.locate(&self.by_state, |&known| {
                self.states[known].order(&next, funding)
            })? {
                Ok(q) => return Ok(Read::State(self.by_state[q])),
                Err(position) => position,
            };
            if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
                return Ok(Read::AutomatonStates);
            }
            let q = self.states.len();
            funding.retain(next.retained_bytes())?;
            funding.push_permit_retained(&mut self.states)?;
            funding.insert_permit_retained(&mut self.by_state, position)?;
            funding.push_permit_retained(&mut self.undefined)?;
            self.states.push(next);
            self.by_state.insert(position, q);
            self.undefined.push(None);
            Ok(Read::State(q))
        })();
        self.settle(read, &budget)
    }

    /// Close the admitted observation prefix through `watermark` without
    /// inventing another event position. Open finite-window obligations whose
    /// upper endpoint is covered by the caller's complete watermark settle
    /// with the witnesses and guards already read.
    ///
    /// The caller must only use this transition after the profile's progress
    /// rules establish completeness through the watermark. A watermark alone
    /// does not assert that the input is complete.
    pub fn close_at(
        &mut self,
        from: usize,
        watermark: &Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Read<core::convert::Infallible> {
        let budget = Budget::new(bounds, storage);
        let funding = Funding::new(&budget);
        let read = (|| {
            let Some(known) = self.states.get(from) else {
                return Ok(Read::Fault(WindowFault::UnknownState));
            };
            let mut next = known.copied(funding)?;
            if next.undefined.is_none() {
                let count = self.obligations.len();
                for instance in 0..self.instances {
                    funding.work(1)?;
                    for (index, obligation) in self.obligations.iter().enumerate() {
                        let Obligation::Until { interval, .. } = obligation else {
                            continue;
                        };
                        let Some(upper) = interval.upper() else {
                            continue;
                        };
                        if funding.ratio_order(upper, watermark)?.is_gt() {
                            continue;
                        }
                        let slot = instance * count + index;
                        if let Status::Open { acc, .. } = next.statuses[slot] {
                            next.statuses[slot] = Status::Done(acc);
                        }
                    }
                }
            }
            let position = match funding.locate(&self.by_state, |&known| {
                self.states[known].order(&next, funding)
            })? {
                Ok(q) => return Ok(Read::State(self.by_state[q])),
                Err(position) => position,
            };
            if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
                return Ok(Read::AutomatonStates);
            }
            let q = self.states.len();
            funding.retain(next.retained_bytes())?;
            funding.push_permit_retained(&mut self.states)?;
            funding.insert_permit_retained(&mut self.by_state, position)?;
            funding.push_permit_retained(&mut self.undefined)?;
            self.states.push(next);
            self.by_state.insert(position, q);
            self.undefined.push(None);
            Ok(Read::State(q))
        })();
        self.settle(read, &budget)
    }

    /// Keep the leases of the states the read reached and turn a stop into
    /// a read.
    fn settle<Stop>(
        &mut self,
        read: Result<Read<Stop>, TimedClaimError>,
        budget: &Budget<'_, TimedClaimError>,
    ) -> Read<Stop> {
        self.state_leases.extend(budget.take_retained());
        read.unwrap_or_else(Read::Stopped)
    }

    fn position<Reading, Stop>(
        &mut self,
        previous: WindowState,
        stamp: &Rational,
        first: bool,
        stutter: bool,
        atoms: &mut dyn FnMut(usize, FormulaNodeId) -> Result<Reading, Stop>,
        funding: Funding<'_, '_>,
    ) -> Result<Read<Stop>, TimedClaimError>
    where
        Reading: IntoWindowAtomReading<Cause>,
    {
        let count = self.obligations.len();
        let mut next = WindowState {
            tail: previous.tail || stutter,
            ..previous
        };
        let mut undefined = None;
        if next.undefined.is_none() {
            for at in 0..self.instances {
                funding.work(1)?;
                // Every atom at this position, in clause-node order, as the
                // evaluator reads them; the first undefined one stops.
                let mut values = BTreeMap::new();
                for &atom in &self.atoms {
                    let value = match atoms(at, atom) {
                        Ok(reading) => match reading.into_window_atom_reading() {
                            WindowAtomReading::True => Tri::True,
                            WindowAtomReading::False => Tri::False,
                            WindowAtomReading::Insufficient => {
                                next.insufficient[at] = true;
                                Tri::Unknown
                            }
                            WindowAtomReading::Undefined(cause) => {
                                undefined = Some(Undefined {
                                    instance: at,
                                    atom,
                                    cause,
                                });
                                break;
                            }
                        },
                        Err(stop) => return Ok(Read::Atom(stop)),
                    };
                    values.insert(atom, value);
                }
                if undefined.is_some() {
                    next.undefined = Some(at);
                    break;
                }
                for (index, obligation) in self.obligations.iter().enumerate() {
                    let slot = at * count + index;
                    let Status::Open { mut acc, mut held } = next.statuses[slot] else {
                        continue;
                    };
                    next.statuses[slot] = match obligation {
                        Obligation::Origin(expr) if first => Status::Done(read(expr, &values)),
                        Obligation::Origin(_) => next.statuses[slot],
                        Obligation::Until {
                            left,
                            right,
                            interval,
                        } => {
                            if !interval
                                .reaches(stamp, funding.bounds(), funding.storage())
                                .map_err(TimedClaimError::from)?
                            {
                                Status::Done(acc)
                            } else {
                                if interval
                                    .contains(stamp, funding.bounds(), funding.storage())
                                    .map_err(TimedClaimError::from)?
                                {
                                    acc = acc.max(read(right, &values).min(held));
                                }
                                held = held.min(read(left, &values));
                                if acc == Tri::True || held == Tri::False {
                                    Status::Done(acc)
                                } else {
                                    Status::Open { acc, held }
                                }
                            }
                        }
                    };
                }
            }
        }
        let position = match funding.locate(&self.by_state, |&known| {
            self.states[known].order(&next, funding)
        })? {
            Ok(q) => return Ok(Read::State(self.by_state[q])),
            Err(position) => position,
        };
        if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
            return Ok(Read::AutomatonStates);
        }
        let q = self.states.len();
        funding.retain(next.retained_bytes())?;
        funding.push_permit_retained(&mut self.states)?;
        funding.insert_permit_retained(&mut self.by_state, position)?;
        funding.push_permit_retained(&mut self.undefined)?;
        self.states.push(next);
        self.by_state.insert(position, q);
        self.undefined.push(undefined);
        Ok(Read::State(q))
    }
}

/// A state predicate's value under the position's atom `values`.
fn read(expr: &Expr, values: &BTreeMap<FormulaNodeId, Tri>) -> Tri {
    kleene(expr, |leaf| match leaf {
        Expr::Atom(atom) => values.get(atom).copied().unwrap_or(Tri::Unknown),
        _ => Tri::Unknown,
    })
}

/// The root's value under one instance's `statuses`; an open obligation
/// reads unknown.
fn read_root(expr: &Expr, statuses: &[Status]) -> Tri {
    kleene(expr, |leaf| match leaf {
        Expr::Obligation(index) => match statuses.get(*index) {
            Some(Status::Done(value)) => *value,
            _ => Tri::Unknown,
        },
        _ => Tri::Unknown,
    })
}

/// `expr` in Kleene logic, each atom and obligation valued by `leaf`; every
/// operand is read.
fn kleene(expr: &Expr, leaf: impl Fn(&Expr) -> Tri) -> Tri {
    let Ok(value) = fold(
        &mut Kleene {
            leaf,
            expr: PhantomData,
        },
        expr,
    );
    value
}

/// A connective of [`Expr`], open in a walk.
#[derive(Clone, Copy)]
enum Connective {
    Not,
    And,
    Or,
    /// `left implies right`, built as `not left or right`.
    Implies,
}

/// A Kleene connective open in [`kleene`].
#[derive(Clone, Copy)]
enum Kleenean {
    Not,
    And,
    Or,
}

/// [`kleene`] on a heap stack.
struct Kleene<'e, L> {
    leaf: L,
    expr: PhantomData<&'e Expr>,
}

impl<'e, L: Fn(&Expr) -> Tri> Fold for Kleene<'e, L> {
    type Node = &'e Expr;
    type Frame = Kleenean;
    type Out = Tri;
    type Err = core::convert::Infallible;

    fn enter(
        &mut self,
        expr: &'e Expr,
        kids: &mut Kids<'_, '_, &'e Expr>,
    ) -> Result<Entered<Kleenean, Tri>, Self::Err> {
        Ok(match expr {
            Expr::Constant(value) => Entered::Done(Tri::of(*value)),
            Expr::Atom(_) | Expr::Obligation(_) => Entered::Done((self.leaf)(expr)),
            Expr::Not(inner) => {
                kids.push(inner);
                Entered::Open(Kleenean::Not)
            }
            Expr::And(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Kleenean::And)
            }
            Expr::Or(left, right) => {
                kids.extend([&**left, &**right]);
                Entered::Open(Kleenean::Or)
            }
        })
    }

    fn exit(&mut self, connective: Kleenean, kids: &mut [Tri]) -> Result<Tri, Self::Err> {
        let values = kids.iter().copied();
        Ok(match connective {
            Kleenean::Not => values.fold(Tri::Unknown, |_, value| value.negate()),
            Kleenean::And => values.fold(Tri::True, Tri::min),
            Kleenean::Or => values.fold(Tri::False, Tri::max),
        })
    }
}

/// Open `connective`, naming its `operands`.
fn open(
    connective: Connective,
    operands: &[FormulaNodeId],
    kids: &mut Kids<'_, '_, FormulaNodeId>,
) -> Entered<Connective, Expr> {
    kids.extend(operands.iter().copied());
    Entered::Open(connective)
}

/// The expression of a connective over its built operands.
fn connect(connective: Connective, kids: &mut [Expr]) -> Expr {
    let mut operand =
        |at: usize| Box::new(kids.get_mut(at).map_or(Expr::Constant(false), Expr::take));
    match connective {
        Connective::Not => Expr::Not(operand(0)),
        Connective::And => Expr::And(operand(0), operand(1)),
        Connective::Or => Expr::Or(operand(0), operand(1)),
        Connective::Implies => Expr::Or(Box::new(Expr::Not(operand(0))), operand(1)),
    }
}

/// The root of a `BoundedWindow` formula on origin, with its interval
/// operators gathered as obligations, in the order the formula's nodes are
/// first reached.
fn top(
    formula: &CheckedFormula,
    node: FormulaNodeId,
    obligations: &mut Vec<Obligation>,
    funding: Funding<'_, '_>,
) -> Result<Expr, WindowRefusal> {
    funding.walk(
        &mut Top {
            formula,
            obligations,
            funding,
        },
        node,
    )
}

/// [`top`] on a heap stack.
struct Top<'a, 'f, 'm> {
    formula: &'a CheckedFormula,
    obligations: &'a mut Vec<Obligation>,
    funding: Funding<'f, 'm>,
}

impl Fold for Top<'_, '_, '_> {
    type Node = FormulaNodeId;
    type Frame = Connective;
    type Out = Expr;
    type Err = WindowRefusal;

    fn enter(
        &mut self,
        node: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<Connective, Expr>, WindowRefusal> {
        let Some(form) = self.formula.nodes().get(node.index()) else {
            return Err(WindowRefusal::FormulaNode);
        };
        let obligations = &mut *self.obligations;
        Ok(Entered::Done(match form {
            FormulaNode::Constant(value) => Expr::Constant(*value),
            FormulaNode::Holds => origin(obligations, Expr::Atom(node)),
            FormulaNode::Aggregate => return Err(WindowRefusal::UnsupportedForm),
            FormulaNode::Not(inner) => return Ok(open(Connective::Not, &[*inner], kids)),
            FormulaNode::And(left, right) => {
                return Ok(open(Connective::And, &[*left, *right], kids))
            }
            FormulaNode::Or(left, right) => {
                return Ok(open(Connective::Or, &[*left, *right], kids))
            }
            FormulaNode::Implies(left, right) => {
                return Ok(open(Connective::Implies, &[*left, *right], kids))
            }
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let interval = timed(interval.as_ref(), self.funding)?;
                let operand = state(self.formula, *operand)?;
                let truth = Expr::Constant(true);
                match operator {
                    UnaryTemporal::Eventually => obligation(obligations, truth, operand, interval),
                    UnaryTemporal::Always => Expr::Not(Box::new(obligation(
                        obligations,
                        truth,
                        Expr::Not(Box::new(operand)),
                        interval,
                    ))),
                    // On origin a past operator reads position 0, at offset 0.
                    UnaryTemporal::Once => {
                        if contains_zero(&interval, self.funding)? {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    UnaryTemporal::Historically => {
                        if contains_zero(&interval, self.funding)? {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(true)
                        }
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let interval = timed(interval.as_ref(), self.funding)?;
                let left = state(self.formula, *left)?;
                let right = state(self.formula, *right)?;
                match operator {
                    BinaryTemporal::Until => obligation(obligations, left, right, interval),
                    BinaryTemporal::Release => Expr::Not(Box::new(obligation(
                        obligations,
                        Expr::Not(Box::new(left)),
                        Expr::Not(Box::new(right)),
                        interval,
                    ))),
                    BinaryTemporal::Since => {
                        if contains_zero(&interval, self.funding)? {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    BinaryTemporal::Triggered => {
                        if contains_zero(&interval, self.funding)? {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(true)
                        }
                    }
                }
            }
        }))
    }

    fn exit(&mut self, connective: Connective, kids: &mut [Expr]) -> Result<Expr, WindowRefusal> {
        Ok(connect(connective, kids))
    }
}

fn obligation(
    obligations: &mut Vec<Obligation>,
    left: Expr,
    right: Expr,
    interval: TimedInterval,
) -> Expr {
    obligations.push(Obligation::Until {
        left,
        right,
        interval: Box::new(interval),
    });
    Expr::Obligation(obligations.len() - 1)
}

fn origin(obligations: &mut Vec<Obligation>, expr: Expr) -> Expr {
    obligations.push(Obligation::Origin(expr));
    Expr::Obligation(obligations.len() - 1)
}

/// A state predicate: a boolean combination of atoms with no temporal
/// operator.
fn state(formula: &CheckedFormula, node: FormulaNodeId) -> Result<Expr, WindowRefusal> {
    fold(&mut State(formula), node)
}

/// [`state`] on a heap stack.
struct State<'a>(&'a CheckedFormula);

impl Fold for State<'_> {
    type Node = FormulaNodeId;
    type Frame = Connective;
    type Out = Expr;
    type Err = WindowRefusal;

    fn enter(
        &mut self,
        node: FormulaNodeId,
        kids: &mut Kids<'_, '_, FormulaNodeId>,
    ) -> Result<Entered<Connective, Expr>, WindowRefusal> {
        let Some(form) = self.0.nodes().get(node.index()) else {
            return Err(WindowRefusal::FormulaNode);
        };
        match form {
            FormulaNode::Constant(value) => Ok(Entered::Done(Expr::Constant(*value))),
            FormulaNode::Holds => Ok(Entered::Done(Expr::Atom(node))),
            FormulaNode::Aggregate => Err(WindowRefusal::UnsupportedForm),
            FormulaNode::Not(inner) => Ok(open(Connective::Not, &[*inner], kids)),
            FormulaNode::And(left, right) => Ok(open(Connective::And, &[*left, *right], kids)),
            FormulaNode::Or(left, right) => Ok(open(Connective::Or, &[*left, *right], kids)),
            FormulaNode::Implies(left, right) => {
                Ok(open(Connective::Implies, &[*left, *right], kids))
            }
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                Err(WindowRefusal::NestedWindow)
            }
        }
    }

    fn exit(&mut self, connective: Connective, kids: &mut [Expr]) -> Result<Expr, WindowRefusal> {
        Ok(connect(connective, kids))
    }
}

/// A copy of the bounded timed interval `interval`, under the funding's
/// bounds: the interval owns its endpoints and is not `Clone`.
fn timed(
    interval: Option<&CheckedInterval>,
    funding: Funding<'_, '_>,
) -> Result<TimedInterval, WindowRefusal> {
    let Some(CheckedInterval::Timed(interval)) = interval else {
        return Err(WindowRefusal::UnsupportedForm);
    };
    let Some(upper) = interval.upper() else {
        return Err(WindowRefusal::UnsupportedForm);
    };
    let lower = funding.copy_ratio(interval.lower())?;
    let upper = funding.copy_ratio(upper)?;
    TimedInterval::new(
        lower,
        interval.lower_closed(),
        upper,
        interval.upper_closed(),
        funding.bounds(),
        funding.storage(),
    )
    .map_err(|error| match error {
        TimedIntervalError::Stopped(stop) => WindowRefusal::from(TimedClaimError::from(stop)),
        TimedIntervalError::Invalid(_) => WindowRefusal::UnsupportedForm,
    })
}

/// Whether offset 0 lies in `interval`.
fn contains_zero(
    interval: &TimedInterval,
    funding: Funding<'_, '_>,
) -> Result<bool, WindowRefusal> {
    let zero = zero(funding)?;
    Ok(interval
        .contains(&zero, funding.bounds(), funding.storage())
        .map_err(TimedClaimError::from)?)
}

fn zero(funding: Funding<'_, '_>) -> Result<Rational, TimedClaimError> {
    whole(0, funding)
}

fn whole(value: i64, funding: Funding<'_, '_>) -> Result<Rational, TimedClaimError> {
    Ok(Rational::from_parts(
        &Integer::from(value),
        &Integer::one(),
        funding.bounds(),
        funding.storage(),
    )?)
}

#[cfg(any(test, feature = "test-support"))]
#[allow(dead_code, reason = "test-support builds use only the oracle hooks")]
mod tests {
    use super::*;
    use ix_trace_rs::trace;

    const DEPTH: usize = 100_000;
    const DROP_DEPTH: usize = 1_000_000;

    fn on_small_stack(run: impl FnOnce() + Send + 'static) {
        std::thread::Builder::new()
            .stack_size(512 * 1024)
            .spawn(run)
            .expect("the thread starts")
            .join()
            .expect("no overflow on a 512 KiB stack");
    }

    // Deterministic choices for the derived-debug comparison corpus.
    // The recursive bodies the walks replaced, kept as their oracle.

    /// A state predicate's value under the position's atom `values`.
    fn read_recursive(expr: &Expr, values: &BTreeMap<FormulaNodeId, Tri>) -> Tri {
        match expr {
            Expr::Constant(value) => Tri::of(*value),
            Expr::Atom(atom) => values.get(atom).copied().unwrap_or(Tri::Unknown),
            Expr::Not(inner) => read_recursive(inner, values).negate(),
            Expr::And(left, right) => {
                read_recursive(left, values).min(read_recursive(right, values))
            }
            Expr::Or(left, right) => {
                read_recursive(left, values).max(read_recursive(right, values))
            }
            Expr::Obligation(_) => Tri::Unknown,
        }
    }

    /// The root's value under one instance's `statuses`; an open obligation
    /// reads unknown.
    fn read_root_recursive(expr: &Expr, statuses: &[Status]) -> Tri {
        match expr {
            Expr::Constant(value) => Tri::of(*value),
            Expr::Atom(_) => Tri::Unknown,
            Expr::Not(inner) => read_root_recursive(inner, statuses).negate(),
            Expr::And(left, right) => {
                read_root_recursive(left, statuses).min(read_root_recursive(right, statuses))
            }
            Expr::Or(left, right) => {
                read_root_recursive(left, statuses).max(read_root_recursive(right, statuses))
            }
            Expr::Obligation(index) => match statuses.get(*index) {
                Some(Status::Done(value)) => *value,
                _ => Tri::Unknown,
            },
        }
    }

    /// The root of a `BoundedWindow` formula on origin, with its interval
    /// operators gathered as obligations.
    fn top_recursive(
        formula: &CheckedFormula,
        node: FormulaNodeId,
        obligations: &mut Vec<Obligation>,
        funding: Funding<'_, '_>,
    ) -> Result<Expr, WindowRefusal> {
        let Some(form) = formula.nodes().get(node.index()) else {
            return Err(WindowRefusal::FormulaNode);
        };
        let mut recurse =
            |child: FormulaNodeId| top_recursive(formula, child, obligations, funding);
        Ok(match form {
            FormulaNode::Constant(value) => Expr::Constant(*value),
            FormulaNode::Holds => origin(obligations, Expr::Atom(node)),
            FormulaNode::Aggregate => return Err(WindowRefusal::UnsupportedForm),
            FormulaNode::Not(inner) => Expr::Not(Box::new(recurse(*inner)?)),
            FormulaNode::And(left, right) => {
                Expr::And(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
            }
            FormulaNode::Or(left, right) => {
                Expr::Or(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
            }
            FormulaNode::Implies(left, right) => Expr::Or(
                Box::new(Expr::Not(Box::new(recurse(*left)?))),
                Box::new(recurse(*right)?),
            ),
            FormulaNode::Unary {
                operator,
                interval,
                operand,
            } => {
                let interval = timed(interval.as_ref(), funding)?;
                let operand = state_recursive(formula, *operand)?;
                let truth = Expr::Constant(true);
                match operator {
                    UnaryTemporal::Eventually => obligation(obligations, truth, operand, interval),
                    UnaryTemporal::Always => Expr::Not(Box::new(obligation(
                        obligations,
                        truth,
                        Expr::Not(Box::new(operand)),
                        interval,
                    ))),
                    // On origin a past operator reads position 0, at offset 0.
                    UnaryTemporal::Once => {
                        if contains_zero(&interval, funding)? {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    UnaryTemporal::Historically => {
                        if contains_zero(&interval, funding)? {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(true)
                        }
                    }
                }
            }
            FormulaNode::Binary {
                operator,
                interval,
                left,
                right,
            } => {
                let interval = timed(interval.as_ref(), funding)?;
                let left = state_recursive(formula, *left)?;
                let right = state_recursive(formula, *right)?;
                match operator {
                    BinaryTemporal::Until => obligation(obligations, left, right, interval),
                    BinaryTemporal::Release => Expr::Not(Box::new(obligation(
                        obligations,
                        Expr::Not(Box::new(left)),
                        Expr::Not(Box::new(right)),
                        interval,
                    ))),
                    BinaryTemporal::Since => {
                        if contains_zero(&interval, funding)? {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    BinaryTemporal::Triggered => {
                        if contains_zero(&interval, funding)? {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(true)
                        }
                    }
                }
            }
        })
    }

    /// A state predicate: a boolean combination of atoms with no temporal
    /// operator.
    fn state_recursive(
        formula: &CheckedFormula,
        node: FormulaNodeId,
    ) -> Result<Expr, WindowRefusal> {
        let Some(form) = formula.nodes().get(node.index()) else {
            return Err(WindowRefusal::FormulaNode);
        };
        let recurse = |child: FormulaNodeId| state_recursive(formula, child);
        Ok(match form {
            FormulaNode::Constant(value) => Expr::Constant(*value),
            FormulaNode::Holds => Expr::Atom(node),
            FormulaNode::Aggregate => return Err(WindowRefusal::UnsupportedForm),
            FormulaNode::Not(inner) => Expr::Not(Box::new(recurse(*inner)?)),
            FormulaNode::And(left, right) => {
                Expr::And(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
            }
            FormulaNode::Or(left, right) => {
                Expr::Or(Box::new(recurse(*left)?), Box::new(recurse(*right)?))
            }
            FormulaNode::Implies(left, right) => Expr::Or(
                Box::new(Expr::Not(Box::new(recurse(*left)?))),
                Box::new(recurse(*right)?),
            ),
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                return Err(WindowRefusal::NestedWindow)
            }
        })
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

        fn tri(&mut self) -> Tri {
            [Tri::False, Tri::Unknown, Tri::True][self.below(3)]
        }
    }

    #[derive(Clone, Copy, Debug, Eq, PartialEq)]
    /// Result category for a test-support comparison with the recursive window oracle.
    pub enum WindowOracleOutcome {
        /// The checked clause builds and reads as a bounded window.
        Built,
        /// The checked clause nests temporal windows.
        NestedWindow,
        /// The checked clause contains a form the bounded-window automaton refuses.
        UnsupportedForm,
    }

    /// Compare iterative window walks and readers with their recursive oracles.
    pub fn compare_window_oracle(
        clause: &filament_checked::model::temporal::CheckedTemporalClause,
        seed: u64,
    ) -> WindowOracleOutcome {
        let formula = clause.formula();
        let got_state = state(formula, formula.root());
        let expected_state = state_recursive(formula, formula.root());
        assert_eq!(format!("{got_state:?}"), format!("{expected_state:?}"));

        let mut walked = Vec::new();
        let mut oracle = Vec::new();
        let (bounds, storage) = crate::timed::test_context();
        let budget = Budget::new(&bounds, &storage);
        let funding = Funding::new(&budget);
        let got = top(formula, formula.root(), &mut walked, funding);
        let expected = top_recursive(formula, formula.root(), &mut oracle, funding);
        assert_eq!(format!("{got:?}"), format!("{expected:?}"));
        assert_eq!(
            format!("{walked:?}"),
            format!("{oracle:?}"),
            "obligation order"
        );

        let root = match got {
            Ok(root) => root,
            Err(WindowRefusal::NestedWindow) => return WindowOracleOutcome::NestedWindow,
            Err(WindowRefusal::UnsupportedForm) => return WindowOracleOutcome::UnsupportedForm,
            Err(error) => panic!("unexpected checker-built window refusal: {error:?}"),
        };
        let mut rng = Rng(seed);
        let mut values = BTreeMap::new();
        for atom in (0..formula.nodes().len()).filter_map(|node| formula.node_id(node)) {
            if rng.below(4) != 0 {
                values.insert(atom, rng.tri());
            }
        }
        let statuses: Vec<Status> = (0..oracle.len() + 1)
            .map(|_| {
                if rng.flip() {
                    Status::Done(rng.tri())
                } else {
                    Status::Open {
                        acc: rng.tri(),
                        held: rng.tri(),
                    }
                }
            })
            .collect();
        assert_eq!(read(&root, &values), read_recursive(&root, &values));
        assert_eq!(
            read_root(&root, &statuses),
            read_root_recursive(&root, &statuses)
        );
        for obligation in &oracle {
            let exprs = match obligation {
                Obligation::Until { left, right, .. } => vec![left, right],
                Obligation::Origin(expr) => vec![expr],
            };
            for expr in exprs {
                assert_eq!(read(expr, &values), read_recursive(expr, &values));
                assert_eq!(
                    read_root(expr, &statuses),
                    read_root_recursive(expr, &statuses)
                );
            }
        }
        WindowOracleOutcome::Built
    }

    #[trace("FR-356-AC-8", "TC-902")]
    #[test]
    fn a_deep_expression_drops_on_a_small_stack() {
        on_small_stack(|| {
            let mut expr = Expr::Obligation(0);
            for level in 0..DROP_DEPTH {
                expr = match level % 3 {
                    0 => Expr::Not(Box::new(expr)),
                    1 => Expr::And(Box::new(Expr::Constant(true)), Box::new(expr)),
                    _ => Expr::Or(Box::new(expr), Box::new(Expr::Obligation(1))),
                };
            }
            drop(expr);
        });
    }

    /// A 100,000-deep expression is read, read at the root and written on a
    /// 512 KiB stack.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn a_deep_expression_is_read_and_written_on_a_small_stack() {
        on_small_stack(|| {
            let atom = FormulaNodeId::from_arena_index(0);
            let mut expr = Expr::Atom(atom);
            let mut root = Expr::Obligation(0);
            for _ in 0..DEPTH / 2 {
                expr = Expr::Not(Box::new(Expr::And(
                    Box::new(Expr::Constant(true)),
                    Box::new(expr),
                )));
                root = Expr::Or(Box::new(Expr::Constant(false)), Box::new(root));
            }
            let values = BTreeMap::from([(atom, Tri::False)]);
            // `not` an even number of times over `true and false`.
            assert_eq!(read(&expr, &values), Tri::False);
            assert_eq!(read_root(&root, &[Status::Done(Tri::True)]), Tri::True);
            assert_eq!(read_root(&root, &[]), Tri::Unknown);
            let written = format!("{expr:?}");
            assert!(written.starts_with("Not(And(Constant(true), Not(And("));
            assert!(written.contains("Atom(FormulaNodeId(0))))"));
        });
    }

    /// The derived `Debug` of an expression, kept as the hand form's oracle.
    #[allow(
        dead_code,
        reason = "the fields are read only through the derived Debug"
    )]
    #[derive(Debug)]
    enum Derived {
        Constant(bool),
        Atom(FormulaNodeId),
        Not(Box<Derived>),
        And(Box<Derived>, Box<Derived>),
        Or(Box<Derived>, Box<Derived>),
        Obligation(usize),
    }

    /// A random expression of at most `depth` levels and its mirror.
    fn random_expr(rng: &mut Rng, depth: usize) -> (Expr, Derived) {
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(6)
        };
        match choice {
            0 => {
                let value = rng.flip();
                (Expr::Constant(value), Derived::Constant(value))
            }
            1 => {
                let atom = FormulaNodeId::from_arena_index(rng.below(300));
                (Expr::Atom(atom), Derived::Atom(atom))
            }
            2 => {
                let at = rng.below(300);
                (Expr::Obligation(at), Derived::Obligation(at))
            }
            3 => {
                let (inner, mirror) = random_expr(rng, depth - 1);
                (Expr::Not(Box::new(inner)), Derived::Not(Box::new(mirror)))
            }
            choice => {
                let (left, left_mirror) = random_expr(rng, depth - 1);
                let (right, right_mirror) = random_expr(rng, depth - 1);
                let (left, right) = (Box::new(left), Box::new(right));
                let (left_mirror, right_mirror) = (Box::new(left_mirror), Box::new(right_mirror));
                if choice == 4 {
                    (
                        Expr::And(left, right),
                        Derived::And(left_mirror, right_mirror),
                    )
                } else {
                    (
                        Expr::Or(left, right),
                        Derived::Or(left_mirror, right_mirror),
                    )
                }
            }
        }
    }

    /// The hand `Debug` writes the derived text in the plain, alternate and
    /// hexadecimal forms on random expressions.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn debug_writes_the_derived_form_in_every_form() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        for _ in 0..500 {
            let depth = 1 + rng.below(5);
            let (expr, mirror) = random_expr(&mut rng, depth);
            assert_eq!(format!("{expr:?}"), format!("{mirror:?}"));
            assert_eq!(format!("{expr:#?}"), format!("{mirror:#?}"));
            assert_eq!(format!("{expr:x?}"), format!("{mirror:x?}"));
        }
    }
}

#[cfg(feature = "test-support")]
pub use tests::{compare_window_oracle, WindowOracleOutcome};
