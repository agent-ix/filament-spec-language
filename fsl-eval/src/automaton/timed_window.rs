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
//! The zone search (EN-6, `fsl-analyze`) and the zone certificate checker
//! (FR-245, `fsl-replay`) both build this one automaton, so the checker
//! rebuilds what the search read (ADR-018 LA-5).

use std::collections::BTreeMap;
use std::fmt;
use std::marker::PhantomData;

use crate::simulation::model::PlaceConstraint;
use crate::temporal::{
    AtomReading, InsufficientDataEvaluation, TemporalOutcome, TemporalPosition, UndefinedCause,
    UndefinedEvaluation,
};
use filament_checked::model::task::ClockOp;
use filament_checked::model::temporal::{
    BinaryTemporal, CheckedFormula, CheckedInterval, FormulaNode, FormulaNodeId, UnaryTemporal,
};
use filament_exact::{Integer, Rational};
use filament_semantic_value::bound::TimedInterval;
use fsl_foundation::walk::{
    debug_tree, drop_children, fold, DebugField, DebugNode, Entered, Fold, Kids,
};
use fsl_semantics::source::{TemporalClauseNode, TimedPropertyForm};
use ix_trace_rs::implements;

/// Why a clause has no TT-2 window automaton.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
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
    /// A read of [`bounded_window_verdict`] broke an invariant.
    #[error("the window automaton broke an invariant: {0:?}")]
    Broken(WindowFault),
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
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct WindowState {
    /// Whether the behaviour is in its idle tail.
    pub tail: bool,
    stamp: Option<Rational>,
    statuses: Vec<Status>,
    insufficient: Vec<bool>,
    undefined: Option<usize>,
}

/// An undefined reading: the instance's index, the atom and its cause.
#[derive(Clone, Debug)]
pub struct Undefined {
    /// The instance's index.
    pub instance: usize,
    /// The atom read undefined.
    pub atom: FormulaNodeId,
    /// Its cause.
    pub cause: UndefinedCause,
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
pub enum Read {
    /// The automaton state.
    State(usize),
    /// The read broke an invariant.
    Fault(WindowFault),
    /// An atom's reading stopped.
    Atom(WindowAtomStop),
    /// `max_states` automaton states are reached.
    AutomatonStates,
}

/// Why a position's atom gives no reading.
#[derive(Debug, thiserror::Error)]
pub enum WindowAtomStop {
    /// The claim has no instance of the index read.
    #[error("window-instance")]
    Instance,
    /// The letters reached no truth value.
    #[error("{0:?}")]
    Letter(Box<crate::model_subject::AtomStop>),
}

impl From<crate::model_subject::AtomStop> for WindowAtomStop {
    fn from(stop: crate::model_subject::AtomStop) -> Self {
        Self::Letter(Box::new(stop))
    }
}

/// The reading of atom `atom` for the instance of index `instance` at the
/// position being read.
pub type Atoms<'f> = dyn FnMut(usize, FormulaNodeId) -> Result<AtomReading, WindowAtomStop> + 'f;

/// FR-242's TT-2 automaton for one clause, with the states it has reached.
pub struct WindowClaim {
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
    index: BTreeMap<WindowState, usize>,
    undefined: Vec<Option<Undefined>>,
    max_states: u64,
}

impl WindowClaim {
    /// The automaton of `formula` over `instances` instances; `period` is a
    /// tick source's.
    ///
    /// # Errors
    ///
    /// [`WindowRefusal::NestedWindow`] for an interval operator under
    /// another temporal operator.
    pub fn new(
        formula: &CheckedFormula,
        instances: usize,
        period: Option<Rational>,
        max_states: u64,
    ) -> Result<Self, WindowRefusal> {
        let mut obligations = Vec::new();
        let root = top(formula, formula.root(), &mut obligations)?;
        let mut breakpoints: Vec<Rational> = obligations
            .iter()
            .filter_map(|obligation| match obligation {
                Obligation::Until { interval, .. } => Some(
                    [Some(interval.lower()), interval.upper()]
                        .into_iter()
                        .flatten()
                        .cloned()
                        .collect::<Vec<_>>(),
                ),
                Obligation::Origin(_) => None,
            })
            .flatten()
            .collect();
        breakpoints.sort();
        breakpoints.dedup();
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
            index: BTreeMap::new(),
            undefined: Vec::new(),
            max_states,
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
    pub fn undefined(&self, q: usize) -> Option<&Undefined> {
        self.undefined.get(q).and_then(Option::as_ref)
    }

    /// The index of the first instance for which `q` falsifies the clause:
    /// its value is false and it read every window's data.
    pub fn violated(&self, q: usize) -> Option<usize> {
        let state = self.states.get(q)?;
        (0..self.instances).find(|&at| {
            self.value(state, at) == Tri::False
                && !state.insufficient.get(at).copied().unwrap_or(true)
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
    fn value(&self, state: &WindowState, at: usize) -> Tri {
        let count = self.obligations.len();
        state
            .statuses
            .get(at * count..(at + 1) * count)
            .map_or(Tri::Unknown, |statuses| read_root(&self.root, statuses))
    }

    /// The pieces of the `h` axis on which every obligation decides alike:
    /// each breakpoint, and each open stretch between and around them, as
    /// constraints on the place `h` with a representative time stamp.
    pub fn pieces(&self, h: usize) -> Vec<(Vec<PlaceConstraint>, Rational)> {
        let zero = zero();
        let two = Rational::from_integer(Integer::one().add(&Integer::one()));
        let half = |value: &Rational| value.div(&two).unwrap_or_else(|| value.clone());
        let mut pieces = Vec::new();
        let mut previous: Option<&Rational> = None;
        for point in &self.breakpoints {
            match previous {
                None if point > &zero => pieces.push((
                    vec![PlaceConstraint::new(h, ClockOp::Less, point.clone())],
                    half(point),
                )),
                None => {}
                Some(low) => pieces.push((
                    vec![
                        PlaceConstraint::new(h, ClockOp::Greater, low.clone()),
                        PlaceConstraint::new(h, ClockOp::Less, point.clone()),
                    ],
                    half(&low.add(point)),
                )),
            }
            pieces.push((
                vec![PlaceConstraint::new(h, ClockOp::Equal, point.clone())],
                point.clone(),
            ));
            previous = Some(point);
        }
        match previous {
            Some(last) => pieces.push((
                vec![PlaceConstraint::new(h, ClockOp::Greater, last.clone())],
                last.add(&Rational::from_integer(Integer::one())),
            )),
            None => pieces.push((Vec::new(), zero)),
        }
        pieces
    }

    /// The state position 0 reads, at time 0.
    pub fn initial(&mut self, atoms: &mut Atoms<'_>) -> Read {
        let open = WindowState {
            tail: false,
            stamp: self.period.as_ref().map(|_| zero()),
            statuses: vec![
                Status::Open {
                    acc: Tri::False,
                    held: Tri::True,
                };
                self.obligations.len() * self.instances
            ],
            insufficient: vec![false; self.instances],
            undefined: None,
        };
        self.position(open, &zero(), true, false, atoms)
    }

    /// The state a position at `stamp` reads from automaton state `from`;
    /// `stutter` for an idle-tail position.
    pub fn step(
        &mut self,
        from: usize,
        stamp: Stamp<'_>,
        stutter: bool,
        atoms: &mut Atoms<'_>,
    ) -> Read {
        let Some(mut previous) = self.states.get(from).cloned() else {
            return Read::Fault(WindowFault::UnknownState);
        };
        let at = match (stamp, &previous.stamp) {
            (Stamp::At(stamp), None) => stamp.clone(),
            (Stamp::After(advance), Some(own)) => {
                let next = own.add(advance);
                // Past the last interval end every stamp reads alike, so
                // the state keeps one: the last end plus the period.
                let ceiling = match (self.breakpoints.last(), &self.period) {
                    (Some(last), Some(period)) => Some(last.add(period)),
                    _ => None,
                };
                match ceiling {
                    Some(ceiling) if next > ceiling => ceiling,
                    _ => next,
                }
            }
            _ => return Read::Fault(WindowFault::StampKind),
        };
        if previous.stamp.is_some() {
            previous.stamp = Some(at.clone());
        }
        self.position(previous, &at, false, stutter, atoms)
    }

    fn position(
        &mut self,
        previous: WindowState,
        stamp: &Rational,
        first: bool,
        stutter: bool,
        atoms: &mut Atoms<'_>,
    ) -> Read {
        let count = self.obligations.len();
        let mut next = WindowState {
            tail: previous.tail || stutter,
            ..previous
        };
        let mut undefined = None;
        if next.undefined.is_none() {
            for at in 0..self.instances {
                // Every atom at this position, in clause-node order, as the
                // evaluator reads them; the first undefined one stops.
                let mut values = BTreeMap::new();
                for &atom in &self.atoms {
                    let value = match atoms(at, atom) {
                        Ok(AtomReading::True) => Tri::True,
                        Ok(AtomReading::False) => Tri::False,
                        Ok(AtomReading::Undefined(UndefinedCause::InsufficientData(_))) => {
                            next.insufficient[at] = true;
                            Tri::Unknown
                        }
                        Ok(AtomReading::Undefined(cause)) => {
                            undefined = Some(Undefined {
                                instance: at,
                                atom,
                                cause,
                            });
                            break;
                        }
                        Err(stop) => return Read::Atom(stop),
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
                            if !interval.reaches(stamp) {
                                Status::Done(acc)
                            } else {
                                if interval.contains(stamp) {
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
        if let Some(&q) = self.index.get(&next) {
            return Read::State(q);
        }
        if u64::try_from(self.states.len()).unwrap_or(u64::MAX) >= self.max_states {
            return Read::AutomatonStates;
        }
        let q = self.states.len();
        self.index.insert(next.clone(), q);
        self.states.push(next);
        self.undefined.push(undefined);
        Read::State(q)
    }
}

/// FR-242's TT-2 translation read on one finite timed trace, as the
/// reference evaluator `evaluate_timed_at` reads it at the origin: the
/// positions have the time stamps `stamps` (non-decreasing) and
/// `atoms(atom, position)` gives each atom's reading. Every atom is read at
/// every position. A trace that ends while an obligation is open, its
/// window still reachable, leaves it unknown, as the evaluator's scan past
/// the trace does.
///
/// # Errors
///
/// [`WindowRefusal::UnsupportedForm`] for a clause that is not a
/// `BoundedWindow`, [`WindowRefusal::NestedWindow`] as the engine
/// refuses it, [`WindowRefusal::Broken`] for a broken invariant.
#[doc(hidden)]
pub fn bounded_window_verdict(
    node: &TemporalClauseNode,
    stamps: &[Rational],
    atoms: &mut dyn FnMut(FormulaNodeId, usize) -> AtomReading,
) -> Result<TemporalOutcome, WindowRefusal> {
    if !matches!(
        node.clause().timed_form(),
        Some(TimedPropertyForm::BoundedWindow { .. })
    ) {
        return Err(WindowRefusal::UnsupportedForm);
    }
    let clause = node.clause().evaluator_view();
    bounded_formula_verdict(clause.formula(), stamps, atoms)
}

/// FR-254's timed statistical event reader over one sampled trace.
pub fn bounded_formula_verdict(
    formula: &CheckedFormula,
    stamps: &[Rational],
    atoms: &mut dyn FnMut(FormulaNodeId, usize) -> AtomReading,
) -> Result<TemporalOutcome, WindowRefusal> {
    let mut window = WindowClaim::new(formula, 1, None, u64::MAX)?;
    let mut q = None;
    let mut undefined = None;
    let mut insufficient = None;
    for (position, stamp) in stamps.iter().enumerate() {
        let at = TemporalPosition::new(u64::try_from(position).unwrap_or(u64::MAX));
        let mut read = |_: usize, atom: FormulaNodeId| {
            let reading = atoms(atom, position);
            if let AtomReading::Undefined(UndefinedCause::InsufficientData(data)) = &reading {
                if insufficient.is_none() {
                    insufficient = Some(InsufficientDataEvaluation {
                        at,
                        atom,
                        data: *data,
                    });
                }
            }
            Ok(reading)
        };
        let read = match q {
            None => window.initial(&mut read),
            Some(from) => window.step(from, Stamp::At(stamp), false, &mut read),
        };
        q = Some(match read {
            Read::State(next) => next,
            Read::Fault(fault) => return Err(WindowRefusal::Broken(fault)),
            Read::Atom(_) | Read::AutomatonStates => {
                return Err(WindowRefusal::Broken(WindowFault::UnboundedReadStopped))
            }
        });
        if let Some(found) = q.and_then(|q| window.undefined(q)) {
            undefined.get_or_insert_with(|| UndefinedEvaluation {
                at,
                cause: found.cause.clone(),
            });
            break;
        }
    }
    let Some(q) = q else {
        return Ok(TemporalOutcome::Pending);
    };
    if let Some(undefined) = undefined {
        return Ok(TemporalOutcome::Undefined(undefined));
    }
    let state = window
        .state(q)
        .ok_or(WindowRefusal::Broken(WindowFault::UnknownState))?;
    Ok(match (window.value(state, 0), insufficient) {
        (_, Some(insufficient)) => TemporalOutcome::InsufficientData(insufficient),
        (Tri::False, None) => TemporalOutcome::Violated {
            at: TemporalPosition::new(0),
        },
        (Tri::True, None) => TemporalOutcome::Holds,
        (Tri::Unknown, None) => TemporalOutcome::Pending,
    })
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
) -> Result<Expr, WindowRefusal> {
    fold(
        &mut Top {
            formula,
            obligations,
        },
        node,
    )
}

/// [`top`] on a heap stack.
struct Top<'a> {
    formula: &'a CheckedFormula,
    obligations: &'a mut Vec<Obligation>,
}

impl Fold for Top<'_> {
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
                let interval = timed(interval.as_ref())?;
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
                        if interval.contains(&zero()) {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    UnaryTemporal::Historically => {
                        if interval.contains(&zero()) {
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
                let interval = timed(interval.as_ref())?;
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
                        if interval.contains(&zero()) {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    BinaryTemporal::Triggered => {
                        if interval.contains(&zero()) {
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

fn timed(interval: Option<&CheckedInterval>) -> Result<TimedInterval, WindowRefusal> {
    match interval {
        Some(CheckedInterval::Timed(interval)) if interval.is_bounded() => Ok(interval.clone()),
        _ => Err(WindowRefusal::UnsupportedForm),
    }
}

fn zero() -> Rational {
    Rational::from_integer(Integer::zero())
}

#[cfg(test)]
mod tests {
    use super::*;
    use filament_checked::construct::checked_formula;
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
    ) -> Result<Expr, WindowRefusal> {
        let Some(form) = formula.nodes().get(node.index()) else {
            return Err(WindowRefusal::FormulaNode);
        };
        let mut recurse = |child: FormulaNodeId| top_recursive(formula, child, obligations);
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
                let interval = timed(interval.as_ref())?;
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
                        if interval.contains(&zero()) {
                            origin(obligations, operand)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    UnaryTemporal::Historically => {
                        if interval.contains(&zero()) {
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
                let interval = timed(interval.as_ref())?;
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
                        if interval.contains(&zero()) {
                            origin(obligations, right)
                        } else {
                            Expr::Constant(false)
                        }
                    }
                    BinaryTemporal::Triggered => {
                        if interval.contains(&zero()) {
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

    fn rational(value: i64) -> Rational {
        Rational::from_integer(Integer::from(value))
    }

    /// An interval of each kind `top` tells apart: missing, bounded from 0,
    /// bounded away from 0, with no upper end, and a step interval.
    fn interval(rng: &mut Rng) -> Option<CheckedInterval> {
        let timed = |interval| Some(CheckedInterval::Timed(interval));
        match rng.below(8) {
            0 => None,
            1 | 2 => {
                timed(TimedInterval::new(rational(0), true, rational(2), true).expect("valid"))
            }
            3 | 4 => {
                timed(TimedInterval::new(rational(1), true, rational(3), false).expect("valid"))
            }
            5 => timed(TimedInterval::unbounded(rational(1), false).expect("valid")),
            6 => Some(CheckedInterval::Steps(
                filament_semantic_value::bound::TemporalInterval::new(
                    0,
                    filament_semantic_value::bound::TemporalUpper::Finite(2),
                )
                .expect("valid"),
            )),
            _ => timed(TimedInterval::new(rational(0), false, rational(1), true).expect("valid")),
        }
    }

    /// A random formula of at most `depth` levels in `nodes`, operands
    /// first; temporal operators mostly near the root, and rarely an
    /// aggregate or a node outside the arena.
    fn random_formula(
        rng: &mut Rng,
        nodes: &mut Vec<FormulaNode>,
        depth: usize,
        temporal: bool,
    ) -> FormulaNodeId {
        let id = FormulaNodeId::from_arena_index;
        let choice = if depth == 0 {
            rng.below(3)
        } else {
            rng.below(9)
        };
        let nested = temporal && rng.below(4) != 0;
        let node = match choice {
            0 => FormulaNode::Constant(rng.flip()),
            1 => FormulaNode::Holds,
            2 => match rng.below(40) {
                0 => FormulaNode::Aggregate,
                1 => FormulaNode::Not(id(usize::MAX)),
                _ => FormulaNode::Holds,
            },
            3 => FormulaNode::Not(random_formula(rng, nodes, depth - 1, temporal)),
            4 => {
                let left = random_formula(rng, nodes, depth - 1, temporal);
                FormulaNode::And(left, random_formula(rng, nodes, depth - 1, temporal))
            }
            5 => {
                let left = random_formula(rng, nodes, depth - 1, temporal);
                FormulaNode::Or(left, random_formula(rng, nodes, depth - 1, temporal))
            }
            6 => {
                let left = random_formula(rng, nodes, depth - 1, temporal);
                FormulaNode::Implies(left, random_formula(rng, nodes, depth - 1, temporal))
            }
            7 => FormulaNode::Unary {
                operator: [
                    UnaryTemporal::Eventually,
                    UnaryTemporal::Always,
                    UnaryTemporal::Once,
                    UnaryTemporal::Historically,
                ][rng.below(4)],
                interval: interval(rng),
                operand: random_formula(rng, nodes, depth - 1, !nested),
            },
            _ => {
                let operator = [
                    BinaryTemporal::Until,
                    BinaryTemporal::Release,
                    BinaryTemporal::Since,
                    BinaryTemporal::Triggered,
                ][rng.below(4)];
                let interval = interval(rng);
                let left = random_formula(rng, nodes, depth - 1, !nested);
                FormulaNode::Binary {
                    operator,
                    interval,
                    left,
                    right: random_formula(rng, nodes, depth - 1, !nested),
                }
            }
        };
        nodes.push(node);
        id(nodes.len() - 1)
    }

    /// `top` and `state` build the same expressions and obligations, in the
    /// same order, and raise the same refusal, as the recursive bodies; and
    /// `read` and `read_root` value each built expression as the recursive
    /// bodies do.
    #[trace("FR-356-AC-11", "TC-902")]
    #[test]
    fn window_walks_match_the_recursive_bodies() {
        let mut rng = Rng(0x9E37_79B9_7F4A_7C15);
        let (mut built, mut refused) = (0, 0);
        for _ in 0..4000 {
            let mut nodes = Vec::new();
            let depth = 1 + rng.below(6);
            let root = random_formula(&mut rng, &mut nodes, depth, true);
            let formula = checked_formula(nodes, root);

            let got = state(&formula, root);
            let expected = state_recursive(&formula, root);
            assert_eq!(format!("{got:?}"), format!("{expected:?}"));

            let mut walked = Vec::new();
            let mut oracle = Vec::new();
            let got = top(&formula, root, &mut walked);
            let expected = top_recursive(&formula, root, &mut oracle);
            assert_eq!(format!("{got:?}"), format!("{expected:?}"));
            assert_eq!(format!("{walked:?}"), format!("{oracle:?}"));
            let Ok(root) = expected else {
                refused += 1;
                continue;
            };
            built += 1;

            // Most nodes are read with a value; the rest read unknown.
            let mut values = BTreeMap::new();
            for atom in (0..formula.nodes().len()).filter_map(|index| formula.node_id(index)) {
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
            assert_eq!(
                read_root(&root, &statuses),
                read_root_recursive(&root, &statuses)
            );
            assert_eq!(read(&root, &values), read_recursive(&root, &values));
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
        }
        assert!(
            built > 500 && refused > 500,
            "{built} built, {refused} refused"
        );
    }

    /// A 1,000,000-deep expression, through every connective, drops on a
    /// 512 KiB stack.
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
