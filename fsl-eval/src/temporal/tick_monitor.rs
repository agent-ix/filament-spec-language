// SPDX-License-Identifier: AGPL-3.0-or-later
//! The reference evaluator of a tick-monitor plan (FSL FR-251, FR-251-AC-7).
//!
//! It evaluates the declarative meaning of a timed clause over a stream of
//! counter readings, directly and without the plan's entries: the half-open
//! tick cover `[k, k + 1)` widened by the uncertainty `u` to
//! `[k - u, k + 1 + u)` (FSpec FR-160 "Counter-tick intervals and
//! endpoints"), three-valued results with `pending` and `indeterminate`,
//! counter width and the reading-gap fault, and watermarks.
//!
//! Every value is a pair of possibility sets over `{true, false}`: the
//! *open* set, which counts events that may still arrive, and the *closed*
//! set, which assumes no further event. A singleton open set is a verdict.
//! Otherwise the result is `pending` when the closed set is a singleton (the
//! declared progress resolves it) and `indeterminate` when the closed
//! evidence stays conflicting. Boolean and temporal operators lift pointwise
//! over the sets. Time stamps compare by their widened covers: the offset of
//! two stamps `d` ticks apart is the open interval `(d - w, d + w)` with
//! `w = 1 + 2u`; an offset between an event and itself is exactly 0.
//!
//! Every interval operator, at any depth, keeps its entries in a buffer of
//! the plan's capacity and retention ([`TickShape`]). An event that would
//! exceed a buffer is merged with the newest entry into one `lost` entry that
//! spans both: no event disappears, and any result that depends on a lost
//! entry and is not otherwise decided settles `Incomplete`. An instance
//! settles when its value is final or its lookahead has passed, and an entry
//! is dropped once it is settled, reported and past its retention. Unbounded
//! operators keep a constant-size accumulator per live instance, bounded by
//! the shared activation capacity.

use std::collections::BTreeMap;
use std::convert::Infallible;

use filament_checked::model::temporal::{Activation, CheckedFormula, FormulaNode, FormulaNodeId};
use filament_exact::{Bounds, Integer, Rational, Stop, StorageBox, StorageBudget};
use fsl_foundation::walk::{fold, Entered, Fold, Kids};

use super::numbers::Numbers;
use super::tick_shape::{temporal_leaves, TickShape};

/// An exact tick-interval bound of one interval operator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TickBound {
    /// Lower endpoint in ticks.
    pub lower: StorageBox<Rational>,
    /// Whether the lower endpoint is included.
    pub lower_closed: bool,
    /// Upper endpoint in ticks, or `None` for `[a, *]` (FR-943).
    pub upper: Option<StorageBox<Rational>>,
    /// Whether the upper endpoint is included.
    pub upper_closed: bool,
}

/// What the reference evaluator needs to know about one plan.
#[derive(Clone, Debug)]
pub struct TickMonitorSpec<'f> {
    /// The checked formula.
    pub formula: &'f CheckedFormula,
    /// The clause activation.
    pub activation: Activation,
    /// The tick bound of each interval operator, by formula node index.
    pub bounds: BTreeMap<usize, TickBound>,
    /// The clock uncertainty in ticks, at least 0.
    pub uncertainty: StorageBox<Rational>,
    /// The counter width in bits.
    pub width_bits: u32,
    /// The largest admitted tick difference between consecutive readings.
    pub max_reading_gap: u64,
    /// The buffer capacity of each buffered operator, by formula node index.
    pub capacities: BTreeMap<usize, u64>,
    /// The bound on live activations of the root (`monitor.max_activations`);
    /// an `on origin` root with capacity 0 is never started.
    pub activation_capacity: u64,
    /// The `holds` atoms with no admitted projection, by formula index.
    pub unprojectable: std::collections::BTreeSet<usize>,
    /// Whether a reading is the exact instant (a position counter, FR-251
    /// "Exact position readings"): a distance is then known, not covered by
    /// `[k, k + 1)` widened by the uncertainty, so a witness exactly at a
    /// bound is determinate.
    pub exact: bool,
}

/// One input of the reference evaluator.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum TickStep {
    /// A counter reading that creates an event position.
    Reading {
        /// The raw (wrapping) counter reading.
        reading: u64,
        /// The truth of each `holds` atom, by formula node index.
        atoms: BTreeMap<usize, bool>,
        /// Whether the activation guard holds at this event.
        guard: bool,
    },
    /// A bare counter poll: no event position, no entry call.
    Poll {
        /// The raw counter reading.
        reading: u64,
    },
    /// An admitted progress assertion: no event at or before `boundary`
    /// arrives later.
    Watermark {
        /// The unwrapped history-boundary tick.
        boundary: u64,
    },
}

/// Why a step was not applied.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum TickStepError {
    /// A `holds` atom of the formula has no value in the event.
    #[error("event is missing the value of atom {atom}")]
    MissingAtom {
        /// The formula node index of the atom.
        atom: usize,
    },
    /// An event arrived at a tick the watermark already covered.
    #[error("event at tick {tick} is not after the watermark {boundary}")]
    EventBehindWatermark {
        /// The unwrapped event tick.
        tick: i128,
        /// The asserted boundary.
        boundary: i128,
    },
}

/// The settlement of one obligation instance.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum TickOutcome {
    /// Definitely true.
    True,
    /// Definitely false.
    False,
    /// Declared progress could still resolve the verdict.
    Pending,
    /// Closed evidence stays conflicting.
    Indeterminate,
    /// A buffer limit hid evidence; `capacity` is the buffer's capacity.
    Incomplete {
        /// The capacity that was reached.
        capacity: u64,
    },
    /// An atom of the formula has no admitted projection, so the instances
    /// that read it settle `Incomplete(LimitReached{atom_projection})`
    /// (FSpec FR-487-AC-12).
    AtomProjection {
        /// The formula index of the atom.
        atom: usize,
    },
    /// The root activation exceeded the activation capacity and was not
    /// started.
    ActivationLimit {
        /// The activation capacity.
        capacity: u64,
    },
    /// The instance was open across a reading-gap fault.
    Failed {
        /// The checked gap in ticks.
        gap: u64,
        /// The plan's maximum reading gap.
        max_reading_gap: u64,
    },
}

/// One emitted result: the instance and its new outcome.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct TickResult {
    /// The formula node index of the subformula.
    pub subformula: usize,
    /// The event position the instance began at.
    pub position: usize,
    /// The unwrapped tick of that event.
    pub origin: i128,
    /// The outcome.
    pub outcome: TickOutcome,
}

/// What hid evidence from a value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Lost {
    /// The buffer of this interval operator overflowed.
    Buffer(usize),
    /// The activation capacity refused the instance.
    Activation,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Poss {
    t: bool,
    f: bool,
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Val {
    open: Poss,
    closed: Poss,
    /// What hid evidence that this value depends on; the left operand's
    /// wins.
    lost: Option<Lost>,
    /// The lowest atom without an admitted projection that this value
    /// depends on (FSpec FR-487-AC-12).
    atom: Option<usize>,
}

const BOTH: Poss = Poss { t: true, f: true };
const ONLY_T: Poss = Poss { t: true, f: false };
const ONLY_F: Poss = Poss { t: false, f: true };

impl Val {
    const TRUE: Self = Self::fixed(ONLY_T);
    const FALSE: Self = Self::fixed(ONLY_F);
    const UNKNOWN: Self = Self::fixed(BOTH);
    const fn fixed(poss: Poss) -> Self {
        Self {
            open: poss,
            closed: poss,
            lost: None,
            atom: None,
        }
    }
    fn of(value: bool) -> Self {
        if value {
            Self::TRUE
        } else {
            Self::FALSE
        }
    }
    fn lost_by(lost: Lost) -> Self {
        Self {
            lost: Some(lost),
            ..Self::UNKNOWN
        }
    }
    fn not(self) -> Self {
        let flip = |p: Poss| Poss { t: p.f, f: p.t };
        Self {
            open: flip(self.open),
            closed: flip(self.closed),
            lost: self.lost,
            atom: self.atom,
        }
    }
    fn and(self, other: Self) -> Self {
        let both = |a: Poss, b: Poss| Poss {
            t: a.t && b.t,
            f: a.f || b.f,
        };
        Self {
            open: both(self.open, other.open),
            closed: both(self.closed, other.closed),
            lost: self.lost.or(other.lost),
            atom: match (self.atom, other.atom) {
                (Some(a), Some(b)) => Some(a.min(b)),
                (a, b) => a.or(b),
            },
        }
    }
    fn or(self, other: Self) -> Self {
        self.not().and(other.not()).not()
    }
    fn outcome(self, capacities: &BTreeMap<usize, u64>, activation: u64) -> TickOutcome {
        match (self.open.t, self.open.f) {
            (true, false) => TickOutcome::True,
            (false, _) => TickOutcome::False,
            _ if self.atom.is_some() => TickOutcome::AtomProjection {
                atom: self.atom.unwrap_or(0),
            },
            _ => match self.lost {
                Some(Lost::Buffer(node)) => TickOutcome::Incomplete {
                    capacity: capacities.get(&node).copied().unwrap_or(0),
                },
                Some(Lost::Activation) => TickOutcome::ActivationLimit {
                    capacity: activation,
                },
                None if self.closed.t != self.closed.f => TickOutcome::Pending,
                None => TickOutcome::Indeterminate,
            },
        }
    }
    fn is_final(self) -> bool {
        self.open.t != self.open.f
    }
}

#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum Membership {
    All,
    Some,
    No,
}

/// One entry of an interval operator's buffer: one event, or, once the buffer
/// overflowed, a run of events merged into one `lost` entry.
#[derive(Clone, Copy, Debug)]
struct Cell {
    first: usize,
    last: usize,
    t_first: i128,
    t_last: i128,
    lost: bool,
    /// The value, once the instance can no longer change.
    set: Option<Val>,
    /// The outcome last reported.
    rep: Option<TickOutcome>,
}

struct Event {
    tick: i128,
    atoms: BTreeMap<usize, bool>,
    guard: bool,
}

/// A live instance of an unbounded operator, or of a root that is not an
/// interval operator: a constant-size accumulator (FSL FR-251 "State").
#[derive(Clone, Copy, Debug)]
struct Elem {
    node: usize,
    pos: usize,
    acc: Val,
    pfx: Val,
    rep: Option<TickOutcome>,
}

/// `value` as a whole tick count; a value past the `i128` range saturates.
/// Saturation never changes a comparison: an admitted tick grows by less than
/// `2^width_bits` per reading (the wire format admits 1 to 64 bits) or is a `u64`
/// watermark plus one, so every tick distance a threshold is compared with
/// lies strictly inside the `i128` range by more than the one step the
/// endpoint adjustments of [`Thresholds::of`] take.
fn tick_of(value: &Integer, numbers: Numbers<'_>) -> Result<i128, Stop> {
    Ok(match numbers.to_i128(value)? {
        Some(tick) => tick,
        None if value.is_negative() => i128::MIN,
        None => i128::MAX,
    })
}

/// The whole tick distances at which a distance `d` meets the endpoints of
/// one interval bound under the cover width `w`: every comparison of a tick
/// distance with the bound, decided once when the evaluator is built.
#[derive(Clone, Copy, Debug)]
struct Thresholds {
    /// Whether the distance 0 lies inside the bound.
    zero_inside: bool,
    /// Whether the lower endpoint is above 0.
    lower_positive: bool,
    /// The least `d` with `d >= lower`.
    lower_ceiling: i128,
    /// The least `d` past the lower endpoint, by its closedness.
    exact_lower: i128,
    /// The greatest `d` before the upper endpoint, by its closedness.
    exact_upper: Option<i128>,
    /// The least `d` with `d - w >= lower`.
    cover_lower_from: i128,
    /// The greatest `d` with `d + w <= lower`.
    cover_lower_until: i128,
    /// The greatest `d` with `d + w <= upper`.
    cover_upper_until: Option<i128>,
    /// The least `d` with `d - w >= upper`.
    cover_upper_from: Option<i128>,
}

impl Thresholds {
    fn of(
        (lower, lower_closed): (&Rational, bool),
        (upper, upper_closed): (Option<&Rational>, bool),
        width: &Rational,
        numbers: Numbers<'_>,
    ) -> Result<Self, Stop> {
        let ceiling =
            |value: &Rational| -> Result<i128, Stop> { tick_of(&numbers.ceiling(value)?, numbers) };
        let floor =
            |value: &Rational| -> Result<i128, Stop> { tick_of(&numbers.floor(value)?, numbers) };
        let zero = numbers.zero()?;
        let from_zero = numbers.order(&zero, lower)?;
        let above = from_zero.is_gt() || (from_zero.is_eq() && lower_closed);
        let below = match upper {
            None => true,
            Some(upper) => {
                let order = numbers.order(&zero, upper)?;
                order.is_lt() || (order.is_eq() && upper_closed)
            }
        };
        let lower_ceiling = ceiling(lower)?;
        let exact_lower = if lower_closed {
            lower_ceiling
        } else {
            floor(lower)?.saturating_add(1)
        };
        let (exact_upper, cover_upper_until, cover_upper_from) = match upper {
            None => (None, None, None),
            Some(upper) => (
                Some(if upper_closed {
                    floor(upper)?
                } else {
                    ceiling(upper)?.saturating_sub(1)
                }),
                Some(floor(&numbers.sub(upper, width)?)?),
                Some(ceiling(&numbers.add(upper, width)?)?),
            ),
        };
        Ok(Self {
            zero_inside: above && below,
            lower_positive: from_zero.is_lt(),
            lower_ceiling,
            exact_lower,
            exact_upper,
            cover_lower_from: ceiling(&numbers.add(lower, width)?)?,
            cover_lower_until: floor(&numbers.sub(lower, width)?)?,
            cover_upper_until,
            cover_upper_from,
        })
    }
}

/// The whole tick ages of one operator's entries: the age at which an
/// instance's lookahead has passed, and the age past its retention.
#[derive(Clone, Copy, Debug)]
struct Ages {
    settled: Option<i128>,
    retained: i128,
}

/// How a temporal operator reads one operand expression: `(index, event)`
/// to its value.
type Read<'r> = &'r mut dyn FnMut(usize, usize) -> Val;

/// What an open expression node combines once its operands are read.
#[derive(Clone, Copy)]
enum Pending {
    Not,
    And,
    Or,
    Implies,
    /// The temporal operator `(node, event)`: its value is computed again
    /// over the operand values, in the order the first pass read them.
    Temporal(usize, usize),
}

/// The walk of [`TickMonitorReference::expr`]: an expression node at an
/// event. A Boolean node names its operands; a temporal operator is computed
/// once with a reader that only records the operand expressions it reads,
/// which become its children, and once more on exit with their values.
struct Operands<'m, 'f> {
    monitor: &'m TickMonitorReference<'f>,
}

impl Fold for Operands<'_, '_> {
    type Node = (usize, usize);
    type Frame = Pending;
    type Out = Val;
    type Err = Infallible;

    fn enter(
        &mut self,
        (index, pos): (usize, usize),
        kids: &mut Kids<'_, '_, (usize, usize)>,
    ) -> Result<Entered<Pending, Val>, Infallible> {
        let monitor = self.monitor;
        let binary = |pending, a: &FormulaNodeId, b: &FormulaNodeId, kids: &mut Kids<'_, '_, _>| {
            kids.extend([(a.index(), pos), (b.index(), pos)]);
            Entered::Open(pending)
        };
        Ok(match &monitor.spec.formula.nodes()[index] {
            FormulaNode::Constant(value) => Entered::Done(Val::of(*value)),
            FormulaNode::Holds if monitor.spec.unprojectable.contains(&index) => {
                Entered::Done(Val {
                    atom: Some(index),
                    ..Val::UNKNOWN
                })
            }
            FormulaNode::Holds => Entered::Done(
                monitor.events[pos]
                    .atoms
                    .get(&index)
                    .map_or(Val::UNKNOWN, |value| Val::of(*value)),
            ),
            FormulaNode::Aggregate => Entered::Done(Val::UNKNOWN),
            FormulaNode::Not(operand) => {
                kids.push((operand.index(), pos));
                Entered::Open(Pending::Not)
            }
            FormulaNode::And(a, b) => binary(Pending::And, a, b, kids),
            FormulaNode::Or(a, b) => binary(Pending::Or, a, b, kids),
            FormulaNode::Implies(a, b) => binary(Pending::Implies, a, b, kids),
            FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                let mut reads = Vec::new();
                let value = monitor.temporal_val_reading(index, pos, &mut |child, at| {
                    reads.push((child, at));
                    Val::UNKNOWN
                });
                if reads.is_empty() {
                    Entered::Done(value)
                } else {
                    kids.extend(reads);
                    Entered::Open(Pending::Temporal(index, pos))
                }
            }
        })
    }

    fn exit(&mut self, pending: Pending, kids: &mut [Val]) -> Result<Val, Infallible> {
        let operand = |at: usize| kids.get(at).copied().unwrap_or(Val::UNKNOWN);
        Ok(match pending {
            Pending::Not => operand(0).not(),
            Pending::And => operand(0).and(operand(1)),
            Pending::Or => operand(0).or(operand(1)),
            Pending::Implies => operand(0).not().or(operand(1)),
            Pending::Temporal(index, pos) => {
                let mut values = kids.iter().copied();
                self.monitor.temporal_val_reading(index, pos, &mut |_, _| {
                    values.next().unwrap_or(Val::UNKNOWN)
                })
            }
        })
    }
}

/// The streaming reference evaluator of one plan.
pub struct TickMonitorReference<'f> {
    spec: TickMonitorSpec<'f>,
    shape: TickShape,
    /// The thresholds of each interval bound, by formula node index.
    thresholds: BTreeMap<usize, Thresholds>,
    /// The thresholds of `[0, *]`, read by an unbounded past operator written
    /// with no interval.
    whole: Thresholds,
    /// The ages of each operator's entries, by formula node index.
    ages: BTreeMap<usize, Ages>,
    events: Vec<Event>,
    watermark: i128,
    now: i128,
    hz: i128,
    baseline: Option<u64>,
    cells: BTreeMap<usize, Vec<Cell>>,
    /// The summary cell of each unbounded past operator: the accumulator the
    /// entries that aged out were folded into, in the operator's polarity
    /// (FR-251 "Summary cell"). It starts `indeterminate`: the monitor does not
    /// observe the system's origin (`HistoryCutoff`).
    summary: BTreeMap<usize, Val>,
    elems: Vec<Elem>,
    /// Values of unbounded or root instances that finished or were refused.
    ufinal: BTreeMap<(usize, usize), Val>,
    /// The unwrapped tick history restarts at after a reading-gap fault
    /// (FR-251-AC-15); past operators reaching before it are indeterminate.
    history_start: Option<i128>,
    emitted: BTreeMap<(usize, usize), TickOutcome>,
}

impl<'f> TickMonitorReference<'f> {
    /// A fresh evaluator for `spec` with the unwrapped time at 0; its shape
    /// and the thresholds of its bounds are computed under `limits` and held
    /// from `storage`.
    ///
    /// # Errors
    ///
    /// The stop of an exact sum, order or copy, or of holding a result.
    pub fn new(
        spec: TickMonitorSpec<'f>,
        limits: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let numbers = Numbers::under(limits, storage);
        let shape = TickShape::of(
            spec.formula,
            &spec.bounds,
            &spec.uncertainty,
            limits,
            storage,
        )?;
        let width = shape.width();
        let mut thresholds = BTreeMap::new();
        for (node, bound) in &spec.bounds {
            limits.poll()?;
            let of = Thresholds::of(
                (&bound.lower, bound.lower_closed),
                (bound.upper.as_deref(), bound.upper_closed),
                width,
                numbers,
            )?;
            thresholds.insert(*node, of);
        }
        let whole = Thresholds::of((&numbers.zero()?, true), (None, false), width, numbers)?;
        let mut ages = BTreeMap::new();
        for (node, info) in shape.nodes() {
            limits.poll()?;
            let settled = match info.lookahead.as_deref() {
                Some(lookahead) => Some(tick_of(&numbers.ceiling(lookahead)?, numbers)?),
                None => None,
            };
            let retained = tick_of(&numbers.ceiling(&info.retention)?, numbers)?;
            ages.insert(*node, Ages { settled, retained });
        }
        let cells = shape
            .nodes()
            .iter()
            .filter(|(_, node)| node.buffered)
            .map(|(index, _)| (*index, Vec::new()))
            .collect();
        let summary = Self::unbounded_past(&shape)
            .into_iter()
            .map(|node| (node, Val::UNKNOWN))
            .collect();
        Ok(Self {
            spec,
            shape,
            thresholds,
            whole,
            ages,
            events: Vec::new(),
            watermark: -1,
            now: 0,
            hz: 0,
            baseline: None,
            cells,
            summary,
            elems: Vec::new(),
            ufinal: BTreeMap::new(),
            history_start: None,
            emitted: BTreeMap::new(),
        })
    }

    /// The formula nodes that keep a buffer: the interval operators with an
    /// upper bound and every past operator.
    ///
    /// # Errors
    ///
    /// The stop of computing the shape under `limits` and `storage`.
    pub fn buffered_nodes(
        spec: &TickMonitorSpec<'_>,
        limits: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Vec<usize>, Stop> {
        let shape = TickShape::of(
            spec.formula,
            &spec.bounds,
            &spec.uncertainty,
            limits,
            storage,
        )?;
        Ok(shape
            .nodes()
            .iter()
            .filter(|(_, node)| node.buffered)
            .map(|(index, _)| *index)
            .collect())
    }

    /// The past operators with no upper bound (`once`, `historically`, `since`
    /// and `triggered` with no interval or `[a, *]`).
    fn unbounded_past(shape: &TickShape) -> Vec<usize> {
        shape
            .nodes()
            .iter()
            .filter(|(_, node)| {
                !node.future
                    && node
                        .bound
                        .as_ref()
                        .is_none_or(|bound| bound.upper.is_none())
            })
            .map(|(index, _)| *index)
            .collect()
    }

    fn is_future(&self, node: usize) -> bool {
        self.shape.node(node).is_some_and(|shape| shape.future)
    }

    /// Whether the cell `dmin..=dmax` ticks from an instance of `node` lies
    /// inside the bound of `node`: the distances are compared with the
    /// bound's whole thresholds ([`Thresholds`]).
    fn member(&self, node: usize, dmin: i128, dmax: i128, same: bool) -> Membership {
        // An unbounded past operator written with no interval reads `[0, *]`.
        let bound = match self.thresholds.get(&node) {
            Some(bound) => bound,
            None if self.summary.contains_key(&node) => &self.whole,
            None => return Membership::All,
        };
        if same {
            return if bound.zero_inside {
                Membership::All
            } else {
                Membership::No
            };
        }
        if self.spec.exact {
            let at_lower = |d: i128| d >= bound.exact_lower;
            let at_upper = |d: i128| bound.exact_upper.is_none_or(|upper| d <= upper);
            let inside = |d: i128| at_lower(d) && at_upper(d);
            return if inside(dmin) && inside(dmax) {
                Membership::All
            } else if !at_lower(dmax) || !at_upper(dmin) {
                Membership::No
            } else {
                Membership::Some
            };
        }
        let within = bound.cover_upper_until.is_none_or(|upper| dmax <= upper);
        let beyond = bound.cover_upper_from.is_some_and(|upper| dmin >= upper);
        if dmin >= bound.cover_lower_from && within {
            Membership::All
        } else if dmax <= bound.cover_lower_until || beyond {
            Membership::No
        } else {
            Membership::Some
        }
    }

    /// Whether an instance of `node` at `tick` can gain no more events.
    fn closed(&self, node: usize, tick: i128) -> bool {
        self.thresholds
            .get(&node)
            .and_then(|bound| bound.cover_upper_from)
            .is_some_and(|upper| self.hz - tick >= upper)
    }

    fn member_val(member: Membership) -> Val {
        match member {
            Membership::All => Val::TRUE,
            Membership::Some => Val::UNKNOWN,
            Membership::No => Val::FALSE,
        }
    }

    /// The left operand `phi` of `node` at a cell `dmin..=dmax` ticks from the
    /// instance, counted only where the cell is at least the lower bound away:
    /// the left operand of `since`, `triggered`, `until` and `release` ranges
    /// over `[a, d)` (ADR-018 IV-2). Where that is uncertain the operand may
    /// or may not be required.
    fn guard(&self, node: usize, phi: Val, dmin: i128, dmax: i128, same: bool) -> Val {
        let Some(bound) = self.thresholds.get(&node) else {
            return phi;
        };
        if !bound.lower_positive {
            return phi;
        }
        // The offset 0 of an event and itself lies below a positive lower
        // bound.
        if same {
            return Val::TRUE;
        }
        let (reached, absent) = if self.spec.exact {
            (dmin >= bound.lower_ceiling, dmax < bound.lower_ceiling)
        } else {
            (
                dmin >= bound.cover_lower_from,
                dmax <= bound.cover_lower_until,
            )
        };
        if reached {
            phi
        } else if absent {
            Val::TRUE
        } else {
            phi.or(Val::UNKNOWN)
        }
    }

    /// The value of the Boolean expression `index` at event `pos`.
    ///
    /// A temporal operator reads its operand expressions at other events,
    /// and they may hold temporal operators again, so the expression and
    /// every operator it reaches are walked from one heap stack
    /// ([`Operands`]).
    fn expr(&self, index: usize, pos: usize) -> Val {
        let Ok(value) = fold(&mut Operands { monitor: self }, (index, pos));
        value
    }

    /// The value of the temporal operator `node` at event `pos`.
    fn temporal_val(&self, node: usize, pos: usize) -> Val {
        self.temporal_val_reading(node, pos, &mut |child, at| self.expr(child, at))
    }

    /// The value of the temporal operator `node` at event `pos`, reading each
    /// operand expression it needs through `read`. Which operands it reads,
    /// and in what order, depends on the buffers only, never on a value
    /// `read` returns.
    fn temporal_val_reading(&self, node: usize, pos: usize, read: Read<'_>) -> Val {
        if self.cells.contains_key(&node) {
            return self.cell_val(node, pos, read);
        }
        if let Some(elem) = self.elems.iter().find(|e| e.node == node && e.pos == pos) {
            return self.elem_val_reading(elem, read);
        }
        self.ufinal
            .get(&(node, pos))
            .copied()
            .unwrap_or(Val::UNKNOWN)
    }

    fn cell_val(&self, node: usize, pos: usize, read: Read<'_>) -> Val {
        let Some(cells) = self.cells.get(&node) else {
            return Val::UNKNOWN;
        };
        let Some(index) = cells.iter().position(|c| c.first <= pos && pos <= c.last) else {
            return Val::UNKNOWN;
        };
        let cell = &cells[index];
        if cell.lost {
            return Val::lost_by(Lost::Buffer(node));
        }
        match cell.set {
            Some(value) => value,
            None => self.compute_reading(node, pos, cell.t_first, read),
        }
    }

    /// An operand of `owner` at `cell`: lost when the cell was merged.
    fn operand(&self, owner: usize, child: usize, cell: &Cell) -> Val {
        self.operand_reading(owner, child, cell, &mut |child, at| self.expr(child, at))
    }

    fn operand_reading(&self, owner: usize, child: usize, cell: &Cell, read: Read<'_>) -> Val {
        if cell.lost {
            return Val::lost_by(Lost::Buffer(owner));
        }
        read(child, cell.first)
    }

    /// Evaluate the interval operator `node` for the instance at event `pos`
    /// (tick `tick`) over its buffer.
    fn compute(&self, node: usize, pos: usize, tick: i128) -> Val {
        self.compute_reading(node, pos, tick, &mut |child, at| self.expr(child, at))
    }

    fn compute_reading(&self, node: usize, pos: usize, tick: i128, read: Read<'_>) -> Val {
        let (Some(info), Some(cells)) = (self.shape.node(node), self.cells.get(&node)) else {
            return Val::UNKNOWN;
        };
        let polar = |value: Val| if info.dual { value.not() } else { value };
        let phi = |cell: &Cell, read: Read<'_>| match info.left {
            Some(child) => polar(self.operand_reading(node, child, cell, read)),
            None => Val::TRUE,
        };
        let psi =
            |cell: &Cell, read: Read<'_>| polar(self.operand_reading(node, info.right, cell, read));
        let mut acc = self.summary.get(&node).copied().unwrap_or(Val::FALSE);
        if info.future {
            let mut prefix = Val::TRUE;
            for cell in cells.iter().filter(|cell| cell.first >= pos) {
                let same = cell.first == pos && cell.last == pos;
                let member = self.member(node, cell.t_first - tick, cell.t_last - tick, same);
                acc = acc.or(Self::member_val(member).and(psi(cell, read)).and(prefix));
                prefix = prefix.and(self.guard(
                    node,
                    phi(cell, read),
                    cell.t_first - tick,
                    cell.t_last - tick,
                    same,
                ));
            }
            if !self.closed(node, tick) {
                acc = acc.or(Val {
                    open: BOTH,
                    closed: ONLY_F,
                    lost: None,
                    atom: None,
                }
                .and(prefix));
            }
        } else {
            for cell in cells.iter().filter(|cell| cell.last <= pos) {
                let same = cell.first == pos && cell.last == pos;
                let member = self.member(node, tick - cell.t_last, tick - cell.t_first, same);
                acc = acc
                    .and(self.guard(
                        node,
                        phi(cell, read),
                        tick - cell.t_last,
                        tick - cell.t_first,
                        same,
                    ))
                    .or(Self::member_val(member).and(psi(cell, read)));
            }
            if let Some(start) = self
                .history_start
                .filter(|_| !self.summary.contains_key(&node))
            {
                // History before the marker is gone: an event there could have
                // been in the window, and nothing says whether it was.
                let before = start - 1;
                if self.member(node, tick - before, tick - before, false) != Membership::No {
                    acc = acc.or(Val::UNKNOWN);
                }
            }
        }
        polar(acc)
    }

    /// The interval operator whose buffer carries the operands of the
    /// unbounded operator `node`: its lowest-numbered interval operand.
    fn carrier(&self, node: usize) -> Option<usize> {
        let info = self.shape.node(node)?;
        info.left
            .into_iter()
            .chain([info.right])
            .flat_map(|operand| temporal_leaves(self.spec.formula, operand))
            .find(|leaf| self.cells.contains_key(leaf))
    }

    fn fold_cell(
        &self,
        node: usize,
        origin: (usize, i128),
        cell: &Cell,
        acc: (Val, Val),
        carrier: usize,
    ) -> (Val, Val) {
        self.fold_cell_reading(node, origin, cell, acc, carrier, &mut |child, at| {
            self.expr(child, at)
        })
    }

    fn fold_cell_reading(
        &self,
        node: usize,
        origin: (usize, i128),
        cell: &Cell,
        (acc, pfx): (Val, Val),
        carrier: usize,
        read: Read<'_>,
    ) -> (Val, Val) {
        let Some(info) = self.shape.node(node) else {
            return (acc, pfx);
        };
        let polar = |value: Val| if info.dual { value.not() } else { value };
        let (psi, phi) = if cell.lost {
            (
                Val::lost_by(Lost::Buffer(carrier)),
                Val::lost_by(Lost::Buffer(carrier)),
            )
        } else {
            (
                polar(read(info.right, cell.first)),
                info.left
                    .map_or(Val::TRUE, |left| polar(read(left, cell.first))),
            )
        };
        // A distance below the interval's lower bound holds no witness
        // (`[a, *]`, FR-943).
        let member = Self::member_val(self.member(
            node,
            cell.t_first - origin.1,
            cell.t_last - origin.1,
            cell.first == origin.0 && cell.last == origin.0,
        ));
        (
            acc.or(member.and(psi).and(pfx)),
            pfx.and(self.guard(
                node,
                phi,
                cell.t_first - origin.1,
                cell.t_last - origin.1,
                cell.first == origin.0 && cell.last == origin.0,
            )),
        )
    }

    fn elem_val(&self, elem: &Elem) -> Val {
        self.elem_val_reading(elem, &mut |child, at| self.expr(child, at))
    }

    fn elem_val_reading(&self, elem: &Elem, read: Read<'_>) -> Val {
        let Some(info) = self.shape.node(elem.node) else {
            return read(elem.node, elem.pos);
        };
        let polar = |value: Val| if info.dual { value.not() } else { value };
        let (mut acc, mut pfx) = (elem.acc, elem.pfx);
        if let Some(carrier) = self.carrier(elem.node) {
            for cell in self
                .cells
                .get(&carrier)
                .into_iter()
                .flatten()
                .filter(|cell| cell.last >= elem.pos)
            {
                (acc, pfx) = self.fold_cell_reading(
                    elem.node,
                    (elem.pos, self.events[elem.pos].tick),
                    cell,
                    (acc, pfx),
                    carrier,
                    read,
                );
            }
        }
        let open = Val {
            open: BOTH,
            closed: ONLY_F,
            lost: None,
            atom: None,
        };
        polar(acc.or(open.and(pfx)))
    }

    fn outcome_of(&self, value: Val) -> TickOutcome {
        value.outcome(&self.spec.capacities, self.spec.activation_capacity)
    }

    /// Apply one step and return the results whose outcome changed.
    pub fn step(&mut self, step: &TickStep) -> Result<Vec<TickResult>, TickStepError> {
        match step {
            TickStep::Poll { .. } => Ok(Vec::new()),
            TickStep::Watermark { boundary } => {
                self.watermark = self.watermark.max(i128::from(*boundary));
                self.hz = self.now.max(self.watermark + 1);
                self.settle();
                let mut results = self.report(true);
                self.drop_cells();
                results.sort_by_key(|r| (r.subformula, r.position));
                Ok(results)
            }
            TickStep::Reading {
                reading,
                atoms,
                guard,
            } => self.reading(*reading, atoms, *guard),
        }
    }

    fn modulus(&self) -> i128 {
        1_i128 << self.spec.width_bits
    }

    fn reading(
        &mut self,
        reading: u64,
        atoms: &BTreeMap<usize, bool>,
        guard: bool,
    ) -> Result<Vec<TickResult>, TickStepError> {
        let delta = match self.baseline {
            None => 0,
            Some(base) => (i128::from(reading) - i128::from(base)).rem_euclid(self.modulus()),
        };
        if delta > i128::from(self.spec.max_reading_gap) {
            self.baseline = Some(reading);
            self.now += delta;
            return Ok(self.gap(u64::try_from(delta).unwrap_or(u64::MAX)));
        }
        for (index, node) in self.spec.formula.nodes().iter().enumerate() {
            if matches!(node, FormulaNode::Holds)
                && !self.spec.unprojectable.contains(&index)
                && !atoms.contains_key(&index)
            {
                return Err(TickStepError::MissingAtom { atom: index });
            }
        }
        let tick = self.now + delta;
        if tick <= self.watermark {
            return Err(TickStepError::EventBehindWatermark {
                tick,
                boundary: self.watermark,
            });
        }
        self.baseline = Some(reading);
        self.now = tick;
        self.hz = tick;
        self.settle();
        self.drop_cells();
        let position = self.events.len();
        self.events.push(Event {
            tick,
            atoms: atoms.clone(),
            guard,
        });
        let mut results = self.push(position);
        self.settle();
        results.extend(self.start(position));
        results.extend(self.report(false));
        results.sort_by_key(|r| (r.subformula, r.position));
        Ok(results)
    }

    /// Settle every instance that can no longer change: its value is final,
    /// or its lookahead has passed.
    fn settle(&mut self) {
        let nodes: Vec<usize> = self.cells.keys().rev().copied().collect();
        for node in nodes {
            let Some(ages) = self.ages.get(&node).copied() else {
                continue;
            };
            let cells = self.cells.get(&node).cloned().unwrap_or_default();
            let mut updates = Vec::new();
            for (index, cell) in cells.iter().enumerate() {
                if cell.set.is_some() || cell.lost {
                    continue;
                }
                let value = self.compute(node, cell.first, cell.t_first);
                let elapsed = ages
                    .settled
                    .is_some_and(|settled| self.hz - cell.t_first >= settled);
                if value.is_final() || elapsed {
                    updates.push((index, value));
                }
            }
            if let Some(buffer) = self.cells.get_mut(&node) {
                for (index, value) in updates {
                    buffer[index].set = Some(value);
                }
            }
        }
    }

    /// Whether the settled entry `index` of `node` contributes nothing to any
    /// instance: its operand is definitely false and its left operand
    /// definitely true.
    fn inert(&self, node: usize, index: usize) -> bool {
        let (Some(info), Some(cells)) = (self.shape.node(node), self.cells.get(&node)) else {
            return false;
        };
        let cell = &cells[index];
        if cell.lost || cell.set.is_none() {
            return false;
        }
        let polar = |value: Val| if info.dual { value.not() } else { value };
        let psi = polar(self.operand(node, info.right, cell));
        let phi = info
            .left
            .map_or(Val::TRUE, |left| polar(self.operand(node, left, cell)));
        psi == Val::FALSE && phi == Val::TRUE
    }

    /// Whether an unsettled instance of `node` can still read cell `index`.
    fn needed(&self, node: usize, index: usize) -> bool {
        let Some(cells) = self.cells.get(&node) else {
            return false;
        };
        if self.inert(node, index) {
            return false;
        }
        let cell = &cells[index];
        let future = self.is_future(node);
        cells.iter().enumerate().any(|(other, open)| {
            if open.set.is_some() || open.lost || other == index {
                return false;
            }
            if future {
                other < index
                    && self.member(
                        node,
                        cell.t_first - open.t_first,
                        cell.t_last - open.t_first,
                        false,
                    ) != Membership::No
            } else {
                other > index
                    && self.member(
                        node,
                        open.t_first - cell.t_last,
                        open.t_first - cell.t_first,
                        false,
                    ) != Membership::No
            }
        })
    }

    /// Whether every operator the operands of `node` read has settled at
    /// event `pos` (FR-251 "Settled operand").
    fn operands_settled(&self, node: usize, pos: usize) -> bool {
        let Some(info) = self.shape.node(node) else {
            return true;
        };
        info.left
            .into_iter()
            .chain([info.right])
            .all(|operand| self.leaves_settled(operand, pos))
    }

    /// `acc` with the entry `cell` folded in: the Kleene recursion of FR-092 at
    /// a lower bound of 0, in the operator's polarity.
    fn fold_summary(&self, node: usize, cell: &Cell, acc: Val) -> Val {
        let Some(info) = self.shape.node(node) else {
            return acc;
        };
        let polar = |value: Val| if info.dual { value.not() } else { value };
        let psi = polar(self.expr(info.right, cell.first));
        let phi = info
            .left
            .map_or(Val::TRUE, |left| polar(self.expr(left, cell.first)));
        acc.and(phi).or(psi)
    }

    /// Drop the entries nothing reads any more, folding each into the
    /// instances of unbounded operators that it carries. Every fold reads the
    /// buffers as they were before any entry is dropped.
    fn drop_cells(&mut self) {
        let nodes: Vec<usize> = self.cells.keys().copied().collect();
        let mut dropped: Vec<(usize, Vec<usize>)> = Vec::new();
        for node in &nodes {
            let Some(ages) = self.ages.get(node).copied() else {
                continue;
            };
            let cells = self.cells.get(node).cloned().unwrap_or_default();
            let mut gone = Vec::new();
            let summarised = self.summary.contains_key(node);
            for (index, cell) in cells.iter().enumerate() {
                let reported = match (cell.set, cell.rep) {
                    (Some(value), Some(rep)) => self.outcome_of(value) == rep,
                    _ => false,
                };
                let aged = reported && self.hz - cell.t_last >= ages.retained;
                if summarised {
                    // An unbounded past operator folds the aged entries of a
                    // prefix whose operands have settled into its summary cell
                    // (FR-251 "Folding").
                    if aged && !cell.lost && self.operands_settled(*node, cell.first) {
                        gone.push(index);
                        continue;
                    }
                    break;
                }
                if aged && !self.needed(*node, index) {
                    gone.push(index);
                }
            }
            dropped.push((*node, gone));
        }
        let mut folded = Vec::new();
        for (node, gone) in &dropped {
            let cells = self.cells.get(node).cloned().unwrap_or_default();
            for index in gone {
                let cell = cells[*index];
                for (at, elem) in self.elems.iter().enumerate() {
                    if self.carrier(elem.node) == Some(*node) && cell.last >= elem.pos {
                        folded.push((at, *node, cell));
                    }
                }
            }
        }
        let mut summarised = Vec::new();
        for (node, gone) in &dropped {
            if !self.summary.contains_key(node) {
                continue;
            }
            let cells = self.cells.get(node).cloned().unwrap_or_default();
            let mut acc = self.summary[node];
            for index in gone {
                acc = self.fold_summary(*node, &cells[*index], acc);
            }
            summarised.push((*node, acc));
        }
        for (at, node, cell) in folded {
            let elem = self.elems[at];
            let (acc, pfx) = self.fold_cell(
                elem.node,
                (elem.pos, self.events[elem.pos].tick),
                &cell,
                (elem.acc, elem.pfx),
                node,
            );
            self.elems[at].acc = acc;
            self.elems[at].pfx = pfx;
        }
        for (node, acc) in summarised {
            self.summary.insert(node, acc);
        }
        for (node, gone) in dropped {
            if let Some(buffer) = self.cells.get_mut(&node) {
                let mut index = 0;
                buffer.retain(|_| {
                    let keep = !gone.contains(&index);
                    index += 1;
                    keep
                });
            }
        }
    }

    /// Add event `position` to every buffer; returns the results of the
    /// instances that the overflow made incomplete.
    fn push(&mut self, position: usize) -> Vec<TickResult> {
        let tick = self.events[position].tick;
        let nodes: Vec<usize> = self.cells.keys().copied().collect();
        let mut results = Vec::new();
        let mut merged_past = Vec::new();
        for node in nodes {
            let future = self.is_future(node);
            let capacity = self.spec.capacities.get(&node).map_or(usize::MAX, |value| {
                usize::try_from(*value).unwrap_or(usize::MAX)
            });
            let cell = Cell {
                first: position,
                last: position,
                t_first: tick,
                t_last: tick,
                lost: false,
                set: None,
                rep: None,
            };
            let len = self.cells.get(&node).map_or(0, Vec::len);
            if len < capacity.max(1) {
                if let Some(buffer) = self.cells.get_mut(&node) {
                    buffer.push(cell);
                }
                continue;
            }
            let outcome = self.outcome_of(Val::lost_by(Lost::Buffer(node)));
            let Some(buffer) = self.cells.get_mut(&node) else {
                continue;
            };
            let Some(last) = buffer.last_mut() else {
                continue;
            };
            let old = *last;
            last.last = position;
            last.t_last = tick;
            last.lost = true;
            last.set = Some(Val::lost_by(Lost::Buffer(node)));
            last.rep = Some(outcome);
            if future {
                if !old.lost && old.set.is_none() {
                    results.push(TickResult {
                        subformula: node,
                        position: old.first,
                        origin: old.t_first,
                        outcome,
                    });
                }
                results.push(TickResult {
                    subformula: node,
                    position,
                    origin: tick,
                    outcome,
                });
            } else {
                merged_past.push(node);
            }
        }
        // The new instance of a past operator reads the merged entry as lost;
        // its own result is decided by the entries that remain.
        for node in merged_past {
            let value = self.compute(node, position, tick);
            results.push(TickResult {
                subformula: node,
                position,
                origin: tick,
                outcome: self.outcome_of(value),
            });
            // The overflow of an unbounded past operator is sticky: the lost
            // event's contribution is unknown from then on, so the buffer is
            // emptied and the summary cell reset to `indeterminate` (FR-251
            // "Overflow is sticky").
            if let Some(summary) = self.summary.get_mut(&node) {
                *summary = Val::UNKNOWN;
                if let Some(cells) = self.cells.get_mut(&node) {
                    cells.clear();
                }
            }
        }
        for result in &results {
            self.emitted
                .insert((result.subformula, result.position), result.outcome);
        }
        results
    }

    /// Start the instances of unbounded operators and non-interval roots at
    /// `position`, and fold the event into the live ones whose operands are
    /// temporal-free.
    fn start(&mut self, position: usize) -> Vec<TickResult> {
        let formula = self.spec.formula;
        let root = formula.root().index();
        let activated = match self.spec.activation {
            Activation::Origin => position == 0,
            Activation::Each { guarded } => !guarded || self.events[position].guard,
        };
        // Nested unbounded operators start at every position; the root starts
        // where the clause activates it, unless it is an interval operator,
        // which keeps a buffer instead.
        let starting: Vec<usize> = (0..formula.nodes().len())
            .filter(|index| {
                let temporal = self.shape.node(*index).is_some();
                let buffered = self.cells.contains_key(index);
                if *index == root {
                    !buffered && activated
                } else {
                    temporal && !buffered
                }
            })
            .collect();
        let mut results = Vec::new();
        for node in starting {
            if u64::try_from(self.elems.len()).unwrap_or(u64::MAX) >= self.spec.activation_capacity
            {
                self.ufinal
                    .insert((node, position), Val::lost_by(Lost::Activation));
                let outcome = self.outcome_of(Val::lost_by(Lost::Activation));
                self.emitted.insert((node, position), outcome);
                results.push(TickResult {
                    subformula: node,
                    position,
                    origin: self.events[position].tick,
                    outcome,
                });
                continue;
            }
            self.elems.push(Elem {
                node,
                pos: position,
                acc: Val::FALSE,
                pfx: Val::TRUE,
                rep: None,
            });
        }
        // Temporal-free operands fold at event time.
        let mut folded = Vec::new();
        for (at, elem) in self.elems.iter().enumerate() {
            let Some(info) = self.shape.node(elem.node) else {
                continue;
            };
            if self.carrier(elem.node).is_some() || elem.pos > position {
                continue;
            }
            let polar = |value: Val| if info.dual { value.not() } else { value };
            let psi = polar(self.expr(info.right, position));
            let phi = info
                .left
                .map_or(Val::TRUE, |left| polar(self.expr(left, position)));
            let distance = self.events[position].tick - self.events[elem.pos].tick;
            let same = elem.pos == position;
            let member = Self::member_val(self.member(elem.node, distance, distance, same));
            let phi = self.guard(elem.node, phi, distance, distance, same);
            folded.push((
                at,
                elem.acc.or(member.and(psi).and(elem.pfx)),
                elem.pfx.and(phi),
            ));
        }
        for (at, acc, pfx) in folded {
            self.elems[at].acc = acc;
            self.elems[at].pfx = pfx;
        }
        results
    }

    fn leaves_settled(&self, node: usize, pos: usize) -> bool {
        temporal_leaves(self.spec.formula, node)
            .into_iter()
            .all(|leaf| match self.cells.get(&leaf) {
                Some(cells) => cells
                    .iter()
                    .find(|c| c.first <= pos && pos <= c.last)
                    .is_none_or(|c| c.lost || c.set.is_some()),
                None => self.ufinal.contains_key(&(leaf, pos)),
            })
    }

    /// Report what changed. An instance is reported once when its outcome
    /// settles; the pending ones are reported again at every watermark step
    /// (FR-251-AC-14).
    fn report(&mut self, watermark: bool) -> Vec<TickResult> {
        let mut results = Vec::new();
        let nodes: Vec<usize> = self.cells.keys().copied().collect();
        for node in nodes {
            let cells = self.cells.get(&node).cloned().unwrap_or_default();
            let mut reps = Vec::new();
            for (index, cell) in cells.iter().enumerate() {
                if cell.lost {
                    continue;
                }
                let value = cell
                    .set
                    .unwrap_or_else(|| self.compute(node, cell.first, cell.t_first));
                let outcome = self.outcome_of(value);
                self.emitted.insert((node, cell.first), outcome);
                let report = if outcome == TickOutcome::Pending {
                    watermark
                } else {
                    cell.rep != Some(outcome)
                };
                reps.push((index, outcome));
                if report {
                    results.push(TickResult {
                        subformula: node,
                        position: cell.first,
                        origin: cell.t_first,
                        outcome,
                    });
                }
            }
            if let Some(buffer) = self.cells.get_mut(&node) {
                for (index, outcome) in reps {
                    buffer[index].rep = Some(outcome);
                }
            }
        }
        let mut finished = Vec::new();
        for (at, elem) in self.elems.clone().iter().enumerate() {
            let value = self.elem_val(elem);
            let outcome = self.outcome_of(value);
            self.emitted.insert((elem.node, elem.pos), outcome);
            let report = if outcome == TickOutcome::Pending {
                watermark
            } else {
                elem.rep != Some(outcome)
            };
            if report {
                results.push(TickResult {
                    subformula: elem.node,
                    position: elem.pos,
                    origin: self.events[elem.pos].tick,
                    outcome,
                });
            }
            self.elems[at].rep = Some(outcome);
            let done = value.is_final()
                || (self.shape.node(elem.node).is_none()
                    && self.leaves_settled(elem.node, elem.pos));
            if done {
                finished.push((at, value));
            }
        }
        for (at, value) in finished.into_iter().rev() {
            let elem = self.elems.remove(at);
            self.ufinal.insert((elem.node, elem.pos), value);
        }
        results
    }

    /// The reading-gap fault: every instance still `Pending` fails.
    fn gap(&mut self, gap: u64) -> Vec<TickResult> {
        let failed = TickOutcome::Failed {
            gap,
            max_reading_gap: self.spec.max_reading_gap,
        };
        let mut results = Vec::new();
        let nodes: Vec<usize> = self.cells.keys().copied().collect();
        for node in nodes {
            for cell in self.cells.get(&node).cloned().unwrap_or_default() {
                if !cell.lost && cell.rep == Some(TickOutcome::Pending) {
                    self.emitted.insert((node, cell.first), failed);
                    results.push(TickResult {
                        subformula: node,
                        position: cell.first,
                        origin: cell.t_first,
                        outcome: failed,
                    });
                }
            }
        }
        for elem in std::mem::take(&mut self.elems) {
            if elem.rep == Some(TickOutcome::Pending) {
                self.emitted.insert((elem.node, elem.pos), failed);
                results.push(TickResult {
                    subformula: elem.node,
                    position: elem.pos,
                    origin: self.events[elem.pos].tick,
                    outcome: failed,
                });
            }
        }
        for cells in self.cells.values_mut() {
            cells.clear();
        }
        for summary in self.summary.values_mut() {
            *summary = Val::UNKNOWN;
        }
        self.history_start = Some(self.now);
        results.sort_by_key(|r| (r.subformula, r.position));
        results
    }

    /// The current outcome of an instance, or `None` if it does not exist.
    pub fn outcome(&self, subformula: usize, position: usize) -> Option<TickOutcome> {
        self.emitted.get(&(subformula, position)).copied()
    }

    /// The outcome of an instance evaluated afresh from the current state.
    pub fn current(&self, subformula: usize, position: usize) -> TickOutcome {
        self.outcome_of(self.temporal_val(subformula, position))
    }

    /// The `(first tick, last tick, lost)` of each cell of a buffered
    /// node's buffer, oldest first.
    pub fn cells_of(&self, node: usize) -> Vec<(i128, i128, bool)> {
        self.cells.get(&node).map_or_else(Vec::new, |cells| {
            cells
                .iter()
                .map(|cell| (cell.t_first, cell.t_last, cell.lost))
                .collect()
        })
    }

    /// The unwrapped time of the latest admitted reading.
    pub fn now(&self) -> i128 {
        self.now
    }
}

/// The comparison of FR-160 "Counter-tick intervals and endpoints": whether
/// `b - a <= bound` for readings `a` and `b` under `uncertainty`. Returns
/// `Some(true)`, `Some(false)` or `None` for indeterminate.
///
/// # Errors
///
/// The stop of an exact sum or order under `limits` and `storage`.
pub fn within_bound(
    bound: i128,
    uncertainty: &Rational,
    request_tick: i128,
    ack_tick: i128,
    limits: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<bool>, Stop> {
    let numbers = Numbers::under(limits, storage);
    let whole = |value: i128| numbers.rational(&Integer::from(value));
    let width = numbers.add(&whole(1)?, &numbers.mul(&whole(2)?, uncertainty)?)?;
    let d = whole(ack_tick - request_tick)?;
    let lo = numbers.sub(&d, &width)?;
    let hi = numbers.add(&d, &width)?;
    let bound = whole(bound)?;
    Ok(if numbers.order(&hi, &bound)?.is_le() {
        Some(true)
    } else if numbers.order(&lo, &bound)?.is_ge() {
        Some(false)
    } else {
        None
    })
}

/// Whether tick `a` is definitely before tick `b` under `uncertainty`
/// (every point of `a`'s cover lies below every point of `b`'s).
///
/// # Errors
///
/// The stop of an exact sum or order under `limits` and `storage`.
pub fn definitely_before(
    uncertainty: &Rational,
    a: i128,
    b: i128,
    limits: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    let numbers = Numbers::under(limits, storage);
    let whole = |value: i128| numbers.rational(&Integer::from(value));
    // a's cover is [a - u, a + 1 + u), b's is [b - u, b + 1 + u): the
    // latest point of a is open at a + 1 + u.
    let latest = numbers.add(&numbers.add(&whole(a)?, &whole(1)?)?, uncertainty)?;
    let earliest = numbers.sub(&whole(b)?, uncertainty)?;
    Ok(numbers.order(&latest, &earliest)?.is_le())
}

#[cfg(test)]
mod tests {
    use std::collections::{BTreeMap, BTreeSet};

    use filament_checked::construct;
    use filament_checked::model::temporal::{
        Activation, BinaryTemporal, FormulaNode, FormulaNodeId, UnaryTemporal,
    };
    use filament_exact::{Integer, Rational, StorageBox};
    use ix_trace_rs::trace;

    use super::{
        Cell, Elem, Lost, Membership, TickBound, TickMonitorReference, TickMonitorSpec, TickStep,
        Val, BOTH, ONLY_F,
    };

    impl TickMonitorReference<'_> {
        /// The recursive evaluation the heap-stack walk replaced: each
        /// operand expression a temporal operator reads is evaluated by a
        /// native call.
        fn expr_recursive(&self, index: usize, pos: usize) -> Val {
            match &self.spec.formula.nodes()[index] {
                FormulaNode::Constant(value) => Val::of(*value),
                FormulaNode::Holds if self.spec.unprojectable.contains(&index) => Val {
                    atom: Some(index),
                    ..Val::UNKNOWN
                },
                FormulaNode::Holds => self.events[pos]
                    .atoms
                    .get(&index)
                    .map_or(Val::UNKNOWN, |value| Val::of(*value)),
                FormulaNode::Aggregate => Val::UNKNOWN,
                FormulaNode::Not(operand) => self.expr_recursive(operand.index(), pos).not(),
                FormulaNode::And(a, b) => self
                    .expr_recursive(a.index(), pos)
                    .and(self.expr_recursive(b.index(), pos)),
                FormulaNode::Or(a, b) => self
                    .expr_recursive(a.index(), pos)
                    .or(self.expr_recursive(b.index(), pos)),
                FormulaNode::Implies(a, b) => self
                    .expr_recursive(a.index(), pos)
                    .not()
                    .or(self.expr_recursive(b.index(), pos)),
                FormulaNode::Unary { .. } | FormulaNode::Binary { .. } => {
                    self.temporal_val_recursive(index, pos)
                }
            }
        }

        // The recursive bodies of the temporal reads, as the walk's
        // predecessor wrote them: each reads its operands through
        // `expr_recursive`, never through the walk's `*_reading` helpers.
        /// The value of the temporal operator `node` at event `pos`.
        fn temporal_val_recursive(&self, node: usize, pos: usize) -> Val {
            if self.cells.contains_key(&node) {
                return self.cell_val_recursive(node, pos);
            }
            if let Some(elem) = self.elems.iter().find(|e| e.node == node && e.pos == pos) {
                return self.elem_val_recursive(elem);
            }
            self.ufinal
                .get(&(node, pos))
                .copied()
                .unwrap_or(Val::UNKNOWN)
        }

        fn cell_val_recursive(&self, node: usize, pos: usize) -> Val {
            let Some(cells) = self.cells.get(&node) else {
                return Val::UNKNOWN;
            };
            let Some(index) = cells.iter().position(|c| c.first <= pos && pos <= c.last) else {
                return Val::UNKNOWN;
            };
            let cell = &cells[index];
            if cell.lost {
                return Val::lost_by(Lost::Buffer(node));
            }
            match cell.set {
                Some(value) => value,
                None => self.compute_recursive(node, pos, cell.t_first),
            }
        }

        /// An operand of `owner` at `cell`: lost when the cell was merged.
        fn operand_recursive(&self, owner: usize, child: usize, cell: &Cell) -> Val {
            if cell.lost {
                return Val::lost_by(Lost::Buffer(owner));
            }
            self.expr_recursive(child, cell.first)
        }

        /// Evaluate the interval operator `node` for the instance at event `pos`
        /// (tick `tick`) over its buffer.
        fn compute_recursive(&self, node: usize, pos: usize, tick: i128) -> Val {
            let (Some(info), Some(cells)) = (self.shape.node(node), self.cells.get(&node)) else {
                return Val::UNKNOWN;
            };
            let polar = |value: Val| if info.dual { value.not() } else { value };
            let phi = |cell: &Cell| match info.left {
                Some(child) => polar(self.operand_recursive(node, child, cell)),
                None => Val::TRUE,
            };
            let psi = |cell: &Cell| polar(self.operand_recursive(node, info.right, cell));
            let mut acc = self.summary.get(&node).copied().unwrap_or(Val::FALSE);
            if info.future {
                let mut prefix = Val::TRUE;
                for cell in cells.iter().filter(|cell| cell.first >= pos) {
                    let same = cell.first == pos && cell.last == pos;
                    let member = self.member(node, cell.t_first - tick, cell.t_last - tick, same);
                    acc = acc.or(Self::member_val(member).and(psi(cell)).and(prefix));
                    prefix = prefix.and(self.guard(
                        node,
                        phi(cell),
                        cell.t_first - tick,
                        cell.t_last - tick,
                        same,
                    ));
                }
                if !self.closed(node, tick) {
                    acc = acc.or(Val {
                        open: BOTH,
                        closed: ONLY_F,
                        lost: None,
                        atom: None,
                    }
                    .and(prefix));
                }
            } else {
                for cell in cells.iter().filter(|cell| cell.last <= pos) {
                    let same = cell.first == pos && cell.last == pos;
                    let member = self.member(node, tick - cell.t_last, tick - cell.t_first, same);
                    acc = acc
                        .and(self.guard(
                            node,
                            phi(cell),
                            tick - cell.t_last,
                            tick - cell.t_first,
                            same,
                        ))
                        .or(Self::member_val(member).and(psi(cell)));
                }
                if let Some(start) = self
                    .history_start
                    .filter(|_| !self.summary.contains_key(&node))
                {
                    // History before the marker is gone: an event there could have
                    // been in the window, and nothing says whether it was.
                    let before = start - 1;
                    if self.member(node, tick - before, tick - before, false) != Membership::No {
                        acc = acc.or(Val::UNKNOWN);
                    }
                }
            }
            polar(acc)
        }

        fn fold_cell_recursive(
            &self,
            node: usize,
            origin: (usize, i128),
            cell: &Cell,
            (acc, pfx): (Val, Val),
            carrier: usize,
        ) -> (Val, Val) {
            let Some(info) = self.shape.node(node) else {
                return (acc, pfx);
            };
            let polar = |value: Val| if info.dual { value.not() } else { value };
            let (psi, phi) = if cell.lost {
                (
                    Val::lost_by(Lost::Buffer(carrier)),
                    Val::lost_by(Lost::Buffer(carrier)),
                )
            } else {
                (
                    polar(self.expr_recursive(info.right, cell.first)),
                    info.left.map_or(Val::TRUE, |left| {
                        polar(self.expr_recursive(left, cell.first))
                    }),
                )
            };
            // A distance below the interval's lower bound holds no witness
            // (`[a, *]`, FR-943).
            let member = Self::member_val(self.member(
                node,
                cell.t_first - origin.1,
                cell.t_last - origin.1,
                cell.first == origin.0 && cell.last == origin.0,
            ));
            (
                acc.or(member.and(psi).and(pfx)),
                pfx.and(self.guard(
                    node,
                    phi,
                    cell.t_first - origin.1,
                    cell.t_last - origin.1,
                    cell.first == origin.0 && cell.last == origin.0,
                )),
            )
        }

        fn elem_val_recursive(&self, elem: &Elem) -> Val {
            let Some(info) = self.shape.node(elem.node) else {
                return self.expr_recursive(elem.node, elem.pos);
            };
            let polar = |value: Val| if info.dual { value.not() } else { value };
            let (mut acc, mut pfx) = (elem.acc, elem.pfx);
            if let Some(carrier) = self.carrier(elem.node) {
                for cell in self
                    .cells
                    .get(&carrier)
                    .into_iter()
                    .flatten()
                    .filter(|cell| cell.last >= elem.pos)
                {
                    (acc, pfx) = self.fold_cell_recursive(
                        elem.node,
                        (elem.pos, self.events[elem.pos].tick),
                        cell,
                        (acc, pfx),
                        carrier,
                    );
                }
            }
            let open = Val {
                open: BOTH,
                closed: ONLY_F,
                lost: None,
                atom: None,
            };
            polar(acc.or(open.and(pfx)))
        }
    }

    struct Rng(u64);

    impl Rng {
        fn below(&mut self, bound: u64) -> u64 {
            self.0 ^= self.0 << 13;
            self.0 ^= self.0 >> 7;
            self.0 ^= self.0 << 17;
            self.0 % bound
        }
    }

    /// `numerator / denominator` ticks, held under a fixture owner.
    fn ratio(numerator: u64, denominator: u64) -> StorageBox<Rational> {
        let (bounds, storage) = crate::test_support::context();
        let value = Rational::from_parts(
            &Integer::from(numerator),
            &Integer::from(denominator),
            &bounds,
            &storage,
        )
        .expect("a small ratio fits the fixture bounds");
        StorageBox::admitted(value, &bounds, &storage).expect("the fixture owner holds a ratio")
    }

    fn q(value: u64) -> StorageBox<Rational> {
        ratio(value, 1)
    }

    /// A random formula of at most `depth` levels over atoms `atoms`, written
    /// parent first into `nodes`; returns its index.
    fn random(
        rng: &mut Rng,
        nodes: &mut Vec<FormulaNode>,
        bounds: &mut BTreeMap<usize, TickBound>,
        atoms: &mut Vec<usize>,
        depth: u32,
    ) -> usize {
        let at = nodes.len();
        nodes.push(FormulaNode::Holds);
        let choice = if depth == 0 { 0 } else { rng.below(9) };
        let id = FormulaNodeId::from_arena_index;
        let node = match choice {
            0 | 1 => {
                atoms.push(at);
                FormulaNode::Holds
            }
            2 => FormulaNode::Not(id(random(rng, nodes, bounds, atoms, depth - 1))),
            3..=5 => {
                let left = random(rng, nodes, bounds, atoms, depth - 1);
                let right = random(rng, nodes, bounds, atoms, depth - 1);
                match choice {
                    3 => FormulaNode::And(id(left), id(right)),
                    4 => FormulaNode::Or(id(left), id(right)),
                    _ => FormulaNode::Implies(id(left), id(right)),
                }
            }
            6 | 7 => {
                let operator = [
                    UnaryTemporal::Eventually,
                    UnaryTemporal::Always,
                    UnaryTemporal::Once,
                    UnaryTemporal::Historically,
                ][usize::try_from(rng.below(4)).expect("fits")];
                let operand = random(rng, nodes, bounds, atoms, depth - 1);
                FormulaNode::Unary {
                    operator,
                    interval: None,
                    operand: id(operand),
                }
            }
            _ => {
                let operator = [
                    BinaryTemporal::Until,
                    BinaryTemporal::Release,
                    BinaryTemporal::Since,
                    BinaryTemporal::Triggered,
                ][usize::try_from(rng.below(4)).expect("fits")];
                let left = random(rng, nodes, bounds, atoms, depth - 1);
                let right = random(rng, nodes, bounds, atoms, depth - 1);
                FormulaNode::Binary {
                    operator,
                    interval: None,
                    left: id(left),
                    right: id(right),
                }
            }
        };
        if matches!(node, FormulaNode::Unary { .. } | FormulaNode::Binary { .. })
            && rng.below(3) != 0
        {
            let lower = rng.below(2);
            bounds.insert(
                at,
                TickBound {
                    lower: q(lower),
                    lower_closed: rng.below(2) == 0,
                    upper: (rng.below(4) != 0).then(|| q(lower + 1 + rng.below(3))),
                    upper_closed: rng.below(2) == 0,
                },
            );
        }
        nodes[at] = node;
        at
    }

    /// FR-251-AC-7: on random formulas with nested past and future operators,
    /// bounded and unbounded, and random readings and watermarks, the value
    /// of every subformula at every event read through the heap-stack walk
    /// equals the value of the native recursion it replaced, after every
    /// step.
    #[trace("FR-251-AC-7", "TC-902")]
    #[test]
    fn the_operand_walk_matches_the_recursive_evaluation() {
        let mut rng = Rng(0x2545_F491_4F6C_DD1D);
        let mut compared = 0_u64;
        for _ in 0..300 {
            let (mut nodes, mut bounds, mut atoms) = (Vec::new(), BTreeMap::new(), Vec::new());
            let depth = 1 + u32::try_from(rng.below(5)).expect("fits");
            random(&mut rng, &mut nodes, &mut bounds, &mut atoms, depth);
            let formula = construct::checked_formula(nodes, FormulaNodeId::from_arena_index(0));
            let (limits, storage) = crate::test_support::context();
            let mut monitor = TickMonitorReference::new(
                TickMonitorSpec {
                    formula: &formula,
                    activation: Activation::Each { guarded: false },
                    bounds,
                    uncertainty: ratio(1, 4),
                    width_bits: 20,
                    max_reading_gap: 100,
                    capacities: BTreeMap::new(),
                    activation_capacity: 16,
                    unprojectable: BTreeSet::new(),
                    exact: rng.below(2) == 0,
                },
                &limits,
                &storage,
            )
            .expect("the monitor fits the fixture bounds");
            let mut tick = 0_u64;
            for _ in 0..6 {
                let step = if rng.below(5) == 0 {
                    TickStep::Watermark {
                        boundary: tick + rng.below(3),
                    }
                } else {
                    tick += rng.below(3) + 1;
                    TickStep::Reading {
                        reading: tick,
                        atoms: atoms
                            .iter()
                            .map(|atom| (*atom, rng.below(2) == 0))
                            .collect(),
                        guard: true,
                    }
                };
                if monitor.step(&step).is_err() {
                    continue;
                }
                for index in 0..formula.nodes().len() {
                    for pos in 0..monitor.events.len() {
                        assert_eq!(
                            monitor.expr(index, pos),
                            monitor.expr_recursive(index, pos),
                            "node {index} at event {pos}"
                        );
                        compared += 1;
                    }
                }
            }
        }
        assert!(
            compared > 10_000,
            "the generator compares enough: {compared}"
        );
    }
}
