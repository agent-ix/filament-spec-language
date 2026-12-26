// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-146 static definedness: stable paths, guard facts, interval proofs and
//! the call sites termination checking consumes.
//!
//! Facts are only ever added by the accepted guard forms: `present(p)` for a
//! stable path `p`, `contains(c, v)` for stable paths `c` and `v` (or a
//! literal map key `v`), and an
//! integer ordering or equality between a stable integer path (or
//! `size(p)`) and an integer literal, and two-path sum or difference bounds.
//! Other non-literal comparisons yield only the accepted difference facts.
//! The walk and every guard-fact helper
//! it calls run on the walker toolkit, and each path's facts are persistent
//! (one trie path more than its parent's), so no depth of typed expression is
//! a limit and no chain of nested guards copies facts per level (ADR-030
//! D-1).

use filament_checked::node::{
    Arithmetic, CheckedLiteral, Connective, IndexedKind, NodeKind, OrderedKind, RecordField, Visit,
};
use std::collections::{BTreeMap, BTreeSet};
use std::convert::Infallible;
use std::marker::PhantomData;
use std::ops::ControlFlow;
use std::rc::Rc;

mod conversions;
mod persistent;
#[cfg(kani)]
mod proofs;
mod sums;

use self::persistent::PersistentMap;
use self::sums::{decimal_sum_prefixes, rational_sum_prefixes};
use super::check::holds_float;
use super::exact_ops::Exact;
use super::refusal::{
    CheckCause, InvalidDispatchDeclaration, Obligation, OperandText, ProvedInterval,
    SemanticCheckRefusal,
};
use filament_checked::model::dispatch::DispatchOperation;
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::observation::Observation;
use filament_checked::model::observation::Observations;
use filament_checked::node::NodeId;
use filament_checked::node::Slot;
use filament_checked::CheckedNode;
use filament_exact::{compare_shifted, DecimalType, Integer, IntegerInterval, RationalDomain};
use filament_exact::{ArithmeticOperator, OrderingOperator};
use filament_exact::{CollectionKind, CollectionType, MapType, QuantityCarrier, Value, ValueType};
use filament_exact::{Stop, StorageBox};
use filament_semantic_value::checking::CheckMode;
use filament_semantic_value::declaration::{EqualityOperator, FieldRef};
use filament_semantic_value::location::ExpressionLocation as Location;
use ix_trace_rs::implements;

/// One step of a stable path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) enum Step {
    Field(RecordField),
    Value,
    /// A model attribute read in a state clause (FR-104), or in a function
    /// body an integer range fact only (`range_path`), with the
    /// observation it reads at: a fact about one observation of a path
    /// never discharges an obligation at another.
    Attribute(FieldRef, Observation),
    /// A model attribute read in the component `n` of a `hyper` clause's
    /// atom (FR-487): a fact about one component never discharges an
    /// obligation at another.
    Component(FieldRef, usize),
}

/// A parameter, `let` or binder root followed by field projections and
/// guarded `value` steps.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub(crate) struct StablePath {
    pub(crate) root: Slot,
    pub(crate) steps: Vec<Step>,
}

/// What an interval fact is about.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
enum Subject {
    Value(StablePath),
    Size(StablePath),
    /// An unordered pair of distinct integer paths, stored in path order.
    Sum(StablePath, StablePath),
}

/// The facts proved on one reachable path. Each is a persistent map, so a
/// path's facts are its parent's plus one entry at the cost of one trie
/// path, and a chain of nested guards shares them all.
#[derive(Clone, Default)]
struct Facts {
    intervals: PersistentMap<Subject, ProvedInterval>,
    present: PersistentMap<StablePath, ()>,
    nonzero: PersistentMap<StablePath, ()>,
    /// The membership facts `contains(c, v)`: each stable collection path
    /// `c` with the stable paths `v` it is proved to hold.
    members: PersistentMap<StablePath, Rc<BTreeSet<StablePath>>>,
    /// Literal map keys remain distinct from stable-path membership facts.
    map_literals: PersistentMap<StablePath, StorageBox<Vec<Value>>>,
    /// FR-577 difference bounds `(u, v) -> c` record `u - v <= c` for two
    /// integer value paths.
    differences: PersistentMap<(StablePath, StablePath), StorageBox<Integer>>,
    /// Bounds `(v, c) -> k` record `v - size(c) <= k` for an integer value
    /// path `v` and a stable collection path `c`: `v < size(c)` is `k = -1`.
    below_size: PersistentMap<(StablePath, StablePath), StorageBox<Integer>>,
}

/// How a call argument relates to the caller's parameters.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum ArgumentShape {
    /// Exactly parameter `p`.
    Parameter(Slot),
    /// `p - k` for a literal `k >= 1`.
    Decremented(Slot),
    /// A nonempty stable projection path rooted at parameter `p`.
    Projection(Slot),
    /// A removal filter of collection parameter `p` under a membership
    /// fact, optionally inside a same-kind conversion: its bound count is
    /// at most `size(p) - 1` (FSpec FR-146 cardinality decrease).
    Shrunk(Slot),
    /// Anything else.
    Other,
}

/// Whether a call-graph edge is an ordinary named call or an FR-151 dispatch
/// edge (TC-196 D08). A cycle containing a dispatch edge is refused
/// `definition-cycle` before the measure logic runs; an ordinary cycle keeps
/// its existing measure-decrease obligations unaffected.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) enum CallEdgeKind {
    Ordinary,
    Dispatch,
}

/// One reachable call.
#[derive(Clone, Debug)]
pub(crate) struct CallSite {
    pub(crate) callee: usize,
    pub(crate) location: Location,
    pub(crate) arguments: Vec<ArgumentShape>,
    pub(crate) kind: CallEdgeKind,
}

/// Arithmetic used by the interval kernel: the stage's bounded exact
/// operations in production and machine integers only in Kani proofs. A
/// stop is the arithmetic's own and propagates unchanged.
trait Arith<W> {
    fn zero(&self) -> W;
    fn one(&self) -> W;
    fn copy(&self, value: &W) -> Result<W, Stop>;
    fn add(&self, left: &W, right: &W) -> Result<W, Stop>;
    fn sub_one(&self, value: &W) -> Result<W, Stop>;
    fn mul(&self, left: &W, right: &W) -> Result<W, Stop>;
    fn neg(&self, value: &W) -> Result<W, Stop>;
}

impl Arith<Integer> for Exact<'_> {
    fn zero(&self) -> Integer {
        Integer::zero()
    }
    fn one(&self) -> Integer {
        Integer::one()
    }
    fn copy(&self, value: &Integer) -> Result<Integer, Stop> {
        Exact::copy(self, value)
    }
    fn add(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        Exact::add(self, left, right)
    }
    fn sub_one(&self, value: &Integer) -> Result<Integer, Stop> {
        Exact::sub(self, value, &Integer::one())
    }
    fn mul(&self, left: &Integer, right: &Integer) -> Result<Integer, Stop> {
        Exact::mul(self, left, right)
    }
    fn neg(&self, value: &Integer) -> Result<Integer, Stop> {
        Exact::neg(self, value)
    }
}

/// Machine-integer arithmetic for the Kani proofs of the interval kernel.
#[cfg(kani)]
struct Machine;

#[cfg(kani)]
impl Arith<i64> for Machine {
    fn zero(&self) -> i64 {
        0
    }
    fn one(&self) -> i64 {
        1
    }
    fn copy(&self, value: &i64) -> Result<i64, Stop> {
        Ok(*value)
    }
    fn add(&self, left: &i64, right: &i64) -> Result<i64, Stop> {
        Ok(left + right)
    }
    fn sub_one(&self, value: &i64) -> Result<i64, Stop> {
        Ok(value - 1)
    }
    fn mul(&self, left: &i64, right: &i64) -> Result<i64, Stop> {
        Ok(left * right)
    }
    fn neg(&self, value: &i64) -> Result<i64, Stop> {
        Ok(-*value)
    }
}

/// One end of an extended integer interval.
#[derive(Debug, Eq, Ord, PartialEq, PartialOrd)]
enum End<W = Integer> {
    NegativeInfinity,
    Finite(W),
    PositiveInfinity,
}

impl<W: Ord> End<W> {
    fn copy(&self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(match self {
            Self::NegativeInfinity => Self::NegativeInfinity,
            Self::Finite(value) => Self::Finite(arith.copy(value)?),
            Self::PositiveInfinity => Self::PositiveInfinity,
        })
    }

    fn negate(&self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(match self {
            Self::NegativeInfinity => Self::PositiveInfinity,
            Self::Finite(value) => Self::Finite(arith.neg(value)?),
            Self::PositiveInfinity => Self::NegativeInfinity,
        })
    }

    fn sign(&self, arith: &impl Arith<W>) -> std::cmp::Ordering {
        match self {
            Self::NegativeInfinity => std::cmp::Ordering::Less,
            Self::Finite(value) => value.cmp(&arith.zero()),
            Self::PositiveInfinity => std::cmp::Ordering::Greater,
        }
    }

    /// The sum of two ends of the same side; the side decides `inf - inf`.
    fn add(&self, other: &Self, lower: bool, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(match (self, other) {
            (Self::Finite(left), Self::Finite(right)) => Self::Finite(arith.add(left, right)?),
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) if lower => {
                Self::NegativeInfinity
            }
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) if !lower => {
                Self::PositiveInfinity
            }
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) => Self::NegativeInfinity,
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) => Self::PositiveInfinity,
        })
    }

    /// The product, with `0 * inf = 0`.
    fn mul(&self, other: &Self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        use std::cmp::Ordering::{Equal, Greater, Less};
        Ok(match (self, other) {
            (Self::Finite(left), Self::Finite(right)) => Self::Finite(arith.mul(left, right)?),
            _ => match (self.sign(arith), other.sign(arith)) {
                (Equal, _) | (_, Equal) => Self::Finite(arith.zero()),
                (Less, Less) | (Greater, Greater) => Self::PositiveInfinity,
                (Less, Greater) | (Greater, Less) => Self::NegativeInfinity,
            },
        })
    }
}

/// An extended integer interval, `lower <= upper` unless empty.
#[derive(Debug, Eq, PartialEq)]
struct Interval<W = Integer> {
    lower: End<W>,
    upper: End<W>,
}

impl<W: Ord> Interval<W> {
    fn unbounded() -> Self {
        Self {
            lower: End::NegativeInfinity,
            upper: End::PositiveInfinity,
        }
    }

    fn copy(&self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: self.lower.copy(arith)?,
            upper: self.upper.copy(arith)?,
        })
    }

    fn point(value: &W, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: End::Finite(arith.copy(value)?),
            upper: End::Finite(arith.copy(value)?),
        })
    }

    fn is_empty(&self) -> bool {
        self.lower > self.upper
    }

    fn add(&self, other: &Self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: self.lower.add(&other.lower, true, arith)?,
            upper: self.upper.add(&other.upper, false, arith)?,
        })
    }

    fn negate(&self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: self.upper.negate(arith)?,
            upper: self.lower.negate(arith)?,
        })
    }

    fn mul(&self, other: &Self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        let products = [
            self.lower.mul(&other.lower, arith)?,
            self.lower.mul(&other.upper, arith)?,
            self.upper.mul(&other.lower, arith)?,
            self.upper.mul(&other.upper, arith)?,
        ];
        let lower = products.iter().min();
        let upper = products.iter().max();
        Ok(Self {
            lower: lower.map_or(Ok(End::NegativeInfinity), |end| end.copy(arith))?,
            upper: upper.map_or(Ok(End::PositiveInfinity), |end| end.copy(arith))?,
        })
    }

    fn intersect(&self, other: &Self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: (&self.lower).max(&other.lower).copy(arith)?,
            upper: (&self.upper).min(&other.upper).copy(arith)?,
        })
    }

    fn hull(&self, other: &Self, arith: &impl Arith<W>) -> Result<Self, Stop> {
        Ok(Self {
            lower: (&self.lower).min(&other.lower).copy(arith)?,
            upper: (&self.upper).max(&other.upper).copy(arith)?,
        })
    }

    fn within(&self, outer: &Self) -> bool {
        outer.lower <= self.lower && self.upper <= outer.upper
    }

    fn excludes_zero(&self, arith: &impl Arith<W>) -> bool {
        let zero = End::Finite(arith.zero());
        self.lower > zero || self.upper < zero
    }

    fn magnitude(&self, arith: &impl Arith<W>) -> Result<End<W>, Stop> {
        let lower = self.lower.negate(arith)?;
        if lower < self.upper {
            self.upper.copy(arith)
        } else {
            Ok(lower)
        }
    }
}

impl Interval<Integer> {
    fn of_domain(domain: &IntegerInterval, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            lower: End::Finite(exact.copy(domain.lower())?),
            upper: End::Finite(exact.copy(domain.upper())?),
        })
    }

    fn of_proved(proved: &ProvedInterval, exact: Exact<'_>) -> Result<Self, Stop> {
        Ok(Self {
            lower: match &proved.lower {
                Some(lower) => End::Finite(exact.copy(lower)?),
                None => End::NegativeInfinity,
            },
            upper: match &proved.upper {
                Some(upper) => End::Finite(exact.copy(upper)?),
                None => End::PositiveInfinity,
            },
        })
    }

    fn proved(&self, exact: Exact<'_>) -> Result<ProvedInterval, Stop> {
        let finite = |end: &End<Integer>| match end {
            End::Finite(value) => exact
                .copy(value)
                .and_then(|copy| exact.retain(copy))
                .map(Some),
            End::NegativeInfinity | End::PositiveInfinity => Ok(None),
        };
        Ok(ProvedInterval {
            lower: finite(&self.lower)?,
            upper: finite(&self.upper)?,
        })
    }
}

/// FR-146 gives a rational literal the point intervals of its reduced value,
/// independently of the expected type used to admit the literal.
pub(super) fn rational_literal_domain(
    kind: &NodeKind<NodeId>,
    exact: Exact<'_>,
) -> Result<Option<RationalDomain>, Stop> {
    let NodeKind::Literal(CheckedLiteral(Value::Rational(value))) = kind else {
        return Ok(None);
    };
    let point = |end: &Integer| {
        IntegerInterval::construct(
            exact.copy(end)?,
            exact.copy(end)?,
            exact.bounds(),
            exact.storage(),
        )
    };
    RationalDomain::construct(
        point(value.numerator())?,
        point(value.denominator())?,
        exact.bounds(),
        exact.storage(),
    )
    .map(Some)
}

fn interval_text(interval: &Interval, exact: Exact<'_>) -> Result<String, Stop> {
    let end_text = |end: &End| match end {
        End::Finite(value) => exact.text(value),
        End::NegativeInfinity => Ok("-∞".to_owned()),
        End::PositiveInfinity => Ok("∞".to_owned()),
    };
    Ok(format!(
        "[{}, {}]",
        end_text(&interval.lower)?,
        end_text(&interval.upper)?
    ))
}

fn declared(value_type: &ValueType, exact: Exact<'_>) -> Result<Interval, Stop> {
    match value_type {
        ValueType::Int(domain) => Interval::of_domain(domain, exact),
        _ => Ok(Interval::unbounded()),
    }
}

fn same_decimal_type(left: &DecimalType, right: &DecimalType) -> bool {
    left.lower() == right.lower()
        && left.upper() == right.upper()
        && left.min_scale() == right.min_scale()
        && left.max_scale() == right.max_scale()
        && left.rounding() == right.rounding()
}

fn cardinality(collection: &CollectionType) -> Interval {
    match collection.bound() {
        Some(bound) => Interval {
            lower: End::Finite(Integer::from(bound.minimum())),
            upper: End::Finite(Integer::from(bound.maximum())),
        },
        // An unbounded collection (ADR-014 §2) holds any finite count.
        None => Interval {
            lower: End::Finite(Integer::zero()),
            upper: End::PositiveInfinity,
        },
    }
}

/// The entry-count interval a map type declares; an unbounded map holds any
/// finite count.
fn map_cardinality(map: &MapType) -> Interval {
    match map.bound() {
        Some(bound) => Interval {
            lower: End::Finite(Integer::from(bound.minimum())),
            upper: End::Finite(Integer::from(bound.maximum())),
        },
        None => Interval {
            lower: End::Finite(Integer::zero()),
            upper: End::PositiveInfinity,
        },
    }
}

/// The interval of every accumulated prefix of a `sum` over `size`
/// summands each in `summand`, in every visit order: the empty prefix when
/// the source may be empty, and every prefix of `k` summands for
/// `1 <= k <= max`, whose sum lies in `[k * lower, k * upper]`.
fn prefix_sums(summand: &Interval, size: &Interval, exact: Exact<'_>) -> Result<Interval, Stop> {
    let zero = End::Finite(Integer::zero());
    let one = End::Finite(Integer::one());
    let longest = &size.upper;
    let shortest = if size.lower <= zero { &zero } else { &one };
    if *longest < one {
        return Interval::point(&Integer::zero(), &exact);
    }
    let reach = |end: &End| -> Result<(End, End), Stop> {
        let candidates = [
            shortest.mul(end, &exact)?,
            one.mul(end, &exact)?,
            longest.mul(end, &exact)?,
        ];
        let lower = candidates
            .iter()
            .min()
            .map_or(Ok(End::NegativeInfinity), |end| end.copy(&exact))?;
        let upper = candidates
            .iter()
            .max()
            .map_or(Ok(End::PositiveInfinity), |end| end.copy(&exact))?;
        Ok((lower, upper))
    };
    let (low_lower, low_upper) = reach(&summand.lower)?;
    let (high_lower, high_upper) = reach(&summand.upper)?;
    let proved = Interval {
        lower: low_lower.min(high_lower),
        upper: low_upper.max(high_upper),
    };
    if *shortest == zero {
        proved.hull(&Interval::point(&Integer::zero(), &exact)?, &exact)
    } else {
        Ok(proved)
    }
}

/// The first stop a walk's infallible steps met. A step that stops yields a
/// conservative stand-in, and the walk reports the recorded stop in place
/// of any verdict it reached.
#[derive(Default)]
struct StopLatch(std::cell::Cell<Option<Stop>>);

impl StopLatch {
    /// `result`'s value, or `None` after recording its stop.
    fn ok<T>(&self, result: Result<T, Stop>) -> Option<T> {
        match result {
            Ok(value) => Some(value),
            Err(stop) => {
                let first = self.0.take();
                self.0.set(Some(first.unwrap_or(stop)));
                None
            }
        }
    }

    fn take(&self) -> Option<Stop> {
        self.0.take()
    }
}

/// Join two outcomes of a branch point: keep common interval subjects as
/// their hull, and the common presence and nonzero facts.
fn join(
    left: Option<Rc<Facts>>,
    right: Option<Rc<Facts>>,
    exact: Exact<'_>,
    latch: &StopLatch,
) -> Option<Rc<Facts>> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(left), Some(right)) if Rc::ptr_eq(&left, &right) => Some(left),
        (Some(left), Some(right)) => Some(Rc::new(Facts {
            intervals: left
                .intervals
                .intersect_with(&right.intervals, &|left, right| {
                    let hull = Interval::of_proved(left, exact).and_then(|left| {
                        left.hull(&Interval::of_proved(right, exact)?, &exact)?
                            .proved(exact)
                    });
                    latch.ok(hull).unwrap_or_default()
                }),
            present: left.present.intersect_with(&right.present, &|_, _| ()),
            nonzero: left.nonzero.intersect_with(&right.nonzero, &|_, _| ()),
            members: left.members.intersect_with(&right.members, &|left, right| {
                Rc::new(left.intersection(right).cloned().collect())
            }),
            map_literals: left
                .map_literals
                .intersect_with(&right.map_literals, &|left, right| {
                    let mut common = Vec::new();
                    for key in left.iter() {
                        let held = right.iter().try_fold(false, |held, other| {
                            Ok::<_, Stop>(
                                held || filament_exact::compare_keys(
                                    key,
                                    other,
                                    exact.bounds(),
                                    exact.storage(),
                                )? == Some(std::cmp::Ordering::Equal),
                            )
                        });
                        match latch.ok(held) {
                            Some(true) => {
                                match latch.ok(key.checked_copy(exact.bounds(), exact.storage())) {
                                    Some(copy) => common.push(copy),
                                    None => return StorageBox::clone(left),
                                }
                            }
                            Some(false) => {}
                            None => return StorageBox::clone(left),
                        }
                    }
                    latch
                        .ok(exact.retain(common))
                        .unwrap_or_else(|| StorageBox::clone(left))
                }),
            // A difference bound holds at a join only on both sides, with
            // the larger (weaker) bound retained.
            differences: left
                .differences
                .intersect_with(&right.differences, &|left, right| {
                    StorageBox::clone(left.max(right))
                }),
            below_size: left
                .below_size
                .intersect_with(&right.below_size, &|left, right| {
                    StorageBox::clone(left.max(right))
                }),
        })),
    }
}

/// The relation a guard asserts between a subject and a literal.
#[derive(Clone, Copy)]
enum Relation {
    Less,
    LessOrEqual,
    Greater,
    GreaterOrEqual,
    Equal,
    NotEqual,
}

/// Refine one integer interval by a literal relation. Kept as the shared
/// kernel so Kani exercises the exact relation branch used by guard facts.
#[implements("FR-065-AC-11")]
fn relate_interval<W: Ord>(
    current: Interval<W>,
    relation: Relation,
    literal: &W,
    arith: &impl Arith<W>,
) -> Result<Interval<W>, Stop> {
    let one = arith.one();
    match relation {
        Relation::Less => current.intersect(
            &Interval {
                lower: End::NegativeInfinity,
                upper: End::Finite(arith.sub_one(literal)?),
            },
            arith,
        ),
        Relation::LessOrEqual => current.intersect(
            &Interval {
                lower: End::NegativeInfinity,
                upper: End::Finite(arith.copy(literal)?),
            },
            arith,
        ),
        Relation::Greater => current.intersect(
            &Interval {
                lower: End::Finite(arith.add(literal, &one)?),
                upper: End::PositiveInfinity,
            },
            arith,
        ),
        Relation::GreaterOrEqual => current.intersect(
            &Interval {
                lower: End::Finite(arith.copy(literal)?),
                upper: End::PositiveInfinity,
            },
            arith,
        ),
        Relation::Equal => current.intersect(&Interval::point(literal, arith)?, arith),
        Relation::NotEqual => {
            let mut refined = current;
            if matches!(&refined.lower, End::Finite(lower) if lower == literal) {
                refined.lower = End::Finite(arith.add(literal, &one)?);
            }
            if matches!(&refined.upper, End::Finite(upper) if upper == literal) {
                refined.upper = End::Finite(arith.sub_one(literal)?);
            }
            Ok(refined)
        }
    }
}

impl Relation {
    fn negated(self) -> Self {
        match self {
            Self::Less => Self::GreaterOrEqual,
            Self::LessOrEqual => Self::Greater,
            Self::Greater => Self::LessOrEqual,
            Self::GreaterOrEqual => Self::Less,
            Self::Equal => Self::NotEqual,
            Self::NotEqual => Self::Equal,
        }
    }

    /// `k R s` as `s R' k`.
    fn flipped(self) -> Self {
        match self {
            Self::Less => Self::Greater,
            Self::LessOrEqual => Self::GreaterOrEqual,
            Self::Greater => Self::Less,
            Self::GreaterOrEqual => Self::LessOrEqual,
            Self::Equal | Self::NotEqual => self,
        }
    }
}

/// The definedness walker of one declaration.
pub(crate) struct Definedness<'a> {
    pub(crate) calls: Vec<CallSite>,
    parameters: usize,
    dispatch_tables: &'a [DispatchTable],
    dispatch_operations: &'a [DispatchOperation],
    /// A state clause's model reads and their observations (FR-104), or
    /// `None` outside a state clause. Only a state clause extends stable
    /// paths through model attribute reads and `pre(e)`, each attribute
    /// step keyed by its observation.
    observations: Option<&'a Observations>,
    /// The component each model read of a `hyper` atom reads (FR-487), by the
    /// read's location; a read in it takes its component as its observation.
    components: Option<&'a BTreeMap<Location, usize>>,
    /// The stable path each `let` slot aliases, resolved when the `let` was
    /// walked. A slot is bound by exactly one `let` and read only inside its
    /// body, so one table serves every path of the walk and no `let` copies
    /// the facts of the paths above it.
    aliases: BTreeMap<Slot, StablePath>,
    /// Exact numeric literals bound by a `let`, used for membership proofs.
    numeric_literals: BTreeMap<Slot, Value>,
    /// The facts a walk begins with: a postcondition's transferred
    /// precondition facts (FR-577), empty elsewhere.
    initial: Facts,
    /// The check mode (FR-495). Under `CheckMode::Kernel` an unproved
    /// range, nonzero, presence, rational-range or nonempty-reduction
    /// obligation is left to the kernel evaluation instead of refused. A
    /// dispatch declaration refusal and a malformed Rational operand shape are
    /// unchanged. The walk still records every reachable call.
    mode: CheckMode,
    /// The unit's node facts, read for the equality operand context of an
    /// unproved contextual range refusal.
    source_facts: Option<&'a super::source_facts::SourceFactsCell>,
    /// The bounds and storage of the stage this walk runs in.
    exact: Exact<'a>,
    /// The first stop the walk met; it replaces the walk's verdict.
    latch: StopLatch,
}

impl<'a> Definedness<'a> {
    pub(crate) fn new(
        parameters: usize,
        dispatch_tables: &'a [DispatchTable],
        dispatch_operations: &'a [DispatchOperation],
        exact: Exact<'a>,
    ) -> Self {
        Self {
            exact,
            latch: StopLatch::default(),
            calls: Vec::new(),
            parameters,
            dispatch_tables,
            dispatch_operations,
            observations: None,
            components: None,
            aliases: BTreeMap::new(),
            numeric_literals: BTreeMap::new(),
            initial: Facts::default(),
            mode: CheckMode::Linked,
            source_facts: None,
        }
    }

    /// Read node facts from `facts`, the accumulator of the unit whose bodies
    /// this walk checks.
    pub(crate) fn with_source_facts(
        mut self,
        facts: &'a super::source_facts::SourceFactsCell,
    ) -> Self {
        self.source_facts = Some(facts);
        self
    }

    /// Check under `mode`: `CheckMode::Kernel` records no unproved obligation.
    pub(crate) fn with_check_mode(mut self, mode: CheckMode) -> Self {
        self.mode = mode;
        self
    }

    /// Treat each model read of a `hyper` atom as its own observation, the
    /// component `components` records for it (FR-487).
    pub(crate) fn with_components(mut self, components: &'a BTreeMap<Location, usize>) -> Self {
        self.components = Some(components);
        self
    }

    /// Check a state clause body whose model reads observe `observations`
    /// (FR-104 "Definedness facts").
    pub(crate) fn with_observations(mut self, observations: &'a Observations) -> Self {
        self.observations = Some(observations);
        self
    }

    /// Begin the walk with the facts the unit preconditions of the
    /// postcondition's operation establish, shifting slots over (FR-577).
    /// Only this walk uses the transferred facts; its retained closure is
    /// the body's own true-outcome facts.
    pub(crate) fn with_preconditions(
        mut self,
        preconditions: &[CheckedFacts],
        shift: usize,
    ) -> Self {
        self.initial = self
            .latch
            .ok(precondition_facts(preconditions, shift, self.exact))
            .unwrap_or_default();
        self
    }

    /// Check every obligation on a path that can execute.
    pub(crate) fn check(&mut self, root: CheckedNode<'_>) -> Result<(), SemanticCheckRefusal> {
        self.aliases.clear();
        let verdict = self.walk(root, self.initial.clone());
        self.stopped(root)?;
        verdict
    }

    /// The stop the walk met, in place of the verdict it reached.
    fn stopped(&self, root: CheckedNode<'_>) -> Result<(), SemanticCheckRefusal> {
        match self.latch.take() {
            Some(stop) => Err(Self::stop(root, stop)),
            None => Ok(()),
        }
    }

    /// The refusal reporting `stop` at `node`.
    fn stop(node: CheckedNode<'_>, stop: Stop) -> SemanticCheckRefusal {
        SemanticCheckRefusal {
            location: node.location().clone(),
            cause: Box::new(CheckCause::Stopped(stop)),
        }
    }

    /// The size interval of `source` under `facts`: its proved size fact,
    /// else `bound`.
    fn size_of(
        &self,
        node: CheckedNode<'_>,
        source: CheckedNode<'_>,
        facts: &Facts,
        bound: Interval,
    ) -> Result<Interval, SemanticCheckRefusal> {
        match self
            .stable_path(source, facts)
            .and_then(|path| facts.intervals.get(&Subject::Size(path)))
        {
            Some(proved) => Self::completed(node, Interval::of_proved(proved, self.exact)),
            None => Ok(bound),
        }
    }

    /// The refusal of `node`'s range obligation: `proved` does not lie
    /// within `required`.
    fn unproved_range(
        &self,
        node: CheckedNode<'_>,
        required: &Interval,
        proved: &Interval,
    ) -> SemanticCheckRefusal {
        let ends = required
            .proved(self.exact)
            .and_then(|required| Ok((required, proved.proved(self.exact)?)));
        match ends {
            Ok((required, proved)) => Self::refuse(
                node,
                Obligation::Range {
                    required: Box::new(required),
                    proved: Box::new(proved),
                    operand: Default::default(),
                },
            ),
            Err(stop) => Self::stop(node, stop),
        }
    }

    /// `result`'s value, or the refusal reporting its stop at `node`.
    fn completed<T>(
        node: CheckedNode<'_>,
        result: Result<T, Stop>,
    ) -> Result<T, SemanticCheckRefusal> {
        result.map_err(|stop| Self::stop(node, stop))
    }

    /// Admit the body and retain its true-outcome closure on this same
    /// definedness checker. Only an admitted body can produce this value.
    pub(crate) fn check_and_retain(
        &mut self,
        root: CheckedNode<'_>,
    ) -> Result<CheckedFacts, SemanticCheckRefusal> {
        self.check(root)?;
        let (when_true, _) = self.outcomes(root, &Rc::new(Facts::default()));
        self.stopped(root)?;
        Ok(CheckedFacts {
            when_true,
            parameters: self.parameters,
        })
    }

    /// The stable path `node` reads under `facts`, if it reads one: the
    /// projection chain is followed to its root on a loop, then its steps
    /// are applied root first.
    fn stable_path(&self, node: CheckedNode<'_>, facts: &Facts) -> Option<StablePath> {
        // The steps from `node` down to the root, outermost first.
        let mut steps = Vec::new();
        let mut current = node;
        let root = loop {
            match current.kind() {
                NodeKind::Local(slot) => break *slot,
                NodeKind::Field { operand, field, .. } => {
                    steps.push(PathStep::Field(field.clone()));
                    current = current.at(*operand);
                }
                NodeKind::Value(operand) => {
                    steps.push(PathStep::Value);
                    current = current.at(*operand);
                }
                // FR-104: in a state clause a stable path also takes the
                // steps `deref(value(p)).f` and `self.f` take, each keyed by
                // the observation it reads at; `pre(e)` retags no step
                // itself, since the reads under it already carry `pre`.
                NodeKind::Attribute {
                    reference, field, ..
                } => {
                    let observation = self.observations?.of_read(current.location())?;
                    let step = match self
                        .components
                        .and_then(|components| components.get(current.location()))
                    {
                        Some(component) => Step::Component(field.clone(), *component),
                        None => Step::Attribute(field.clone(), observation),
                    };
                    steps.push(PathStep::Attribute(step));
                    current = current.at(*reference);
                }
                NodeKind::Pre(operand) if self.observations.is_some() => {
                    current = current.at(*operand);
                }
                _ => return None,
            }
        };
        let mut path = self.aliases.get(&root).cloned().unwrap_or(StablePath {
            root,
            steps: Vec::new(),
        });
        for step in steps.into_iter().rev() {
            match step {
                PathStep::Field(field) => path.steps.push(Step::Field(field)),
                PathStep::Value => {
                    if !facts.present.contains(&path) {
                        return None;
                    }
                    path.steps.push(Step::Value);
                }
                PathStep::Attribute(step) => path.steps.push(step),
            }
        }
        Some(path)
    }

    /// The path an integer range fact is keyed on: the stable path `node`
    /// reads or, in a function body, a model attribute `deref(r).f` of a
    /// stable reference `r` (QSL-907). A function is pure and reads one
    /// fixed model state, so the single `Current` observation keys it. This
    /// feeds interval facts only: presence, nonzero, `let` aliasing and
    /// termination shapes keep reading [`Self::stable_path`], which takes a
    /// model read only in a state clause (FR-104).
    fn range_path(&self, node: CheckedNode<'_>, facts: &Facts) -> Option<StablePath> {
        if let (
            None,
            NodeKind::Attribute {
                reference, field, ..
            },
        ) = (self.observations, node.kind())
        {
            let mut path = self.stable_path(node.at(*reference), facts)?;
            path.steps
                .push(Step::Attribute(field.clone(), Observation::Current));
            return Some(path);
        }
        self.stable_path(node, facts)
    }

    fn subject(&self, node: CheckedNode<'_>, facts: &Facts) -> Option<Subject> {
        let mut node = node;
        while let NodeKind::Coerce(operand, _) = node.kind() {
            node = node.at(*operand);
        }
        match node.kind() {
            NodeKind::Size(operand) => self
                .stable_path(node.at(*operand), facts)
                .map(Subject::Size),
            NodeKind::Arithmetic(Arithmetic::Add, _, _) => {
                let (_, left, right) = self.term_paths(node, facts)?;
                Some(if left < right {
                    Subject::Sum(left, right)
                } else {
                    Subject::Sum(right, left)
                })
            }
            _ if matches!(node.value_type(), ValueType::Integer | ValueType::Int(_)) => {
                self.range_path(node, facts).map(Subject::Value)
            }
            _ => None,
        }
    }

    /// The operands of exactly one sum or difference of distinct integer
    /// paths. No nested arithmetic or repeated path establishes a term fact.
    fn term_paths(
        &self,
        node: CheckedNode<'_>,
        facts: &Facts,
    ) -> Option<(Arithmetic, StablePath, StablePath)> {
        let NodeKind::Arithmetic(operator @ (Arithmetic::Add | Arithmetic::Subtract), left, right) =
            node.kind()
        else {
            return None;
        };
        let path = |operand| {
            let mut operand = Self::through_conversion(node.at(operand));
            while let NodeKind::Coerce(inner, _) = operand.kind() {
                operand = Self::through_conversion(operand.at(*inner));
            }
            is_integer(operand)
                .then(|| self.range_path(operand, facts))
                .flatten()
        };
        let (left, right) = (path(*left)?, path(*right)?);
        (left != right).then_some((*operator, left, right))
    }

    /// The interval `node` lies in under `facts`, evaluated bottom up on the
    /// walker toolkit.
    fn interval(&self, node: CheckedNode<'_>, facts: &Facts) -> Interval {
        let mut walk = IntervalWalk {
            definedness: self,
            facts,
            values: Vec::new(),
            nodes: PhantomData,
        };
        let ControlFlow::Continue(()) = filament_walk::walk(&mut walk, node);
        walk.values.pop().unwrap_or_else(Interval::unbounded)
    }

    /// The integer literal `node` is, through any `-` and coercions.
    fn literal(&self, node: CheckedNode<'_>) -> Option<Integer> {
        let mut node = node;
        let mut negated = false;
        loop {
            match node.kind() {
                NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                    return self.latch.ok(if negated {
                        self.exact.neg(value)
                    } else {
                        self.exact.copy(value)
                    });
                }
                NodeKind::Negate(operand) => {
                    negated = !negated;
                    node = node.at(*operand);
                }
                NodeKind::Coerce(operand, _) => node = node.at(*operand),
                _ => return None,
            }
        }
    }

    /// A literal map key, preserving the checked scalar value. Integer
    /// coercions and unary signs retain their exact integer value.
    fn map_literal(&self, node: CheckedNode<'_>) -> Option<Value> {
        if is_integer(node) {
            return self.literal(node).map(Value::Integer);
        }
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => self
                .latch
                .ok(value.checked_copy(self.exact.bounds(), self.exact.storage())),
            _ => None,
        }
    }

    /// Apply `subject R k` to `facts`, or `None` when it is unsatisfiable.
    fn relate(
        &self,
        subject: CheckedNode<'_>,
        relation: Relation,
        literal: &Integer,
        facts: &Rc<Facts>,
    ) -> Option<Rc<Facts>> {
        let key = self.subject(subject, facts);
        let difference = self
            .term_paths(subject, facts)
            .filter(|(operator, _, _)| *operator == Arithmetic::Subtract);
        if key.is_none() && difference.is_none() {
            return Some(Rc::clone(facts));
        }
        if matches!(relation, Relation::NotEqual)
            && (matches!(key, Some(Subject::Sum(_, _))) || difference.is_some())
        {
            return Some(Rc::clone(facts));
        }
        let current = self.interval(subject, facts);
        let Some(refined) = self
            .latch
            .ok(relate_interval(current, relation, literal, &self.exact))
        else {
            return Some(Rc::clone(facts));
        };
        if refined.is_empty() {
            return None;
        }
        let unchanged = Rc::clone(facts);
        let mut facts = Facts::clone(facts);
        if let (Relation::NotEqual, true, Some(Subject::Value(path))) =
            (relation, literal.is_zero(), &key)
        {
            facts.nonzero.insert(path.clone(), ());
        }
        let exact = self.exact;
        let recorded = (|| -> Result<(), Stop> {
            if let Some(key) = key {
                facts.intervals.insert(key, refined.proved(exact)?);
            } else if let Some((_, left, right)) = difference {
                if let End::Finite(upper) = refined.upper {
                    facts
                        .differences
                        .insert((left.clone(), right.clone()), exact.retain(upper)?);
                }
                if let End::Finite(lower) = refined.lower {
                    facts
                        .differences
                        .insert((right, left), exact.retain(exact.neg(&lower)?)?);
                }
            }
            Ok(())
        })();
        match self.latch.ok(recorded) {
            Some(()) => Some(Rc::new(facts)),
            None => Some(unchanged),
        }
    }

    /// `node` read through a chain of `convert<..>` forms down to an
    /// integer-typed operand, when `node` is itself integer-typed. A
    /// `ConvertScalar` is exact wherever it is defined (a rounding
    /// conversion is a `ConvertDecimal`), so such a chain denotes the same
    /// integer as its innermost operand. A chain whose end is not an
    /// integer has no integer subject and is left as it is.
    fn through_conversion(node: CheckedNode<'_>) -> CheckedNode<'_> {
        if !is_integer(node) {
            return node;
        }
        let mut inner = node;
        while let NodeKind::ConvertScalar(_, operand) = inner.kind() {
            inner = inner.at(*operand);
        }
        if is_integer(inner) {
            inner
        } else {
            node
        }
    }

    fn comparison(
        &self,
        left: CheckedNode<'_>,
        right: CheckedNode<'_>,
        relation: Relation,
        facts: &Rc<Facts>,
    ) -> Outcomes {
        let (left, right) = (
            Self::through_conversion(left),
            Self::through_conversion(right),
        );
        let (subject, relation, literal) = match (self.literal(left), self.literal(right)) {
            (None, Some(literal)) => (left, relation, literal),
            (Some(literal), None) => (right, relation.flipped(), literal),
            (None, None) => return self.difference(left, right, relation, facts),
            (Some(_), Some(_)) => {
                return (Some(Rc::clone(facts)), Some(Rc::clone(facts)));
            }
        };
        // A two-path disequality establishes no fact on either outcome.
        if matches!(relation, Relation::NotEqual) && self.term_paths(subject, facts).is_some() {
            return (Some(Rc::clone(facts)), Some(Rc::clone(facts)));
        }
        (
            self.relate(subject, relation, &literal, facts),
            self.relate(subject, relation.negated(), &literal, facts),
        )
    }

    /// FR-577: record the difference asserted by an integer ordering between
    /// two nonliteral stable value paths. Equality, disequality, size paths,
    /// and unsupported operands add no fact.
    fn difference(
        &self,
        left: CheckedNode<'_>,
        right: CheckedNode<'_>,
        relation: Relation,
        facts: &Rc<Facts>,
    ) -> Outcomes {
        let unchanged = || Some(Rc::clone(facts));
        if matches!(relation, Relation::Equal | Relation::NotEqual) {
            return (unchanged(), unchanged());
        }
        if let Some(next) = self.below_size_fact(left, right, relation, facts) {
            return (Some(next), unchanged());
        }
        let (Some(Subject::Value(x)), Some(Subject::Value(y))) =
            (self.subject(left, facts), self.subject(right, facts))
        else {
            return (unchanged(), unchanged());
        };
        if x == y {
            return (unchanged(), unchanged());
        }
        let bounded = |relation: Relation| {
            let (upper, lower, strict) = match relation {
                Relation::Less => (&x, &y, true),
                Relation::LessOrEqual => (&x, &y, false),
                Relation::Greater => (&y, &x, true),
                Relation::GreaterOrEqual => (&y, &x, false),
                Relation::Equal | Relation::NotEqual => return unchanged(),
            };
            let mut next = Facts::clone(facts);
            let key = (upper.clone(), lower.clone());
            let Some(bound) = self.tighter(next.differences.get(&key), strict) else {
                return unchanged();
            };
            next.differences.insert(key, bound);
            Some(Rc::new(next))
        };
        (bounded(relation), bounded(relation.negated()))
    }

    /// The facts after `left relation right` holds, when it bounds a stable
    /// integer path below the size of a stable collection (`i < size(c)`).
    fn below_size_fact(
        &self,
        left: CheckedNode<'_>,
        right: CheckedNode<'_>,
        relation: Relation,
        facts: &Rc<Facts>,
    ) -> Option<Rc<Facts>> {
        let (value, collection, strict) = match (
            self.subject(left, facts),
            self.subject(right, facts),
            relation,
        ) {
            (Some(Subject::Value(value)), Some(Subject::Size(collection)), Relation::Less)
            | (Some(Subject::Size(collection)), Some(Subject::Value(value)), Relation::Greater) => {
                (value, collection, true)
            }
            (
                Some(Subject::Value(value)),
                Some(Subject::Size(collection)),
                Relation::LessOrEqual,
            )
            | (
                Some(Subject::Size(collection)),
                Some(Subject::Value(value)),
                Relation::GreaterOrEqual,
            ) => (value, collection, false),
            _ => return None,
        };
        let mut next = Facts::clone(facts);
        let key = (value, collection);
        let bound = self.tighter(next.below_size.get(&key), strict)?;
        next.below_size.insert(key, bound);
        Some(Rc::new(next))
    }

    /// The smaller of a held bound and the bound `-1` (`strict`) or `0` a
    /// new ordering asserts, retained; `None` after latching a stop.
    fn tighter(
        &self,
        held: Option<&StorageBox<Integer>>,
        strict: bool,
    ) -> Option<StorageBox<Integer>> {
        let asserted = if strict {
            self.latch.ok(self.exact.neg(&Integer::one()))?
        } else {
            Integer::zero()
        };
        match held {
            Some(held) if **held <= asserted => Some(StorageBox::clone(held)),
            _ => self.latch.ok(self.exact.retain(asserted)),
        }
    }

    /// The bound on a binary subtraction of two stable value paths, if any.
    fn difference_interval(
        &self,
        minuend: CheckedNode<'_>,
        subtrahend: CheckedNode<'_>,
        facts: &Facts,
    ) -> Option<Interval> {
        let (Some(Subject::Value(u)), Some(Subject::Value(v))) = (
            self.subject(Self::through_conversion(minuend), facts),
            self.subject(Self::through_conversion(subtrahend), facts),
        ) else {
            return None;
        };
        let upper = facts.differences.get(&(u.clone(), v.clone()));
        let lower = facts.differences.get(&(v, u));
        if upper.is_none() && lower.is_none() {
            return None;
        }
        let exact = self.exact;
        let bound = (|| -> Result<Interval, Stop> {
            let mut bound = Interval::unbounded();
            if let Some(upper) = upper {
                bound.upper = End::Finite(exact.copy(upper)?);
            }
            if let Some(lower) = lower {
                bound.lower = End::Finite(exact.neg(lower)?);
            }
            Ok(bound)
        })();
        self.latch.ok(bound)
    }

    /// The facts on the true and false outcomes of a reachable condition,
    /// on the walker toolkit: a connective's right operand is evaluated
    /// under the facts its left operand's outcome establishes.
    fn outcomes(&self, condition: CheckedNode<'_>, facts: &Rc<Facts>) -> Outcomes {
        let mut walk = OutcomeWalk {
            definedness: self,
            results: Vec::new(),
            nodes: PhantomData,
        };
        let ControlFlow::Continue(()) = filament_walk::walk(
            &mut walk,
            OutcomeNode::Evaluate(condition, Rc::clone(facts)),
        );
        walk.results.pop().unwrap_or_default()
    }

    /// The outcomes of a condition that is not a negation, `pre` or
    /// connective: a literal, or a guard form that adds a fact.
    fn guard(&self, condition: CheckedNode<'_>, facts: &Rc<Facts>) -> Outcomes {
        match condition.kind() {
            NodeKind::Literal(CheckedLiteral(Value::Boolean(true))) => {
                (Some(Rc::clone(facts)), None)
            }
            NodeKind::Literal(CheckedLiteral(Value::Boolean(false))) => {
                (None, Some(Rc::clone(facts)))
            }
            NodeKind::Contains(collection, value) => {
                self.membership(condition.at(*collection), condition.at(*value), facts)
            }
            NodeKind::Present(operand) => match self.stable_path(condition.at(*operand), facts) {
                Some(path) => {
                    let mut when_true = Facts::clone(facts);
                    when_true.present.insert(path, ());
                    (Some(Rc::new(when_true)), Some(Rc::clone(facts)))
                }
                None => (Some(Rc::clone(facts)), Some(Rc::clone(facts))),
            },
            NodeKind::Order(operator, OrderedKind::Integers, left, right) => {
                let relation = match operator {
                    OrderingOperator::Less => Relation::Less,
                    OrderingOperator::LessOrEqual => Relation::LessOrEqual,
                    OrderingOperator::Greater => Relation::Greater,
                    OrderingOperator::GreaterOrEqual => Relation::GreaterOrEqual,
                };
                self.comparison(condition.at(*left), condition.at(*right), relation, facts)
            }
            NodeKind::Equality(operator, _, left, right)
                if is_integer(condition.at(*left)) && is_integer(condition.at(*right)) =>
            {
                let relation = match operator {
                    EqualityOperator::Equal => Relation::Equal,
                    EqualityOperator::NotEqual => Relation::NotEqual,
                };
                self.comparison(condition.at(*left), condition.at(*right), relation, facts)
            }
            NodeKind::Equality(operator, _, left, right) => {
                let unchanged = Some(Rc::clone(facts));
                let Some(path) =
                    self.rational_zero_comparand(condition.at(*left), condition.at(*right), facts)
                else {
                    return (unchanged.clone(), unchanged);
                };
                let mut nonzero = Facts::clone(facts);
                nonzero.nonzero.insert(path, ());
                let nonzero = Some(Rc::new(nonzero));
                match operator {
                    EqualityOperator::NotEqual => (nonzero, unchanged),
                    EqualityOperator::Equal => (unchanged, nonzero),
                }
            }
            _ => (Some(Rc::clone(facts)), Some(Rc::clone(facts))),
        }
    }

    /// FSpec FR-146 "Membership facts": `contains(c, v)` for a stable
    /// collection path `c` and a stable path `v` (or a literal map key)
    /// proves `contains(c, v)` and
    /// `size(c) >= 1` on its true outcome; its false outcome proves nothing.
    fn membership(
        &self,
        collection: CheckedNode<'_>,
        value: CheckedNode<'_>,
        facts: &Rc<Facts>,
    ) -> Outcomes {
        let unchanged = || Some(Rc::clone(facts));
        let declared = match collection.value_type() {
            ValueType::Collection(collection_type) => cardinality(collection_type),
            // `contains(m, k)` over a map is the membership fact that proves
            // the index obligation of `m[k]` (FSpec FR-144 "Map values").
            ValueType::Map(map_type) => map_cardinality(map_type),
            _ => return (unchanged(), unchanged()),
        };
        let literal = matches!(collection.value_type(), ValueType::Map(_))
            .then(|| self.map_literal(value))
            .flatten();
        let value = self.stable_path(value, facts);
        let Some(collection) = self.stable_path(collection, facts) else {
            return (unchanged(), unchanged());
        };
        if value.is_none() && literal.is_none() {
            return (unchanged(), unchanged());
        }
        let size = Subject::Size(collection.clone());
        let exact = self.exact;
        let nonempty = match facts.intervals.get(&size) {
            Some(proved) => Interval::of_proved(proved, exact),
            None => Ok(declared),
        }
        .and_then(|held| {
            held.intersect(
                &Interval {
                    lower: End::Finite(Integer::one()),
                    upper: End::PositiveInfinity,
                },
                &exact,
            )
        });
        let Some(nonempty) = self.latch.ok(nonempty) else {
            return (unchanged(), unchanged());
        };
        if nonempty.is_empty() {
            return (None, unchanged());
        }
        let mut when_true = Facts::clone(facts);
        let recorded = (|| -> Result<(), Stop> {
            if let Some(value) = value {
                let mut members = facts
                    .members
                    .get(&collection)
                    .map_or_else(BTreeSet::new, |members| BTreeSet::clone(members));
                members.insert(value);
                when_true.members.insert(collection, Rc::new(members));
            } else if let Some(literal) = literal {
                let mut literals = Vec::new();
                for held in facts.map_literals.get(&collection).into_iter().flatten() {
                    literals.push(held.checked_copy(exact.bounds(), exact.storage())?);
                }
                literals.push(literal);
                when_true
                    .map_literals
                    .insert(collection, exact.retain(literals)?);
            }
            when_true.intervals.insert(size, nonempty.proved(exact)?);
            Ok(())
        })();
        match self.latch.ok(recorded) {
            Some(()) => (Some(Rc::new(when_true)), unchanged()),
            None => (unchanged(), unchanged()),
        }
    }

    /// FSpec FR-146 "Calls, measures and definedness facts": the collection
    /// parameter `argument` is a removal filter of, if it is one. A removal
    /// filter is `filter(x in p: q)`, optionally the operand of a same-kind
    /// collection conversion, of a parameter `p` with the membership fact
    /// `contains(p, e)` for a stable path `e` in which `x` does not occur,
    /// whose predicate `q` is `x != e`, `e != x` or `not (x = e)` (an element
    /// type with no float leaf), or `not contains(d, x)` for a stable
    /// collection path `d` that also holds such an `e`. The
    /// `not bitIdentical(x, e)` shape over a float element type waits on the
    /// kernel admitting float collection elements (IR-1320).
    fn removal_filter(&self, argument: CheckedNode<'_>, facts: &Facts) -> Option<Slot> {
        let mut filter = argument;
        if let NodeKind::ConvertCollection { target, operand } = filter.kind() {
            let operand = filter.at(*operand);
            match operand.value_type() {
                ValueType::Collection(source)
                    if source.kind() == target.kind() && source.element() == target.element() =>
                {
                    filter = operand;
                }
                _ => return None,
            }
        }
        match filter.kind() {
            NodeKind::RemoveOne(collection, item) => {
                return self.one_occurrence_removal(
                    filter.at(*collection),
                    filter.at(*item),
                    facts,
                );
            }
            NodeKind::DropFirst(collection) => {
                return self.tail(filter.at(*collection), facts);
            }
            _ => {}
        }
        let NodeKind::Query {
            visit: Visit::Filter,
            slot: binder,
            source,
            body,
            ..
        } = filter.kind()
        else {
            return None;
        };
        let source = filter.at(*source);
        let ValueType::Collection(collection) = source.value_type() else {
            return None;
        };
        let path = self.stable_path(source, facts)?;
        if !path.steps.is_empty() || path.root >= self.parameters {
            return None;
        }
        let members = facts.members.get(&path)?;
        let binder = *binder;
        let is_binder =
            |node: CheckedNode<'_>| matches!(node.kind(), NodeKind::Local(slot) if *slot == binder);
        let is_member = |node: CheckedNode<'_>| {
            self.stable_path(node, facts)
                .is_some_and(|excluded| excluded.root != binder && members.contains(&excluded))
        };
        let removes = |left: CheckedNode<'_>, right: CheckedNode<'_>| {
            (is_binder(left) && is_member(right)) || (is_binder(right) && is_member(left))
        };
        let element = collection.element();
        // `holds_float` sees a float behind an option, collection or map but
        // not inside a record or tuple field (that needs the type table). A
        // record element with a float field is therefore not caught here; this
        // gate depends on `check_equality_in` refusing such an operand as
        // operator-ineligible before a `!=` over it reaches this point.
        let exact = !holds_float(element);
        let body = filter.at(*body);
        let removal = match body.kind() {
            NodeKind::Equality(EqualityOperator::NotEqual, _, left, right) => {
                exact && removes(body.at(*left), body.at(*right))
            }
            NodeKind::Not(operand) => {
                let negated = body.at(*operand);
                match negated.kind() {
                    NodeKind::Equality(EqualityOperator::Equal, _, left, right) => {
                        exact && removes(negated.at(*left), negated.at(*right))
                    }
                    NodeKind::Contains(other, value) => {
                        let other = negated.at(*other);
                        is_binder(negated.at(*value))
                            && matches!(other.value_type(), ValueType::Collection(d) if d.element() == element)
                            && self
                                .stable_path(other, facts)
                                .filter(|other| other.root != binder)
                                .and_then(|other| facts.members.get(&other))
                                .is_some_and(|held| !held.is_disjoint(members))
                    }
                    _ => false,
                }
            }
            _ => false,
        };
        removal.then_some(path.root)
    }

    /// FSpec FR-146 "one-occurrence removal": `removeOne(p, e)` for a
    /// parameter `p` of any collection kind and a stable path `e` with the
    /// membership fact `contains(p, e)` at this call site. Its bound count is
    /// `size(p) - 1`.
    fn one_occurrence_removal(
        &self,
        collection: CheckedNode<'_>,
        item: CheckedNode<'_>,
        facts: &Facts,
    ) -> Option<Slot> {
        let ValueType::Collection(_) = collection.value_type() else {
            return None;
        };
        let path = self.stable_path(collection, facts)?;
        if !path.steps.is_empty() || path.root >= self.parameters {
            return None;
        }
        let item = self.stable_path(item, facts)?;
        facts
            .members
            .get(&path)
            .is_some_and(|members| members.contains(&item))
            .then_some(path.root)
    }

    /// FSpec FR-146 "tail": `dropFirst(p)` for a parameter `p` of `Sequence`
    /// or `OrderedSet` kind whose size interval at this call site (declared
    /// bound intersected with the proved facts) excludes `0`. Its bound count
    /// is `size(p) - 1`.
    fn tail(&self, collection: CheckedNode<'_>, facts: &Facts) -> Option<Slot> {
        let ValueType::Collection(collection_type) = collection.value_type() else {
            return None;
        };
        if !matches!(
            collection_type.kind(),
            CollectionKind::Sequence | CollectionKind::OrderedSet
        ) {
            return None;
        }
        let path = self.stable_path(collection, facts)?;
        if !path.steps.is_empty() || path.root >= self.parameters {
            return None;
        }
        let declared = cardinality(collection_type);
        let size = match facts.intervals.get(&Subject::Size(path.clone())) {
            Some(proved) => Interval::of_proved(proved, self.exact),
            None => declared.copy(&self.exact),
        }
        .and_then(|held| held.intersect(&declared, &self.exact));
        let size = self.latch.ok(size)?;
        let at_least_one = Interval {
            lower: End::Finite(Integer::one()),
            upper: End::PositiveInfinity,
        };
        (size.lower >= at_least_one.lower && !size.is_empty()).then_some(path.root)
    }

    /// FSpec FR-146 "Accepted proof forms": the rational stable path `x` of
    /// `x != rational(0,1)` or `rational(0,1) != x` (and of `=`, whose false
    /// outcome is the nonzero one). Any other comparison yields no fact.
    fn rational_zero_comparand(
        &self,
        left: CheckedNode<'_>,
        right: CheckedNode<'_>,
        facts: &Facts,
    ) -> Option<StablePath> {
        let is_zero = |node: CheckedNode<'_>| {
            matches!(
                node.kind(),
                NodeKind::Literal(CheckedLiteral(Value::Rational(value))) if value.is_zero()
            )
        };
        let path = if is_zero(right) {
            left
        } else if is_zero(left) {
            right
        } else {
            return None;
        };
        if !matches!(path.value_type(), ValueType::Rational(_)) {
            return None;
        }
        self.stable_path(path, facts)
    }

    /// A carried decimal or rational sum is proved when its prefix totals
    /// are (FSpec FR-142 "Carried quantity sum").
    fn carried_prefixes(
        node: CheckedNode<'_>,
        proved: Option<Interval>,
    ) -> Result<(), SemanticCheckRefusal> {
        proved.map(|_| ()).ok_or_else(|| {
            Self::refuse(
                node,
                Obligation::Range {
                    required: Box::new(ProvedInterval::default()),
                    proved: Box::new(ProvedInterval::default()),
                    operand: Default::default(),
                },
            )
        })
    }

    /// Whether `node` is a nonzero quantity literal under any depth of unary
    /// negation (FR-093 "Negation"; FSpec FR-146-AC-9). Any other root is no
    /// fact, whatever a guard proves of it.
    fn nonzero_quantity_literal(mut node: CheckedNode<'_>) -> bool {
        while let NodeKind::QuantityNegate(operand) = node.kind() {
            node = node.at(*operand);
        }
        matches!(
            node.kind(),
            NodeKind::Literal(CheckedLiteral(Value::Quantity(quantity)))
                if !quantity.magnitude().is_zero()
        )
    }

    fn refuse(node: CheckedNode<'_>, obligation: Obligation) -> SemanticCheckRefusal {
        SemanticCheckRefusal {
            location: node.location().clone(),
            cause: Box::new(CheckCause::Unproved(obligation)),
        }
    }

    fn shape(&self, argument: CheckedNode<'_>, facts: &Facts) -> ArgumentShape {
        let argument = match argument.kind() {
            NodeKind::Coerce(operand, _) => argument.at(*operand),
            _ => argument,
        };
        // QSL-1824: a call argument widened to the parameter's integer type is
        // a `ConvertScalar`; it is exact, so it denotes its integer operand.
        let argument = Self::through_conversion(argument);
        let parameter = |node: CheckedNode<'_>| match node.kind() {
            NodeKind::Local(slot) if *slot < self.parameters => Some(*slot),
            _ => None,
        };
        if let Some(slot) = parameter(argument) {
            return ArgumentShape::Parameter(slot);
        }
        if let Some(slot) = self.removal_filter(argument, facts) {
            return ArgumentShape::Shrunk(slot);
        }
        if let NodeKind::Arithmetic(Arithmetic::Subtract, left, right) = argument.kind() {
            if let (Some(slot), Some(decrement)) = (
                parameter(argument.at(*left)),
                self.literal(argument.at(*right)),
            ) {
                if decrement >= Integer::one() {
                    return ArgumentShape::Decremented(slot);
                }
            }
        }
        match self.stable_path(argument, facts) {
            Some(path) if path.root < self.parameters && !path.steps.is_empty() => {
                ArgumentShape::Projection(path.root)
            }
            _ => ArgumentShape::Other,
        }
    }

    /// Walk `root` under `facts`, depth first in evaluation order, on the
    /// walker toolkit. A node's obligation is discharged once its operands
    /// are walked, and a node whose later operands run under facts its first
    /// operand establishes (`if`, a connective, `let`) walks them once that
    /// operand is walked: the order, and so the first refusal and the order
    /// of [`Self::calls`], is the recursive walk's.
    fn walk(&mut self, root: CheckedNode<'_>, facts: Facts) -> Result<(), SemanticCheckRefusal> {
        let mut walk = DefinednessWalk {
            definedness: self,
            nodes: PhantomData,
        };
        match filament_walk::walk(&mut walk, DefinedNode::Walk(root, Rc::new(facts))) {
            ControlFlow::Continue(()) => Ok(()),
            ControlFlow::Break(refusal) => Err(refusal),
        }
    }

    /// `node`'s first operand is walked under `facts`: enter the operands
    /// that run under the facts its outcome establishes.
    fn branch<'n>(
        &mut self,
        node: CheckedNode<'n>,
        facts: &Rc<Facts>,
        children: &mut filament_walk::Children<'_, DefinedNode<'n>>,
    ) {
        match node.kind() {
            NodeKind::If {
                condition,
                then,
                otherwise,
            } => {
                let (when_true, when_false) = self.outcomes(node.at(*condition), facts);
                if let Some(when_true) = when_true {
                    children.push(DefinedNode::Walk(node.at(*then), when_true));
                }
                if let Some(when_false) = when_false {
                    children.push(DefinedNode::Walk(node.at(*otherwise), when_false));
                }
            }
            NodeKind::Connective(connective, _, left, right) => {
                let (when_true, when_false) = self.outcomes(node.at(*left), facts);
                let under = match connective {
                    Connective::And | Connective::Implies => when_true,
                    Connective::Or => when_false,
                };
                if let Some(under) = under {
                    children.push(DefinedNode::Walk(node.at(*right), under));
                }
            }
            NodeKind::Let {
                slot, value, body, ..
            } => {
                if let Some(value) = self.numeric_literal(node.at(*value)) {
                    self.numeric_literals.insert(*slot, value);
                }
                if let Some(path) = self.stable_path(node.at(*value), facts) {
                    self.aliases.insert(*slot, path);
                }
                children.push(DefinedNode::Walk(node.at(*body), Rc::clone(facts)));
            }
            _ => {}
        }
    }

    /// Discharge `node`'s own obligation, its operands walked under `facts`,
    /// and record the call sites it makes.
    fn discharge(
        &mut self,
        node: CheckedNode<'_>,
        facts: &Facts,
    ) -> Result<(), SemanticCheckRefusal> {
        match self.mode {
            CheckMode::Linked => self.discharge_node(node, facts),
            CheckMode::Kernel => {
                if Self::rational_shape_invalid(node) {
                    return Err(Self::refuse(node, Obligation::RationalRange));
                }
                match self.discharge_node(node, facts) {
                    // FR-495: an unproved obligation is not recorded; the
                    // evaluator meets it at run time.
                    Err(SemanticCheckRefusal { cause, .. })
                        if matches!(cause.as_ref(), CheckCause::Unproved(_)) =>
                    {
                        Ok(())
                    }
                    other => other,
                }
            }
        }
    }

    /// Whether a Rational operation's operand is not a Rational type, which
    /// no checked node can be and so is never left to the kernel.
    fn rational_shape_invalid(node: CheckedNode<'_>) -> bool {
        match node.kind() {
            NodeKind::Rational { left, right, .. } => !matches!(
                (node.at(*left).value_type(), node.at(*right).value_type()),
                (ValueType::Rational(_), ValueType::Rational(_))
            ),
            NodeKind::RationalNegate(operand, _) => {
                !matches!(node.at(*operand).value_type(), ValueType::Rational(_))
            }
            _ => false,
        }
    }

    fn discharge_sequence_index(
        &self,
        node: CheckedNode<'_>,
        collection: NodeId,
        index: NodeId,
        facts: &Facts,
    ) -> Result<(), SemanticCheckRefusal> {
        let collection_node = node.at(collection);
        let ValueType::Collection(collection_type) = collection_node.value_type() else {
            return Err(Self::refuse(node, Obligation::Presence));
        };
        let size = match self
            .stable_path(collection_node, facts)
            .and_then(|path| facts.intervals.get(&Subject::Size(path)))
        {
            Some(proved) => Self::completed(node, Interval::of_proved(proved, self.exact))?,
            None => cardinality(collection_type),
        };
        let index_node = node.at(index);
        let position = self.interval(index_node, facts);
        let zero = End::Finite(Integer::zero());
        // `i < size(c)` held over the same stable paths proves slot `i` live.
        let below_size = || {
            let (Some(Subject::Value(value)), Some(collection)) = (
                self.subject(index_node, facts),
                self.stable_path(collection_node, facts),
            ) else {
                return false;
            };
            facts
                .below_size
                .get(&(value, collection))
                .is_some_and(|bound| bound.is_negative())
        };
        if position.lower >= zero && (position.upper < size.lower || below_size()) {
            Ok(())
        } else {
            Err(Self::refuse(index_node, Obligation::Presence))
        }
    }

    fn discharge_node(
        &mut self,
        node: CheckedNode<'_>,
        facts: &Facts,
    ) -> Result<(), SemanticCheckRefusal> {
        match node.kind() {
            NodeKind::ConvertScalar(_, operand) => {
                self.discharge_conversion(node, node.at(*operand), facts)
            }
            NodeKind::Coerce(operand, target) => {
                let proved = self.interval(node.at(*operand), facts);
                let required = Self::completed(node, Interval::of_domain(target, self.exact))?;
                if proved.within(&required) {
                    Ok(())
                } else {
                    let operand = match self
                        .source_facts
                        .and_then(|facts| facts.equality_range_context(node))
                    {
                        Some(context) => {
                            let diagnostic = format!(
                                "proved {}, expected {}, peer operand {}",
                                Self::completed(node, interval_text(&proved, self.exact))?,
                                context.expected,
                                context.operand,
                            );
                            OperandText::new(&diagnostic)
                        }
                        None => OperandText::default(),
                    };
                    Err(SemanticCheckRefusal {
                        location: node.location().clone(),
                        cause: Box::new(CheckCause::Unproved(Obligation::Range {
                            required: Box::new(Self::completed(node, required.proved(self.exact))?),
                            proved: Box::new(Self::completed(node, proved.proved(self.exact))?),
                            operand,
                        })),
                    })
                }
            }
            NodeKind::QuantityScaleDiv { factor, .. } => {
                let divisor = node.at(*factor);
                let nonzero = match divisor.value_type() {
                    ValueType::Integer | ValueType::Int(_) => {
                        self.interval(divisor, facts).excludes_zero(&self.exact)
                    }
                    ValueType::Rational(domain) => domain.excludes_zero(),
                    ValueType::Decimal(_) => matches!(
                        divisor.kind(),
                        NodeKind::Literal(CheckedLiteral(Value::Decimal(value)))
                            if value.representation().coefficient() != &Integer::zero()
                    ),
                    _ => false,
                };
                if nonzero
                    || self
                        .stable_path(divisor, facts)
                        .is_some_and(|path| facts.nonzero.contains(&path))
                {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::Nonzero))
                }
            }
            NodeKind::IntegerDivision { right, .. } => {
                let divisor = node.at(*right);
                if self.interval(divisor, facts).excludes_zero(&self.exact)
                    || self
                        .stable_path(divisor, facts)
                        .is_some_and(|path| facts.nonzero.contains(&path))
                {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::Nonzero))
                }
            }
            NodeKind::Divide {
                left,
                right,
                domain,
            } => {
                let divisor = self.interval(node.at(*right), facts);
                let nonzero = divisor.excludes_zero(&self.exact)
                    || self
                        .stable_path(node.at(*right), facts)
                        .is_some_and(|path| facts.nonzero.contains(&path));
                if !nonzero {
                    return Err(Self::refuse(node, Obligation::Nonzero));
                }
                let exact = self.exact;
                if let (Some(Value::Integer(dividend)), Some(Value::Integer(divisor))) = (
                    self.numeric_literal(node.at(*left)),
                    self.numeric_literal(node.at(*right)),
                ) {
                    if !divisor.is_zero()
                        && Self::completed(
                            node,
                            exact
                                .ratio(&dividend, &divisor)
                                .and_then(|value| exact.contains_rational(domain, &value)),
                        )?
                    {
                        return Ok(());
                    }
                }
                let dividend = self.interval(node.at(*left), facts);
                let zero = || End::Finite(Integer::zero());
                let one = || End::Finite(Integer::one());
                let fractions = (|| -> Result<bool, Stop> {
                    let numerator = if divisor.lower > zero() {
                        Interval {
                            lower: (&dividend.lower).min(&zero()).copy(&exact)?,
                            upper: (&dividend.upper).max(&zero()).copy(&exact)?,
                        }
                    } else if divisor.upper < zero() {
                        let negated = dividend.negate(&exact)?;
                        Interval {
                            lower: negated.lower.min(zero()),
                            upper: negated.upper.max(zero()),
                        }
                    } else {
                        let magnitude = dividend.magnitude(&exact)?;
                        Interval {
                            lower: magnitude.negate(&exact)?,
                            upper: magnitude,
                        }
                    };
                    let denominator = Interval {
                        lower: one(),
                        upper: divisor.magnitude(&exact)?.max(one()),
                    };
                    Ok(
                        numerator.within(&Interval::of_domain(domain.numerator(), exact)?)
                            && denominator
                                .within(&Interval::of_domain(domain.denominator(), exact)?),
                    )
                })();
                if Self::completed(node, fractions)? {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::RationalRange))
                }
            }
            NodeKind::Rational {
                operator,
                left,
                right,
                domain,
            } => {
                let divisor = node.at(*right);
                let left_literal = Self::completed(
                    node,
                    rational_literal_domain(node.at(*left).kind(), self.exact),
                )?;
                let right_literal =
                    Self::completed(node, rational_literal_domain(divisor.kind(), self.exact))?;
                let (ValueType::Rational(left), ValueType::Rational(right)) =
                    (node.at(*left).value_type(), divisor.value_type())
                else {
                    return Err(Self::refuse(node, Obligation::RationalRange));
                };
                let left = left_literal.as_ref().unwrap_or(left);
                let right = right_literal.as_ref().unwrap_or(right);
                if *operator == ArithmeticOperator::Divide
                    && !right.excludes_zero()
                    && !self
                        .stable_path(divisor, facts)
                        .is_some_and(|path| facts.nonzero.contains(&path))
                {
                    return Err(Self::refuse(node, Obligation::Nonzero));
                }
                let (bounds, storage) = (self.exact.bounds(), self.exact.storage());
                let result =
                    Self::completed(node, left.result_of(*operator, right, bounds, storage))?;
                if Self::completed(node, domain.contains_domain(&result, bounds, storage))? {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::RationalRange))
                }
            }
            NodeKind::RationalNegate(operand, domain) => {
                let (bounds, storage) = (self.exact.bounds(), self.exact.storage());
                let contained = match node.at(*operand).value_type() {
                    ValueType::Rational(source) => {
                        let negated = Self::completed(node, source.negated(bounds, storage))?;
                        Self::completed(node, domain.contains_domain(&negated, bounds, storage))?
                    }
                    _ => false,
                };
                if contained {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::RationalRange))
                }
            }
            NodeKind::Decimal {
                operator: ArithmeticOperator::Divide,
                right,
                ..
            } => {
                // Only a `decimal(c, s)` literal of nonzero coefficient is a
                // nonzero fact, at every scale (FR-093 "Decimal constructors",
                // FSpec FR-146): no declared interval, parameter, `let` name,
                // conditional or negated literal discharges the obligation.
                match node.at(*right).kind() {
                    NodeKind::Literal(CheckedLiteral(Value::Decimal(value)))
                        if value.representation().coefficient() != &Integer::zero() =>
                    {
                        Ok(())
                    }
                    _ => Err(Self::refuse(node, Obligation::Nonzero)),
                }
            }
            // FSpec FR-146 "Accepted proof forms": a quantity carries no
            // declared value interval and no guard form proves one nonzero, so
            // only a quantity literal divisor of nonzero magnitude discharges
            // the obligation. The quotient has the whole rational domain and
            // carries no range obligation.
            NodeKind::Quantity(ArithmeticOperator::Divide, _, right) => {
                if Self::nonzero_quantity_literal(node.at(*right)) {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::Nonzero))
                }
            }
            // FR-093 "Integer power": a negative exponent divides by the
            // base, so it carries the quantity divisor's nonzero obligation
            // above; an exponent of zero or more carries none.
            NodeKind::QuantityPower(base, exponent) => {
                let negative = !matches!(
                    node.at(*exponent).kind(),
                    NodeKind::Literal(CheckedLiteral(Value::Integer(exponent)))
                        if !exponent.is_negative()
                );
                if Self::nonzero_quantity_literal(node.at(*base)) || !negative {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::Nonzero))
                }
            }
            NodeKind::Query {
                visit: Visit::Count,
                source,
                ..
            } => {
                let ValueType::Int(domain) = node.value_type() else {
                    return Ok(());
                };
                let bound = match node.at(*source).value_type() {
                    ValueType::Collection(collection) => cardinality(collection),
                    _ => Interval::unbounded(),
                };
                let size = self.size_of(node, node.at(*source), facts, bound)?;
                let proved = Interval {
                    lower: End::Finite(Integer::zero()),
                    upper: size.upper,
                };
                let required = Self::completed(node, Interval::of_domain(domain, self.exact))?;
                if proved.within(&required) {
                    Ok(())
                } else {
                    Err(self.unproved_range(node, &required, &proved))
                }
            }
            NodeKind::Query {
                visit: Visit::Sum,
                source,
                body,
                ..
            } => {
                let size = match node.at(*source).value_type() {
                    ValueType::Collection(collection) => cardinality(collection),
                    _ => Interval::unbounded(),
                };
                match (node.value_type(), node.at(*body).value_type()) {
                    (ValueType::Int(domain), _) => {
                        let required =
                            Self::completed(node, Interval::of_domain(domain, self.exact))?;
                        let summand = self.interval(node.at(*body), facts);
                        let proved =
                            Self::completed(node, prefix_sums(&summand, &size, self.exact))?;
                        if proved.within(&required) {
                            Ok(())
                        } else {
                            Err(self.unproved_range(node, &required, &proved))
                        }
                    }
                    (ValueType::Rational(result), ValueType::Rational(summand)) => {
                        if Self::completed(
                            node,
                            rational_sum_prefixes(summand, result, &size, self.exact),
                        )?
                        .is_some()
                        {
                            Ok(())
                        } else {
                            Err(Self::refuse(
                                node,
                                Obligation::Range {
                                    required: Box::new(ProvedInterval::default()),
                                    proved: Box::new(ProvedInterval::default()),
                                    operand: Default::default(),
                                },
                            ))
                        }
                    }
                    (ValueType::Decimal(result), ValueType::Decimal(summand)) => {
                        if Self::completed(
                            node,
                            decimal_sum_prefixes(summand, result, &size, self.exact),
                        )?
                        .is_some()
                        {
                            Ok(())
                        } else {
                            Err(Self::refuse(
                                node,
                                Obligation::Range {
                                    required: Box::new(ProvedInterval::default()),
                                    proved: Box::new(ProvedInterval::default()),
                                    operand: Default::default(),
                                },
                            ))
                        }
                    }
                    // FSpec FR-142 "Carried quantity sum": every running total
                    // and the empty sum's zero lie in the carrier. The summand
                    // has the very carried type, so its members are the
                    // carrier's.
                    (ValueType::CarriedQuantity(carried), _) => match carried.carrier() {
                        QuantityCarrier::Integer { domain, .. } => {
                            let required =
                                Self::completed(node, Interval::of_domain(domain, self.exact))?;
                            let proved =
                                Self::completed(node, prefix_sums(&required, &size, self.exact))?;
                            if proved.within(&required) {
                                Ok(())
                            } else {
                                Err(self.unproved_range(node, &required, &proved))
                            }
                        }
                        QuantityCarrier::Decimal(carrier) => Self::carried_prefixes(
                            node,
                            Self::completed(
                                node,
                                decimal_sum_prefixes(carrier, carrier, &size, self.exact),
                            )?,
                        ),
                        QuantityCarrier::Rational(carrier) => Self::carried_prefixes(
                            node,
                            Self::completed(
                                node,
                                rational_sum_prefixes(carrier, carrier, &size, self.exact),
                            )?,
                        ),
                    },
                    // These result families have no additional bounded
                    // definedness domain in this proof system.
                    _ => Ok(()),
                }
            }
            NodeKind::Value(operand) => match self.stable_path(node.at(*operand), facts) {
                Some(path) if facts.present.contains(&path) => Ok(()),
                _ => Err(Self::refuse(node, Obligation::Presence)),
            },
            // FSpec FR-144 "Indexing": the index obligation of a map read is
            // the membership fact `contains(m, k)` over the same stable paths
            // or the same checked literal key.
            NodeKind::Index {
                collection,
                index,
                kind: IndexedKind::Map,
            } => {
                let proved = match (
                    self.stable_path(node.at(*collection), facts),
                    self.stable_path(node.at(*index), facts),
                ) {
                    (Some(collection), Some(index)) => facts
                        .members
                        .get(&collection)
                        .is_some_and(|members| members.contains(&index)),
                    (Some(collection), None) => match self
                        .map_literal(node.at(*index))
                        .zip(facts.map_literals.get(&collection))
                    {
                        Some((index, literals)) => {
                            let mut held = false;
                            for literal in literals {
                                if Self::completed(
                                    node,
                                    filament_exact::compare_keys(
                                        literal,
                                        &index,
                                        self.exact.bounds(),
                                        self.exact.storage(),
                                    ),
                                )? == Some(std::cmp::Ordering::Equal)
                                {
                                    held = true;
                                    break;
                                }
                            }
                            held
                        }
                        None => false,
                    },
                    _ => false,
                };
                if proved {
                    Ok(())
                } else {
                    Err(Self::refuse(node.at(*index), Obligation::Presence))
                }
            }
            NodeKind::Index {
                collection,
                index,
                kind: IndexedKind::Sequence | IndexedKind::OrderedSet,
            } => self.discharge_sequence_index(node, *collection, *index, facts),
            NodeKind::PlaceReference { slots, .. } => {
                for slot in slots {
                    let selector = node.at(*slot);
                    if let NodeKind::Index {
                        collection,
                        index,
                        kind: IndexedKind::Sequence | IndexedKind::OrderedSet,
                    } = selector.kind()
                    {
                        self.discharge_sequence_index(selector, *collection, *index, facts)?;
                    }
                }
                Ok(())
            }
            // A reduction (no identity) of a possibly empty source.
            NodeKind::Fold {
                source,
                identity: None,
                ..
            } => {
                let bound = match node.at(*source).value_type() {
                    ValueType::Collection(collection) => cardinality(collection),
                    _ => Interval::unbounded(),
                };
                let size = self.size_of(node, node.at(*source), facts, bound)?;
                if size.lower < End::Finite(Integer::one()) {
                    return Err(Self::refuse(
                        node,
                        Obligation::NonemptyReduction {
                            size: Box::new(Self::completed(node, size.proved(self.exact))?),
                        },
                    ));
                }
                Ok(())
            }
            NodeKind::Call {
                function,
                arguments,
            } => {
                let arguments = arguments
                    .iter()
                    .map(|argument| self.shape(node.at(*argument), facts))
                    .collect();
                self.calls.push(CallSite {
                    callee: *function,
                    location: node.location().clone(),
                    arguments,
                    kind: CallEdgeKind::Ordinary,
                });
                Ok(())
            }
            NodeKind::Dispatch {
                table, operation, ..
            } => {
                // Defense in depth: `PackageDeclarations::check`'s own
                // upfront validation already refuses an out-of-range
                // operation or table index before any node is walked, so
                // this should be unreachable — but silently treating either
                // as "no edges" would hide real call-graph edges rather
                // than refuse, so both still report a typed refusal. The
                // operation lookup happens once, up front, so the failure
                // path can read its `member` without cloning it on every
                // ordinary dispatch-node walk.
                let table_index = *table;
                let operation_index = *operation;
                let Some(declared_operation) = self.dispatch_operations.get(operation_index) else {
                    return Err(SemanticCheckRefusal {
                        location: node.location().clone(),
                        cause: Box::new(CheckCause::InvalidDispatchDeclaration(Box::new(
                            InvalidDispatchDeclaration::OperationOutOfRange {
                                operation: operation_index,
                            },
                        ))),
                    });
                };
                let callees = self
                    .dispatch_tables
                    .get(table_index)
                    .map(super::node_walk::dispatch_callees)
                    .ok_or_else(|| SemanticCheckRefusal {
                        location: node.location().clone(),
                        cause: Box::new(CheckCause::InvalidDispatchDeclaration(Box::new(
                            InvalidDispatchDeclaration::TableOutOfRange {
                                member: declared_operation.member.clone(),
                                table: table_index,
                            },
                        ))),
                    })?;
                for callee in callees {
                    self.calls.push(CallSite {
                        callee,
                        location: node.location().clone(),
                        arguments: Vec::new(),
                        kind: CallEdgeKind::Dispatch,
                    });
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }
}

/// [`Definedness::walk`]'s walk.
struct DefinednessWalk<'d, 'a, 'n> {
    definedness: &'d mut Definedness<'a>,
    nodes: PhantomData<CheckedNode<'n>>,
}

/// A node of the definedness walk.
enum DefinedNode<'n> {
    /// Walk a node under the facts of its path.
    Walk(CheckedNode<'n>, Rc<Facts>),
    /// The node's first operand is walked: enter the operands that run under
    /// the facts its outcome establishes.
    Branch(CheckedNode<'n>, Rc<Facts>),
    /// The node's obligation, between two of its operands.
    Discharge(CheckedNode<'n>, Rc<Facts>),
}

/// What the definedness walk keeps for an entered node.
enum DefinedFrame<'n> {
    /// Nothing is left to do when the node is exited.
    Done,
    /// The node's operands are walked: discharge its own obligation.
    Discharge(CheckedNode<'n>, Rc<Facts>),
}

impl<'n> filament_walk::Walk for DefinednessWalk<'_, '_, 'n> {
    type Node = DefinedNode<'n>;
    type Frame = DefinedFrame<'n>;
    type Stop = SemanticCheckRefusal;

    fn enter(
        &mut self,
        node: DefinedNode<'n>,
        children: &mut filament_walk::Children<'_, DefinedNode<'n>>,
    ) -> ControlFlow<SemanticCheckRefusal, DefinedFrame<'n>> {
        match node {
            DefinedNode::Branch(node, facts) => {
                self.definedness.branch(node, &facts, children);
                ControlFlow::Continue(DefinedFrame::Done)
            }
            DefinedNode::Discharge(node, facts) => match self.definedness.discharge(node, &facts) {
                Ok(()) => ControlFlow::Continue(DefinedFrame::Done),
                Err(refusal) => ControlFlow::Break(refusal),
            },
            DefinedNode::Walk(node, facts) => match node.kind() {
                NodeKind::If {
                    condition: first, ..
                }
                | NodeKind::Connective(_, _, first, _)
                | NodeKind::Let { value: first, .. } => {
                    children.push(DefinedNode::Walk(node.at(*first), Rc::clone(&facts)));
                    children.push(DefinedNode::Branch(node, facts));
                    ControlFlow::Continue(DefinedFrame::Done)
                }
                NodeKind::Fold {
                    source,
                    step,
                    identity,
                    ..
                } => {
                    // The source, then the identity or the nonempty
                    // obligation of a reduction, then the step.
                    children.push(DefinedNode::Walk(node.at(*source), Rc::clone(&facts)));
                    match identity {
                        Some(identity) => {
                            children.push(DefinedNode::Walk(node.at(*identity), Rc::clone(&facts)))
                        }
                        None => children.push(DefinedNode::Discharge(node, Rc::clone(&facts))),
                    }
                    children.push(DefinedNode::Walk(node.at(*step), facts));
                    ControlFlow::Continue(DefinedFrame::Done)
                }
                _ => {
                    for child in node.children() {
                        children.push(DefinedNode::Walk(child, Rc::clone(&facts)));
                    }
                    ControlFlow::Continue(DefinedFrame::Discharge(node, facts))
                }
            },
        }
    }

    fn exit(&mut self, frame: DefinedFrame<'n>) -> ControlFlow<SemanticCheckRefusal> {
        match frame {
            DefinedFrame::Done => ControlFlow::Continue(()),
            DefinedFrame::Discharge(node, facts) => {
                match self.definedness.discharge(node, &facts) {
                    Ok(()) => ControlFlow::Continue(()),
                    Err(refusal) => ControlFlow::Break(refusal),
                }
            }
        }
    }
}

/// The facts on a condition's true and false outcomes, each `None` when
/// that outcome cannot occur. The facts are shared, so a connective holds its
/// left outcomes without copying them.
type Outcomes = (Option<Rc<Facts>>, Option<Rc<Facts>>);

/// [`Definedness::interval`]'s walk: each node's exit leaves its interval on
/// `values`, built from its operands' intervals, which their exits left
/// there.
struct IntervalWalk<'d, 'a, 'f, 'n> {
    definedness: &'d Definedness<'a>,
    facts: &'f Facts,
    values: Vec<Interval>,
    nodes: PhantomData<CheckedNode<'n>>,
}

/// What an interval walk keeps for an entered node.
enum IntervalFrame {
    /// The node's interval is already on `values`.
    Done,
    Arithmetic(Arithmetic, Option<Interval>),
    If,
    Negate,
}

impl<'n> filament_walk::Walk for IntervalWalk<'_, '_, '_, 'n> {
    type Node = CheckedNode<'n>;
    type Frame = IntervalFrame;
    type Stop = Infallible;

    #[implements("FR-391-AC-10")]
    fn enter(
        &mut self,
        node: CheckedNode<'n>,
        children: &mut filament_walk::Children<'_, CheckedNode<'n>>,
    ) -> ControlFlow<Infallible, IntervalFrame> {
        let (definedness, facts) = (self.definedness, self.facts);
        let exact = definedness.exact;
        let latched = |interval: Result<Interval, Stop>| {
            definedness
                .latch
                .ok(interval)
                .unwrap_or_else(Interval::unbounded)
        };
        let fact = |subject: Subject, fallback: Interval| match facts.intervals.get(&subject) {
            Some(proved) => latched(Interval::of_proved(proved, exact)),
            None => fallback,
        };
        let leaf = match node.kind() {
            NodeKind::Arithmetic(operator, left, right) => {
                let term = definedness.term_paths(node, facts).is_some();
                let operand = |id| {
                    let operand = node.at(id);
                    if term {
                        Definedness::through_conversion(operand)
                    } else {
                        operand
                    }
                };
                children.push(operand(*left));
                children.push(operand(*right));
                let bound = match operator {
                    Arithmetic::Subtract => {
                        definedness.difference_interval(node.at(*left), node.at(*right), facts)
                    }
                    Arithmetic::Add => definedness
                        .subject(node, facts)
                        .and_then(|key| facts.intervals.get(&key))
                        .map(|proved| latched(Interval::of_proved(proved, exact))),
                    Arithmetic::Multiply => None,
                };
                return ControlFlow::Continue(IntervalFrame::Arithmetic(*operator, bound));
            }
            NodeKind::Negate(operand) => {
                children.push(node.at(*operand));
                return ControlFlow::Continue(IntervalFrame::Negate);
            }
            NodeKind::If {
                then, otherwise, ..
            } => {
                children.push(node.at(*then));
                children.push(node.at(*otherwise));
                return ControlFlow::Continue(IntervalFrame::If);
            }
            NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                latched(Interval::point(value, &exact))
            }
            NodeKind::Coerce(_, target) => latched(Interval::of_domain(target, exact)),
            NodeKind::Size(operand) => {
                let operand = node.at(*operand);
                let bound = match operand.value_type() {
                    ValueType::Collection(collection) => cardinality(collection),
                    ValueType::Map(map) => map_cardinality(map),
                    // The size of a text is bounded by its declared length.
                    ValueType::Text(text) => Interval {
                        lower: End::Finite(Integer::from(text.min())),
                        upper: End::Finite(Integer::from(text.max())),
                    },
                    _ => Interval::unbounded(),
                };
                match definedness.stable_path(operand, facts) {
                    Some(path) => fact(Subject::Size(path), bound),
                    None => bound,
                }
            }
            _ => match definedness
                .range_path(node, facts)
                .and_then(|path| facts.intervals.get(&Subject::Value(path)))
            {
                Some(proved) => latched(Interval::of_proved(proved, exact)),
                None => latched(declared(node.value_type(), exact)),
            },
        };
        self.values.push(leaf);
        ControlFlow::Continue(IntervalFrame::Done)
    }

    #[implements("FR-391-AC-10")]
    fn exit(&mut self, frame: IntervalFrame) -> ControlFlow<Infallible> {
        let (exact, latch) = (self.definedness.exact, &self.definedness.latch);
        match frame {
            IntervalFrame::Done => {}
            IntervalFrame::Arithmetic(operator, bound) => {
                let right = self.values.pop().unwrap_or_else(Interval::unbounded);
                let left = self.values.pop().unwrap_or_else(Interval::unbounded);
                let result = match operator {
                    Arithmetic::Add => left.add(&right, &exact),
                    Arithmetic::Subtract => right
                        .negate(&exact)
                        .and_then(|negated| left.add(&negated, &exact)),
                    Arithmetic::Multiply => left.mul(&right, &exact),
                }
                .and_then(|result| match bound {
                    Some(bound) => result.intersect(&bound, &exact),
                    None => Ok(result),
                });
                self.values
                    .push(latch.ok(result).unwrap_or_else(Interval::unbounded));
            }
            IntervalFrame::Negate => {
                let operand = self.values.pop().unwrap_or_else(Interval::unbounded);
                self.values.push(
                    latch
                        .ok(operand.negate(&exact))
                        .unwrap_or_else(Interval::unbounded),
                );
            }
            IntervalFrame::If => {
                let otherwise = self.values.pop().unwrap_or_else(Interval::unbounded);
                let then = self.values.pop().unwrap_or_else(Interval::unbounded);
                self.values.push(
                    latch
                        .ok(then.hull(&otherwise, &exact))
                        .unwrap_or_else(Interval::unbounded),
                );
            }
        }
        ControlFlow::Continue(())
    }
}

/// [`Definedness::outcomes`]'s walk: each condition's exit leaves its
/// outcomes on `results`, and the toolkit enters a connective's right
/// operand only after its left operand has been exited, so the right
/// operand's facts are read from the left's outcomes at the moment it is
/// entered.
struct OutcomeWalk<'d, 'a, 'n> {
    definedness: &'d Definedness<'a>,
    results: Vec<Outcomes>,
    nodes: PhantomData<CheckedNode<'n>>,
}

/// A node of an outcome walk.
enum OutcomeNode<'n> {
    /// Evaluate a condition's outcomes under these facts.
    Evaluate(CheckedNode<'n>, Rc<Facts>),
    /// The right operand of a connective whose left operand's outcomes are
    /// on `results`.
    Right(Connective, CheckedNode<'n>),
}

/// What an outcome walk keeps for an entered node.
enum OutcomeFrame {
    /// The node's outcomes are already on `results`.
    Done,
    /// Swap the outcomes of the operand: a `not`.
    Negate,
    /// Combine the left and right outcomes below the top of `results`.
    Connective(Connective),
}

impl<'n> filament_walk::Walk for OutcomeWalk<'_, '_, 'n> {
    type Node = OutcomeNode<'n>;
    type Frame = OutcomeFrame;
    type Stop = Infallible;

    fn enter(
        &mut self,
        node: OutcomeNode<'n>,
        children: &mut filament_walk::Children<'_, OutcomeNode<'n>>,
    ) -> ControlFlow<Infallible, OutcomeFrame> {
        let definedness = self.definedness;
        match node {
            OutcomeNode::Evaluate(node, facts) => match node.kind() {
                NodeKind::Not(operand) => {
                    children.push(OutcomeNode::Evaluate(node.at(*operand), facts));
                    ControlFlow::Continue(OutcomeFrame::Negate)
                }
                // FR-104: `pre(c)` holds exactly when `c` holds at `pre`;
                // the facts `c` establishes are keyed by the observations
                // its own reads carry.
                NodeKind::Pre(operand) if definedness.observations.is_some() => {
                    children.push(OutcomeNode::Evaluate(node.at(*operand), facts));
                    ControlFlow::Continue(OutcomeFrame::Done)
                }
                NodeKind::Connective(connective, _, left, right) => {
                    children.push(OutcomeNode::Evaluate(node.at(*left), facts));
                    children.push(OutcomeNode::Right(*connective, node.at(*right)));
                    ControlFlow::Continue(OutcomeFrame::Connective(*connective))
                }
                NodeKind::Let { body, .. } => {
                    children.push(OutcomeNode::Evaluate(node.at(*body), facts));
                    ControlFlow::Continue(OutcomeFrame::Done)
                }
                _ => {
                    self.results.push(definedness.guard(node, &facts));
                    ControlFlow::Continue(OutcomeFrame::Done)
                }
            },
            OutcomeNode::Right(connective, right) => {
                let (left_true, left_false) = self.results.last().cloned().unwrap_or_default();
                let under = match connective {
                    Connective::And | Connective::Implies => left_true,
                    Connective::Or => left_false,
                };
                match under {
                    Some(under) => children.push(OutcomeNode::Evaluate(right, under)),
                    None => self.results.push((None, None)),
                }
                ControlFlow::Continue(OutcomeFrame::Done)
            }
        }
    }

    fn exit(&mut self, frame: OutcomeFrame) -> ControlFlow<Infallible> {
        match frame {
            OutcomeFrame::Done => {}
            OutcomeFrame::Negate => {
                let (when_true, when_false) = self.results.pop().unwrap_or_default();
                self.results.push((when_false, when_true));
            }
            OutcomeFrame::Connective(connective) => {
                let (right_true, right_false) = self.results.pop().unwrap_or_default();
                let (left_true, left_false) = self.results.pop().unwrap_or_default();
                let (exact, latch) = (self.definedness.exact, &self.definedness.latch);
                self.results.push(match connective {
                    Connective::And => (right_true, join(left_false, right_false, exact, latch)),
                    Connective::Or => (join(left_true, right_true, exact, latch), right_false),
                    Connective::Implies => {
                        (join(left_false, right_true, exact, latch), right_false)
                    }
                });
            }
        }
        ControlFlow::Continue(())
    }
}

/// One step of a stable path, before the facts it is checked against are
/// applied root first.
enum PathStep {
    Field(RecordField),
    Value,
    Attribute(Step),
}

/// Whether `node` is an integer.
fn is_integer(node: CheckedNode<'_>) -> bool {
    matches!(node.value_type(), ValueType::Integer | ValueType::Int(_))
}

/// What a genuinely checked clause establishes about one exact field.
/// Presence and interval facts remain independent and can both contribute
/// to the exposed writer's refinement obligations.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub(crate) struct Established {
    /// Whether `present(self.<field>)` held on the true outcome.
    pub(crate) presence: bool,
    /// The proved integer interval on `self.<field>` on the true outcome,
    /// if any.
    pub(crate) interval: Option<ProvedInterval>,
}

/// The actual FR-146 closure of an admitted clause. Its constructor and
/// underlying facts are private to the checker; callers can only query a
/// model attribute at its exact root and observation.
#[derive(Clone)]
pub(crate) struct CheckedFacts {
    when_true: Option<Rc<Facts>>,
    /// Number of slots bound by the clause: `self` then operation params.
    parameters: usize,
}

impl std::fmt::Debug for CheckedFacts {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter
            .debug_struct("CheckedFacts")
            .field("reachable", &self.when_true.is_some())
            .finish_non_exhaustive()
    }
}

impl CheckedFacts {
    pub(crate) fn attribute(
        &self,
        root: Slot,
        field: &FieldRef,
        observation: Observation,
    ) -> Established {
        let Some(facts) = &self.when_true else {
            return Established::default();
        };
        let path = StablePath {
            root,
            steps: vec![Step::Attribute(field.clone(), observation)],
        };
        let presence = facts.present.contains(&path);
        let direct = facts.intervals.get(&Subject::Value(path.clone())).cloned();
        let mut value_path = path;
        value_path.steps.push(Step::Value);
        Established {
            presence,
            interval: direct.or_else(|| facts.intervals.get(&Subject::Value(value_path)).cloned()),
        }
    }
}

impl Established {
    /// Separate admitted postconditions are conjunctive. Presence and each
    /// interval end are combined independently, so neither proof form
    /// suppresses the other.
    pub(crate) fn conjoin(&mut self, other: Self) {
        self.presence |= other.presence;
        match (&mut self.interval, other.interval) {
            (None, interval) => self.interval = interval,
            (Some(current), Some(next)) => {
                current.lower = match (current.lower.take(), next.lower) {
                    (Some(left), Some(right)) => Some(left.max(right)),
                    (left, right) => left.or(right),
                };
                current.upper = match (current.upper.take(), next.upper) {
                    (Some(left), Some(right)) => Some(left.min(right)),
                    (left, right) => left.or(right),
                };
            }
            (Some(_), None) => {}
        }
    }
}

/// FR-577: combine the reachable true-outcome facts of the unit preconditions
/// and rekey them to the postcondition's slots. No facts transfer if a
/// precondition is unreachable or their interval constraints conflict.
fn precondition_facts(
    preconditions: &[CheckedFacts],
    shift: usize,
    exact: Exact<'_>,
) -> Result<Facts, Stop> {
    let mut conjunction = Facts::default();
    for precondition in preconditions {
        let Some(facts) = &precondition.when_true else {
            return Ok(Facts::default());
        };
        let rekeyed = rekey(facts, precondition.parameters, shift);
        if !conjoin(&mut conjunction, &rekeyed, exact)? {
            return Ok(Facts::default());
        }
    }
    Ok(conjunction)
}

/// Keep only facts rooted at `self` or an operation parameter, shifting each
/// parameter root past the optional postcondition result slot.
fn rekey(facts: &Facts, parameters: usize, shift: usize) -> Facts {
    let path = |path: StablePath| -> Option<StablePath> {
        let root = match path.root {
            0 => 0,
            root if root < parameters => root + shift,
            _ => return None,
        };
        Some(StablePath {
            root,
            steps: path.steps,
        })
    };
    let subject = |subject: Subject| match subject {
        Subject::Value(inner) => path(inner).map(Subject::Value),
        Subject::Size(inner) => path(inner).map(Subject::Size),
        Subject::Sum(left, right) => Some(Subject::Sum(path(left)?, path(right)?)),
    };
    let mut kept = Facts::default();
    for (key, interval) in facts.intervals.entries() {
        if let Some(key) = subject(key) {
            kept.intervals.insert(key, interval);
        }
    }
    for (key, ()) in facts.present.entries() {
        if let Some(key) = path(key) {
            kept.present.insert(key, ());
        }
    }
    for (key, ()) in facts.nonzero.entries() {
        if let Some(key) = path(key) {
            kept.nonzero.insert(key, ());
        }
    }
    for (key, held) in facts.members.entries() {
        if let Some(key) = path(key) {
            let held: BTreeSet<StablePath> = held.iter().cloned().filter_map(&path).collect();
            if !held.is_empty() {
                kept.members.insert(key, Rc::new(held));
            }
        }
    }
    for (key, literals) in facts.map_literals.entries() {
        if let Some(key) = path(key) {
            kept.map_literals.insert(key, literals);
        }
    }
    for ((upper, lower), bound) in facts.differences.entries() {
        if let (Some(upper), Some(lower)) = (path(upper), path(lower)) {
            kept.differences.insert((upper, lower), bound);
        }
    }
    for ((value, collection), bound) in facts.below_size.entries() {
        if let (Some(value), Some(collection)) = (path(value), path(collection)) {
            kept.below_size.insert((value, collection), bound);
        }
    }
    kept
}

/// Add another precondition's facts. Intervals intersect, and the tighter
/// difference bound wins. Return false when an interval intersection is
/// empty.
fn conjoin(into: &mut Facts, other: &Facts, exact: Exact<'_>) -> Result<bool, Stop> {
    for (key, interval) in other.intervals.entries() {
        let incoming = Interval::of_proved(&interval, exact)?;
        let merged = match into.intervals.get(&key) {
            Some(held) => Interval::of_proved(held, exact)?.intersect(&incoming, &exact)?,
            None => incoming,
        };
        if merged.is_empty() {
            return Ok(false);
        }
        into.intervals.insert(key, merged.proved(exact)?);
    }
    for (key, ()) in other.present.entries() {
        into.present.insert(key, ());
    }
    for (key, ()) in other.nonzero.entries() {
        into.nonzero.insert(key, ());
    }
    for (key, incoming) in other.members.entries() {
        let merged: BTreeSet<StablePath> = match into.members.get(&key) {
            Some(held) => held.union(&incoming).cloned().collect(),
            None => (*incoming).clone(),
        };
        into.members.insert(key, Rc::new(merged));
    }
    for (key, incoming) in other.map_literals.entries() {
        let mut merged = Vec::new();
        for literal in into
            .map_literals
            .get(&key)
            .into_iter()
            .flatten()
            .chain(&incoming)
        {
            merged.push(literal.checked_copy(exact.bounds(), exact.storage())?);
        }
        into.map_literals.insert(key, exact.retain(merged)?);
    }
    for (key, incoming) in other.differences.entries() {
        let merged = match into.differences.get(&key) {
            Some(held) => held.clone().min(incoming),
            None => incoming,
        };
        into.differences.insert(key, merged);
    }
    for (key, incoming) in other.below_size.entries() {
        let merged = match into.below_size.get(&key) {
            Some(held) => held.clone().min(incoming),
            None => incoming,
        };
        into.below_size.insert(key, merged);
    }
    Ok(true)
}

#[cfg(test)]
mod interval_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod kernel_mode_tests;
#[cfg(test)]
mod sum_domain_tests;
