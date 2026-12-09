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

use self::persistent::PersistentMap;
use super::check::{holds_float, DispatchOperation};
use super::refusal::{
    CheckCause, InvalidDispatchDeclaration, Obligation, OperandText, ProvedInterval,
    SemanticCheckRefusal,
};
use filament_checked::model::dispatch::DispatchTable;
use filament_checked::model::observation::Observation;
use filament_checked::model::observation::Observations;
use filament_checked::node::NodeId;
use filament_checked::node::Slot;
use filament_checked::CheckedNode;
use filament_exact::{
    compare_shifted, DecimalType, Integer, IntegerInterval, NonZeroInteger, Rational,
    RationalDomain,
};
use filament_exact::{ArithmeticOperator, OrderingOperator};
use filament_exact::{CollectionKind, CollectionType, MapType, QuantityCarrier, Value, ValueType};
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
    map_literals: PersistentMap<StablePath, Rc<Vec<Value>>>,
    /// FR-577 difference bounds `(u, v) -> c` record `u - v <= c` for two
    /// integer value paths.
    differences: PersistentMap<(StablePath, StablePath), Integer>,
    /// Bounds `(v, c) -> k` record `v - size(c) <= k` for an integer value
    /// path `v` and a stable collection path `c`: `v < size(c)` is `k = -1`.
    below_size: PersistentMap<(StablePath, StablePath), Integer>,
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

/// Arithmetic used by the interval kernel, implemented with exact integers in
/// production and bounded machine integers only in Kani proofs.
trait IntervalInteger: Clone + Ord {
    fn zero() -> Self;
    fn one() -> Self;
    fn add(&self, other: &Self) -> Self;
    fn sub_one(&self) -> Self;
    fn mul(&self, other: &Self) -> Self;
    fn neg(&self) -> Self;
}

impl IntervalInteger for Integer {
    fn zero() -> Self {
        Integer::zero()
    }
    fn one() -> Self {
        Integer::one()
    }
    fn add(&self, other: &Self) -> Self {
        Integer::add(self, other)
    }
    fn sub_one(&self) -> Self {
        Integer::sub(self, &Integer::one())
    }
    fn mul(&self, other: &Self) -> Self {
        Integer::mul(self, other)
    }
    fn neg(&self) -> Self {
        Integer::neg(self)
    }
}

#[cfg(kani)]
impl IntervalInteger for i64 {
    fn zero() -> Self {
        0
    }
    fn one() -> Self {
        1
    }
    fn add(&self, other: &Self) -> Self {
        self + other
    }
    fn sub_one(&self) -> Self {
        self - 1
    }
    fn mul(&self, other: &Self) -> Self {
        self * other
    }
    fn neg(&self) -> Self {
        -*self
    }
}

/// One end of an extended integer interval.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
enum End<W = Integer> {
    NegativeInfinity,
    Finite(W),
    PositiveInfinity,
}

impl<W: IntervalInteger> End<W> {
    fn negate(&self) -> Self {
        match self {
            Self::NegativeInfinity => Self::PositiveInfinity,
            Self::Finite(value) => Self::Finite(value.neg()),
            Self::PositiveInfinity => Self::NegativeInfinity,
        }
    }

    fn sign(&self) -> std::cmp::Ordering {
        match self {
            Self::NegativeInfinity => std::cmp::Ordering::Less,
            Self::Finite(value) => value.cmp(&W::zero()),
            Self::PositiveInfinity => std::cmp::Ordering::Greater,
        }
    }

    /// The sum of two ends of the same side; the side decides `inf - inf`.
    fn add(&self, other: &Self, lower: bool) -> Self {
        match (self, other) {
            (Self::Finite(left), Self::Finite(right)) => Self::Finite(left.add(right)),
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) if lower => {
                Self::NegativeInfinity
            }
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) if !lower => {
                Self::PositiveInfinity
            }
            (Self::NegativeInfinity, _) | (_, Self::NegativeInfinity) => Self::NegativeInfinity,
            (Self::PositiveInfinity, _) | (_, Self::PositiveInfinity) => Self::PositiveInfinity,
        }
    }

    /// The product, with `0 * inf = 0`.
    fn mul(&self, other: &Self) -> Self {
        use std::cmp::Ordering::{Equal, Greater, Less};
        match (self, other) {
            (Self::Finite(left), Self::Finite(right)) => Self::Finite(left.mul(right)),
            _ => match (self.sign(), other.sign()) {
                (Equal, _) | (_, Equal) => Self::Finite(W::zero()),
                (Less, Less) | (Greater, Greater) => Self::PositiveInfinity,
                (Less, Greater) | (Greater, Less) => Self::NegativeInfinity,
            },
        }
    }
}

/// An extended integer interval, `lower <= upper` unless empty.
#[derive(Clone, Debug, Eq, PartialEq)]
struct Interval<W = Integer> {
    lower: End<W>,
    upper: End<W>,
}

impl<W: IntervalInteger> Interval<W> {
    fn unbounded() -> Self {
        Self {
            lower: End::NegativeInfinity,
            upper: End::PositiveInfinity,
        }
    }

    fn point(value: &W) -> Self {
        Self {
            lower: End::Finite(value.clone()),
            upper: End::Finite(value.clone()),
        }
    }

    fn is_empty(&self) -> bool {
        self.lower > self.upper
    }

    fn add(&self, other: &Self) -> Self {
        Self {
            lower: self.lower.add(&other.lower, true),
            upper: self.upper.add(&other.upper, false),
        }
    }

    fn negate(&self) -> Self {
        Self {
            lower: self.upper.negate(),
            upper: self.lower.negate(),
        }
    }

    fn mul(&self, other: &Self) -> Self {
        let products = [
            self.lower.mul(&other.lower),
            self.lower.mul(&other.upper),
            self.upper.mul(&other.lower),
            self.upper.mul(&other.upper),
        ];
        let lower = products.iter().min().cloned();
        let upper = products.iter().max().cloned();
        Self {
            lower: lower.unwrap_or(End::NegativeInfinity),
            upper: upper.unwrap_or(End::PositiveInfinity),
        }
    }

    fn intersect(&self, other: &Self) -> Self {
        Self {
            lower: self.lower.clone().max(other.lower.clone()),
            upper: self.upper.clone().min(other.upper.clone()),
        }
    }

    fn hull(&self, other: &Self) -> Self {
        Self {
            lower: self.lower.clone().min(other.lower.clone()),
            upper: self.upper.clone().max(other.upper.clone()),
        }
    }

    fn within(&self, outer: &Self) -> bool {
        outer.lower <= self.lower && self.upper <= outer.upper
    }

    fn excludes_zero(&self) -> bool {
        let zero = End::Finite(W::zero());
        self.lower > zero || self.upper < zero
    }

    fn magnitude(&self) -> End<W> {
        let lower = self.lower.negate();
        lower.max(self.upper.clone())
    }
}

impl Interval<Integer> {
    fn of_domain(domain: &IntegerInterval) -> Self {
        Self {
            lower: End::Finite(domain.lower().clone()),
            upper: End::Finite(domain.upper().clone()),
        }
    }

    fn of_proved(proved: &ProvedInterval) -> Self {
        Self {
            lower: proved
                .lower
                .clone()
                .map_or(End::NegativeInfinity, End::Finite),
            upper: proved
                .upper
                .clone()
                .map_or(End::PositiveInfinity, End::Finite),
        }
    }

    fn proved(&self) -> ProvedInterval {
        let finite = |end: &End<Integer>| match end {
            End::Finite(value) => Some(value.clone()),
            End::NegativeInfinity | End::PositiveInfinity => None,
        };
        ProvedInterval {
            lower: finite(&self.lower),
            upper: finite(&self.upper),
        }
    }
}

/// FR-146 gives a rational literal the point intervals of its reduced value,
/// independently of the expected type used to admit the literal.
pub(super) fn rational_literal_domain(kind: &NodeKind<NodeId>) -> Option<RationalDomain> {
    let NodeKind::Literal(CheckedLiteral(Value::Rational(value))) = kind else {
        return None;
    };
    Some(
        RationalDomain::new(
            IntegerInterval::spanning(value.numerator().clone(), value.numerator().clone()),
            IntegerInterval::spanning(value.denominator().clone(), value.denominator().clone()),
        )
        .expect("a reduced rational's denominator is positive"),
    )
}

fn interval_text(interval: &Interval) -> String {
    let end_text = |end: &End| match end {
        End::Finite(value) => value.to_string(),
        End::NegativeInfinity => "-∞".to_owned(),
        End::PositiveInfinity => "∞".to_owned(),
    };
    format!(
        "[{}, {}]",
        end_text(&interval.lower),
        end_text(&interval.upper)
    )
}

fn declared(value_type: &ValueType) -> Interval {
    match value_type {
        ValueType::Int(domain) => Interval::of_domain(domain),
        _ => Interval::unbounded(),
    }
}

#[implements("FR-046-AC-5")]
fn rational_sum_prefixes(
    summand: &RationalDomain,
    result: &RationalDomain,
    size: &Interval,
) -> Option<Interval> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    if maximum.is_zero() {
        let zero = Rational::from_integer(Integer::zero());
        return result
            .contains(&zero)
            .then(|| Interval::point(&Integer::zero()));
    }
    if maximum == &Integer::one() {
        let empty_prefix_is_admitted =
            minimum > &Integer::zero() || result.contains(&Rational::from_integer(Integer::zero()));
        return (empty_prefix_is_admitted && result.contains_domain(summand))
            .then(|| Interval::of_domain(summand.numerator()));
    }
    // A prefix of k fractions whose denominators are at most D has an
    // unreduced common denominator at most D^k. Its numerator over that
    // denominator is at most k * A * D^(k-1), where A bounds the absolute
    // summand numerator. Reducing the rational can only shrink both bounds.
    let denominator = summand.denominator().upper();
    if denominator < &Integer::one() || result.denominator().lower() > &Integer::one() {
        return None;
    }
    let empty_prefix_is_admitted =
        minimum > &Integer::zero() || result.contains(&Rational::from_integer(Integer::zero()));
    let numerator_magnitude = summand
        .numerator()
        .lower()
        .abs()
        .max(summand.numerator().upper().abs());
    let numerator_factor = numerator_magnitude.mul(maximum);
    let numerator_power = if numerator_factor.is_zero() {
        Some(Integer::one())
    } else {
        let allowed_magnitude = if summand.numerator().lower() >= &Integer::zero() {
            result.numerator().upper().clone()
        } else if summand.numerator().upper() <= &Integer::zero() {
            result.numerator().lower().abs()
        } else {
            result
                .numerator()
                .lower()
                .abs()
                .min(result.numerator().upper().abs())
        };
        let denominator_power_limit = allowed_magnitude
            .div_rem_truncating(NonZeroInteger::try_from(&numerator_factor).ok()?)
            .0;
        bounded_power(
            denominator,
            &maximum.sub(&Integer::one()),
            &denominator_power_limit,
        )
    };
    let product_bound = bounded_power(denominator, maximum, result.denominator().upper())
        .zip(numerator_power)
        .map(|(denominator_power, numerator_power)| {
            (denominator_power, numerator_factor.mul(&numerator_power))
        });
    // The product bound is only sufficient. When it fails, fall back to the
    // least common multiple of the denominator range: every admitted
    // denominator divides it, so it is also a common denominator, and every
    // summand numerator over it is at most A * lcm / smallest denominator.
    // That multiple can be smaller or larger than the product bound.
    let (denominator_power, maximum_numerator) = match product_bound {
        Some(bound) => bound,
        None => {
            let common = range_lcm(
                summand.denominator().lower(),
                denominator,
                result.denominator().upper(),
            )?;
            let scaled = common
                .div_rem_truncating(NonZeroInteger::try_from(summand.denominator().lower()).ok()?)
                .0;
            (common, numerator_factor.mul(&scaled))
        }
    };
    let possible = if summand.numerator().lower() >= &Integer::zero() {
        Interval {
            lower: End::Finite(Integer::zero()),
            upper: End::Finite(maximum_numerator),
        }
    } else if summand.numerator().upper() <= &Integer::zero() {
        Interval {
            lower: End::Finite(maximum_numerator.neg()),
            upper: End::Finite(Integer::zero()),
        }
    } else {
        Interval {
            lower: End::Finite(maximum_numerator.neg()),
            upper: End::Finite(maximum_numerator),
        }
    };
    let required_numerator = Interval::of_domain(result.numerator());
    (empty_prefix_is_admitted
        && denominator_power >= Integer::one()
        && possible.within(&required_numerator))
    .then_some(possible)
}

#[implements("FR-046-AC-5")]
/// The least common multiple of every integer in `[lower, upper]`, or `None`
/// once it exceeds `limit`.
fn range_lcm(lower: &Integer, upper: &Integer, limit: &Integer) -> Option<Integer> {
    let mut common = Integer::one();
    let mut next = lower.clone();
    while &next <= upper {
        let divisor = gcd(&common, &next)?;
        common = common
            .div_rem_truncating(NonZeroInteger::try_from(&divisor).ok()?)
            .0
            .mul(&next);
        if &common > limit {
            return None;
        }
        next = next.add(&Integer::one());
    }
    Some(common)
}

fn gcd(left: &Integer, right: &Integer) -> Option<Integer> {
    let mut left = left.clone();
    let mut right = right.clone();
    while !right.is_zero() {
        let remainder = left
            .div_rem_truncating(NonZeroInteger::try_from(&right).ok()?)
            .1;
        left = right;
        right = remainder;
    }
    Some(left)
}

/// Compute `base^exponent` only while it stays within `limit`. Exponentiation
/// by squaring keeps large authored cardinalities from turning into linear
/// work during a proof.
fn bounded_power(base: &Integer, exponent: &Integer, limit: &Integer) -> Option<Integer> {
    let two = Integer::from(2_u64);
    let divisor = NonZeroInteger::try_from(&two).ok()?;
    let mut exponent = exponent.clone();
    let mut base = base.clone();
    let mut result = Integer::one();
    if &result > limit || &base > limit {
        return None;
    }
    while !exponent.is_zero() {
        let (half, remainder) = exponent.div_rem_truncating(divisor);
        if !remainder.is_zero() {
            result = result.mul(&base);
            if &result > limit {
                return None;
            }
        }
        exponent = half;
        if !exponent.is_zero() {
            base = base.mul(&base);
            if &base > limit {
                return None;
            }
        }
    }
    Some(result)
}

#[implements("FR-046-AC-5")]
fn decimal_sum_prefixes(
    summand: &DecimalType,
    result: &DecimalType,
    size: &Interval,
) -> Option<Interval> {
    let maximum = match &size.upper {
        End::Finite(maximum) => maximum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    let minimum = match &size.lower {
        End::Finite(minimum) => minimum,
        End::PositiveInfinity | End::NegativeInfinity => return None,
    };
    if maximum.is_zero() {
        let zero = filament_exact::Decimal::new(Integer::zero(), result.min_scale());
        return result
            .contains(&zero)
            .then(|| Interval::point(&Integer::zero()));
    }
    if maximum == &Integer::one() && same_decimal_type(summand, result) {
        let zero = filament_exact::Decimal::new(Integer::zero(), result.min_scale());
        let empty_prefix_is_admitted = minimum > &Integer::zero() || result.contains(&zero);
        return empty_prefix_is_admitted.then(|| Interval {
            lower: End::Finite(summand.lower().clone()),
            upper: End::Finite(summand.upper().clone()),
        });
    }
    let scale = summand.max_scale().max(result.min_scale());
    if scale > result.max_scale() {
        return None;
    }
    // Put each possible summand representation on one exact decimal grid.
    // The selected grid is at least the summand's maximum scale, so every
    // lift is integral and addition stays exact.
    let mut coefficient_lower: Option<Integer> = None;
    let mut coefficient_upper: Option<Integer> = None;
    let coefficient_limit = result.lower().abs().max(result.upper().abs());
    for coefficient in [summand.lower(), summand.upper()] {
        for source_scale in [summand.min_scale(), summand.max_scale()] {
            let lifted = bounded_decimal_scale(
                coefficient,
                u64::from(scale - source_scale),
                &coefficient_limit,
            )?;
            coefficient_lower = Some(
                coefficient_lower
                    .map_or_else(|| lifted.clone(), |current| current.min(lifted.clone())),
            );
            coefficient_upper = Some(
                coefficient_upper
                    .map_or_else(|| lifted.clone(), |current| current.max(lifted.clone())),
            );
        }
    }
    let coefficients = Interval {
        lower: End::Finite(coefficient_lower?),
        upper: End::Finite(coefficient_upper?),
    };
    let possible = prefix_sums(&coefficients, size);
    // Normalization may remove trailing zeroes before the target's minimum
    // scale is applied. Every normalized coefficient is still between one
    // (or negative one) and the original grid coefficient's magnitude.
    let required = Interval {
        lower: End::Finite(match &possible.lower {
            End::Finite(value) if value < &Integer::zero() => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .map_or_else(Integer::one, |value| value.neg());
                value.min(&normalized).clone()
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .unwrap_or_else(Integer::one);
                value.min(&normalized).clone()
            }
            _ => return None,
        }),
        upper: End::Finite(match &possible.upper {
            End::Finite(value) if value > &Integer::zero() => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .unwrap_or_else(Integer::one);
                value.max(&normalized).clone()
            }
            End::Finite(value) if value.is_zero() => Integer::zero(),
            End::Finite(value) => {
                let normalized = fixed_decimal_coefficient_magnitude(summand, maximum)
                    .map_or_else(|| Integer::from(-1_i64), |value| value.neg());
                value.max(&normalized).clone()
            }
            _ => return None,
        }),
    };
    let target_coefficients = Interval {
        lower: End::Finite(result.lower().clone()),
        upper: End::Finite(result.upper().clone()),
    };
    let zero_value = filament_exact::Decimal::new(Integer::zero(), scale);
    let empty_prefix_is_admitted = minimum > &Integer::zero() || result.contains(&zero_value);
    (empty_prefix_is_admitted && required.within(&target_coefficients)).then_some(possible)
}

/// Align one coefficient without materializing a power larger than the
/// result type's largest admitted coefficient. Zero needs no power at all.
fn bounded_decimal_scale(
    coefficient: &Integer,
    shift: u64,
    result_magnitude: &Integer,
) -> Option<Integer> {
    if coefficient.is_zero() {
        return Some(Integer::zero());
    }
    let magnitude = coefficient.abs();
    if compare_shifted(&magnitude, shift, result_magnitude).is_gt() {
        return None;
    }
    let scaled = magnitude.mul(&Integer::power_of_ten(shift));
    Some(if coefficient.is_negative() {
        scaled.neg()
    } else {
        scaled
    })
}

/// For a singleton coefficient and fewer than five summands, every exact
/// normalized prefix retains at least the coefficient with its trailing tens
/// removed, unless its residual is divisible by five. In that case the
/// conservative unit lower bound remains necessary.
fn fixed_decimal_coefficient_magnitude(
    summand: &DecimalType,
    maximum: &Integer,
) -> Option<Integer> {
    if summand.lower() != summand.upper()
        || summand.lower().is_zero()
        || maximum >= &Integer::from(5_u64)
    {
        return None;
    }
    let ten = Integer::from(10_u64);
    let five = Integer::from(5_u64);
    let ten = NonZeroInteger::try_from(&ten).ok()?;
    let five = NonZeroInteger::try_from(&five).ok()?;
    let mut magnitude = summand.lower().abs();
    loop {
        let (quotient, remainder) = magnitude.div_rem_truncating(ten);
        if !remainder.is_zero() {
            break;
        }
        magnitude = quotient;
    }
    let (_, remainder) = magnitude.div_rem_truncating(five);
    (!remainder.is_zero()).then_some(magnitude)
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
fn prefix_sums(summand: &Interval, size: &Interval) -> Interval {
    let zero = End::Finite(Integer::zero());
    let one = End::Finite(Integer::one());
    let longest = size.upper.clone();
    let shortest = if size.lower <= zero {
        zero.clone()
    } else {
        one.clone()
    };
    if longest < one {
        return Interval::point(&Integer::zero());
    }
    let reach = |end: &End| {
        let candidates = [shortest.mul(end), one.mul(end), longest.mul(end)];
        let lower = candidates
            .iter()
            .min()
            .cloned()
            .unwrap_or(End::NegativeInfinity);
        let upper = candidates
            .iter()
            .max()
            .cloned()
            .unwrap_or(End::PositiveInfinity);
        (lower, upper)
    };
    let (low_lower, low_upper) = reach(&summand.lower);
    let (high_lower, high_upper) = reach(&summand.upper);
    let mut proved = Interval {
        lower: low_lower.min(high_lower),
        upper: low_upper.max(high_upper),
    };
    if shortest == zero {
        proved = proved.hull(&Interval::point(&Integer::zero()));
    }
    proved
}

/// Join two outcomes of a branch point: keep common interval subjects as
/// their hull, and the common presence and nonzero facts.
fn join(left: Option<Rc<Facts>>, right: Option<Rc<Facts>>) -> Option<Rc<Facts>> {
    match (left, right) {
        (None, other) | (other, None) => other,
        (Some(left), Some(right)) if Rc::ptr_eq(&left, &right) => Some(left),
        (Some(left), Some(right)) => Some(Rc::new(Facts {
            intervals: left
                .intervals
                .intersect_with(&right.intervals, &|left, right| {
                    Interval::of_proved(left)
                        .hull(&Interval::of_proved(right))
                        .proved()
                }),
            present: left.present.intersect_with(&right.present, &|_, _| ()),
            nonzero: left.nonzero.intersect_with(&right.nonzero, &|_, _| ()),
            members: left.members.intersect_with(&right.members, &|left, right| {
                Rc::new(left.intersection(right).cloned().collect())
            }),
            map_literals: left
                .map_literals
                .intersect_with(&right.map_literals, &|left, right| {
                    Rc::new(
                        left.iter()
                            .filter(|key| {
                                right.iter().any(|other| {
                                    filament_exact::compare_keys(key, other)
                                        == Some(std::cmp::Ordering::Equal)
                                })
                            })
                            .cloned()
                            .collect(),
                    )
                }),
            // A difference bound holds at a join only on both sides, with
            // the larger (weaker) bound retained.
            differences: left
                .differences
                .intersect_with(&right.differences, &|left, right| {
                    left.clone().max(right.clone())
                }),
            below_size: left
                .below_size
                .intersect_with(&right.below_size, &|left, right| {
                    left.clone().max(right.clone())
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
fn relate_interval<W: IntervalInteger>(
    current: Interval<W>,
    relation: Relation,
    literal: &W,
) -> Interval<W> {
    let one = W::one();
    match relation {
        Relation::Less => current.intersect(&Interval {
            lower: End::NegativeInfinity,
            upper: End::Finite(literal.sub_one()),
        }),
        Relation::LessOrEqual => current.intersect(&Interval {
            lower: End::NegativeInfinity,
            upper: End::Finite(literal.clone()),
        }),
        Relation::Greater => current.intersect(&Interval {
            lower: End::Finite(literal.add(&one)),
            upper: End::PositiveInfinity,
        }),
        Relation::GreaterOrEqual => current.intersect(&Interval {
            lower: End::Finite(literal.clone()),
            upper: End::PositiveInfinity,
        }),
        Relation::Equal => current.intersect(&Interval::point(literal)),
        Relation::NotEqual => {
            let mut refined = current;
            let point = End::Finite(literal.clone());
            if refined.lower == point {
                refined.lower = End::Finite(literal.add(&one));
            }
            if refined.upper == point {
                refined.upper = End::Finite(literal.sub_one());
            }
            refined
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
}

impl<'a> Definedness<'a> {
    pub(crate) fn new(
        parameters: usize,
        dispatch_tables: &'a [DispatchTable],
        dispatch_operations: &'a [DispatchOperation],
    ) -> Self {
        Self {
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
        self.initial = precondition_facts(preconditions, shift);
        self
    }

    /// Check every obligation on a path that can execute.
    pub(crate) fn check(&mut self, root: CheckedNode<'_>) -> Result<(), SemanticCheckRefusal> {
        self.aliases.clear();
        self.walk(root, self.initial.clone())
    }

    /// Admit the body and retain its true-outcome closure on this same
    /// definedness checker. Only an admitted body can produce this value.
    pub(crate) fn check_and_retain(
        &mut self,
        root: CheckedNode<'_>,
    ) -> Result<CheckedFacts, SemanticCheckRefusal> {
        self.check(root)?;
        let (when_true, _) = self.outcomes(root, &Rc::new(Facts::default()));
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
    fn literal(node: CheckedNode<'_>) -> Option<Integer> {
        let mut node = node;
        let mut negated = false;
        loop {
            match node.kind() {
                NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => {
                    return Some(if negated { value.neg() } else { value.clone() });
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
    fn map_literal(node: CheckedNode<'_>) -> Option<Value> {
        if is_integer(node) {
            return Self::literal(node).map(Value::Integer);
        }
        match node.kind() {
            NodeKind::Literal(CheckedLiteral(value)) => Some(value.clone()),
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
        let refined = relate_interval(current, relation, literal);
        if refined.is_empty() {
            return None;
        }
        let mut facts = Facts::clone(facts);
        if let (Relation::NotEqual, true, Some(Subject::Value(path))) =
            (relation, literal.is_zero(), &key)
        {
            facts.nonzero.insert(path.clone(), ());
        }
        if let Some(key) = key {
            facts.intervals.insert(key, refined.proved());
        } else if let Some((_, left, right)) = difference {
            if let End::Finite(upper) = refined.upper {
                facts
                    .differences
                    .insert((left.clone(), right.clone()), upper);
            }
            if let End::Finite(lower) = refined.lower {
                facts.differences.insert((right, left), lower.neg());
            }
        }
        Some(Rc::new(facts))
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
        let (subject, relation, literal) = match (Self::literal(left), Self::literal(right)) {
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
            let (upper, lower, bound) = match relation {
                Relation::Less => (&x, &y, Integer::one().neg()),
                Relation::LessOrEqual => (&x, &y, Integer::zero()),
                Relation::Greater => (&y, &x, Integer::one().neg()),
                Relation::GreaterOrEqual => (&y, &x, Integer::zero()),
                Relation::Equal | Relation::NotEqual => return unchanged(),
            };
            let mut next = Facts::clone(facts);
            let key = (upper.clone(), lower.clone());
            let bound = match next.differences.get(&key) {
                Some(held) => held.clone().min(bound),
                None => bound,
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
        let (value, collection, bound) = match (
            self.subject(left, facts),
            self.subject(right, facts),
            relation,
        ) {
            (Some(Subject::Value(value)), Some(Subject::Size(collection)), Relation::Less)
            | (Some(Subject::Size(collection)), Some(Subject::Value(value)), Relation::Greater) => {
                (value, collection, Integer::one().neg())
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
            ) => (value, collection, Integer::zero()),
            _ => return None,
        };
        let mut next = Facts::clone(facts);
        let key = (value, collection);
        let bound = match next.below_size.get(&key) {
            Some(held) => held.clone().min(bound),
            None => bound,
        };
        next.below_size.insert(key, bound);
        Some(Rc::new(next))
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
        let mut bound = Interval::unbounded();
        if let Some(upper) = upper {
            bound.upper = End::Finite(upper.clone());
        }
        if let Some(lower) = lower {
            bound.lower = End::Finite(lower.neg());
        }
        Some(bound)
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
            .then(|| Self::map_literal(value))
            .flatten();
        let value = self.stable_path(value, facts);
        let Some(collection) = self.stable_path(collection, facts) else {
            return (unchanged(), unchanged());
        };
        if value.is_none() && literal.is_none() {
            return (unchanged(), unchanged());
        }
        let size = Subject::Size(collection.clone());
        let nonempty = facts
            .intervals
            .get(&size)
            .map_or_else(|| declared, Interval::of_proved)
            .intersect(&Interval {
                lower: End::Finite(Integer::one()),
                upper: End::PositiveInfinity,
            });
        if nonempty.is_empty() {
            return (None, unchanged());
        }
        let mut when_true = Facts::clone(facts);
        if let Some(value) = value {
            let mut members = facts
                .members
                .get(&collection)
                .map_or_else(BTreeSet::new, |members| BTreeSet::clone(members));
            members.insert(value);
            when_true.members.insert(collection, Rc::new(members));
        } else if let Some(literal) = literal {
            let mut literals = facts
                .map_literals
                .get(&collection)
                .map_or_else(Vec::new, |literals| Vec::clone(literals));
            literals.push(literal);
            when_true.map_literals.insert(collection, Rc::new(literals));
        }
        when_true.intervals.insert(size, nonempty.proved());
        (Some(Rc::new(when_true)), unchanged())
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
        let size = facts
            .intervals
            .get(&Subject::Size(path.clone()))
            .map_or(declared.clone(), Interval::of_proved)
            .intersect(&declared);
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
                Self::literal(argument.at(*right)),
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
        let size = self
            .stable_path(collection_node, facts)
            .and_then(|path| facts.intervals.get(&Subject::Size(path)))
            .map_or_else(|| cardinality(collection_type), Interval::of_proved);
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
                .is_some_and(|bound| *bound <= Integer::one().neg())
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
                let required = Interval::of_domain(target);
                if proved.within(&required) {
                    Ok(())
                } else {
                    let operand = self
                        .source_facts
                        .and_then(|facts| facts.equality_range_context(node))
                        .map_or_else(OperandText::default, |context| {
                            let diagnostic = format!(
                                "proved {}, expected {}, peer operand {}",
                                interval_text(&proved),
                                context.expected,
                                context.operand,
                            );
                            OperandText::new(&diagnostic)
                        });
                    Err(SemanticCheckRefusal {
                        location: node.location().clone(),
                        cause: Box::new(CheckCause::Unproved(Obligation::Range {
                            required: Box::new(required.proved()),
                            proved: Box::new(proved.proved()),
                            operand,
                        })),
                    })
                }
            }
            NodeKind::QuantityScaleDiv { factor, .. } => {
                let divisor = node.at(*factor);
                let nonzero = match divisor.value_type() {
                    ValueType::Integer | ValueType::Int(_) => {
                        self.interval(divisor, facts).excludes_zero()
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
                if self.interval(divisor, facts).excludes_zero()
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
                let nonzero = divisor.excludes_zero()
                    || self
                        .stable_path(node.at(*right), facts)
                        .is_some_and(|path| facts.nonzero.contains(&path));
                if !nonzero {
                    return Err(Self::refuse(node, Obligation::Nonzero));
                }
                if let (Some(Value::Integer(dividend)), Some(Value::Integer(divisor))) = (
                    self.numeric_literal(node.at(*left)),
                    self.numeric_literal(node.at(*right)),
                ) {
                    if Rational::new(dividend, divisor).is_ok_and(|value| domain.contains(&value)) {
                        return Ok(());
                    }
                }
                let dividend = self.interval(node.at(*left), facts);
                let zero = End::Finite(Integer::zero());
                let numerator = if divisor.lower > zero {
                    Interval {
                        lower: dividend.lower.clone().min(zero.clone()),
                        upper: dividend.upper.clone().max(zero),
                    }
                } else if divisor.upper < zero {
                    let negated = dividend.negate();
                    Interval {
                        lower: negated.lower.min(zero.clone()),
                        upper: negated.upper.max(zero),
                    }
                } else {
                    let magnitude = dividend.magnitude();
                    Interval {
                        lower: magnitude.negate(),
                        upper: magnitude,
                    }
                };
                let one = End::Finite(Integer::one());
                let denominator = Interval {
                    lower: one.clone(),
                    upper: divisor.magnitude().max(one),
                };
                if numerator.within(&Interval::of_domain(domain.numerator()))
                    && denominator.within(&Interval::of_domain(domain.denominator()))
                {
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
                let left_literal = rational_literal_domain(node.at(*left).kind());
                let right_literal = rational_literal_domain(divisor.kind());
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
                if domain.contains_domain(&left.result_of(*operator, right)) {
                    Ok(())
                } else {
                    Err(Self::refuse(node, Obligation::RationalRange))
                }
            }
            NodeKind::RationalNegate(operand, domain) => match node.at(*operand).value_type() {
                ValueType::Rational(source) if domain.contains_domain(&source.negated()) => Ok(()),
                _ => Err(Self::refuse(node, Obligation::RationalRange)),
            },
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
                let size = self
                    .stable_path(node.at(*source), facts)
                    .and_then(|path| facts.intervals.get(&Subject::Size(path)))
                    .map_or(bound, Interval::of_proved);
                let proved = Interval {
                    lower: End::Finite(Integer::zero()),
                    upper: size.upper,
                };
                let required = Interval::of_domain(domain);
                if proved.within(&required) {
                    Ok(())
                } else {
                    Err(Self::refuse(
                        node,
                        Obligation::Range {
                            required: Box::new(required.proved()),
                            proved: Box::new(proved.proved()),
                            operand: Default::default(),
                        },
                    ))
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
                        let required = Interval::of_domain(domain);
                        let proved = prefix_sums(&self.interval(node.at(*body), facts), &size);
                        if proved.within(&required) {
                            Ok(())
                        } else {
                            Err(Self::refuse(
                                node,
                                Obligation::Range {
                                    required: Box::new(required.proved()),
                                    proved: Box::new(proved.proved()),
                                    operand: Default::default(),
                                },
                            ))
                        }
                    }
                    (ValueType::Rational(result), ValueType::Rational(summand)) => {
                        if rational_sum_prefixes(summand, result, &size).is_some() {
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
                        if decimal_sum_prefixes(summand, result, &size).is_some() {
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
                            let required = Interval::of_domain(domain);
                            let proved = prefix_sums(&required, &size);
                            if proved.within(&required) {
                                Ok(())
                            } else {
                                Err(Self::refuse(
                                    node,
                                    Obligation::Range {
                                        required: Box::new(required.proved()),
                                        proved: Box::new(proved.proved()),
                                        operand: Default::default(),
                                    },
                                ))
                            }
                        }
                        QuantityCarrier::Decimal(carrier) => Self::carried_prefixes(
                            node,
                            decimal_sum_prefixes(carrier, carrier, &size),
                        ),
                        QuantityCarrier::Rational(carrier) => Self::carried_prefixes(
                            node,
                            rational_sum_prefixes(carrier, carrier, &size),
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
                    (Some(collection), None) => Self::map_literal(node.at(*index))
                        .zip(facts.map_literals.get(&collection))
                        .is_some_and(|(index, literals)| {
                            literals.iter().any(|literal| {
                                filament_exact::compare_keys(literal, &index)
                                    == Some(std::cmp::Ordering::Equal)
                            })
                        }),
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
                let size = match self.stable_path(node.at(*source), facts) {
                    Some(path) => facts
                        .intervals
                        .get(&Subject::Size(path))
                        .map_or(bound, Interval::of_proved),
                    None => bound,
                };
                if size.lower < End::Finite(Integer::one()) {
                    return Err(Self::refuse(
                        node,
                        Obligation::NonemptyReduction {
                            size: Box::new(size.proved()),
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
    Negate,
}

impl<'n> filament_walk::Walk for IntervalWalk<'_, '_, '_, 'n> {
    type Node = CheckedNode<'n>;
    type Frame = IntervalFrame;
    type Stop = Infallible;

    fn enter(
        &mut self,
        node: CheckedNode<'n>,
        children: &mut filament_walk::Children<'_, CheckedNode<'n>>,
    ) -> ControlFlow<Infallible, IntervalFrame> {
        let (definedness, facts) = (self.definedness, self.facts);
        let fact = |subject: Subject, fallback: Interval| {
            facts
                .intervals
                .get(&subject)
                .map_or(fallback, Interval::of_proved)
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
                        .map(Interval::of_proved),
                    Arithmetic::Multiply => None,
                };
                return ControlFlow::Continue(IntervalFrame::Arithmetic(*operator, bound));
            }
            NodeKind::Negate(operand) => {
                children.push(node.at(*operand));
                return ControlFlow::Continue(IntervalFrame::Negate);
            }
            NodeKind::Literal(CheckedLiteral(Value::Integer(value))) => Interval::point(value),
            NodeKind::Coerce(_, target) => Interval::of_domain(target),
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
            _ => match definedness.range_path(node, facts) {
                Some(path) => fact(Subject::Value(path), declared(node.value_type())),
                None => declared(node.value_type()),
            },
        };
        self.values.push(leaf);
        ControlFlow::Continue(IntervalFrame::Done)
    }

    fn exit(&mut self, frame: IntervalFrame) -> ControlFlow<Infallible> {
        match frame {
            IntervalFrame::Done => {}
            IntervalFrame::Arithmetic(operator, bound) => {
                let right = self.values.pop().unwrap_or_else(Interval::unbounded);
                let left = self.values.pop().unwrap_or_else(Interval::unbounded);
                let exact = match operator {
                    Arithmetic::Add => left.add(&right),
                    Arithmetic::Subtract => left.add(&right.negate()),
                    Arithmetic::Multiply => left.mul(&right),
                };
                self.values.push(match bound {
                    Some(bound) => exact.intersect(&bound),
                    None => exact,
                });
            }
            IntervalFrame::Negate => {
                let operand = self.values.pop().unwrap_or_else(Interval::unbounded);
                self.values.push(operand.negate());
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
                self.results.push(match connective {
                    Connective::And => (right_true, join(left_false, right_false)),
                    Connective::Or => (join(left_true, right_true), right_false),
                    Connective::Implies => (join(left_false, right_true), right_false),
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
fn precondition_facts(preconditions: &[CheckedFacts], shift: usize) -> Facts {
    let mut conjunction = Facts::default();
    for precondition in preconditions {
        let Some(facts) = &precondition.when_true else {
            return Facts::default();
        };
        let rekeyed = rekey(facts, precondition.parameters, shift);
        if !conjoin(&mut conjunction, &rekeyed) {
            return Facts::default();
        }
    }
    conjunction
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
fn conjoin(into: &mut Facts, other: &Facts) -> bool {
    for (key, interval) in other.intervals.entries() {
        let incoming = Interval::of_proved(&interval);
        let merged = match into.intervals.get(&key) {
            Some(held) => Interval::of_proved(held).intersect(&incoming),
            None => incoming,
        };
        if merged.is_empty() {
            return false;
        }
        into.intervals.insert(key, merged.proved());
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
        let mut merged = into
            .map_literals
            .get(&key)
            .map_or_else(Vec::new, |held| Vec::clone(held));
        merged.extend(incoming.iter().cloned());
        into.map_literals.insert(key, Rc::new(merged));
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
    true
}

#[cfg(test)]
mod interval_tests;
#[cfg(all(test, not(feature = "test-heavy")))]
mod kernel_mode_tests;
#[cfg(test)]
mod sum_domain_tests;
