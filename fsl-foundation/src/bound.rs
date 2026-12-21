// SPDX-License-Identifier: AGPL-3.0-or-later
//! ADR-014 §4 and §11: the wire-level bound types that cross from
//! layer 3 to the O-20 request writer, to CG and to replay.
//!
//! - [`FiniteBound`] is the finite domain a caller substitutes for one
//!   unbounded domain. Each variant is valid by construction: an empty or
//!   inverted range cannot be built.
//! - [`ProofBound`] pairs the two. It is ADR-014 B-4, the proof bound: part
//!   of a bounded request's obligation identity, never a resource limit.
//! - [`IntervalKey`] is FSpec FR-255's key of one bounded temporal interval,
//!   in its wire form, so `fsl-replay` can name it.
//! - [`TimedIntervalKey`] is the FSpec FR-255 key of FSL FR-234's timed
//!   interval, with the ends' openness.
//!
//! The domain keys and the interval values themselves are SV's
//! (`filament_semantic_value::bound`, FSL FR-400).
//!
//! ADR-014 §1: no value of another bound kind converts into these types.
//! This module defines no `From`/`TryFrom` from an authored bound (B-1), an
//! accounting limit (B-2), a stage limit (B-3), a backend tool budget (B-5)
//! or a profile ceiling (B-6). A caller builds a [`FiniteBound`] explicitly.
//!
//! The module imports only K (`filament-exact`) and SV
//! (`filament-semantic-value`).

use alloc::{string::String, vec::Vec};
use core::num::NonZeroU64;

use filament_exact::{
    Bounds, Integer, IntegerInterval, NodeKey, SemanticStop, Stop, StorageBudget,
};
use filament_semantic_value::bound::{
    DomainKey, InvertedInterval, TemporalInterval, TemporalUpper, TimedInterval,
};

use filament_semantic_value::selection::DefinitionRef;
use ix_trace_rs::implements;

/// The kind of one unbounded domain (ADR-014 §4's table). Its wire
/// spelling is the FSpec FR-331 `kind` of an extent's `domains` and
/// `bounds` entries and of a provider manifest's `domains`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum DomainKind {
    /// A collection type with no cardinality bound.
    Collection,
    /// A population with no declared maximum.
    Population,
    /// `Integer` with no range.
    Integer,
    /// A recursive record or tuple type (FSpec FR-143), at its first
    /// position on the path.
    Recursive,
    /// A loop admitted with an invariant and a well-founded variant and no
    /// finite maximum (FSpec FR-228-AC-5).
    Loop,
    /// A temporal formula under `filament.temporal.infinite-trace/v1`. A finite
    /// prefix never proves infinite satisfaction (FSpec FR-161).
    InfiniteTrace,
    /// A quantity type: its magnitude is an unbounded `Rational`, and no
    /// finite bound ranges over it.
    Quantity,
}

impl DomainKind {
    /// The [`FiniteBoundKind`] a proof bound for this domain must have, or
    /// `None` when no finite bound can stand for it.
    pub const fn finite_kind(self) -> Option<FiniteBoundKind> {
        match self {
            Self::Collection | Self::Population => Some(FiniteBoundKind::Cardinality),
            Self::Integer => Some(FiniteBoundKind::IntegerRange),
            Self::Recursive => Some(FiniteBoundKind::Depth),
            Self::Loop | Self::InfiniteTrace | Self::Quantity => None,
        }
    }

    /// The wire spelling: `collection`, `population`, `integer`,
    /// `recursive`, `loop`, `infinite-trace` or `quantity`.
    pub const fn to_wire(self) -> &'static str {
        match self {
            Self::Collection => "collection",
            Self::Population => "population",
            Self::Integer => "integer",
            Self::Recursive => "recursive",
            Self::Loop => "loop",
            Self::InfiniteTrace => "infinite-trace",
            Self::Quantity => "quantity",
        }
    }

    /// The kind spelled exactly `wire`, or `None`: no normalization.
    pub fn from_wire(wire: &str) -> Option<Self> {
        const ALL: [DomainKind; 7] = [
            DomainKind::Collection,
            DomainKind::Population,
            DomainKind::Integer,
            DomainKind::Recursive,
            DomainKind::Loop,
            DomainKind::InfiniteTrace,
            DomainKind::Quantity,
        ];
        ALL.into_iter().find(|kind| kind.to_wire() == wire)
    }
}

/// Which [`FiniteBound`] variant a domain takes (ADR-014 §4's boundable
/// table, right column).
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FiniteBoundKind {
    /// A collection or population cardinality maximum.
    Cardinality,
    /// An inclusive integer range.
    IntegerRange,
    /// A recursive value type's depth maximum.
    Depth,
    /// The variants of an enum a harness drew (FR-358): a harness-bound
    /// kind only, never a B-4 substitution kind, since an enum always has
    /// an authored domain.
    Variants,
}

/// A finite domain for one unbounded domain (ADR-014 B-4, §4).
///
/// Every value is non-empty: `IntegerRange` holds a kernel
/// [`IntegerInterval`], which refuses `lower > upper`, and `Depth` holds a
/// non-zero maximum, since no value has depth zero. `Cardinality{maximum}`
/// admits the counts `0..=maximum`, which is never empty.
#[derive(Debug, Eq, Hash, PartialEq)]
pub enum FiniteBound {
    /// At most `maximum` members (collection) or instances (population).
    Cardinality {
        /// The inclusive maximum.
        maximum: u64,
    },
    /// An integer in the inclusive range.
    IntegerRange(IntegerInterval),
    /// A recursive value at most `maximum` levels deep.
    Depth {
        /// The inclusive maximum depth.
        maximum: NonZeroU64,
    },
    /// The variants of an enum a harness drew, as member identifiers
    /// ascending by UTF-8 bytes with no duplicate (FR-358). Non-empty by
    /// construction ([`FiniteBound::variants`]).
    Variants {
        /// The drawn variants' member identifiers.
        members: Vec<String>,
    },
}

impl Ord for FiniteBound {
    /// Variants order by [`FiniteBoundKind`]; within one variant, by its
    /// members (an integer range by lower then upper bound).
    fn cmp(&self, other: &Self) -> core::cmp::Ordering {
        self.kind()
            .cmp(&other.kind())
            .then_with(|| match (self, other) {
                (Self::Cardinality { maximum: a }, Self::Cardinality { maximum: b }) => a.cmp(b),
                (Self::IntegerRange(a), Self::IntegerRange(b)) => a
                    .lower()
                    .cmp(b.lower())
                    .then_with(|| a.upper().cmp(b.upper())),
                (Self::Depth { maximum: a }, Self::Depth { maximum: b }) => a.cmp(b),
                (Self::Variants { members: a }, Self::Variants { members: b }) => a.cmp(b),
                _ => core::cmp::Ordering::Equal,
            })
    }
}

impl PartialOrd for FiniteBound {
    fn partial_cmp(&self, other: &Self) -> Option<core::cmp::Ordering> {
        Some(self.cmp(other))
    }
}

/// A [`FiniteBound`] constructor was given an empty or inverted range.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum EmptyFiniteBound {
    /// `lower > upper` for an integer range.
    #[error("integer range lower bound exceeds its upper bound")]
    InvertedIntegerRange,
    /// A depth maximum of zero admits no value.
    #[error("depth maximum zero admits no value")]
    ZeroDepth,
    /// The kernel stopped the range construction.
    #[error("integer range construction stopped: {0:?}")]
    Stopped(Stop),
    /// A variant set with no variant admits no value.
    #[error("a variant set with no variant admits no value")]
    NoVariants,
    /// A variant set names one member twice.
    #[error("a variant set names member {0:?} twice")]
    DuplicateVariant(String),
}

impl From<Stop> for EmptyFiniteBound {
    fn from(stop: Stop) -> Self {
        match stop {
            Stop::Semantic(SemanticStop::EmptyIntegerInterval) => Self::InvertedIntegerRange,
            other => Self::Stopped(other),
        }
    }
}

impl FiniteBound {
    /// `Cardinality{maximum}`.
    pub fn cardinality(maximum: u64) -> Self {
        Self::Cardinality { maximum }
    }

    /// `IntegerRange[lower, upper]`, refusing `lower > upper`.
    pub fn integer_range(
        lower: Integer,
        upper: Integer,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, EmptyFiniteBound> {
        Ok(Self::IntegerRange(IntegerInterval::construct(
            lower, upper, bounds, storage,
        )?))
    }

    /// `Depth{maximum}`, refusing zero.
    pub fn depth(maximum: u64) -> Result<Self, EmptyFiniteBound> {
        NonZeroU64::new(maximum)
            .map(|maximum| Self::Depth { maximum })
            .ok_or(EmptyFiniteBound::ZeroDepth)
    }

    /// `Variants` over `members`, in ascending UTF-8 byte order whatever
    /// order they arrive in, refusing an empty set and a duplicate.
    pub fn variants(members: impl IntoIterator<Item = String>) -> Result<Self, EmptyFiniteBound> {
        let mut members: Vec<String> = members.into_iter().collect();
        members.sort_unstable();
        if members.is_empty() {
            return Err(EmptyFiniteBound::NoVariants);
        }
        for pair in members.windows(2) {
            if let [first, second] = pair {
                if first == second {
                    return Err(EmptyFiniteBound::DuplicateVariant(first.clone()));
                }
            }
        }
        Ok(Self::Variants { members })
    }

    /// A copy of this bound under the caller's bounds, cancellation and live
    /// storage owner (the kernel's `checked_copy` for the integer range).
    ///
    /// # Errors
    ///
    /// The kernel stop when the caller's limits refuse the copy.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        bounds.poll()?;
        Ok(match self {
            Self::Cardinality { maximum } => Self::Cardinality { maximum: *maximum },
            Self::IntegerRange(interval) => {
                Self::IntegerRange(interval.checked_copy(bounds, storage)?)
            }
            Self::Depth { maximum } => Self::Depth { maximum: *maximum },
            Self::Variants { members } => Self::Variants {
                members: members.clone(),
            },
        })
    }

    /// Which variant this is.
    pub fn kind(&self) -> FiniteBoundKind {
        match self {
            Self::Cardinality { .. } => FiniteBoundKind::Cardinality,
            Self::IntegerRange(_) => FiniteBoundKind::IntegerRange,
            Self::Depth { .. } => FiniteBoundKind::Depth,
            Self::Variants { .. } => FiniteBoundKind::Variants,
        }
    }
}

/// One caller-supplied proof bound (ADR-014 B-4): the finite domain
/// substituted for one unbounded domain of an item. It is part of the
/// bounded request's obligation identity (ADR-013 O-09), and a result
/// qualifies only over it.
///
/// Its `kind` (FSpec FR-331 `kind`) pairs with its bound: [`ProofBound::new`]
/// refuses a bound whose kind is not the one [`DomainKind::finite_kind`]
/// names, so no `ProofBound` exists with a missing or mispaired kind.
#[derive(Debug, Eq, Hash, PartialEq)]
pub struct ProofBound {
    domain: DomainKey,
    kind: Option<DomainKind>,
    bound: FiniteBound,
}

/// Why [`ProofBound::new`] refused a kind and bound pairing.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum ProofBoundRefusal {
    /// A cardinality, integer-range or depth bound with no kind.
    #[error("a {bound:?} bound needs its domain kind")]
    MissingKind {
        /// The bound's variant.
        bound: FiniteBoundKind,
    },
    /// A kind whose finite bound is not the bound's variant, or a
    /// harness `Variants` bound given a kind (no domain kind describes it).
    #[error("domain kind {kind:?} does not pair with a {bound:?} bound")]
    KindMismatch {
        /// The supplied kind.
        kind: DomainKind,
        /// The bound's variant.
        bound: FiniteBoundKind,
    },
}

impl ProofBound {
    /// Pair `bound` with `domain` and its `kind`. `kind` must be the
    /// domain kind whose [`DomainKind::finite_kind`] is the bound's
    /// variant; it is `None` exactly for a harness-drawn
    /// [`FiniteBound::Variants`] bound (FR-358).
    pub fn new(
        domain: DomainKey,
        kind: Option<DomainKind>,
        bound: FiniteBound,
    ) -> Result<Self, ProofBoundRefusal> {
        match (kind, bound.kind()) {
            (None, FiniteBoundKind::Variants) => {}
            (None, bound) => return Err(ProofBoundRefusal::MissingKind { bound }),
            (Some(kind), bound_kind) if kind.finite_kind() == Some(bound_kind) => {}
            (Some(kind), bound) => return Err(ProofBoundRefusal::KindMismatch { kind, bound }),
        }
        Ok(Self {
            domain,
            kind,
            bound,
        })
    }

    /// A copy of this proof bound under the caller's bounds, cancellation and
    /// live storage owner.
    ///
    /// # Errors
    ///
    /// The kernel stop when the caller's limits refuse the copy.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            domain: self.domain.clone(),
            kind: self.kind,
            bound: self.bound.checked_copy(bounds, storage)?,
        })
    }

    /// The unbounded domain this bound replaces.
    pub fn domain(&self) -> &DomainKey {
        &self.domain
    }

    /// The domain's kind; `None` only for a harness `Variants` bound.
    pub fn kind(&self) -> Option<DomainKind> {
        self.kind
    }

    /// The finite domain substituted for it.
    pub fn bound(&self) -> &FiniteBound {
        &self.bound
    }
}

/// FSpec FR-255's key of one bounded temporal interval, in wire form
/// (ADR-014 TR-3, §10 scenario 5): (`lower`, `upper`, selected profile
/// identity, clock binding). Equality is componentwise.
///
/// `clock_binding` is the structural node id of the clock-binding value node
/// the interval's offsets count under; equal identities have equal keys.
#[derive(Clone, Debug, Eq, Ord, PartialEq, PartialOrd)]
pub struct IntervalKey {
    lower: u64,
    upper: u64,
    profile: DefinitionRef,
    clock_binding: NodeKey,
}

impl IntervalKey {
    /// The key of `[lower, upper]` under `profile` and `clock_binding`,
    /// refusing `lower > upper`.
    pub fn new(
        lower: u64,
        upper: u64,
        profile: DefinitionRef,
        clock_binding: NodeKey,
    ) -> Result<Self, InvertedInterval> {
        if lower > upper {
            return Err(InvertedInterval { lower, upper });
        }
        Ok(Self {
            lower,
            upper,
            profile,
            clock_binding,
        })
    }

    /// The key of `interval` under `profile` and `clock_binding`, or `None`
    /// for an `[a, *]` interval: the key's upper offset is a number, and
    /// FSpec FR-255 names no key for an open end.
    pub fn of(
        interval: &TemporalInterval,
        profile: DefinitionRef,
        clock_binding: NodeKey,
    ) -> Option<Self> {
        match interval.upper() {
            TemporalUpper::Finite(upper) => {
                Self::new(interval.lower(), upper, profile, clock_binding).ok()
            }
            TemporalUpper::Open => None,
        }
    }

    /// The inclusive lower offset.
    pub fn lower(&self) -> u64 {
        self.lower
    }

    /// The inclusive upper offset.
    pub fn upper(&self) -> u64 {
        self.upper
    }

    /// The selected temporal profile.
    pub fn profile(&self) -> &DefinitionRef {
        &self.profile
    }

    /// The clock-binding node the offsets count under.
    pub fn clock_binding(&self) -> &NodeKey {
        &self.clock_binding
    }
}

/// FSpec FR-255's key of one timed interval: its bounds with each end's
/// openness, the selected profile identity and the clock binding (FSL
/// FR-234-AC-2). Equality is componentwise.
#[derive(Debug, Eq, PartialEq)]
pub struct TimedIntervalKey {
    interval: TimedInterval,
    profile: DefinitionRef,
    clock_binding: NodeKey,
}

impl TimedIntervalKey {
    /// The key of `interval` under `profile` and `clock_binding`.
    #[implements("FR-234-AC-2")]
    pub fn new(interval: TimedInterval, profile: DefinitionRef, clock_binding: NodeKey) -> Self {
        Self {
            interval,
            profile,
            clock_binding,
        }
    }

    /// The interval the key names.
    pub fn interval(&self) -> &TimedInterval {
        &self.interval
    }

    /// The selected temporal profile.
    pub fn profile(&self) -> &DefinitionRef {
        &self.profile
    }

    /// The clock-binding node the bounds count under.
    pub fn clock_binding(&self) -> &NodeKey {
        &self.clock_binding
    }
}

#[cfg(test)]
mod tests {
    /// TC-1295: a tick interval's integral closed bounds are read
    /// from `[a, b]` (zero width included); an open end, a rational bound or a
    /// bound above `u64::MAX` is no tick interval.
    #[trace("TC-1295")]
    /// FR-097-AC-9: a proof bound exists only with the kind its variant
    /// pairs with; `None` is for a `Variants` bound alone.
    #[trace("TC-436", "FR-097-AC-9")]
    #[test]
    fn a_proof_bound_refuses_a_missing_or_mispaired_kind() {
        let domain = || DomainKey::Population {
            member_type: node(1),
            ordinal: 0,
        };
        assert!(ProofBound::new(
            domain(),
            Some(DomainKind::Population),
            FiniteBound::cardinality(2)
        )
        .is_ok());
        assert!(ProofBound::new(
            domain(),
            Some(DomainKind::Collection),
            FiniteBound::cardinality(2)
        )
        .is_ok());
        assert_eq!(
            ProofBound::new(domain(), None, FiniteBound::cardinality(2)),
            Err(ProofBoundRefusal::MissingKind {
                bound: FiniteBoundKind::Cardinality
            })
        );
        assert_eq!(
            ProofBound::new(
                domain(),
                Some(DomainKind::Integer),
                FiniteBound::cardinality(2)
            ),
            Err(ProofBoundRefusal::KindMismatch {
                kind: DomainKind::Integer,
                bound: FiniteBoundKind::Cardinality
            })
        );
        let variants = FiniteBound::variants(["A".to_owned()]).expect("one variant");
        assert!(ProofBound::new(domain(), None, variants).is_ok());
        let variants = FiniteBound::variants(["A".to_owned()]).expect("one variant");
        assert!(ProofBound::new(domain(), Some(DomainKind::Collection), variants).is_err());
    }

    /// FR-097-AC-9, FR-331: the seven wire spellings round-trip exactly,
    /// and a near-miss is refused rather than normalized.
    #[trace("TC-436", "FR-097-AC-9")]
    #[test]
    fn domain_kind_wire_spellings_round_trip_exactly() {
        let spellings = [
            (DomainKind::Collection, "collection"),
            (DomainKind::Population, "population"),
            (DomainKind::Integer, "integer"),
            (DomainKind::Recursive, "recursive"),
            (DomainKind::Loop, "loop"),
            (DomainKind::InfiniteTrace, "infinite-trace"),
            (DomainKind::Quantity, "quantity"),
        ];
        for (kind, wire) in spellings {
            assert_eq!(kind.to_wire(), wire);
            assert_eq!(DomainKind::from_wire(wire), Some(kind));
        }
        assert_eq!(DomainKind::from_wire("Collection"), None);
        assert_eq!(DomainKind::from_wire("infinite_trace"), None);
    }

    use super::*;
    use alloc::{borrow::ToOwned, string::ToString, vec, vec::Vec};
    use ix_trace_rs::trace;

    fn node(fill: u8) -> NodeKey {
        crate::test_context::node_key(
            "test",
            vec![filament_exact::PathSegment::Text(fill.to_string())],
            0,
        )
        .expect("test node has a valid structural identity")
    }

    fn profile() -> DefinitionRef {
        DefinitionRef::new("agent-ix", "filament.temporal.event-position/v1").unwrap()
    }

    /// ADR-014 §4: an integer range's constructor refuses an inverted range,
    /// a depth's refuses zero, and every admitted bound reports its kind.
    #[trace("TC-436", "FR-097-AC-1")]
    #[test]
    fn finite_bounds_refuse_empty_ranges_and_report_their_kind() {
        let (bounds, storage) = crate::test_context::context();
        assert_eq!(
            FiniteBound::integer_range(
                Integer::from(5_i64),
                Integer::from(4_i64),
                &bounds,
                &storage
            ),
            Err(EmptyFiniteBound::InvertedIntegerRange)
        );
        assert_eq!(FiniteBound::depth(0), Err(EmptyFiniteBound::ZeroDepth));
        let one_point = FiniteBound::integer_range(
            Integer::from(4_i64),
            Integer::from(4_i64),
            &bounds,
            &storage,
        )
        .expect("a one-point range is not empty");
        assert_eq!(one_point.kind(), FiniteBoundKind::IntegerRange);
        assert_eq!(
            FiniteBound::cardinality(0).kind(),
            FiniteBoundKind::Cardinality
        );
        assert_eq!(
            FiniteBound::depth(1).unwrap().kind(),
            FiniteBoundKind::Depth
        );
    }

    fn at(fill: u8, path: Vec<u32>) -> DomainKey {
        DomainKey::Node {
            node: node(fill),
            path,
        }
    }

    /// ADR-014 §4: node domain keys order by node, then path, and name the
    /// node's own position with an empty path.
    #[trace("TC-436", "FR-097-AC-1")]
    #[test]
    fn domain_keys_order_by_node_then_path() {
        let root = at(1, Vec::new());
        let element = at(1, vec![0]);
        let other = at(2, Vec::new());
        assert!(root < element);
        assert!(element < other);
        assert_ne!(root, element);
    }

    /// ADR-012 §15.4, §15.7: a population key and a node key over the same
    /// object type node and the same ordinal are distinct keys.
    #[trace("TC-436", "FR-097-AC-1")]
    #[test]
    fn a_population_key_never_equals_a_node_key() {
        let population = DomainKey::Population {
            member_type: node(1),
            ordinal: 0,
        };
        let field = at(1, vec![0]);
        assert_ne!(population, field);
        assert!(field < population);
    }

    /// ADR-014 §4: every `Node` key sorts before every `Population` key,
    /// whatever their nodes and member types; population keys order by
    /// member type, then ordinal.
    #[trace("TC-436", "FR-097-AC-1")]
    #[test]
    fn node_keys_sort_before_population_keys_which_order_by_member_then_ordinal() {
        let population = |member: u8, ordinal| DomainKey::Population {
            member_type: node(member),
            ordinal,
        };
        assert!(at(9, vec![7]) < population(1, 0));
        assert!(population(1, 0) < population(1, 1));
        assert!(population(1, 1) < population(2, 0));
    }

    /// ADR-014 TR-3: an interval key refuses `lower > upper` and compares
    /// componentwise, so a different clock binding is a different key.
    #[trace("TC-436", "FR-097-AC-1")]
    #[test]
    fn interval_keys_refuse_inversion_and_compare_componentwise() {
        assert_eq!(
            IntervalKey::new(3, 2, profile(), node(9)),
            Err(InvertedInterval { lower: 3, upper: 2 })
        );
        let key = IntervalKey::new(0, 4, profile(), node(9)).unwrap();
        assert_eq!(key, IntervalKey::new(0, 4, profile(), node(9)).unwrap());
        assert_ne!(key, IntervalKey::new(0, 4, profile(), node(8)).unwrap());
        assert_ne!(key, IntervalKey::new(1, 4, profile(), node(9)).unwrap());
        assert_eq!((key.lower(), key.upper()), (0, 4));
    }
}
