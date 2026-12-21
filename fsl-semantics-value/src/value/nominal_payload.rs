// SPDX-License-Identifier: AGPL-3.0-or-later
//! The facts a nominal declaration node carries beyond its structural key:
//! an enum's ordering and cases, a dimension's terms, a unit's dimension,
//! target and conversion, and a dimension equivalence's pair and scale
//! (FR-322 "Nominal nodes"). Plain data with borrowed accessors; a node key
//! cannot stand in for these facts.

use filament_exact::{Bounds, Integer, NodeKey, Rational, Stop, StorageBudget};
use filament_semantic_value::node_table::{
    standalone, DebugTable, DebugWith, NodeKeyDebug, NodeList, With,
};

use super::enumeration::EnumDeclarationPreimage;
use super::semantic_node::NodeOwner;
use super::unit::{copy_terms, DimensionEquivalencePreimage, DimensionPreimage, UnitPreimage};

/// The payload of one nominal node.
#[derive(Eq, PartialEq)]
pub enum NominalPayload {
    /// An enum declaration.
    Enum(EnumPayload),
    /// A dimension.
    Dimension(DimensionPayload),
    /// A declared unit, boxed: its two exact rationals would make every
    /// payload as large.
    Unit(Box<UnitPayload>),
    /// A dimension equivalence.
    DimensionEquivalence(DimensionEquivalencePayload),
}

impl DebugWith for NominalPayload {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Enum(payload) => f.debug_tuple("Enum").field(payload).finish(),
            Self::Dimension(payload) => f
                .debug_tuple("Dimension")
                .field(&With(payload, table))
                .finish(),
            Self::Unit(payload) => f.debug_tuple("Unit").field(&With(payload, table)).finish(),
            Self::DimensionEquivalence(payload) => f
                .debug_tuple("DimensionEquivalence")
                .field(&With(payload, table))
                .finish(),
        }
    }
}

impl std::fmt::Debug for NominalPayload {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl NominalPayload {
    /// A copy whose exact numbers are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(match self {
            Self::Enum(payload) => Self::Enum(payload.clone()),
            Self::Dimension(payload) => Self::Dimension(payload.checked_copy(bounds, storage)?),
            Self::Unit(payload) => Self::Unit(Box::new(payload.checked_copy(bounds, storage)?)),
            Self::DimensionEquivalence(payload) => {
                Self::DimensionEquivalence(payload.checked_copy(bounds, storage)?)
            }
        })
    }

    /// The declaring owner a preimage-read payload retains.
    pub fn owner(&self) -> Option<&NodeOwner> {
        match self {
            Self::Enum(payload) => payload.owner(),
            Self::Dimension(payload) => payload.owner(),
            Self::Unit(payload) => payload.owner(),
            Self::DimensionEquivalence(_) => None,
        }
    }
}

/// An enum declaration's ordering and cases.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumPayload {
    ordered: bool,
    members: Vec<String>,
    owner: Option<NodeOwner>,
}

impl EnumPayload {
    /// An enum that is `ordered` or not, with `members` (the case texts in
    /// declaration order, or sorted for an unordered enum).
    pub fn new(ordered: bool, members: Vec<String>) -> Self {
        Self {
            ordered,
            members,
            owner: None,
        }
    }

    /// The payload of `preimage`.
    pub fn of(preimage: &EnumDeclarationPreimage) -> Self {
        let mut payload = Self::new(preimage.is_ordered(), preimage.members().to_vec());
        payload.owner = Some(preimage.owner().clone());
        payload
    }

    /// Whether the enum selects ordered semantics.
    pub fn is_ordered(&self) -> bool {
        self.ordered
    }

    /// The case names, in the order the declaration holds them.
    pub fn members(&self) -> &[String] {
        &self.members
    }

    /// The declaring owner, when the payload was read from a preimage.
    pub fn owner(&self) -> Option<&NodeOwner> {
        self.owner.as_ref()
    }
}

/// A dimension: whether it is a base dimension and its `(base dimension
/// node, exponent)` terms. Empty terms may describe a base dimension or an
/// empty derived dimension.
#[derive(Eq, PartialEq)]
pub struct DimensionPayload {
    base: bool,
    terms: Vec<(NodeKey, Integer)>,
    owner: Option<NodeOwner>,
}

impl DebugWith for DimensionPayload {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { base, terms, owner } = self;
        f.debug_struct("DimensionPayload")
            .field("base", base)
            .field(
                "terms",
                &terms
                    .iter()
                    .map(|value| (NodeKeyDebug(&value.0, table), &value.1))
                    .collect::<Vec<_>>(),
            )
            .field("owner", &owner)
            .finish()
    }
}

impl std::fmt::Debug for DimensionPayload {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl DimensionPayload {
    /// A dimension over `terms`, treating an empty list as a base dimension.
    pub fn new(terms: Vec<(NodeKey, Integer)>) -> Self {
        let base = terms.is_empty();
        Self::new_with_base(base, terms)
    }

    /// A derived dimension over `terms`, including one whose normalized base
    /// map is empty.
    pub fn new_derived(terms: Vec<(NodeKey, Integer)>) -> Self {
        Self::new_with_base(false, terms)
    }

    fn new_with_base(base: bool, terms: Vec<(NodeKey, Integer)>) -> Self {
        Self {
            base,
            terms,
            owner: None,
        }
    }

    /// The payload of `preimage`, its exponents reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn of(
        preimage: &DimensionPreimage,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        let mut payload = Self::new_with_base(
            preimage.is_base(),
            copy_terms(preimage.terms(), bounds, storage)?,
        );
        payload.owner = Some(preimage.owner().clone());
        Ok(payload)
    }

    /// A copy whose exponents are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            base: self.base,
            terms: copy_terms(&self.terms, bounds, storage)?,
            owner: self.owner.clone(),
        })
    }

    /// The `(dimension node, exponent)` terms, strictly ascending by key.
    pub fn terms(&self) -> &[(NodeKey, Integer)] {
        &self.terms
    }

    /// The declaring owner, when the payload was read from a preimage.
    pub fn owner(&self) -> Option<&NodeOwner> {
        self.owner.as_ref()
    }

    /// Whether this is a base dimension.
    pub fn is_base(&self) -> bool {
        self.base
    }
}

/// A declared unit: its dimension, its conversion target and the exact
/// conversion `value_in_target = factor * value + offset`.
#[derive(Eq, PartialEq)]
pub struct UnitPayload {
    dimension: NodeKey,
    target: Option<NodeKey>,
    factor: Rational,
    offset: Rational,
    owner: Option<NodeOwner>,
}

impl DebugWith for UnitPayload {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            dimension,
            target,
            factor,
            offset,
            owner,
        } = self;
        f.debug_struct("UnitPayload")
            .field("dimension", &NodeKeyDebug(dimension, table))
            .field(
                "target",
                &target.as_ref().map(|key| NodeKeyDebug(key, table)),
            )
            .field("factor", &factor)
            .field("offset", &offset)
            .field("owner", &owner)
            .finish()
    }
}

impl std::fmt::Debug for UnitPayload {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl UnitPayload {
    /// A unit of `dimension` converting to `target` (`None` for a root unit)
    /// by `factor` and `offset`.
    pub fn new(
        dimension: NodeKey,
        target: Option<NodeKey>,
        factor: Rational,
        offset: Rational,
    ) -> Self {
        Self {
            dimension,
            target,
            factor,
            offset,
            owner: None,
        }
    }

    /// The payload of `preimage`, or `None` when a spelled rational is not a
    /// valid rational (a zero denominator).
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn of(
        preimage: &UnitPreimage,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        let (scale_n, scale_d) = preimage.scale();
        let (offset_n, offset_d) = preimage.offset();
        if scale_d.is_zero() || offset_d.is_zero() {
            return Ok(None);
        }
        let mut payload = Self::new(
            preimage.dimension().clone(),
            preimage.target().cloned(),
            Rational::from_parts(scale_n, scale_d, bounds, storage)?,
            Rational::from_parts(offset_n, offset_d, bounds, storage)?,
        );
        payload.owner = Some(preimage.owner().clone());
        Ok(Some(payload))
    }

    /// A copy whose factor and offset are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            dimension: self.dimension.clone(),
            target: self.target.clone(),
            factor: self.factor.checked_copy(bounds, storage)?,
            offset: self.offset.checked_copy(bounds, storage)?,
            owner: self.owner.clone(),
        })
    }

    /// The declaring owner, when the payload was read from a preimage.
    pub fn owner(&self) -> Option<&NodeOwner> {
        self.owner.as_ref()
    }

    /// The dimension node of the unit.
    pub fn dimension(&self) -> &NodeKey {
        &self.dimension
    }

    /// The unit node this unit converts to, or `None` for a root unit.
    pub fn target(&self) -> Option<&NodeKey> {
        self.target.as_ref()
    }

    /// The exact scale factor.
    pub fn factor(&self) -> &Rational {
        &self.factor
    }

    /// The exact offset.
    pub fn offset(&self) -> &Rational {
        &self.offset
    }
}

/// A dimension equivalence: the two related dimension nodes in ascending key
/// order and the root ratio stated for the first.
#[derive(Eq, PartialEq)]
pub struct DimensionEquivalencePayload {
    dimensions: [NodeKey; 2],
    scale: Rational,
}

impl DebugWith for DimensionEquivalencePayload {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { dimensions, scale } = self;
        f.debug_struct("DimensionEquivalencePayload")
            .field("dimensions", &NodeList(dimensions.iter(), table))
            .field("scale", &scale)
            .finish()
    }
}

impl std::fmt::Debug for DimensionEquivalencePayload {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl DimensionEquivalencePayload {
    /// An equivalence of `dimensions` with root `scale`.
    pub fn new(dimensions: [NodeKey; 2], scale: Rational) -> Self {
        Self { dimensions, scale }
    }

    /// The payload of `preimage`, its ratio reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn of(
        preimage: &DimensionEquivalencePreimage,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, Stop> {
        Ok(Self::new(
            preimage.dimensions(),
            preimage.root_scale().checked_copy(bounds, storage)?,
        ))
    }

    /// A copy whose ratio is reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self::new(
            self.dimensions.clone(),
            self.scale.checked_copy(bounds, storage)?,
        ))
    }

    /// The two dimension nodes, ascending.
    pub fn dimensions(&self) -> &[NodeKey; 2] {
        &self.dimensions
    }

    /// The root ratio stated for the first dimension.
    pub fn scale(&self) -> &Rational {
        &self.scale
    }
}
