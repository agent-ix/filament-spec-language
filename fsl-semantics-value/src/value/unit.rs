// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-142 dimension, unit and compound-unit preimages: the compile-side half
//! of the unit graph. The runtime half (`Dimension`, `Unit`, `UnitEdge`,
//! `UnitGraph`'s topology, `CompoundUnit`) is `filament_semantic_value::unit`
//! (ADR-011 §6.1 layer SV).
//!
//! Base dimensions and units are I04 nominal nodes keyed by the structural
//! [`NodeKey`] the check stage carries for each declaration; nothing here
//! hashes or recomputes a key. This module reads the preimage documents and
//! admits the nodes ([`admit_unit_graph`]): semantic well-formedness, graph
//! topology and the owner join. A node id spelled in a document is a
//! checked-package node id read into a [`NodeKey`].
//!
//! A compound-unit preimage's kernel [`UnitId`] ([`CompoundUnitPreimage::id`])
//! is `filament_semantic_value::unit::compound_unit_id` of its spelled terms.

use std::collections::{BTreeMap, BTreeSet};

use ix_trace_rs::implements;
use serde::Deserialize;

use super::semantic_node::{
    canonical_integer, is_qualified_name, refuse, NodeIdDocument, NodeOwner, NominalRefusal,
    OwnerSelection, RationalDocument,
};
use filament_exact::{
    evaluate_rational_arithmetic, Bounds, Integer, NodeKey, Outcome, Rational, RationalArithmetic,
    Stop, StorageBudget, UnitId,
};
use filament_semantic_value::semantic_node::{IdentityRefusal, SemanticGraphCause};
use filament_semantic_value::unit::{
    compound_unit_id, CompoundUnitCause, CompoundUnitError, DimensionNode, InvalidCompoundUnit,
    NominalDeclaration, UnitGraph, UnitNode,
};

const DIMENSION_VERSION_V1: &str = "filament.dimension-node/v1";
const DIMENSION_VERSION_V2: &str = "filament.dimension-node/v2";
const UNIT_VERSION: &str = "filament.unit-node/v1";
const COMPOUND_UNIT_VERSION: &str = "filament.value.compound-unit/v1";

// ---- dimensions --------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DimensionTermDocument {
    dimension_node_id: NodeIdDocument,
    exponent: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DimensionDocument {
    version: String,
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    base: Option<bool>,
    terms: Vec<DimensionTermDocument>,
}

/// Read schema terms: canonical node ids and integer spellings, in order.
/// `None` is a term that is not canonical; a [`Stop`] is never read as one.
fn read_terms<'a>(
    terms: impl IntoIterator<Item = (&'a NodeIdDocument, &'a str)>,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<(NodeKey, Integer)>>, Stop> {
    let mut read = Vec::new();
    for (id, exponent) in terms {
        let Some(key) = id.key(bounds, storage)? else {
            return Ok(None);
        };
        let Some(exponent) = canonical_integer(exponent, bounds, storage)? else {
            return Ok(None);
        };
        read.push((key, exponent));
    }
    Ok(Some(read))
}

/// A copy of `terms`, every exponent reserved against `storage`.
pub(crate) fn copy_terms(
    terms: &[(NodeKey, Integer)],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Vec<(NodeKey, Integer)>, Stop> {
    let mut copy = Vec::new();
    for (key, exponent) in terms {
        copy.push((key.clone(), exponent.checked_copy(bounds, storage)?));
    }
    Ok(copy)
}

/// A dimension preimage that satisfies its versioned input schema. In v1,
/// empty terms declare a base dimension. In v2, `base` keeps an empty derived
/// dimension distinct from a base dimension.
#[derive(Debug, Eq, PartialEq)]
pub struct DimensionPreimage {
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    base: bool,
    terms: Vec<(NodeKey, Integer)>,
}

impl DimensionPreimage {
    /// Read a preimage object; any schema violation is non-canonical.
    #[ix_trace_rs::string_edge]
    pub fn from_json(
        value: serde_json::Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let non_canonical =
            || NominalRefusal::from(refuse(SemanticGraphCause::NonCanonicalPreimage));
        let has_base_field = value
            .as_object()
            .is_some_and(|document| document.contains_key("base"));
        let document: DimensionDocument =
            serde_json::from_value(value).map_err(|_| non_canonical())?;
        let terms = read_terms(
            document
                .terms
                .iter()
                .map(|term| (&term.dimension_node_id, term.exponent.as_str())),
            bounds,
            storage,
        )?
        .ok_or_else(non_canonical)?;
        let base = match document.version.as_str() {
            DIMENSION_VERSION_V1 if !has_base_field => terms.is_empty(),
            DIMENSION_VERSION_V2 => document.base.ok_or_else(non_canonical)?,
            _ => return Err(non_canonical()),
        };
        if (base && !terms.is_empty())
            || !document.owner.is_well_formed()
            || !is_qualified_name(&document.qualified_declaration, bounds, storage)?
        {
            return Err(non_canonical());
        }
        Ok(Self {
            owner: document.owner,
            qualified_declaration: document.qualified_declaration,
            base,
            terms,
        })
    }

    /// Build a preimage, treating empty terms as a base dimension. `terms`
    /// name base dimensions by node key in ascending order, checked at
    /// [`admit_unit_graph`]. Use [`Self::new_derived`] when an empty normalized
    /// map belongs to a derived dimension.
    pub fn new(
        owner: NodeOwner,
        qualified_declaration: Vec<String>,
        terms: Vec<(NodeKey, Integer)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let base = terms.is_empty();
        Self::new_with_base(owner, qualified_declaration, terms, base, bounds, storage)
    }

    /// Build a derived-dimension preimage, including one with an empty
    /// normalized map. `terms` name base dimensions by node key in ascending
    /// order, checked at [`admit_unit_graph`].
    pub fn new_derived(
        owner: NodeOwner,
        qualified_declaration: Vec<String>,
        terms: Vec<(NodeKey, Integer)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        Self::new_with_base(owner, qualified_declaration, terms, false, bounds, storage)
    }

    fn new_with_base(
        owner: NodeOwner,
        qualified_declaration: Vec<String>,
        terms: Vec<(NodeKey, Integer)>,
        base: bool,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        if (base && !terms.is_empty())
            || !owner.is_well_formed()
            || !is_qualified_name(&qualified_declaration, bounds, storage)?
        {
            return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into());
        }
        Ok(Self {
            owner,
            qualified_declaration,
            base,
            terms,
        })
    }

    /// The owner projection.
    pub fn owner(&self) -> &NodeOwner {
        &self.owner
    }

    /// Qualified declaration name segments.
    pub fn qualified_declaration(&self) -> &[String] {
        &self.qualified_declaration
    }

    /// Retained `(base dimension, exponent)` terms, as spelled.
    pub fn terms(&self) -> &[(NodeKey, Integer)] {
        &self.terms
    }

    /// Whether this declares a base dimension.
    pub fn is_base(&self) -> bool {
        self.base
    }

    /// A copy whose exponents are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            owner: self.owner.clone(),
            qualified_declaration: self.qualified_declaration.clone(),
            base: self.base,
            terms: copy_terms(&self.terms, bounds, storage)?,
        })
    }
}

impl DimensionPreimage {
    /// The dimension's structural node key: its owner and qualified name.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn key(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<NodeKey, Stop> {
        self.owner.nominal_key(
            "dimension",
            &self.qualified_declaration,
            DIMENSION_ORDINAL,
            bounds,
            storage,
        )
    }

    /// The dimension's qualified name, which lowering builds its node from
    /// (FR-094).
    fn nominal_declaration(&self) -> NominalDeclaration {
        NominalDeclaration {
            qualified_declaration: self.qualified_declaration.clone(),
            ..NominalDeclaration::default()
        }
    }
}

// ---- dimension equivalences ---------------------------------------------------

/// A dimension equivalence (FR-091 "Dimension keys", FSpec FR-142 "Dimension
/// equivalence"): the two related dimension nodes in ascending structural key
/// order and the root ratio stated for the node listed first, so a pair
/// written in either order is one equivalence.
#[derive(Debug, Eq, PartialEq)]
pub struct DimensionEquivalencePreimage {
    owner: NodeOwner,
    dimensions: [NodeKey; 2],
    root_scale: Rational,
}

impl DimensionEquivalencePreimage {
    /// The preimage of `first ~ second` whose canonical root of `first` is
    /// `root_ratio` canonical roots of `second`. The nodes are put in
    /// ascending key order, the ratio inverted when that swaps them.
    /// `None` for two equal nodes or a ratio that is not positive, which
    /// the assembler refuses first.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    #[implements("FR-091-AC-68")]
    pub fn new(
        owner: NodeOwner,
        first: NodeKey,
        second: NodeKey,
        root_ratio: &Rational,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        if first == second
            || !owner.is_well_formed()
            || root_ratio.numerator().is_negative()
            || root_ratio.is_zero()
        {
            return Ok(None);
        }
        let (dimensions, root_scale) = if first < second {
            ([first, second], root_ratio.checked_copy(bounds, storage)?)
        } else {
            let one = Rational::from_parts(&Integer::one(), &Integer::one(), bounds, storage)?;
            let inverse = evaluate_rational_arithmetic(
                RationalArithmetic::Divide(&one, root_ratio),
                None,
                bounds,
                storage,
            );
            match inverse {
                Outcome::Completed(inverse) => ([second, first], inverse),
                Outcome::Stopped(stop) => return Err(stop),
            }
        };
        Ok(Some(Self {
            owner,
            dimensions,
            root_scale,
        }))
    }

    /// The two related dimension nodes, in ascending key order.
    pub fn dimensions(&self) -> [NodeKey; 2] {
        self.dimensions.clone()
    }

    /// One canonical root of the first node in canonical roots of the
    /// second.
    pub fn root_scale(&self) -> &Rational {
        &self.root_scale
    }

    /// A copy whose ratio is reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            owner: self.owner.clone(),
            dimensions: self.dimensions.clone(),
            root_scale: self.root_scale.checked_copy(bounds, storage)?,
        })
    }
}

// ---- units -------------------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct UnitDocument {
    version: String,
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    dimension_node_id: NodeIdDocument,
    // A required member whose value may be `null`: `Option` would also accept
    // an absent member, which the schema refuses.
    target_unit_node_id: serde_json::Value,
    scale: RationalDocument,
    offset: RationalDocument,
}

/// A spelled rational: exact numerator and positive denominator.
type SpelledRational = (Integer, Integer);

/// A `filament.unit-node/v1` preimage that satisfies the preimage schema.
#[derive(Debug, Eq, PartialEq)]
pub struct UnitPreimage {
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    dimension: NodeKey,
    target: Option<NodeKey>,
    scale: SpelledRational,
    offset: SpelledRational,
}

/// The ordinal of a dimension's key. Ordinal 0 stays with records, tuples
/// and enums, which a same-named dimension must not share a key with.
pub(crate) const DIMENSION_ORDINAL: u64 = 1;
/// The ordinal of a unit's key: the one after the same-named dimension's.
pub(crate) const UNIT_ORDINAL: u64 = DIMENSION_ORDINAL + 1;

impl UnitPreimage {
    /// Build a preimage from its parts, applying the schema checks
    /// [`Self::from_json`] applies (`NonCanonicalPreimage`). The `(scale,
    /// offset)` pair are `Rational`s, so they are reduced with a positive
    /// denominator; `target` is `None` for a canonical root.
    pub fn new(
        owner: NodeOwner,
        qualified_declaration: Vec<String>,
        dimension: NodeKey,
        target: Option<NodeKey>,
        (scale, offset): (&Rational, &Rational),
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        if !owner.is_well_formed() || !is_qualified_name(&qualified_declaration, bounds, storage)? {
            return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into());
        }
        let parts = |value: &Rational| -> Result<SpelledRational, Stop> {
            Ok((
                value.numerator().checked_copy(bounds, storage)?,
                value.denominator().checked_copy(bounds, storage)?,
            ))
        };
        Ok(Self {
            owner,
            qualified_declaration,
            dimension,
            target,
            scale: parts(scale)?,
            offset: parts(offset)?,
        })
    }

    /// Read a preimage object; any schema violation is non-canonical.
    #[ix_trace_rs::string_edge]
    pub fn from_json(
        value: serde_json::Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let non_canonical = NominalRefusal::from(refuse(SemanticGraphCause::NonCanonicalPreimage));
        let document: UnitDocument =
            serde_json::from_value(value).map_err(|_| non_canonical.clone())?;
        let target = match document.target_unit_node_id {
            serde_json::Value::Null => None,
            reference => {
                let id = serde_json::from_value::<NodeIdDocument>(reference)
                    .map_err(|_| non_canonical.clone())?;
                Some(
                    id.key(bounds, storage)?
                        .ok_or_else(|| non_canonical.clone())?,
                )
            }
        };
        let well_formed = document.version == UNIT_VERSION
            && document.owner.is_well_formed()
            && is_qualified_name(&document.qualified_declaration, bounds, storage)?;
        match (
            document.dimension_node_id.key(bounds, storage)?,
            document.scale.parts(bounds, storage)?,
            document.offset.parts(bounds, storage)?,
        ) {
            (Some(dimension), Some(scale), Some(offset)) if well_formed => Ok(Self {
                owner: document.owner,
                qualified_declaration: document.qualified_declaration,
                dimension,
                target,
                scale,
                offset,
            }),
            _ => Err(non_canonical),
        }
    }

    /// The owner projection.
    pub fn owner(&self) -> &NodeOwner {
        &self.owner
    }

    /// Qualified declaration name segments.
    pub fn qualified_declaration(&self) -> &[String] {
        &self.qualified_declaration
    }

    /// The unit's dimension node id, as read.
    pub fn dimension(&self) -> &NodeKey {
        &self.dimension
    }

    /// The target unit node id as read, or `None` for a canonical root.
    pub fn target(&self) -> Option<&NodeKey> {
        self.target.as_ref()
    }

    /// The edge's scale as spelled: `(numerator, denominator)`.
    pub fn scale(&self) -> (&Integer, &Integer) {
        (&self.scale.0, &self.scale.1)
    }

    /// The edge's offset as spelled: `(numerator, denominator)`.
    pub fn offset(&self) -> (&Integer, &Integer) {
        (&self.offset.0, &self.offset.1)
    }

    /// The unit's qualified name, which lowering builds its node from
    /// (FR-094).
    fn nominal_declaration(&self) -> NominalDeclaration {
        NominalDeclaration {
            qualified_declaration: self.qualified_declaration.clone(),
            ..NominalDeclaration::default()
        }
    }
}

impl UnitPreimage {
    /// A copy whose scale and offset are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        let parts = |(numerator, denominator): &SpelledRational| -> Result<SpelledRational, Stop> {
            Ok((
                numerator.checked_copy(bounds, storage)?,
                denominator.checked_copy(bounds, storage)?,
            ))
        };
        Ok(Self {
            owner: self.owner.clone(),
            qualified_declaration: self.qualified_declaration.clone(),
            dimension: self.dimension.clone(),
            target: self.target.clone(),
            scale: parts(&self.scale)?,
            offset: parts(&self.offset)?,
        })
    }

    /// The unit's structural node key: its owner and qualified name.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn key(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<NodeKey, Stop> {
        // A unit shares package and path with a same-named dimension; the
        // ordinal keeps the two ids distinct.
        self.owner.nominal_key(
            "unit",
            &self.qualified_declaration,
            UNIT_ORDINAL,
            bounds,
            storage,
        )
    }

    /// Refuse an unreduced rational, then a zero scale or a non-identity root
    /// ([`UnitNode::checked`]). The node keeps `declaration`.
    fn check_semantics(
        &self,
        declaration: NominalDeclaration,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<UnitNode, NominalRefusal> {
        let reduced =
            |(numerator, denominator): &SpelledRational| -> Result<Rational, NominalRefusal> {
                let unreduced =
                    || NominalRefusal::from(refuse(SemanticGraphCause::UnreducedRational));
                if denominator.is_zero() {
                    return Err(unreduced());
                }
                let value = Rational::from_parts(numerator, denominator, bounds, storage)?;
                if value.numerator() == numerator && value.denominator() == denominator {
                    Ok(value)
                } else {
                    Err(unreduced())
                }
            };
        let (scale, offset) = (reduced(&self.scale)?, reduced(&self.offset)?);
        UnitNode::checked(
            self.dimension.clone(),
            self.target.clone(),
            scale,
            offset,
            declaration,
        )
        .map_err(|cause| refuse(cause).into())
    }
}

// ---- admission ---------------------------------------------------------------

/// Admit dimension and unit nodes keyed by the paired structural keys.
///
/// Each node is first checked for semantic well-formedness and the node set
/// for repeated keys. The graph, referenced by key, is then checked for
/// unknown or derived dimension terms, unknown dimensions, unknown and
/// cross-dimension targets, per-dimension root count and target cycles
/// ([`UnitGraph::from_checked_nodes`]). Each supplied key must equal its
/// preimage's structural [`DimensionPreimage::key`] or [`UnitPreimage::key`],
/// else the refusal is `StaleKey`. Finally every owner must join the
/// selection. Every refusal is `invalid_semantic_graph`; the typed cause names
/// the first failed check.
pub fn admit_unit_graph(
    dimensions: impl IntoIterator<Item = (DimensionPreimage, NodeKey)>,
    units: impl IntoIterator<Item = (UnitPreimage, NodeKey)>,
    owners: &OwnerSelection,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<UnitGraph, NominalRefusal> {
    let mut owners_seen = Vec::new();
    let mut keys = BTreeSet::new();
    let mut admitted_dimensions = BTreeMap::new();
    for (preimage, key) in dimensions {
        let terms = copy_terms(&preimage.terms, bounds, storage)?;
        let node = if preimage.is_base() {
            DimensionNode::checked(terms, preimage.nominal_declaration())
        } else {
            DimensionNode::checked_derived(terms, preimage.nominal_declaration())
        }
        .map_err(refuse)?;
        if !is_key(preimage.key(bounds, storage), &key)? {
            return Err(refuse(SemanticGraphCause::StaleKey).into());
        }
        if !keys.insert(key.clone()) {
            return Err(refuse(SemanticGraphCause::DuplicateNode).into());
        }
        owners_seen.push(preimage.owner);
        admitted_dimensions.insert(key, node);
    }
    let mut admitted_units = BTreeMap::new();
    for (preimage, key) in units {
        let node = preimage.check_semantics(preimage.nominal_declaration(), bounds, storage)?;
        if !is_key(preimage.key(bounds, storage), &key)? {
            return Err(refuse(SemanticGraphCause::StaleKey).into());
        }
        if !keys.insert(key.clone()) {
            return Err(refuse(SemanticGraphCause::DuplicateNode).into());
        }
        owners_seen.push(preimage.owner);
        admitted_units.insert(key, node);
    }
    let graph =
        UnitGraph::from_checked_nodes(&admitted_dimensions, &admitted_units, bounds, storage)?;
    if owners_seen.iter().any(|owner| !owners.contains(owner)) {
        return Err(refuse(SemanticGraphCause::OwnerNotSelected).into());
    }
    Ok(graph)
}

/// Whether the key a preimage builds is `supplied`. A key the preimage cannot
/// build is a stale key; a kernel stop other than a refused identity is not.
fn is_key(built: Result<NodeKey, Stop>, supplied: &NodeKey) -> Result<bool, Stop> {
    match built {
        Ok(built) => Ok(&built == supplied),
        Err(Stop::Semantic(_)) => Ok(false),
        Err(stop) => Err(stop),
    }
}

// ---- compound units ----------------------------------------------------------

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CompoundTermDocument {
    unit_node_id: NodeIdDocument,
    exponent: String,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct CompoundDocument {
    version: String,
    terms: Vec<CompoundTermDocument>,
}

/// A schema-valid `filament.value.compound-unit/v1` preimage, as spelled.
#[derive(Debug, Eq, PartialEq)]
pub struct CompoundUnitPreimage {
    terms: Vec<(NodeKey, Integer)>,
}

impl CompoundUnitPreimage {
    /// Read a preimage object; any schema violation is non-canonical.
    #[ix_trace_rs::string_edge]
    pub fn from_json(
        value: serde_json::Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, CompoundUnitError> {
        let non_canonical = InvalidCompoundUnit {
            cause: CompoundUnitCause::NonCanonicalPreimage,
        };
        let document: CompoundDocument =
            serde_json::from_value(value).map_err(|_| non_canonical)?;
        let terms = read_terms(
            document
                .terms
                .iter()
                .map(|term| (&term.unit_node_id, term.exponent.as_str())),
            bounds,
            storage,
        )?
        .filter(|_| document.version == COMPOUND_UNIT_VERSION)
        .ok_or(non_canonical)?;
        Ok(Self { terms })
    }

    /// The spelled `(unit node id, exponent)` terms, for
    /// [`UnitGraph::compound_unit`].
    pub fn terms(&self) -> &[(NodeKey, Integer)] {
        &self.terms
    }

    /// The compound-arm [`UnitId`] of exactly these spelled terms
    /// ([`compound_unit_id`]), its canonical encoding bounded by `limits`.
    ///
    /// # Errors
    ///
    /// The inner [`IdentityRefusal`] when the encoding would exceed `limits`;
    /// the outer kernel [`Stop`] for cancellation, a limit or storage.
    pub fn id(
        &self,
        limits: filament_canonical::Limits,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<UnitId, IdentityRefusal>, Stop> {
        compound_unit_id(
            self.terms.iter().map(|(id, exponent)| (id, exponent)),
            limits,
            bounds,
            storage,
        )
    }

    /// A copy whose exponents are reserved against `storage`.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub fn checked_copy(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<Self, Stop> {
        Ok(Self {
            terms: copy_terms(&self.terms, bounds, storage)?,
        })
    }
}
