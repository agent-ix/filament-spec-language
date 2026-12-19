// SPDX-License-Identifier: AGPL-3.0-or-later
//! I04 nominal semantic-node declarations shared by enum, dimension and unit
//! nodes (ADR-011 §6.2: layer 3 `semantic_value`).
//!
//! A node key is the structural [`NodeKey`] the check stage carries for the
//! declaration; nothing here hashes or recomputes one. This module owns the
//! owner projection and the reader for a node id spelled in a document: a
//! checked-package node id `{package, path, ordinal}` whose path segments are
//! names or nested node ids ([`NodeIdDocument::key`]).

use std::collections::BTreeSet;

use serde::Deserialize;

use crate::value::node_path;
use filament_exact::{Bounds, Integer, InvalidNodeKey, NodeKey, SemanticStop, Stop, StorageBudget};
use filament_semantic_value::semantic_node::{InvalidSemanticGraph, SemanticGraphCause};

/// The stable subject projection of the exact admitted owner of a nominal
/// declaration.
#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[serde(tag = "kind", rename_all = "snake_case")]
pub enum NodeOwner {
    /// An exact admitted source.
    Source(OwnerSubject),
    /// An exact DefinitionRef.
    Definition(OwnerSubject),
    /// An exact model-selected declaration.
    Model(ModelSubject),
}

/// Authority and identity of a source or definition owner.
#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
pub struct OwnerSubject {
    /// Nonempty authority.
    pub authority: String,
    /// Nonempty identity.
    pub identity: String,
    /// The nonempty name of the package whose nodes this owner mints; it is
    /// the package component of every node key under the owner.
    pub package_name: String,
}

impl OwnerSubject {
    /// An owner subject of `authority` and `identity` minting nodes in
    /// package `package_name`.
    pub fn new(
        authority: impl Into<String>,
        identity: impl Into<String>,
        package_name: impl Into<String>,
    ) -> Self {
        Self {
            authority: authority.into(),
            identity: identity.into(),
            package_name: package_name.into(),
        }
    }
}

/// Identity and node of a model owner.
#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd)]
#[serde(deny_unknown_fields)]
pub struct ModelSubject {
    /// The domain package identity.
    pub identity: String,
    /// The IR node identity.
    pub node: String,
}

impl NodeOwner {
    /// The structural key of the declaration `path` under this owner: the
    /// owner supplies the package and the leading path segments, the
    /// declaration path follows, and the ordinal is 0. A source or
    /// definition owner is package `package_name` with path `path`; a model
    /// owner is package `identity` with path `[node, ..path]`. The owner's strings are never parsed or hashed.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn declaration_key(
        &self,
        path: &[String],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, Stop> {
        self.declaration_key_at(path, 0, bounds, storage)
    }

    /// [`Self::declaration_key`] with an explicit producer `ordinal`, which
    /// separates declarations of different kinds that share one package and
    /// declaration path (FR-322: the ordinal is unique among nodes sharing
    /// both).
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn declaration_key_at(
        &self,
        path: &[String],
        ordinal: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, Stop> {
        let (package, prefix): (&String, Option<&str>) = match self {
            Self::Source(subject) | Self::Definition(subject) => (&subject.package_name, None),
            Self::Model(subject) => (&subject.identity, Some(subject.node.as_str())),
        };
        node_path::node_key(
            package,
            node_path::prefixed_declared_path(prefix, path, bounds)?,
            ordinal,
            bounds,
            storage,
        )
    }

    /// The structural key of a `scalar_type` nominal node of `form`
    /// (`dimension` or `unit`) declared as `path`: a source or definition
    /// owner keys it as [`Self::declaration_key_at`] does; a model owner
    /// keys it as every node without a `declaration`, package `identity`,
    /// path `["scalar_type", form, node]` and ordinal 0 (FR-322 "Nominal
    /// nodes", the `node` opaque and never split).
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn nominal_key(
        &self,
        form: &str,
        path: &[String],
        ordinal: u64,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, Stop> {
        let Self::Model(subject) = self else {
            return self.declaration_key_at(path, ordinal, bounds, storage);
        };
        node_path::node_key(
            &subject.identity,
            node_path::model_declaration_path("scalar_type", form, &subject.node, bounds)?,
            0,
            bounds,
            storage,
        )
    }

    /// The structural key of a model-owned declaration of `form`
    /// (`record_value_type` or `variant_type`): package `identity`, path
    /// `["model", form, node, ..path]`, ordinal 0, the IR `declaration_id`
    /// shape.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built, or when this is not a
    /// model owner (the stop is then `EmptyPackage`: no model package).
    pub fn model_declaration_key(
        &self,
        form: &str,
        path: &[String],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, Stop> {
        let Self::Model(subject) = self else {
            return Err(node_path::node_stop(InvalidNodeKey::EmptyPackage));
        };
        node_path::node_key(
            &subject.identity,
            node_path::model_member_path(form, &subject.node, path, bounds)?,
            0,
            bounds,
            storage,
        )
    }

    /// The structural handle of the record or tuple `name` declared under
    /// this owner, which `ValueType::Composite` carries before lowering.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn declared_type_handle(
        &self,
        name: &str,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<NodeKey, Stop> {
        self.declaration_key(&[name.to_owned()], bounds, storage)
    }

    pub(crate) fn is_well_formed(&self) -> bool {
        match self {
            Self::Source(subject) | Self::Definition(subject) => {
                !subject.authority.is_empty()
                    && !subject.identity.is_empty()
                    && !subject.package_name.is_empty()
            }
            Self::Model(subject) => !subject.identity.is_empty() && !subject.node.is_empty(),
        }
    }
}

/// The owners the package's lock selection admits; a declaration owner must
/// join this set.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct OwnerSelection(BTreeSet<NodeOwner>);

impl OwnerSelection {
    /// Select exactly `owners`.
    pub fn new(owners: impl IntoIterator<Item = NodeOwner>) -> Self {
        Self(owners.into_iter().collect())
    }

    /// Whether `owner` joins the selection.
    pub fn contains(&self, owner: &NodeOwner) -> bool {
        self.0.contains(owner)
    }
}

pub(crate) fn refuse(cause: SemanticGraphCause) -> InvalidSemanticGraph {
    InvalidSemanticGraph { cause }
}

/// A checked-package node id as a document spells it:
/// `{"package", "path": [name | nested node id, ...], "ordinal"}`. Kept as
/// parsed JSON and read by [`Self::key`], which walks nested ids with an
/// explicit stack, never recursion.
#[derive(Deserialize)]
#[serde(transparent)]
pub(crate) struct NodeIdDocument(serde_json::Value);

impl NodeIdDocument {
    /// The structural key this document spells, or `None` for a shape or
    /// nesting that is not a valid node identity, through the shared
    /// `fsl_foundation::node_wire` codec.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage: a stop is
    /// never read as a malformed document.
    pub(crate) fn key(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<NodeKey>, Stop> {
        match fsl_foundation::node_wire::node_key_from_json(&self.0, bounds, storage) {
            Ok(key) => Ok(Some(key)),
            Err(Stop::Semantic(SemanticStop::NodeWire(_) | SemanticStop::NodeKey(_))) => Ok(None),
            Err(stop) => Err(stop),
        }
    }
}

/// A schema `Rational`: canonical integer numerator and positive denominator
/// spellings.
#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
pub(crate) struct RationalDocument {
    numerator: String,
    denominator: String,
}

impl RationalDocument {
    /// The exact spelled parts, or `None` for a non-canonical spelling.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] for cancellation, a limit or storage.
    pub(crate) fn parts(
        &self,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<(Integer, Integer)>, Stop> {
        let Some(numerator) = canonical_integer(&self.numerator, bounds, storage)? else {
            return Ok(None);
        };
        let Some(denominator) = canonical_integer(&self.denominator, bounds, storage)? else {
            return Ok(None);
        };
        Ok((!denominator.is_zero() && !denominator.is_negative())
            .then_some((numerator, denominator)))
    }
}

/// The integer a canonical spelling names, or `None` for any other spelling.
pub(crate) fn canonical_integer(
    spelling: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Integer>, Stop> {
    match Integer::parse_canonical(spelling, bounds, storage) {
        Ok(integer) => Ok(Some(integer)),
        Err(Stop::Semantic(SemanticStop::IntegerSpelling)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// A schema `QualifiedName`: one or more identifiers.
///
/// # Errors
///
/// The kernel [`Stop`] for cancellation, a limit or storage.
pub fn is_qualified_name(
    segments: &[String],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<bool, Stop> {
    if segments.is_empty() {
        return Ok(false);
    }
    for segment in segments {
        if !filament_exact::is_identifier(segment, bounds, storage)? {
            return Ok(false);
        }
    }
    Ok(true)
}

/// Why a nominal declaration was refused: an `invalid_semantic_graph` refusal,
/// or the kernel stop (cancellation, a limit or storage) it reached. A stop is
/// never a malformed preimage.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
pub enum NominalRefusal {
    /// The preimage or its graph is invalid.
    #[error(transparent)]
    Graph(#[from] InvalidSemanticGraph),
    /// The bounded kernel stopped the admission.
    #[error("stopped: {0:?}")]
    Stopped(Stop),
}

impl From<Stop> for NominalRefusal {
    fn from(stop: Stop) -> Self {
        Self::Stopped(stop)
    }
}

impl From<filament_semantic_value::unit::UnitGraphError> for NominalRefusal {
    fn from(error: filament_semantic_value::unit::UnitGraphError) -> Self {
        match error {
            filament_semantic_value::unit::UnitGraphError::Invalid(invalid) => Self::Graph(invalid),
            filament_semantic_value::unit::UnitGraphError::Stopped(stop) => Self::Stopped(stop),
        }
    }
}
