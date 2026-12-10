// SPDX-License-Identifier: AGPL-3.0-or-later
//! Identity vocabulary shared by value and checked model data.

use filament_canonical::FixedShape;
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};
use filament_exact::NodeKey;
use serde::Serialize;

use crate::value::semantic_node::{NodeOwner, OwnerSubject};

/// The owner of a declared node (ADR-013 O-04): the declaring source unit's
/// `SourceOwner{kind: "source", authority, identity}`, a required E3 input
/// (FR-091). A builtin or anonymous node carries none.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
pub struct SourceOwner {
    authority: String,
    identity: String,
    kind: SourceOwnerKind,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(rename_all = "snake_case")]
enum SourceOwnerKind {
    Source,
}

/// Why a [`SourceOwner`] cannot be formed: FSpec's `SourceOwner` members
/// are `Nonempty`.
#[derive(Clone, Copy, Debug, Eq, PartialEq, thiserror::Error)]
pub enum InvalidSourceOwner {
    /// `authority` is empty.
    #[error("the source owner's authority is empty")]
    EmptyAuthority,
    /// `identity` is empty.
    #[error("the source owner's identity is empty")]
    EmptyIdentity,
}

/// FR-001: a unit's owner is the authority and identity of the
/// `RawSourceRef` it was admitted under. A `RawSourceRef`'s members are
/// non-empty, so this cannot fail.
impl From<&fsl_foundation::source::provenance::RawSourceRef> for SourceOwner {
    fn from(source: &fsl_foundation::source::provenance::RawSourceRef) -> Self {
        Self {
            authority: source.authority().to_owned(),
            identity: source.identity().to_owned(),
            kind: SourceOwnerKind::Source,
        }
    }
}

impl SourceOwner {
    /// The source owner `{kind: "source", authority, identity}`.
    pub fn new(
        authority: impl Into<String>,
        identity: impl Into<String>,
    ) -> Result<Self, InvalidSourceOwner> {
        let authority = authority.into();
        let identity = identity.into();
        if authority.is_empty() {
            return Err(InvalidSourceOwner::EmptyAuthority);
        }
        if identity.is_empty() {
            return Err(InvalidSourceOwner::EmptyIdentity);
        }
        Ok(Self {
            authority,
            identity,
            kind: SourceOwnerKind::Source,
        })
    }

    /// This owner as the nominal source descriptor `{kind: "source", authority,
    /// identity}` owner subject (FR-091 "Enum declarations").
    /// Bind this source owner to a package for checked model admission.
    pub fn node_owner(&self, package_name: &str) -> NodeOwner {
        NodeOwner::Source(OwnerSubject {
            authority: self.authority.clone(),
            identity: self.identity.clone(),
            package_name: package_name.to_owned(),
        })
    }

    /// The owner's authority.
    pub fn authority(&self) -> &str {
        &self.authority
    }

    /// The owner's identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// The owner of a model-owned node (FR-094, ADR-013 O-04, C-02): FSpec's
/// content-only `ModelOwner{kind: "model", identity, node}`. `identity` is
/// the declaring domain package's `DomainPackageRef` identity; `node` is the
/// declaration's IR node identity. The owner carries no version, and the
/// source `model` selects the package by identity alone, so
/// a change of the domain package that leaves a node's content unchanged keys
/// the same node.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
pub struct ModelOwner {
    identity: String,
    kind: ModelOwnerKind,
    node: String,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(rename_all = "snake_case")]
enum ModelOwnerKind {
    Model,
}

/// Why a [`ModelOwner`] cannot be formed: FSpec's `ModelOwner` members are
/// `Nonempty`.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq, thiserror::Error)]
pub enum InvalidModelOwner {
    /// `identity` is empty.
    #[error("the model owner's identity is empty")]
    EmptyIdentity,
    /// `node` is empty.
    #[error("the model owner's node is empty")]
    EmptyNode,
}

impl ModelOwner {
    /// The model owner `{kind: "model", identity, node}`.
    pub fn new(
        identity: impl Into<String>,
        node: impl Into<String>,
    ) -> Result<Self, InvalidModelOwner> {
        let identity = identity.into();
        let node = node.into();
        if identity.is_empty() {
            return Err(InvalidModelOwner::EmptyIdentity);
        }
        if node.is_empty() {
            return Err(InvalidModelOwner::EmptyNode);
        }
        Ok(Self {
            identity,
            kind: ModelOwnerKind::Model,
            node,
        })
    }

    /// The declaring domain package's identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The declaration's IR node identity.
    pub fn node(&self) -> &str {
        &self.node
    }
}

/// The owner of a selected model package's `model_root` node (FSpec FR-322
/// `ModelRootOwner`): the selected package's identity, never a declaration
/// or an alias.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
pub struct ModelRootOwner {
    identity: String,
    kind: ModelRootOwnerKind,
}

#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(rename_all = "snake_case")]
enum ModelRootOwnerKind {
    ModelRoot,
}

impl ModelRootOwner {
    /// The root owner `{kind: "model_root", identity}`.
    pub fn new(identity: impl Into<String>) -> Result<Self, InvalidModelOwner> {
        let identity = identity.into();
        if identity.is_empty() {
            return Err(InvalidModelOwner::EmptyIdentity);
        }
        Ok(Self {
            identity,
            kind: ModelRootOwnerKind::ModelRoot,
        })
    }

    /// The selected package's identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// A structural node's `owner` (FR-092, FR-094): a source-declared node's
/// [`SourceOwner`] or a model-owned node's [`ModelOwner`]. Serialized as the
/// owner itself; its `kind` member tells the two apart.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[serde(untagged)]
pub enum Owner {
    /// A node declared by an FSL source unit.
    Source(SourceOwner),
    /// A node standing for a domain package's declaration or clause.
    Model(ModelOwner),
    /// A selected model package's root node.
    ModelRoot(ModelRootOwner),
}

/// A local draft handle; its value never reaches a checked package.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PlaceholderId(pub(crate) usize);

impl PlaceholderId {
    /// Construct a pending identity handle for checker-side resolution.
    pub const fn new(value: usize) -> Self {
        Self(value)
    }
}

/// A node reference during lowering. The pending form must be resolved to
/// an admitted structural identity before the body crosses a wire boundary.
#[derive(Clone, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum NodeRef {
    /// A source-supplied or producer-assigned structural node identity.
    Admitted(NodeKey),
    /// A local group member whose structural identity is not yet assigned.
    Pending(PlaceholderId),
}

impl DebugWith for NodeRef {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Admitted(node) => f
                .debug_tuple("Admitted")
                .field(&NodeKeyDebug(node, table))
                .finish(),
            Self::Pending(id) => f.debug_tuple("Pending").field(id).finish(),
        }
    }
}

impl std::fmt::Debug for NodeRef {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl From<NodeKey> for NodeRef {
    fn from(node: NodeKey) -> Self {
        Self::Admitted(node)
    }
}

impl NodeRef {
    /// Borrow the admitted node identity after placeholder resolution.
    pub fn admitted(&self) -> Option<&NodeKey> {
        match self {
            Self::Admitted(node) => Some(node),
            Self::Pending(_) => None,
        }
    }

}

/// The checked semantic graph's closed `node_tag` vocabulary.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize, FixedShape)]
#[cfg_attr(test, derive(serde::Deserialize))]
#[serde(rename_all = "snake_case")]
pub enum NodeTag {
    /// `scalar_type`.
    ScalarType,
    /// `composite_type`.
    CompositeType,
    /// `bounded_domain`.
    BoundedDomain,
    /// `value`.
    Value,
    /// `expression`.
    Expression,
    /// `function`.
    Function,
    /// `model`.
    Model,
    /// `relation`.
    Relation,
    /// `state`.
    State,
    /// `temporal`.
    Temporal,
    /// `protocol`.
    Protocol,
    /// `claim`.
    Claim,
    /// `correspondence`.
    Correspondence,
    /// `hybrid`: a hybrid model, mode or transition (FSpec FR-481).
    Hybrid,
    /// `timed_model`: a timed model's `clock_place` template, which a
    /// `presence_read` over the place references (FSpec FR-322
    /// "Presence").
    TimedModel,
    /// `extension`: a declaration form of a selected extension (FSpec
    /// FR-469), the one tag every extension's forms share.
    Extension,
}

impl NodeTag {
    /// Every node tag, the checked package's core node kinds.
    pub const ALL: [Self; 16] = [
        Self::ScalarType,
        Self::CompositeType,
        Self::BoundedDomain,
        Self::Value,
        Self::Expression,
        Self::Function,
        Self::Model,
        Self::Relation,
        Self::State,
        Self::Temporal,
        Self::Protocol,
        Self::Claim,
        Self::Correspondence,
        Self::Hybrid,
        Self::TimedModel,
        Self::Extension,
    ];

    /// The closed v2 node tag spelling used as a derived path segment.
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::ScalarType => "scalar_type",
            Self::CompositeType => "composite_type",
            Self::BoundedDomain => "bounded_domain",
            Self::Value => "value",
            Self::Expression => "expression",
            Self::Function => "function",
            Self::Model => "model",
            Self::Relation => "relation",
            Self::State => "state",
            Self::Temporal => "temporal",
            Self::Protocol => "protocol",
            Self::Claim => "claim",
            Self::Correspondence => "correspondence",
            Self::Hybrid => "hybrid",
            Self::TimedModel => "timed_model",
            Self::Extension => "extension",
        }
    }
}

