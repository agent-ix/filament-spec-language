// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-141 declaration-qualified enumerations and their I04 nominal node
//! identities.
//!
//! A declaration's node key and a member's node key are the structural
//! [`NodeKey`]s the check stage carries; nothing here hashes or recomputes
//! one. Admission checks semantic well-formedness and the owner join, and a
//! member preimage's `declaration_node_id` must be the admitted
//! declaration's own key.
//!
//! The runtime half -- the structural [`EnumDeclaration`], [`EnumValue`],
//! the member index and the FR-141 comparison -- is
//! `filament_semantic_value::enumeration` (ADR-011 §6.1 layer SV).
//! [`AdmittedEnumDeclaration`] pairs that declaration with the owner and
//! qualified name it was admitted with.

use serde::Deserialize;

use super::semantic_node::{
    is_qualified_name, refuse, NodeIdDocument, NodeOwner, NominalRefusal, OwnerSelection,
};
use crate::value::node_path;
use filament_exact::{is_identifier, Bounds, NodeKey, Stop, StorageBudget, VariantId};
use filament_semantic_value::enumeration::{is_member_list, EnumDeclaration, EnumValue};
use filament_semantic_value::semantic_node::SemanticGraphCause;

const DECLARATION_VERSION: &str = "filament.enum-declaration-node/v1";
const MEMBER_VERSION: &str = "filament.enum-member-node/v1";

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct DeclarationDocument {
    version: String,
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    ordered: bool,
    members: Vec<String>,
}

#[derive(Deserialize)]
#[serde(deny_unknown_fields)]
struct MemberDocument {
    version: String,
    declaration_node_id: NodeIdDocument,
    case: String,
}

/// A `filament.enum-declaration-node/v1` preimage that satisfies the preimage
/// schema.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumDeclarationPreimage {
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
    ordered: bool,
    members: Vec<String>,
}

impl EnumDeclarationPreimage {
    /// Read a preimage object; any schema violation is non-canonical.
    #[ix_trace_rs::string_edge]
    pub fn from_json(
        value: serde_json::Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let document: DeclarationDocument = serde_json::from_value(value)
            .map_err(|_| refuse(SemanticGraphCause::NonCanonicalPreimage))?;
        let well_formed = document.version == DECLARATION_VERSION
            && document.owner.is_well_formed()
            && is_qualified_name(&document.qualified_declaration, bounds, storage)?
            && is_member_list(&document.members, bounds, storage)?;
        if !well_formed {
            return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into());
        }
        Ok(Self {
            owner: document.owner,
            qualified_declaration: document.qualified_declaration,
            ordered: document.ordered,
            members: document.members,
        })
    }

    /// Build a preimage from its parts. It applies the schema checks
    /// [`Self::from_json`] applies and refuses with `NonCanonicalPreimage`:
    /// the members are nonempty, distinct identifiers, and the owner and
    /// the qualified name are well formed. Member order is the caller's:
    /// declaration order for an `ordered enum`, sorted otherwise (FR-141).
    pub fn new(
        owner: NodeOwner,
        qualified_declaration: Vec<String>,
        ordered: bool,
        members: Vec<String>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let well_formed = owner.is_well_formed()
            && is_qualified_name(&qualified_declaration, bounds, storage)?
            && is_member_list(&members, bounds, storage)?;
        if !well_formed {
            return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into());
        }
        Ok(Self {
            owner,
            qualified_declaration,
            ordered,
            members,
        })
    }

    /// The declaration's structural node key: its owner and qualified name.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn key(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<NodeKey, Stop> {
        self.owner
            .declaration_key(&self.qualified_declaration, bounds, storage)
    }

    /// The owner projection.
    pub fn owner(&self) -> &NodeOwner {
        &self.owner
    }

    /// Qualified declaration name segments.
    pub fn qualified_declaration(&self) -> &[String] {
        &self.qualified_declaration
    }

    /// Whether the declaration selects ordered semantics.
    pub fn is_ordered(&self) -> bool {
        self.ordered
    }

    /// Declaration-ordered (or case-sorted, if unordered) member cases.
    pub fn members(&self) -> &[String] {
        &self.members
    }
}

/// A `filament.enum-member-node/v1` preimage that satisfies the preimage schema.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct EnumMemberPreimage {
    declaration: NodeKey,
    case: String,
}

impl EnumMemberPreimage {
    /// Read a preimage object; any schema violation is non-canonical.
    #[ix_trace_rs::string_edge]
    pub fn from_json(
        value: serde_json::Value,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let document: MemberDocument = serde_json::from_value(value)
            .map_err(|_| refuse(SemanticGraphCause::NonCanonicalPreimage))?;
        let declaration = document.declaration_node_id.key(bounds, storage)?;
        let declaration = match declaration {
            Some(declaration)
                if document.version == MEMBER_VERSION
                    && is_identifier(&document.case, bounds, storage)? =>
            {
                declaration
            }
            _ => return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into()),
        };
        Ok(Self {
            declaration,
            case: document.case,
        })
    }

    /// Build a preimage from its parts: the case of the enum declaration
    /// keyed by `declaration`. It applies the schema check
    /// [`Self::from_json`] applies to the case and refuses with
    /// `NonCanonicalPreimage`.
    pub fn new(
        declaration: NodeKey,
        case: impl Into<String>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let case = case.into();
        if !is_identifier(&case, bounds, storage)? {
            return Err(refuse(SemanticGraphCause::NonCanonicalPreimage).into());
        }
        Ok(Self { declaration, case })
    }

    /// The member's structural node key (FR-322, a derived node): the
    /// declaration's package, the path `["value", "enum_value", <declaration
    /// node>, <case>]` and ordinal 0.
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when the key cannot be built.
    pub fn key(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<NodeKey, Stop> {
        enum_value_key(&self.declaration, &self.case, bounds, storage)
    }

    /// The referenced declaration node id, as read.
    pub fn declaration(&self) -> &NodeKey {
        &self.declaration
    }

    /// The member case name.
    pub fn case(&self) -> &str {
        &self.case
    }
}

/// An admitted enum declaration node: the runtime [`EnumDeclaration`]
/// (key, ordering, members) together with the rest of its declaration
/// (owner and qualified name). The members are held
/// once, by the runtime declaration.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct AdmittedEnumDeclaration {
    declaration: EnumDeclaration,
    owner: NodeOwner,
    qualified_declaration: Vec<String>,
}

impl AdmittedEnumDeclaration {
    /// Admit a declaration node whose graph retains `key`.
    ///
    /// Order: semantic well-formedness, then the owner join.
    pub fn admit(
        preimage: EnumDeclarationPreimage,
        key: NodeKey,
        owners: &OwnerSelection,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Self, NominalRefusal> {
        let EnumDeclarationPreimage {
            owner,
            qualified_declaration,
            ordered,
            members,
        } = preimage;
        let declaration = EnumDeclaration::new(key, ordered, members, bounds, storage)??;
        if !owners.contains(&owner) {
            return Err(refuse(SemanticGraphCause::OwnerNotSelected).into());
        }
        Ok(Self {
            declaration,
            owner,
            qualified_declaration,
        })
    }

    /// The declaration node key.
    pub fn key(&self) -> NodeKey {
        self.declaration.key()
    }

    /// The admitted runtime declaration.
    pub fn declaration(&self) -> &EnumDeclaration {
        &self.declaration
    }

    /// The owner projection.
    pub fn owner(&self) -> &NodeOwner {
        &self.owner
    }

    /// Qualified declaration name segments.
    pub fn qualified_declaration(&self) -> &[String] {
        &self.qualified_declaration
    }

    /// The admitted content, as a preimage.
    pub fn preimage(&self) -> EnumDeclarationPreimage {
        EnumDeclarationPreimage {
            owner: self.owner.clone(),
            qualified_declaration: self.qualified_declaration.clone(),
            ordered: self.declaration.is_ordered(),
            members: self.declaration.members().to_vec(),
        }
    }

    /// Admit a member node of this declaration whose graph retains `key`.
    pub fn admit_member(
        &self,
        preimage: &EnumMemberPreimage,
        key: NodeKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<EnumValue, NominalRefusal> {
        // The member's declaration id must be this declaration's own key.
        if preimage.declaration != self.key() {
            return Err(refuse(SemanticGraphCause::ForeignDeclaration).into());
        }
        Ok(self
            .declaration
            .member(&preimage.case, key, bounds, storage)??)
    }
}

/// The key of the `enum_value` node of `case` of the declaration keyed by
/// `declaration` (FR-322, a derived node): the declaration's package, the
/// path `["value", "enum_value", <declaration node>, <case>]`, ordinal 0.
/// Any non-empty case name is kept as written (a model variant type's).
///
/// # Errors
///
/// The kernel [`Stop`] when the key cannot be built.
pub fn enum_value_key(
    declaration: &NodeKey,
    case: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    enum_value_key_in(
        declaration.view().package(),
        declaration,
        case,
        bounds,
        storage,
    )
}

/// [`enum_value_key`] under `package`, the importing package: a model
/// variant type's declaration sits in the model's package, its cases in the
/// package that imports it.
///
/// # Errors
///
/// The kernel [`Stop`] when the key cannot be built.
pub fn enum_value_key_in(
    package: &str,
    declaration: &NodeKey,
    case: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    node_path::node_key(
        package,
        node_path::enum_value_path(declaration, case, bounds)?,
        0,
        bounds,
        storage,
    )
}

/// Mint the FR-141/OQ-F enum-member `VariantId` of a member `case` of the
/// enum declaration keyed by `declaration`: the declaration node and the exact
/// case name. The member's own node key ([`EnumMemberPreimage::key`]) is that
/// declaration's path plus the same case name (ADR-013 O-14 "Sum types").
///
/// # Errors
///
/// The kernel [`Stop`] for an empty case name, a limit or storage.
pub fn mint_variant_id(
    declaration: NodeKey,
    case: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<VariantId, Stop> {
    VariantId::construct(
        declaration,
        node_path::owned_text(case, bounds)?,
        bounds,
        storage,
    )
}

/// The `VariantId` of member `member` of the union whose declaration node is
/// `declaration` (FSpec FR-441): the union declaration and the exact member
/// name.
///
/// # Errors
///
/// The kernel [`Stop`] for an empty member name, a limit or storage.
pub fn mint_union_variant_id(
    declaration: NodeKey,
    member: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<VariantId, Stop> {
    VariantId::construct(
        declaration,
        node_path::owned_text(member, bounds)?,
        bounds,
        storage,
    )
}
