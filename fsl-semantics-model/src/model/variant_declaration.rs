// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-owned enumeration declarations shared by admission and observation.

use std::collections::BTreeMap;

use filament_exact::{EffectiveId, EnumShape, InvalidNodeKey, NodeKey, VariantId};
use filament_semantic_value::enumeration::{EnumDeclaration, EnumValue};
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug};

use filament_checked::key::DeclarationKey;

use crate::model::domain_package::DomainPackageRecord;
use crate::model::key::model_declaration_key;
use crate::model::normalize::EffectiveView;
use crate::value::enumeration::mint_variant_id;

/// The runtime members of a model variant type whose checked node is
/// `declaration`, for `cases` in ascending UTF-8 byte order of their names
/// (FSpec FR-144's key order for an unordered enumeration). Each member is
/// keyed by [`mint_variant_id`] over the declaration and its case, and a case
/// name is any non-empty string, kept exactly. `None` when `cases` is empty,
/// repeats a name or has an empty name, which the model's intake refuses
/// before a variant type is declared.
fn variant_type_members(declaration: NodeKey, cases: &[String]) -> Option<Vec<EnumValue>> {
    let runtime = EnumDeclaration::model_owned(declaration.clone(), cases.to_vec()).ok()?;
    cases
        .iter()
        .map(|case| {
            let member = declared_member_key(&declaration, case).ok()?;
            runtime.member(case, member).ok()
        })
        .collect()
}

/// The member's key (FR-322, a derived node): `["value", "enum_value",
/// <declaration node>, <case>]` under the declaration's package, which is
/// `EnumMemberPreimage::key`.
fn declared_member_key(
    declaration: &NodeKey,
    case: &str,
) -> Result<NodeKey, filament_exact::InvalidNodeKey> {
    crate::value::enumeration::enum_value_key(declaration, case)
}

/// A model variant type in the type environment (FR-056 "Variant types",
/// FR-081, FR-360 item 11): the effective type the normalized view gives a
/// `filament.meaning.model.variant-type/v1` declaration, named `M::<artifact
/// id>`, with its cases. One declaration holds both keys of the type and of
/// each case: the FR-081 effective identity and the checked node key, so
/// neither is derived from the other and neither depends on the alias a unit
/// gives the model.
#[derive(Clone, Eq, PartialEq)]
pub(crate) struct VariantTypeDeclaration {
    key: EffectiveId,
    name: String,
    declaration: DeclarationKey,
    node: NodeKey,
    cases: Vec<VariantCaseDeclaration>,
    members: Vec<EnumValue>,
}

impl DebugWith for VariantTypeDeclaration {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self {
            key,
            name,
            declaration,
            node,
            cases,
            members,
        } = self;
        f.debug_struct("VariantTypeDeclaration")
            .field("key", &key)
            .field("name", &name)
            .field("declaration", &declaration)
            .field("node", &NodeKeyDebug(node, table))
            .field("cases", &cases)
            .field("members", &members)
            .finish()
    }
}

impl std::fmt::Debug for VariantTypeDeclaration {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl VariantTypeDeclaration {
    /// The variant type `name` with effective identity `key`, declared by
    /// the model record `declaration` and checked node key `node`; `cases`
    /// are kept in ascending UTF-8 byte order of their names. Each case's
    /// checked key is the FR-141 member identity over `node` and the case
    /// name. `None` when `cases` is not a valid case set of a model-owned
    /// enumeration (see [`variant_type_members`]).
    pub(crate) fn new(
        key: EffectiveId,
        name: String,
        declaration: DeclarationKey,
        node: NodeKey,
        mut cases: Vec<(EffectiveId, String)>,
    ) -> Option<Self> {
        cases.sort_by(|left, right| left.1.cmp(&right.1));
        let names: Vec<String> = cases.iter().map(|(_, case)| case.clone()).collect();
        let members = variant_type_members(node.clone(), &names)?;
        let cases = cases
            .into_iter()
            .map(|(key, case)| {
                let variant = mint_variant_id(node.clone(), &case).ok()?;
                Some(VariantCaseDeclaration {
                    key,
                    name: case,
                    variant,
                })
            })
            .collect::<Option<Vec<_>>>()?;
        Some(Self {
            key,
            name,
            declaration,
            node,
            cases,
            members,
        })
    }

    /// The variant type's effective identity.
    pub(crate) fn key(&self) -> EffectiveId {
        self.key.clone()
    }

    /// The qualified name `M::<artifact id>`.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The model record that declares the variant type.
    pub(crate) fn declaration(&self) -> &DeclarationKey {
        &self.declaration
    }

    /// The variant type's checked node key (FSpec FR-322 "Model-owned
    /// members" step 2), a function of the selected document's identity and
    /// the type node alone.
    pub(crate) fn node(&self) -> NodeKey {
        self.node.clone()
    }

    /// Borrow the same validated checked node key as [`Self::node`].
    pub(crate) fn node_ref(&self) -> &NodeKey {
        &self.node
    }

    /// The cases, ascending by the UTF-8 bytes of their names.
    pub(crate) fn cases(&self) -> &[VariantCaseDeclaration] {
        &self.cases
    }

    /// The kernel enum shape of the type: its cases' checked keys in
    /// ascending UTF-8 byte order of the case names, which is FSpec FR-144's
    /// key order for an unordered enumeration.
    pub(crate) fn shape(&self) -> EnumShape {
        EnumShape::new(
            false,
            self.cases.iter().map(VariantCaseDeclaration::variant),
        )
    }

    /// The runtime members, in the order of [`Self::cases`].
    pub(crate) fn members(&self) -> &[EnumValue] {
        &self.members
    }
}

/// One case of a [`VariantTypeDeclaration`]: an effective member of the
/// variant type, keyed by its own effective identity and by its checked key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub(crate) struct VariantCaseDeclaration {
    key: EffectiveId,
    name: String,
    variant: VariantId,
}

impl VariantCaseDeclaration {
    /// The case's effective identity.
    pub(crate) fn key(&self) -> EffectiveId {
        self.key.clone()
    }

    /// The case name, compared as exact UTF-8 bytes.
    pub(crate) fn name(&self) -> &str {
        &self.name
    }

    /// The case's checked key: the FR-141 member identity over the variant
    /// type's checked node and the case name.
    pub(crate) fn variant(&self) -> VariantId {
        self.variant.clone()
    }

    /// Borrow the same validated checked member key as [`Self::variant`].
    pub(crate) fn variant_ref(&self) -> &VariantId {
        &self.variant
    }
}

/// Why a variant type of a selected model could not be declared.
pub(crate) enum VariantTypeFault {
    /// A key the admitted view does not resolve: a broken invariant of I1,
    /// carrying the node.
    Broken(String),
    /// The type's checked node key has no preimage.
    Handle(InvalidNodeKey),
}

/// Each payload-free variant type of `view`'s package, declared by its
/// effective identity and checked node key together, with the effective
/// identity of every case (FR-056 "Effective identity of a variant type",
/// FR-360 item 11), each with the declaration key it was read from. Payload
/// variants are instead assembled as union composites. The one builder of
/// the type environment and replay admission, so both agree on every key and
/// rank. `alias` names the type `alias::<artifact id>`.
pub(crate) fn variant_type_declarations(
    view: &EffectiveView,
    alias: &str,
) -> Result<Vec<(DeclarationKey, VariantTypeDeclaration)>, VariantTypeFault> {
    let package = view.domain_package();
    let identities = view.type_identities();
    let by_key: BTreeMap<&DeclarationKey, &DomainPackageRecord> = package
        .records
        .iter()
        .map(|record| (record.key(), record))
        .collect();
    let mut declared = Vec::new();
    for record in &package.records {
        let DomainPackageRecord::Enum(variant_type) = record else {
            continue;
        };
        if package.records.iter().any(|record| {
            matches!(record, DomainPackageRecord::Variant(case)
                if case.owner == variant_type.key && case.payload_type.is_some())
        }) {
            // A payload-bearing model variant is a union composite, not an
            // enum. Its type is added to `composites` below.
            continue;
        }
        let broken = |node: &str| VariantTypeFault::Broken(node.to_owned());
        let identity = identities
            .get(&variant_type.key)
            .ok_or_else(|| broken(&variant_type.key.node))?;
        let node = model_declaration_key(
            &variant_type.key.package,
            "model",
            "variant_type",
            &variant_type.key.node,
        )
        .map_err(VariantTypeFault::Handle)?;
        let mut cases = Vec::with_capacity(variant_type.members.len());
        for entry in view
            .declarations()
            .members_of(identity)
            .filter(|entry| entry.visible())
        {
            match by_key.get(entry.original()).copied() {
                Some(DomainPackageRecord::Variant(case)) => {
                    cases.push((entry.effective_id(), case.case.clone()))
                }
                Some(_) | None => return Err(broken(&entry.original().node)),
            }
        }
        if cases.len() != variant_type.members.len() {
            return Err(broken(&variant_type.key.node));
        }
        let Some(type_declaration) = VariantTypeDeclaration::new(
            identity.clone(),
            if alias.is_empty() {
                variant_type.name.clone()
            } else {
                format!("{alias}::{}", variant_type.name)
            },
            variant_type.key.clone(),
            node,
            cases,
        ) else {
            return Err(broken(&variant_type.key.node));
        };
        declared.push((variant_type.key.clone(), type_declaration));
    }
    Ok(declared)
}

