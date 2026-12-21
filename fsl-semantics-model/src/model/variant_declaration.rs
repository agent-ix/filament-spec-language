// SPDX-License-Identifier: AGPL-3.0-or-later
//! Model-owned enumeration declarations shared by admission and observation.

use std::collections::BTreeMap;

use filament_exact::{Bounds, EffectiveId, EnumShape, NodeKey, Stop, StorageBudget, VariantId};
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
fn variant_type_members(
    declaration: &NodeKey,
    cases: &[String],
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<Vec<EnumValue>>, Stop> {
    let mut names = Vec::new();
    for case in cases {
        names.push(crate::model::key::owned_text(case, bounds)?);
    }
    let Ok(runtime) = EnumDeclaration::model_owned(declaration.clone(), names) else {
        return Ok(None);
    };
    let mut members = Vec::with_capacity(cases.len());
    for case in cases {
        let Some(member) =
            semantic_absent(declared_member_key(declaration, case, bounds, storage))?
        else {
            return Ok(None);
        };
        match runtime.member(case, member, bounds, storage)? {
            Ok(member) => members.push(member),
            Err(_) => return Ok(None),
        }
    }
    Ok(Some(members))
}

/// `Ok(None)` for a construction the kernel refuses on its shape; every other
/// stop is returned unchanged.
fn semantic_absent<T>(built: Result<T, Stop>) -> Result<Option<T>, Stop> {
    match built {
        Ok(value) => Ok(Some(value)),
        Err(Stop::Semantic(_)) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The member's key (FR-322, a derived node): `["value", "enum_value",
/// <declaration node>, <case>]` under the declaration's package, which is
/// `EnumMemberPreimage::key`.
fn declared_member_key(
    declaration: &NodeKey,
    case: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    crate::value::enumeration::enum_value_key(declaration, case, bounds, storage)
}

/// A model variant type in the type environment (FR-056 "Variant types",
/// FR-081, FR-360 item 11): the effective type the normalized view gives a
/// `filament.meaning.model.variant-type/v1` declaration, named `M::<artifact
/// id>`, with its cases. One declaration holds both keys of the type and of
/// each case: the FR-081 effective identity and the checked node key, so
/// neither is derived from the other and neither depends on the alias a unit
/// gives the model.
#[derive(Clone, Eq, PartialEq)]
pub struct VariantTypeDeclaration {
    key: EffectiveId,
    name: String,
    declaration: DeclarationKey,
    node: NodeKey,
    cases: Vec<VariantCaseDeclaration>,
    members: Vec<EnumValue>,
    shape: EnumShape,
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
            shape: _,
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
    ///
    /// # Errors
    ///
    /// The kernel [`Stop`] when a key or member exceeds a limit, its storage
    /// cannot be reserved or the work is cancelled.
    pub(crate) fn new(
        key: EffectiveId,
        name: String,
        declaration: DeclarationKey,
        node: NodeKey,
        mut cases: Vec<(EffectiveId, String)>,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Self>, Stop> {
        cases.sort_by(|left, right| left.1.cmp(&right.1));
        let names: Vec<String> = cases.iter().map(|(_, case)| case.clone()).collect();
        let Some(members) = variant_type_members(&node, &names, bounds, storage)? else {
            return Ok(None);
        };
        let mut declared = Vec::with_capacity(cases.len());
        for (key, case) in cases {
            let Some(variant) =
                semantic_absent(mint_variant_id(node.clone(), &case, bounds, storage))?
            else {
                return Ok(None);
            };
            declared.push(VariantCaseDeclaration {
                key,
                name: case,
                variant,
            });
        }
        let Some(shape) = semantic_absent(EnumShape::construct(
            false,
            declared
                .iter()
                .map(VariantCaseDeclaration::variant)
                .collect(),
            bounds,
            storage,
        ))?
        else {
            return Ok(None);
        };
        Ok(Some(Self {
            key,
            name,
            declaration,
            node,
            cases: declared,
            members,
            shape,
        }))
    }

    /// The variant type's effective identity.
    pub fn key(&self) -> EffectiveId {
        self.key.clone()
    }

    /// The qualified name `M::<artifact id>`.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The model record that declares the variant type.
    pub fn declaration(&self) -> &DeclarationKey {
        &self.declaration
    }

    /// The variant type's checked node key (FSpec FR-322 "Model-owned
    /// members" step 2), a function of the selected document's identity and
    /// the type node alone.
    pub fn node(&self) -> NodeKey {
        self.node.clone()
    }

    /// Borrow the same validated checked node key as [`Self::node`].
    pub fn node_ref(&self) -> &NodeKey {
        &self.node
    }

    /// The cases, ascending by the UTF-8 bytes of their names.
    pub fn cases(&self) -> &[VariantCaseDeclaration] {
        &self.cases
    }

    /// The kernel enum shape of the type: its cases' checked keys in
    /// ascending UTF-8 byte order of the case names, which is FSpec FR-144's
    /// key order for an unordered enumeration.
    pub fn shape(&self) -> EnumShape {
        self.shape.clone()
    }

    /// The runtime members, in the order of [`Self::cases`].
    pub fn members(&self) -> &[EnumValue] {
        &self.members
    }
}

/// One case of a [`VariantTypeDeclaration`]: an effective member of the
/// variant type, keyed by its own effective identity and by its checked key.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct VariantCaseDeclaration {
    key: EffectiveId,
    name: String,
    variant: VariantId,
}

impl VariantCaseDeclaration {
    /// The case's effective identity.
    pub fn key(&self) -> EffectiveId {
        self.key.clone()
    }

    /// The case name, compared as exact UTF-8 bytes.
    pub fn name(&self) -> &str {
        &self.name
    }

    /// The case's checked key: the FR-141 member identity over the variant
    /// type's checked node and the case name.
    pub fn variant(&self) -> VariantId {
        self.variant.clone()
    }

    /// Borrow the same validated checked member key as [`Self::variant`].
    pub fn variant_ref(&self) -> &VariantId {
        &self.variant
    }
}

/// Why a variant type of a selected model could not be declared.
pub enum VariantTypeFault {
    /// A key the admitted view does not resolve: a broken invariant of I1,
    /// carrying the node.
    Broken(String),
    /// Building a key, identity or member stopped: a malformed key, a
    /// limit, storage or cancellation, never a verdict on the model.
    Stopped(Stop),
}

/// Each payload-free variant type of `view`'s package, declared by its
/// effective identity and checked node key together, with the effective
/// identity of every case (FR-056 "Effective identity of a variant type",
/// FR-360 item 11), each with the declaration key it was read from. Payload
/// variants are instead assembled as union composites. The one builder of
/// the type environment and replay admission, so both agree on every key and
/// rank. `alias` names the type `alias::<artifact id>`.
///
/// # Errors
///
/// [`VariantTypeFault::Broken`] for a key the view does not resolve, and
/// [`VariantTypeFault::Stopped`] when the kernel stops a construction.
pub fn variant_type_declarations(
    view: &EffectiveView,
    alias: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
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
            bounds,
            storage,
        )
        .map_err(VariantTypeFault::Stopped)?;
        let mut cases = Vec::with_capacity(variant_type.members.len());
        for entry in view
            .declarations()
            .members_of(identity)
            .filter(|entry| entry.visible())
        {
            match by_key.get(entry.original()).copied() {
                Some(DomainPackageRecord::Variant(case)) => cases.push((
                    entry
                        .effective_id(bounds, storage)
                        .map_err(VariantTypeFault::Stopped)?,
                    case.case.clone(),
                )),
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
            bounds,
            storage,
        )
        .map_err(VariantTypeFault::Stopped)?
        else {
            return Err(broken(&variant_type.key.node));
        };
        declared.push((variant_type.key.clone(), type_declaration));
    }
    Ok(declared)
}
