// SPDX-License-Identifier: AGPL-3.0-or-later
//! Provenance and identity carriers the four #231 envelopes need (ADR-013
//! O-07, O-09, O-11, O-19), scoped to the layer-6 `replay` module.
//!
//! Where each type's canonical home is:
//!
//! - [`fsl_foundation::QualifiedName`] (O-11) is shared by evaluation and replay.
//! - O-07's occurrence key and O-12's source region have their canonical
//!   home in `fsl_foundation::source::provenance` (#213 S-4);
//!   this crate carries them from there.
//! - [`ObligationIdentity`] (O-09) is canonical in `fsl-package`; this
//!   module owns only replay-specific source, name and evidence types.
//!
//! The shared name type carries a typed (never bare-`&str`) vocabulary.
use filament_exact::{EffectiveId, OriginalDeclarationKey};
use filament_semantic_value::bound::DomainKey;
use fsl_foundation::bound::{FiniteBound, ProofBound};
use ix_trace_rs::implements;
use serde_json::{Map, Value as Json};

/// The wire shape a [`DefinitionSourceRef`] decodes from: `(authority,
/// identity)` -- FR-001's two source labels. Named once here and reused by
/// every envelope's wire struct (`fsl_replay::ReplayRequestWire`) that
/// carries a list of these, and read and written only by
/// [`DefinitionSourceRef::from_wire`] and [`DefinitionSourceRef::to_wire`].
#[doc(hidden)]
pub type SourceRefWire = (String, String);

/// One entry of a replay request's `sources` list: FR-001's two labels
/// (authority, identity). The replay executor recompiles a source under
/// exactly these labels (ADR-013 §7 S-4b: "The replay executor's
/// recompilation under the reference's labels (FR-001) is TK-01's"). It is
/// not the O-07 `fsl_foundation::source::provenance::RawSourceRef`, which
/// is minted by admission.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DefinitionSourceRef {
    authority: String,
    identity: String,
}

impl DefinitionSourceRef {
    /// Name a source document by its two labels.
    pub fn new(authority: String, identity: String) -> Self {
        Self {
            authority,
            identity,
        }
    }

    /// Read one wire entry. The labels are carried as given, and a blank one
    /// refuses where the source is admitted.
    pub fn from_wire(wire: SourceRefWire) -> Self {
        let (authority, identity) = wire;
        Self::new(authority, identity)
    }

    /// This reference as one wire entry, the inverse of [`Self::from_wire`].
    pub fn to_wire(&self) -> SourceRefWire {
        (self.authority.clone(), self.identity.clone())
    }

    /// The source's authority (e.g. a registry or repository host).
    pub fn authority(&self) -> &str {
        &self.authority
    }

    /// The source's identity within that authority.
    pub fn identity(&self) -> &str {
        &self.identity
    }
}

/// Internal operations on [`DefinitionSourceRef`] used by higher replay layers.
#[doc(hidden)]
pub trait DefinitionSourceRefExt: Sized {
    /// A wire entry's variable-length bytes: its two labels, as the #231
    /// readers measure them against the reader bound.
    fn wire_len(wire: &SourceRefWire) -> usize;
}

impl DefinitionSourceRefExt for DefinitionSourceRef {
    fn wire_len(wire: &SourceRefWire) -> usize {
        let (authority, identity) = wire;
        authority.len().saturating_add(identity.len())
    }
}

/// One `v2` lock semantic-profile selection: a profile identifier and its
/// selected value, exactly as the lock records it. Opaque to #231 -- no
/// consumer here inspects an individual selection; they only round-trip
/// exactly (FR-070-AC-3).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ProfileSelection {
    profile: String,
    value: String,
}

impl ProfileSelection {
    /// Name a profile selection by its profile identifier and selected value.
    pub fn new(profile: String, value: String) -> Self {
        Self { profile, value }
    }

    /// The profile identifier.
    pub fn profile(&self) -> &str {
        &self.profile
    }

    /// The selected value.
    pub fn value(&self) -> &str {
        &self.value
    }
}

/// One declared finite domain of the proving run (ADR-013 O-09; ADR-014
/// B-4, §11): the [`ProofBound`] the bounded request substituted, keyed by
/// its full [`DomainKey`] (a node and the path into its type, or a
/// population), so two bounds on one parameter at different paths, or on a
/// field and a population, stay distinct. It is a
/// typed `FiniteBound`, so an empty or inverted domain cannot be carried, and
/// no accounting limit, stage limit or profile ceiling can stand in for it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct DeclaredDomain(ProofBound);

impl DeclaredDomain {
    /// The declared domain `bound`. Every input type is re-exported at this
    /// crate's root, so a client builds one through `fsl_replay` alone:
    ///
    /// ```
    /// use fsl_replay::{
    ///     DeclaredDomain, DomainKey, DomainKind, FiniteBound, Integer, ProofBound, NodeKey,
    /// };
    ///
    /// let parameter = NodeKey::new(
    ///     "package",
    ///     vec![filament_exact::PathSegment::Text("x".to_owned())],
    ///     0,
    /// )?;
    /// let bound = FiniteBound::integer_range(Integer::from(0_i64), Integer::from(9_i64))?;
    /// let domain = DomainKey::Node { node: parameter.clone(), path: Vec::new() };
    /// let declared = DeclaredDomain::new(ProofBound::new(domain, Some(DomainKind::Integer), bound)?);
    /// assert_eq!(declared.domain(), &DomainKey::Node { node: parameter, path: Vec::new() });
    /// # Ok::<(), Box<dyn std::error::Error>>(())
    /// ```
    pub fn new(bound: ProofBound) -> Self {
        Self(bound)
    }

    /// The domain key: what the domain is a domain of.
    pub fn domain(&self) -> &DomainKey {
        self.0.domain()
    }

    /// The declared finite domain.
    pub fn bound(&self) -> &FiniteBound {
        self.0.bound()
    }

    /// The whole proof bound.
    pub fn proof_bound(&self) -> &ProofBound {
        &self.0
    }
}

/// A resolved position within a family's own trace (ADR-013 O-25: "the
/// trace position where the family has one"). Opaque to #231: only the
/// owning family evaluator interprets it; the common envelope only stores
/// and round-trips it.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct TracePosition(String);

impl TracePosition {
    /// Wrap an already-resolved trace-position descriptor.
    pub fn new(descriptor: String) -> Self {
        Self(descriptor)
    }

    /// The trace position's descriptor.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

/// Why a JSON value is not read as an identity spelling.
#[doc(hidden)]
pub enum FormDefectKind<'a> {
    /// The value at the position is of another JSON kind.
    WrongKind,
    /// The object has a member it does not read.
    UnknownMember(&'a str),
    /// The object lacks a member it reads.
    MissingMember,
    /// The owner chain held no declaration.
    NoOriginal,
}

/// A [`FormDefectKind`] with the members that lead to it from the read value.
#[doc(hidden)]
pub struct FormDefect<'a> {
    #[doc(hidden)]
    pub at: Vec<&'static str>,
    #[doc(hidden)]
    pub kind: FormDefectKind<'a>,
}

/// `object` has exactly `members`.
#[doc(hidden)]
pub fn exact_members<'a>(
    object: &'a Map<String, Json>,
    members: &[&str],
) -> Result<(), FormDefectKind<'a>> {
    if let Some(extra) = object.keys().find(|name| !members.contains(&name.as_str())) {
        return Err(FormDefectKind::UnknownMember(extra));
    }
    if members.iter().any(|member| !object.contains_key(*member)) {
        return Err(FormDefectKind::MissingMember);
    }
    Ok(())
}

/// The effective id `form` spells: FSpec FR-201's `{"owner_effective_type",
/// "original": {"package", "node"}}`, nested through the owner chain.
#[doc(hidden)]
pub fn read_effective_chain(form: &Json) -> Result<EffectiveId, FormDefect<'_>> {
    const OWNER: &str = "owner_effective_type";
    // Read from the leaf down to the root, then fold root first, so the
    // nesting depth costs no call stack.
    let mut originals = Vec::new();
    let mut owners = 0usize;
    let mut current = form;
    let defect = |owners: usize, below: Option<&'static str>, kind| {
        let mut at = vec![OWNER; owners];
        at.extend(below);
        FormDefect { at, kind }
    };
    loop {
        let object = current
            .as_object()
            .ok_or_else(|| defect(owners, None, FormDefectKind::WrongKind))?;
        exact_members(object, &[OWNER, "original"]).map_err(|kind| defect(owners, None, kind))?;
        let original = object["original"]
            .as_object()
            .ok_or_else(|| defect(owners, Some("original"), FormDefectKind::WrongKind))?;
        exact_members(original, &["package", "node"])
            .map_err(|kind| defect(owners, Some("original"), kind))?;
        let (Json::String(package), Json::String(node)) = (&original["package"], &original["node"])
        else {
            return Err(defect(owners, Some("original"), FormDefectKind::WrongKind));
        };
        originals.push(OriginalDeclarationKey::new(package.clone(), node.clone()));
        match &object[OWNER] {
            Json::Null => break,
            owner @ Json::Object(_) => {
                owners += 1;
                current = owner;
            }
            _ => return Err(defect(owners, Some(OWNER), FormDefectKind::WrongKind)),
        }
    }
    let mut identity: Option<EffectiveId> = None;
    for original in originals.into_iter().rev() {
        identity = Some(EffectiveId::new(identity, original));
    }
    identity.ok_or_else(|| defect(0, None, FormDefectKind::NoOriginal))
}

/// Whether `form` spells an effective id: `effective_form`'s object, never
/// its `null` of an empty chain.
pub(crate) fn is_effective_form(form: &Json) -> bool {
    !form.is_null() && read_effective_chain(form).is_ok()
}

/// A checked package's identity and document-type contract version,
/// independent of its contents. `version` is the wire's fixed
/// `contract_version` tag, not a source-package revision.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PackageId {
    identity: Box<str>,
    version: Box<str>,
}

impl PackageId {

    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    pub(crate) fn from_identity(identity: &str) -> Self {
        Self {
            identity: identity.into(),
            version: fsl_package::CHECKED_PACKAGE_V2.into(),
        }
    }

    #[implements("FR-404-AC-2", "FR-404-AC-5")]
    pub(crate) fn from_package_members(identity: String, version: String) -> Self {
        Self {
            identity: identity.into_boxed_str(),
            version: version.into_boxed_str(),
        }
    }

    /// The checked package's library identity.
    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The checked-package document-type tag (`contract_version`), not a
    /// source-package revision.
    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    pub fn version(&self) -> &str {
        &self.version
    }
}

/// Internal operations on [`PackageId`] used by higher replay layers.
#[doc(hidden)]
pub trait PackageIdExt: Sized {
    fn from_checked_package(package: &fsl_package::CheckedPackage) -> Self;
}

impl PackageIdExt for PackageId {
    #[implements("FR-404-AC-1", "FR-404-AC-5")]
    fn from_checked_package(package: &fsl_package::CheckedPackage) -> Self {
        Self::from_identity(package.checked().package_name())
    }
}

impl std::fmt::Display for PackageId {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(formatter, "{}@{}", self.identity, self.version)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
}
