// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-150 producer keys and structural model identities.
//!
//! An original declaration identity is the producer key the correspondence
//! supplies: `{package, node}`, the domain package identity and the IR node
//! identity (`model-complete.md`, "Identity domains"). An effective identity
//! is the structural [`EffectiveId`] chain of those original keys; a
//! declaration's node identity is the IR `declaration_id` recipe
//! ([`model_node_key`]). Nothing here hashes or parses the opaque node
//! string.
//!
//! `DeclarationKey` is a plain value of `filament-checked` (FR-400, ADR-011 X-13)
//! and is not re-exported here. Its old path no longer resolves:
//!
//! ```compile_fail,E0603
//! use fsl_semantics::model::key::DeclarationKey;
//! ```
//!
//! Its new owner does:
//!
//! ```no_run
//! use filament_checked::key::DeclarationKey;
//! let _ = DeclarationKey { package: String::new(), node: String::new() };
//! ```
use filament_canonical::{Encode, Error, FixedShape, Limits, Sink, Writer};
use filament_checked::key::DeclarationKey;
use filament_exact::{
    Bounds, InvalidNodeKey, NodeKey, OriginalDeclarationKey, SemanticStop, Stop, StorageBudget,
};
use ix_trace_rs::implements;
use serde::{Deserialize, Serialize};

use crate::model::domain_package::DomainPackageRecord;
use crate::model::normalize::ModelRefusal;
use crate::model::refusal::ModelRefusalCause;
use crate::value::node_path;
use fsl_foundation::diagnostic::Code;

/// The model stage's identity text encoding limits: no byte bound of their
/// own; a declaration key is a field of a domain package that intake's
/// `intake.input_bytes` already bounded.
const LIMITS: Limits = Limits::new(u64::MAX);

/// The kernel's structural `EffectiveId` (FSpec FR-150): the owner chain of
/// original declaration keys. Re-exported at this path so every
/// `crate::model::key::EffectiveId` import keeps working unchanged.
pub use filament_exact::EffectiveId;

/// The declaration-node text used to identify a population in snapshots.
/// Its ordering is the ordering of that text, preserving map iteration and
/// canonical snapshot bytes.
#[derive(Clone, Debug, Deserialize, Eq, Hash, Ord, PartialEq, PartialOrd, Serialize)]
#[serde(transparent)]
pub struct PopulationKey(String);

impl std::borrow::Borrow<str> for PopulationKey {
    fn borrow(&self) -> &str {
        self.as_str()
    }
}

impl PopulationKey {
    /// Decode the exact text accepted by the existing snapshot reader.
    pub fn decode(text: String) -> Self {
        Self(text)
    }

    /// Key a population by the declaration node recorded by its model.
    pub fn from_declaration(declaration: &DeclarationKey) -> Self {
        Self(declaration.node.clone())
    }

    /// The exact declaration-node text.
    pub fn as_str(&self) -> &str {
        &self.0
    }
}

impl std::fmt::Display for PopulationKey {
    fn fmt(&self, formatter: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        formatter.write_str(self.as_str())
    }
}

/// The structural key of a model declaration node: the declaring package's
/// identity, the path `[tag, form, node]` (the IR node string is one opaque
/// segment, never split or hashed) and ordinal 0.
///
/// # Errors
///
/// The kernel [`Stop`] when the identity is empty, a limit is reached,
/// storage cannot be reserved or the work is cancelled.
pub fn model_declaration_key(
    identity: &str,
    tag: &str,
    form: &str,
    node: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    node_path::node_key(
        identity,
        node_path::model_declaration_path(tag, form, node, bounds)?,
        0,
        bounds,
        storage,
    )
}

/// The key of the model declaration node of `record`, or `None` for a record
/// kind no checked node names: `[tag, form, node]` under the declaring
/// package's identity (FR-322 "Model-owned members" step 2), so it is also
/// the declaration key under which a model record value type or event type
/// is declared in the type environment (FR-359 item 9).
///
/// # Errors
///
/// As [`model_declaration_key`].
pub fn record_node_key(
    record: &DomainPackageRecord,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Stop> {
    let Some((node_tag, form)) = record_form(record) else {
        return Ok(None);
    };
    let key = record.key();
    model_declaration_key(&key.package, node_tag, form, &key.node, bounds, storage).map(Some)
}

/// A domain package record's model node tag and form, or `None` for a
/// record kind no checked node names (FR-094 "Model declaration nodes";
/// one arm per record kind, FR-094-CON-1).
pub fn record_form(record: &DomainPackageRecord) -> Option<(&'static str, &'static str)> {
    match record {
        DomainPackageRecord::ObjectType(object) => Some(match object.interface_features {
            None => ("model", "object_type"),
            Some(_) => ("model", "systems_interface"),
        }),
        DomainPackageRecord::StateMachine(_) => Some(("model", "state_machine")),
        DomainPackageRecord::Process(_) => Some(("model", "process")),
        DomainPackageRecord::PersistenceInterface(_) => Some(("model", "persistence_interface")),
        DomainPackageRecord::Relationship(_) => Some(("relation", "relationship")),
        DomainPackageRecord::RecordValueType(_) => Some(("model", "record_value_type")),
        DomainPackageRecord::TupleValueType(_) => Some(("model", "tuple_value_type")),
        DomainPackageRecord::EventType(_) => Some(("model", "event_type")),
        DomainPackageRecord::Enum(_) => Some(("model", "variant_type")),
        DomainPackageRecord::Variant(_)
        | DomainPackageRecord::TuplePosition(_)
        | DomainPackageRecord::FieldMember(_)
        | DomainPackageRecord::Clause(_)
        | DomainPackageRecord::Namespace(_)
        | DomainPackageRecord::ScalarType(_)
        | DomainPackageRecord::SequenceType(_)
        | DomainPackageRecord::OptionType(_)
        | DomainPackageRecord::MapType(_)
        | DomainPackageRecord::AliasType(_)
        | DomainPackageRecord::ValueBound(_)
        | DomainPackageRecord::OperationMember(_)
        | DomainPackageRecord::Component(_)
        | DomainPackageRecord::Endpoint(_)
        | DomainPackageRecord::Allocation(_)
        | DomainPackageRecord::Population(_) => None,
    }
}

/// The structural node identity of the model declaration `key` names under
/// `form_tag`/`form`: the IR `declaration_id` recipe
/// `{package: identity, path: [tag, form, node], ordinal: 0}`. The opaque
/// node string is one segment, never split or parsed.
///
/// # Errors
///
/// The kernel [`Stop`] when the package is empty, a limit is reached,
/// storage cannot be reserved or the work is cancelled.
pub fn model_node_key(
    package: &str,
    form_tag: &str,
    form: &str,
    node: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    ModelNodeIdentity::new(package, form_tag, form, node)
        .map_err(node_key_stop)?
        .to_node_key(bounds, storage)
}

/// A borrowed model declaration's structural node identity, using the same
/// package/path recipe and validation as [`model_node_key`].
#[derive(Clone, Copy, Debug)]
pub struct ModelNodeIdentity<'a> {
    node: fsl_foundation::node_wire::TextNodeIdentity<'a, 3>,
}

impl<'a> ModelNodeIdentity<'a> {
    /// Validate a borrowed model declaration identity without retaining a key.
    /// The nonempty path has ordinal zero; its text segments are opaque.
    ///
    /// # Errors
    ///
    /// [`InvalidNodeKey::EmptyPackage`] when `package` is empty.
    pub fn new(
        package: &'a str,
        form_tag: &'a str,
        form: &'a str,
        node: &'a str,
    ) -> Result<Self, InvalidNodeKey> {
        fsl_foundation::node_wire::TextNodeIdentity::new(package, [form_tag, form, node], 0)
            .map(|node| Self { node })
    }

    /// Emit the shared borrowed model-node recipe through an admitted sink.
    ///
    /// # Errors
    /// The sink's typed admission or encoding refusal.
    pub fn project<S: fsl_foundation::node_wire::NodeIdentitySink>(
        &self,
        sink: &mut S,
    ) -> Result<(), S::Error> {
        self.node.project(sink)
    }

    /// The owned node key of this identity, its package and path text
    /// reserved against `storage`.
    ///
    /// # Errors
    /// The kernel [`Stop`] when a limit is reached, storage cannot be
    /// reserved or the work is cancelled.
    #[implements("FR-226-AC-13")]
    pub fn to_node_key(self, bounds: &Bounds, storage: &StorageBudget) -> Result<NodeKey, Stop> {
        node_path::node_key(
            self.node.package(),
            node_path::declared_path(self.node.path().iter().copied(), bounds)?,
            0,
            bounds,
            storage,
        )
    }
}

impl Encode for ModelNodeIdentity<'_> {
    fn encode_into<S: Sink + ?Sized>(&self, writer: &mut Writer<'_, S>) -> Result<(), Error> {
        self.node.encode_into(writer)
    }
}

/// The structural node identity of the object type `key` declares.
///
/// # Errors
///
/// As [`model_node_key`].
pub fn object_type_node_key(
    key: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    model_node_key(
        &key.package,
        "model",
        "object_type",
        &key.node,
        bounds,
        storage,
    )
}

/// The node of the object type `key` declares as a probabilistic declaration
/// names it: the `model` node of a selected domain package, and for an object
/// type the unit declares in its own source the type's own declaration node
/// (FSpec FR-640 Reader rule 1), which its source owner identity names, under
/// the checked package's name `package_name`. `None` when no node key can be
/// formed.
///
/// # Errors
///
/// The kernel [`Stop`] when a limit is reached, storage cannot be reserved or
/// the work is cancelled.
#[ix_trace_rs::string_edge]
pub fn declaring_node_key(
    key: &DeclarationKey,
    package_name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Stop> {
    if key.package.starts_with("source/") {
        source_object_node_key(key, package_name, bounds, storage)
    } else {
        absent_when_malformed(object_type_node_key(key, bounds, storage))
    }
}

/// The own declaration node of the object type `key` declares in the unit's
/// source: the checked package's name and its type name, at ordinal 0 (every
/// unit of a package names its types under the package name). `None` when no
/// node key can be formed.
///
/// # Errors
///
/// As [`declaring_node_key`].
pub(crate) fn source_object_node_key(
    key: &DeclarationKey,
    package_name: &str,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<Option<NodeKey>, Stop> {
    let Some(name) = super::intake::type_identity_segment(&key.package, &key.node) else {
        return Ok(None);
    };
    absent_when_malformed(crate::value::node_path::source_object_node_key(
        package_name,
        name,
        bounds,
        storage,
    ))
}

/// `Ok(None)` for a key whose shape is malformed; every other stop is
/// returned unchanged.
fn absent_when_malformed(key: Result<NodeKey, Stop>) -> Result<Option<NodeKey>, Stop> {
    match key {
        Ok(key) => Ok(Some(key)),
        Err(Stop::Semantic(SemanticStop::NodeKey(_))) => Ok(None),
        Err(stop) => Err(stop),
    }
}

/// The structural node identity of the population `key` declares.
///
/// # Errors
///
/// As [`model_node_key`].
#[implements("FR-226-AC-13")]
pub fn population_node_key(
    key: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<NodeKey, Stop> {
    population_node_identity(key)
        .map_err(node_key_stop)?
        .to_node_key(bounds, storage)
}

/// Borrow the same original population declaration identity without retaining a key.
///
/// # Errors
/// The original empty-package validation refusal.
#[implements("FR-226-AC-13")]
pub fn population_node_identity(
    key: &DeclarationKey,
) -> Result<ModelNodeIdentity<'_>, InvalidNodeKey> {
    ModelNodeIdentity::new(&key.package, "relation", "population", &key.node)
}

/// `error` as the kernel stop that carries a malformed node identity.
fn node_key_stop(error: InvalidNodeKey) -> Stop {
    Stop::Semantic(SemanticStop::NodeKey(error))
}

/// The structural effective identity of `original` under `owner`.
///
/// # Errors
///
/// The kernel [`Stop`] when a text limit is reached, storage cannot be
/// reserved or the work is cancelled.
pub fn effective_id_of(
    owner: Option<&EffectiveId>,
    original: &DeclarationKey,
    bounds: &Bounds,
    storage: &StorageBudget,
) -> Result<EffectiveId, Stop> {
    let original = OriginalDeclarationKey::construct(
        owned_text(&original.package, bounds)?,
        owned_text(&original.node, bounds)?,
        bounds,
        storage,
    )?;
    EffectiveId::construct(owner, original, bounds, storage)
}

/// A copy of `text` whose length is checked against the caller's text input
/// limit before any byte is allocated.
///
/// # Errors
///
/// [`Stop::ValueLimit`] past the text input limit, a failed allocation or
/// cancellation.
pub(crate) fn owned_text(text: &str, bounds: &Bounds) -> Result<String, Stop> {
    bounds.poll()?;
    let bound = bounds.limits().text_input_bytes;
    let needed = filament_exact::length_amount(text.len());
    if needed > bound {
        return Err(Stop::ValueLimit {
            limit: filament_exact::LimitKind::TextInputBytes,
            bound,
            needed: filament_exact::Needed::Exact(needed),
        });
    }
    let mut owned = String::new();
    owned.try_reserve_exact(text.len()).map_err(|_| {
        Stop::Physical(filament_exact::PhysicalStop::Allocation {
            requested_bytes: text.len(),
        })
    })?;
    owned.push_str(text);
    Ok(owned)
}

/// The `filament.model.complete.rules/v1` manifest identity this crate reads.
pub const RULES_IDENTITY: &str = "filament.model.complete.rules/v1";

/// Every derivation fact cites one of these four rules
/// (`model-effective-declaration.schema.json`, `$defs.RuleRef`); `decode` and
/// `canonicalize` never appear as a fact's rule.
pub const RULE_QUALIFY: RuleRef = RuleRef {
    identity: "filament.model.normalize.qualify/v1",
};
/// See [`RULE_QUALIFY`].
pub const RULE_INHERIT: RuleRef = RuleRef {
    identity: "filament.model.normalize.inherit/v2",
};
/// See [`RULE_QUALIFY`].
pub const RULE_SUBSET: RuleRef = RuleRef {
    identity: "filament.model.normalize.subset/v2",
};
/// See [`RULE_QUALIFY`].
pub const RULE_REDEFINE: RuleRef = RuleRef {
    identity: "filament.model.normalize.redefine/v2",
};

/// A [`DeclarationKey`]'s `$defs.DeclarationKey` preimage view. The key is a
/// plain value in `filament-checked`; its identity encoding stays with the model
/// stage that mints identities (FR-400).
pub(super) fn declaration_key_wire(key: &DeclarationKey) -> DeclarationKeyWire<'_> {
    DeclarationKeyWire {
        package: &key.package,
        node: &key.node,
    }
}

/// The RFC 8785 text of `key`'s preimage (FR-120 "Identities"), the identity
/// text a model transition carries for the declaration `key` names.
pub fn declaration_identity_text(key: &DeclarationKey) -> Result<String, Error> {
    declaration_identity_text_with(key, |wire| filament_canonical::to_vec(wire, LIMITS))
}

fn declaration_identity_text_with(
    key: &DeclarationKey,
    encode: impl FnOnce(&DeclarationKeyWire<'_>) -> Result<Vec<u8>, Error>,
) -> Result<String, Error> {
    let bytes = encode(&declaration_key_wire(key))?;
    Ok(String::from_utf8(bytes).unwrap_or_else(|error| panic!("RFC 8785 text is UTF-8: {error}")))
}

/// A [`DeclarationKey`]'s preimage form: `{package, node}`.
#[derive(Serialize, FixedShape)]
pub(super) struct DeclarationKeyWire<'a> {
    package: &'a str,
    node: &'a str,
}

/// A rule reference: `{identity}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct RuleRef {
    /// The normative rule identity, e.g. `filament.model.normalize.qualify/v1`.
    pub identity: &'static str,
}

/// One derivation fact: `{ordinal, rule, inputs, parent}`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Fact {
    /// Zero-based decimal-string position in the declaration's `derivation` array.
    pub ordinal: usize,
    /// The rule that derived this fact.
    pub rule: RuleRef,
    /// Ordered producer keys the fact consumed.
    pub inputs: Vec<DeclarationKey>,
    /// The effective declaration an `inherit` fact links to; `None` for
    /// every other rule.
    pub parent: Option<EffectiveId>,
}

/// One effective declaration's structural facts: the owner, the original
/// producer key and the derivation. `owner_effective_type` is `None` for an
/// effective type, `Some` for an effective member of that owning effective type.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct EffectiveDeclarationPreimage {
    /// `None` for an effective type; the owning effective type's identity for
    /// an effective member.
    pub owner_effective_type: Option<EffectiveId>,
    /// The original producer declaration this effective declaration derives from.
    pub original: DeclarationKey,
    /// The ordered derivation facts.
    pub derivation: Vec<Fact>,
}

impl EffectiveDeclarationPreimage {
    /// This declaration's structural effective identity: its original key
    /// under its owner.
    ///
    /// # Errors
    ///
    /// As [`effective_id_of`].
    pub fn identity(&self, bounds: &Bounds, storage: &StorageBudget) -> Result<EffectiveId, Stop> {
        effective_id_of(
            self.owner_effective_type.as_ref(),
            &self.original,
            bounds,
            storage,
        )
    }

    /// Whether `derivation` is well-formed: every fact's `ordinal` matches
    /// its array position (`unsorted-derivation`), and no two facts retain
    /// the same rule and input path twice (`duplicate-path`) — TC-195 N10's
    /// `invalid_mutations` named these "refused by the semantic check", i.e.
    /// this engine's own job over an already-constructed preimage (for
    /// example one read back from a checked-package `model_correspondence`
    /// node), not a wire decode (PR #140 F5). Returns the first
    /// [`ModelRefusalCause::UnsortedDerivation`] or
    /// [`ModelRefusalCause::DuplicatePath`], in derivation order.
    ///
    /// # Errors
    /// The first derivation cause, boxed to keep the returned error small.
    #[implements("FR-081-AC-9")]
    pub fn validate_derivation(&self) -> Result<(), Box<ModelRefusalCause>> {
        self.validate_derivation_defect()
            .map_err(|defect| defect.cause)
    }

    /// Return the first derivation defect, including its human-readable detail.
    ///
    /// # Errors
    /// The first [`DerivationDefect`] found in derivation order.
    #[cfg(feature = "test-support")]
    pub fn validate_derivation_detail(&self) -> Result<(), DerivationDefect> {
        self.validate_derivation_defect()
    }

    fn validate_derivation_defect(&self) -> Result<(), DerivationDefect> {
        for (position, fact) in self.derivation.iter().enumerate() {
            if fact.ordinal != position {
                return Err(DerivationDefect {
                    cause: Box::new(ModelRefusalCause::UnsortedDerivation {
                        original: self.original.clone(),
                        position,
                        ordinal: fact.ordinal,
                    }),
                    #[cfg(feature = "test-support")]
                    detail: format!(
                        "{} derivation fact at position {position} has ordinal {}, not {position}",
                        self.original.node, fact.ordinal
                    ),
                });
            }
        }
        for earlier in 0..self.derivation.len() {
            for later in (earlier + 1)..self.derivation.len() {
                if self.derivation[earlier].rule == self.derivation[later].rule
                    && self.derivation[earlier].inputs == self.derivation[later].inputs
                {
                    return Err(DerivationDefect {
                        cause: Box::new(ModelRefusalCause::DuplicatePath {
                            original: self.original.clone(),
                            earlier,
                            later,
                        }),
                        #[cfg(feature = "test-support")]
                        detail: format!(
                            "{} derivation retains the same input path at positions {earlier} and {later}",
                            self.original.node
                        ),
                    });
                }
            }
        }
        Ok(())
    }
}

/// A defect in a preimage's derivation: its cause and the sentence naming
/// the facts at fault.
#[derive(Clone, Debug, Eq, PartialEq, thiserror::Error)]
#[error("{detail}")]
#[cfg(feature = "test-support")]
pub struct DerivationDefect {
    /// The FR-150 cause.
    pub cause: Box<ModelRefusalCause>,
    /// The offending positions, in words.
    pub detail: String,
}

#[cfg(not(feature = "test-support"))]
#[derive(Debug)]
struct DerivationDefect {
    cause: Box<ModelRefusalCause>,
}

/// A lowercase hex encoding of `bytes`.
pub fn hex(bytes: &[u8]) -> String {
    bytes.iter().map(|byte| format!("{byte:02x}")).collect()
}

/// The refusal for a node identity that cannot be carried structurally: a
/// failed reservation is resource exhaustion, any other shape is a malformed
/// declaration.
#[must_use]
pub fn node_key_refusal(error: &InvalidNodeKey) -> ModelRefusal {
    match error {
        InvalidNodeKey::Allocation { requested } => ModelRefusal {
            code: Code::ResourceExhausted,
            cause: ModelRefusalCause::AllocationFailed {
                requested: *requested,
            },
            detail: format!("a structural node identity could not be reserved: {error}"),
        },
        other => ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::MalformedDeclaration,
            detail: format!("a declaration has no structural node identity: {other}"),
        },
    }
}

/// The refusal for a node identity whose construction stopped on a malformed
/// shape; every other stop (cancellation, a limit, storage) is returned
/// unchanged and is never a verdict.
///
/// # Errors
///
/// `stop` itself when it is not a malformed node identity.
pub fn node_key_stop_refusal(stop: Stop) -> Result<ModelRefusal, Stop> {
    match stop {
        Stop::Semantic(SemanticStop::NodeKey(error)) => Ok(node_key_refusal(&error)),
        other => Err(other),
    }
}

/// The refusal for an object universe that has no structural identity.
///
/// # Errors
///
/// The kernel stop that ended the identity's construction, unless it is a
/// malformed node identity (see [`node_key_stop_refusal`]).
pub fn universe_identity_refusal(
    error: &crate::model::normalize::UniverseIdentityError,
) -> Result<ModelRefusal, Stop> {
    use crate::model::normalize::UniverseIdentityError;
    match error {
        UniverseIdentityError::Key(key) => Ok(node_key_refusal(key)),
        UniverseIdentityError::NoRootType => Ok(ModelRefusal {
            code: Code::InvalidModelBinding,
            cause: ModelRefusalCause::MalformedDeclaration,
            detail: "the object universe declares no root object type".to_owned(),
        }),
        UniverseIdentityError::Stopped(stop) => node_key_stop_refusal(stop.clone()),
    }
}

pub(crate) fn text_equal_with_work<E>(
    left: &str,
    right: &str,
    work: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<bool, E> {
    work(1)?;
    if left.len() != right.len() {
        return Ok(false);
    }
    let (mut left, mut right) = (left.bytes(), right.bytes());
    loop {
        work(1)?;
        match (left.next(), right.next()) {
            (Some(left), Some(right)) if left == right => {}
            (None, None) => return Ok(true),
            _ => return Ok(false),
        }
    }
}
/// Compare declaration-key text while charging each unit of caller work.
///
/// # Errors
/// Returns the caller's first work-admission failure.
pub fn declaration_equal_with_work<E>(
    left: &DeclarationKey,
    right: &DeclarationKey,
    work: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<bool, E> {
    Ok(text_equal_with_work(&left.package, &right.package, work)?
        && text_equal_with_work(&left.node, &right.node, work)?)
}
pub(crate) fn effective_equal_with_work<E>(
    left: &EffectiveId,
    right: &EffectiveId,
    work: &mut impl FnMut(u64) -> Result<(), E>,
) -> Result<bool, E> {
    work(1)?;
    let (left, right) = (left.owner_chain(), right.owner_chain());
    if left.len() != right.len() {
        return Ok(false);
    }
    for (left, right) in left.iter().zip(right) {
        work(1)?;
        if !text_equal_with_work(left.package(), right.package(), work)?
            || !text_equal_with_work(left.node(), right.node(), work)?
        {
            return Ok(false);
        }
    }
    Ok(true)
}

#[cfg(test)]
mod declaration_identity_tests {
    use super::{declaration_identity_text_with, DeclarationKey};
    use filament_canonical::Error;

    #[test]
    fn declaration_identity_encoding_returns_the_canonical_allocation_fault() {
        let key = DeclarationKey {
            package: "pkg".to_owned(),
            node: "node".to_owned(),
        };
        let result =
            declaration_identity_text_with(&key, |_| Err(Error::Allocation { requested: 64 }));

        assert!(matches!(result, Err(Error::Allocation { requested: 64 })));
    }
}

#[cfg(test)]
mod population_key_tests {
    use super::PopulationKey;
    use std::collections::BTreeMap;

    #[test]
    fn transparent_population_key_preserves_text_order_and_map_bytes() {
        let a = PopulationKey::decode("a".to_owned());
        let b = PopulationKey::decode("b".to_owned());
        assert!(a < b);
        assert_eq!(a.to_string(), "a");
        assert!(serde_json::to_vec(&a).is_ok_and(|bytes| bytes.as_slice() == br#""a""#));

        let mut map = BTreeMap::new();
        map.insert(b, 2_u8);
        map.insert(a, 1_u8);
        assert!(serde_json::to_vec(&map).is_ok_and(|bytes| bytes.as_slice() == br#"{"a":1,"b":2}"#));
    }
}

#[cfg(test)]
mod node_key_tests {
    use super::{
        declaring_node_key, effective_id_of, model_node_key, node_key_stop_refusal,
        population_node_key, DeclarationKey, ModelNodeIdentity,
    };
    use crate::model::refusal::ModelRefusalCause;
    use filament_exact::{Cancel, LimitKind, Stop};
    use fsl_semantics_value::test_context::context;

    fn declaration(package: &str, node: &str) -> DeclarationKey {
        DeclarationKey {
            package: package.to_owned(),
            node: node.to_owned(),
        }
    }

    #[test]
    fn model_node_key_is_the_borrowed_identity_owned() {
        let (bounds, storage) = context();
        let key = model_node_key("pkg", "model", "object_type", "T", &bounds, &storage)
            .expect("a model node key");
        let identity = ModelNodeIdentity::new("pkg", "model", "object_type", "T")
            .expect("a borrowed identity")
            .to_node_key(&bounds, &storage)
            .expect("an owned identity");
        assert_eq!(key, identity);
        assert_eq!(key.view().package(), "pkg");
        assert_eq!(key.view().path().count(), 3);
    }

    #[test]
    fn a_malformed_key_is_absent_and_refused_but_cancellation_propagates() {
        let (bounds, storage) = context();
        assert_eq!(
            declaring_node_key(&declaration("", "T"), "p", &bounds, &storage),
            Ok(None)
        );
        let stop = population_node_key(&declaration("", "P"), &bounds, &storage)
            .expect_err("an empty package has no key");
        let refusal = node_key_stop_refusal(stop).expect("a malformed key is refused");
        assert_eq!(refusal.cause, ModelRefusalCause::MalformedDeclaration);

        let cancel = Cancel::new();
        let cancelled = filament_exact::Bounds::new(*bounds.limits(), cancel.clone());
        cancel.cancel(filament_exact::CancelCause::Requested);
        let stop = declaring_node_key(&declaration("pkg", "T"), "p", &cancelled, &storage)
            .expect_err("cancellation stops the key");
        assert!(matches!(stop, Stop::Cancelled { .. }));
        assert_eq!(node_key_stop_refusal(stop.clone()), Err(stop));
    }

    #[test]
    fn effective_identity_text_is_bounded_by_the_text_input_limit() {
        let (bounds, storage) = context();
        let owner = effective_id_of(None, &declaration("pkg", "T"), &bounds, &storage)
            .expect("an owner identity");
        let member = effective_id_of(Some(&owner), &declaration("pkg", "T.f"), &bounds, &storage)
            .expect("a member identity");
        assert_eq!(member.owner_chain().len(), 2);

        let mut limits = *bounds.limits();
        limits.text_input_bytes = 2;
        let tight = filament_exact::Bounds::new(limits, Cancel::new());
        let stop = effective_id_of(None, &declaration("pkg", "T"), &tight, &storage)
            .expect_err("a three-byte package exceeds a two-byte limit");
        assert!(matches!(
            stop,
            Stop::ValueLimit {
                limit: LimitKind::TextInputBytes,
                bound: 2,
                ..
            }
        ));
    }
}
