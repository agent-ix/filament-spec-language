// SPDX-License-Identifier: AGPL-3.0-or-later
//! FR-304, FR-305: the S3 check of an authored model-to-implementation
//! abstraction relation (ADR-017 §3 AR-1 to AR-3), in the `check` core.
//!
//! A relation is a set of bindings, at most one per key: an object type's
//! [`ObjectBinding`], a population's [`PopulationBinding`] and an
//! operation's [`FrameBinding`]. [`SourceCheckedGraph::check_abstraction`] checks
//! the authored bindings against the admitted domain packages the unit
//! selects and produces the one [`CheckedAbstractionRelation`], or every
//! refusal; the relation's constructor is private to this module, so the
//! checker is its only writer.
//!
//! A relation may leave elements unbound: the unbound refusal belongs to the
//! item that references the element (FR-307), not to the relation.
//!
//! The Rust spellings are lexical keys that compare by bytes after S3 has
//! checked their Rust syntax (FR-304-AC-6); the S2 declaration form
//! (`fsl_forms::AbstractionDeclarationForm`) carries each spelling as
//! written.

use super::PackageTable;
use filament_checked::model::operation::OperationKey;
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::collections::BTreeSet;

use filament_exact::{EffectiveId, Identifier, NodeKey};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{AbstractionBindingForm, NameForm};
use fsl_foundation::{Code, Span};
use ix_trace_rs::string_edge;

use super::lowering::{
    generated_location, model_node_content, population_node_content, AdmittedModel, SemanticNode,
};
use super::node_key::{AbstractionTerm, FrameEntry, NodeKeyRefusal, ObjectEntry, PopulationEntry};
use super::node_key::{ModelOwner, NodeTag};
use super::SourceCheckedGraph;
use crate::model::domain_package::DomainPackageRecord;
use crate::model::key::{object_type_node_key, population_node_key};
use filament_checked::key::DeclarationKey;
use filament_checked::model::operation::OperationLookup;

/// A Rust path: a lexical key (FSpec FR-450 `rust-path`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RustPath(String);

/// A Rust field: an identifier or a tuple-field index (FSpec FR-450
/// `rust-field`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RustField(String);

/// A Rust parameter identifier (FSpec FR-450 `rust-name`).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RustParameter(String);

macro_rules! lexical_key {
    ($($name:ident),*) => {$(
        impl $name {
            /// The key holding `spelling`, compared by bytes.
            pub fn new(spelling: impl Into<String>) -> Self {
                Self(spelling.into())
            }

            /// The spelling.
            pub fn as_str(&self) -> &str {
                &self.0
            }
        }
    )*};
}
lexical_key!(RustPath, RustField, RustParameter);

/// A frame binding's receiver (FSpec FR-450 `rust-receiver`): the function's
/// method receiver `self`, or one parameter that carries the context object.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RustReceiver {
    /// The bound function's method receiver, `self`.
    SelfValue,
    /// The named function parameter.
    Parameter(RustParameter),
}

/// An object type's binding (ADR-017 AR-2).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObjectBinding {
    /// The Rust type representing the object.
    pub rust_type: RustPath,
    /// Each bound field's Rust field.
    pub fields: BTreeMap<Identifier, RustField>,
}

/// A population's binding (ADR-017 AR-2).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PopulationBinding {
    /// The path from the implementation state root to the collection.
    pub collection: RustPath,
}

/// An operation frame's binding (ADR-017 AR-2).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FrameBinding {
    /// The implementation function.
    pub function: RustPath,
    /// The function input that carries the operation's context object.
    pub receiver: RustReceiver,
    /// Each operation parameter's Rust parameter.
    pub parameters: BTreeMap<Identifier, RustParameter>,
}

/// Model references recorded for one checked operation-contract requirement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperationContractReferences {
    /// The operation anchor named by the source record, when present.
    pub operation: Option<NodeKey>,
    /// Object-type nodes read by the source record, in structural order.
    pub model_objects: Vec<NodeKey>,
    /// Population domains named by the source record, in canonical order.
    pub populations: Vec<CheckedOperationPopulation>,
}

/// One population domain retained by a checked operation-contract record.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct CheckedOperationPopulation {
    /// The population's declared member object-type node.
    pub member_type: NodeKey,
    /// The population's ordinal in its model package.
    pub ordinal: usize,
    /// The authored maximum, absent when the population is unbounded.
    pub maximum: Option<u64>,
}

/// The key of one binding. Keys order by element kind (object type,
/// population, operation), then by the key itself.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum AbstractionKey {
    /// An object type.
    Object(DeclarationKey),
    /// A population.
    Population(DeclarationKey),
    /// An operation frame.
    Frame(OperationKey),
}

impl AbstractionKey {
    /// The identity of the domain package that owns the element.
    pub fn package(&self) -> &str {
        match self {
            Self::Object(key) | Self::Population(key) => &key.package,
            Self::Frame(key) => &key.declaring.package,
        }
    }
}

/// One authored binding: a key and the value of the kind it keys.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum AuthoredBinding {
    /// An object type and its binding.
    Object {
        /// The object type's declaration key.
        key: DeclarationKey,
        /// The binding.
        value: ObjectBinding,
    },
    /// A population and its binding.
    Population {
        /// The population's declaration key.
        key: DeclarationKey,
        /// The binding.
        value: PopulationBinding,
    },
    /// An operation frame and its binding.
    Frame {
        /// The operation key.
        key: OperationKey,
        /// The binding.
        value: FrameBinding,
    },
}

impl AuthoredBinding {
    /// The binding's key.
    pub fn key(&self) -> AbstractionKey {
        match self {
            Self::Object { key, .. } => AbstractionKey::Object(key.clone()),
            Self::Population { key, .. } => AbstractionKey::Population(key.clone()),
            Self::Frame { key, .. } => AbstractionKey::Frame(key.clone()),
        }
    }
}

/// The `state`/`frame` and `state`/`operation_anchor` nodes of an operation
/// a clause or attempt of the unit names (FR-305).
#[derive(Clone, Eq, PartialEq)]
pub struct FrameNodes {
    frame: NodeKey,
    anchor: NodeKey,
}

impl DebugWith for FrameNodes {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        let Self { frame, anchor } = self;
        f.debug_struct("FrameNodes")
            .field("frame", &NodeKeyDebug(frame, table))
            .field("anchor", &NodeKeyDebug(anchor, table))
            .finish()
    }
}

impl std::fmt::Debug for FrameNodes {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl FrameNodes {
    /// The operation's `state`/`frame` node key.
    pub fn frame(&self) -> NodeKey {
        self.frame.clone()
    }

    /// The operation's `state`/`operation_anchor` node key.
    pub fn anchor(&self) -> NodeKey {
        self.anchor.clone()
    }
}

/// A checked frame binding: the authored binding and, when the operation is
/// named by a clause, attempt, template, or this abstraction, its nodes (FR-305).
#[derive(Clone, Eq, PartialEq)]
pub struct CheckedFrameBinding {
    binding: FrameBinding,
    frame_nodes: Option<FrameNodes>,
}

filament_semantic_value::debug_with_struct!(CheckedFrameBinding, "CheckedFrameBinding" { binding: plain, frame_nodes: with });

impl CheckedFrameBinding {
    /// The authored binding.
    pub fn binding(&self) -> &FrameBinding {
        &self.binding
    }

    /// The operation's frame and anchor nodes: `Some` when a clause, attempt,
    /// template, or abstraction binding names the operation, `None` otherwise.
    pub fn frame_nodes(&self) -> Option<FrameNodes> {
        self.frame_nodes.clone()
    }
}

/// A checked binding.
#[derive(Clone, Eq, PartialEq)]
pub enum CheckedBinding {
    /// An object type's binding.
    Object(ObjectBinding),
    /// A population's binding.
    Population(PopulationBinding),
    /// An operation frame's binding.
    Frame(CheckedFrameBinding),
}

impl DebugWith for CheckedBinding {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Object(binding) => f.debug_tuple("Object").field(binding).finish(),
            Self::Population(binding) => f.debug_tuple("Population").field(binding).finish(),
            Self::Frame(binding) => f.debug_tuple("Frame").field(&With(binding, table)).finish(),
        }
    }
}

impl std::fmt::Debug for CheckedBinding {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

/// The checked abstraction relation: at most one binding per key.
#[derive(Clone, Default, Eq, PartialEq)]
pub struct CheckedAbstractionRelation {
    bindings: BTreeMap<AbstractionKey, CheckedBinding>,
    /// The location of each `abstraction` declaration the bindings were read
    /// from, in source order; empty for a relation bound without source.
    sites: Vec<Location>,
}

filament_semantic_value::debug_with_struct!(CheckedAbstractionRelation, "CheckedAbstractionRelation" { bindings: values, sites: plain });

impl CheckedAbstractionRelation {
    /// This relation read from the declarations located at `sites`: the
    /// emitter writes one `declaration` occurrence of the relation node at
    /// each (FSpec FR-451).
    #[must_use]
    pub fn with_sites(mut self, sites: Vec<Location>) -> Self {
        self.sites = sites;
        self
    }

    /// The location of each declaration the bindings were read from.
    pub fn sites(&self) -> &[Location] {
        &self.sites
    }

    /// The binding of `key`, if bound.
    pub fn get(&self, key: &AbstractionKey) -> Option<&CheckedBinding> {
        self.bindings.get(key)
    }

    /// Every binding, in key order.
    pub fn iter(&self) -> impl Iterator<Item = (&AbstractionKey, &CheckedBinding)> {
        self.bindings.iter()
    }

    /// How many bindings there are.
    pub fn len(&self) -> usize {
        self.bindings.len()
    }

    /// Whether nothing is bound.
    pub fn is_empty(&self) -> bool {
        self.bindings.is_empty()
    }
}

/// The entry of a binding that is not admissible (ADR-017 AR-3).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum MalformedEntry {
    /// A frame binding maps a parameter to the receiver's spelling.
    ReceiverParameter {
        /// The operation parameter.
        parameter: Identifier,
        /// The Rust parameter, which is also the receiver.
        rust: RustParameter,
    },
    /// The key names a declaration that is not an object type.
    NotAnObjectType,
    /// The key names a declaration that is not a population.
    NotAPopulation,
    /// An object binding names a field the type does not declare.
    UnknownField(Identifier),
    /// A frame binding names a parameter the operation does not declare.
    UnknownParameter(Identifier),
    /// A frame binding omits a parameter the operation declares.
    OmittedParameter(Identifier),
    /// A frame binding binds one parameter twice.
    DuplicateEntry(Identifier),
    /// A frame binding maps two parameters to one Rust parameter.
    SharedRustParameter {
        /// The first operation parameter, in identifier order.
        first: Identifier,
        /// The second operation parameter.
        second: Identifier,
        /// The Rust parameter both map to.
        rust: RustParameter,
    },
}

/// Why S3 refused an authored binding (ADR-017 AR-3).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum AbstractionRefusal {
    /// The key resolves to no admitted declaration, or an operation key
    /// names a type that does not itself declare the operation.
    MissingDeclaration {
        /// The binding's key.
        key: AbstractionKey,
        /// The identity of the domain package that owns the key.
        package: String,
    },
    /// Two bindings for one key, equal or not.
    ConflictingBinding {
        /// The key.
        key: AbstractionKey,
        /// The earlier binding.
        first: Box<AuthoredBinding>,
        /// The later binding.
        second: Box<AuthoredBinding>,
    },
    /// A binding with a defective entry.
    MalformedDeclaration {
        /// The binding's key.
        key: AbstractionKey,
        /// The defective entry.
        entry: MalformedEntry,
    },
    /// A Rust spelling contains a malformed identifier or field segment
    /// (FSpec FR-450 rules 3 and 6).
    InvalidRustSpelling {
        /// The binding's key.
        key: AbstractionKey,
        /// The malformed segment, as written.
        segment: String,
        /// The span of that segment, excluding the quotes, when the spelling
        /// came from an authored abstraction declaration.
        span: Option<Span>,
    },
    /// An object binding binds one field twice, equal or not (FSpec FR-450
    /// rule 4).
    ConflictingField {
        /// The object type's key.
        key: AbstractionKey,
        /// The field.
        field: Identifier,
        /// The first binding's Rust field.
        first: RustField,
        /// The span of the first field binding.
        first_span: Span,
        /// The second binding's Rust field.
        second: RustField,
        /// The span of the second field binding.
        second_span: Span,
    },
    /// A name written in an `abstraction` declaration that names no
    /// declaration of its model's domain package: no key can be formed for it
    /// (FSpec FR-450 rule 1).
    UnresolvedName {
        /// The identity of the domain package the name's alias selects, when
        /// the alias names a model.
        package: Option<String>,
        /// The name as written, such as `M::T`.
        name: String,
        /// The span of the name.
        span: Span,
    },
    /// An admitted operation declares a parameter whose name is not an
    /// identifier: a broken check invariant.
    Internal(InternalFault),
    /// A `guarantee` declaration refused (FSpec FR-490), a `Relation` family
    /// declaration beside the relation.
    Guarantee(Box<super::guarantee::GuaranteeRefusal>),
    /// A `compose` declaration refused (FSpec FR-491), a `Relation` family
    /// declaration beside the relation.
    Composition(Box<super::composition::CompositionRefusal>),
    /// An `induction` declaration refused (FR-1064).
    Induction(Box<super::induction::InductionRefusal>),
    /// The relation checks but has no nodes, which a step relation reading it
    /// needs.
    RelationNodes(Box<AbstractionNodeRefusal>),
}

impl AbstractionRefusal {
    /// A relation with no nodes: the one mapping of `reason`, for `check` and
    /// for a binding.
    pub(super) fn of_nodes(reason: AbstractionNodeRefusal) -> Self {
        match classify_node_refusal(reason) {
            Err(fault) => Self::Internal(fault),
            Ok(reason) => Self::RelationNodes(Box::new(reason)),
        }
    }

    /// The catalog code.
    pub fn code(&self) -> Code {
        match self {
            Self::MissingDeclaration { .. } | Self::UnresolvedName { .. } => {
                Code::MissingDeclaration
            }
            Self::ConflictingBinding { .. }
            | Self::ConflictingField { .. }
            | Self::MalformedDeclaration { .. }
            | Self::InvalidRustSpelling { .. }
            | Self::RelationNodes(_) => Code::InvalidModelBinding,
            Self::Internal(_) => Code::RuntimeInvariant,
            Self::Guarantee(refusal) => refusal.code(),
            Self::Composition(refusal) => refusal.code(),
            Self::Induction(refusal) => refusal.code(),
        }
    }

    /// The catalog cause.
    pub fn cause(&self) -> &'static str {
        match self {
            Self::MissingDeclaration { .. } | Self::UnresolvedName { .. } => "missing-name",
            Self::ConflictingBinding { .. } | Self::ConflictingField { .. } => {
                "conflicting-binding"
            }
            Self::MalformedDeclaration { .. }
            | Self::InvalidRustSpelling { .. }
            | Self::RelationNodes(_) => "malformed-declaration",
            Self::Internal(_) => "established-invariant-broken",
            Self::Guarantee(refusal) => refusal.cause(),
            Self::Composition(refusal) => refusal.cause(),
            Self::Induction(refusal) => refusal.cause(),
        }
    }
}

/// The `Origin::TypeDeclaration` name an `abstraction` declaration is
/// located under (FSpec FR-451). `Origin` is the kernel's closed enum, which
/// has no abstraction variant, so the declaration kind rides in the name; the
/// space keeps it from naming a declared type, as a protocol's does.
pub(crate) fn declaration_origin(name: &str) -> String {
    format!("abstraction {name}")
}

/// The `Origin::TypeDeclaration` name for one authored abstraction frame
/// binding. The binding ordinal distinguishes links in the same relation;
/// the declared-spans table maps it to the binding's complete source span.
pub(crate) fn frame_binding_origin(name: &str, ordinal: usize) -> String {
    format!("abstraction {name} frame binding {ordinal}")
}

/// The names one `model` alias exports: its package identity and every
/// declaration of any kind, by artifact id (`M::<artifact>`).
#[derive(Clone, Debug)]
pub(super) struct ModelNames {
    package: String,
    exports: BTreeMap<Identifier, DeclarationKey>,
}

impl ModelNames {
    /// The identity of the domain package the alias selects.
    pub(super) fn package(&self) -> &str {
        &self.package
    }

    /// The declaration the alias exports as `name`.
    pub(super) fn export(&self, name: &Identifier) -> Option<&DeclarationKey> {
        self.exports.get(name)
    }

    /// Every declaration the alias exports, in name order.
    pub(super) fn exports(&self) -> impl Iterator<Item = &DeclarationKey> {
        self.exports.values()
    }
}

/// The names of each admitted model, by alias.
pub(super) fn model_names(models: &[AdmittedModel]) -> PackageTable<ModelNames> {
    let mut table = PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let exports = model
            .record_keys()
            .filter_map(|key| {
                let artifact =
                    crate::model::intake::type_identity_segment(&key.package, &key.node)?;
                Some((Identifier::new(artifact).ok()?, key.clone()))
            })
            .collect();
        let package = model.selection().identity.clone();
        table.insert(alias, &package.clone(), ModelNames { package, exports });
    }
    table
}

/// A written receiver as its typed form: FSpec FR-450's `self` is the
/// method receiver, any other spelling a parameter. This is the one place the
/// written text is read (FR-064's string-edge).
#[string_edge]
fn receiver_of(spelling: &str) -> RustReceiver {
    if spelling == "self" {
        RustReceiver::SelfValue
    } else {
        RustReceiver::Parameter(RustParameter::new(spelling))
    }
}

/// The parts of `name`, a `::`-separated model name, when it has `count`.
pub(super) fn name_parts(name: &NameForm, count: usize) -> Option<Vec<Identifier>> {
    let parts: Vec<Identifier> = name
        .name
        .split("::")
        .map(Identifier::new)
        .collect::<Result<_, _>>()
        .ok()?;
    (parts.len() == count).then_some(parts)
}

impl SourceCheckedGraph {
    /// FR-304: the relation the unit's `abstraction` declarations check to,
    /// when it holds any.
    pub fn abstraction(&self) -> Option<&CheckedAbstractionRelation> {
        self.abstraction.as_ref()
    }

    /// Where a refusal in the `index`th `abstraction` declaration is located:
    /// that declaration.
    pub(super) fn abstraction_location(&self, index: usize) -> Location {
        Location::root(Origin::TypeDeclaration {
            name: self
                .abstractions
                .get(index)
                .map(|declaration| declaration_origin(&declaration.name.name))
                .unwrap_or_default(),
        })
    }

    /// FR-304: the one relation the unit's `abstraction` declarations check
    /// to, with each declaration as a site, or `None` when the unit declares
    /// none. Every name is resolved against the admitted domain packages,
    /// then every binding is checked together, so key uniqueness spans the
    /// declarations (FSpec FR-450 rule 5). Refusals come in source order of
    /// the bindings, each with the index of its declaration.
    ///
    /// # Errors
    ///
    /// Every refused name and binding.
    pub(super) fn check_declared_abstraction(
        &self,
    ) -> Result<Option<CheckedAbstractionRelation>, Vec<(usize, AbstractionRefusal)>> {
        if self.abstractions.is_empty() {
            return Ok(None);
        }
        let items = self
            .abstractions
            .iter()
            .enumerate()
            .flat_map(|(index, declaration)| {
                declaration
                    .bindings
                    .iter()
                    .map(move |binding| (index, self.authored_binding(binding)))
            })
            .collect();
        let relation = self.check_resolved(items)?;
        let sites = (0..self.abstractions.len())
            .map(|index| self.abstraction_location(index))
            .collect();
        Ok(Some(relation.with_sites(sites)))
    }

    /// One written binding as an [`AuthoredBinding`], its names resolved.
    /// A name resolves to a declaration of any kind; whether that kind is the
    /// binding's is the check's (FSpec FR-450 rule 2).
    #[implements("FR-304-AC-6")]
    fn authored_binding(
        &self,
        binding: &AbstractionBindingForm,
    ) -> Result<AuthoredBinding, Box<AbstractionRefusal>> {
        let unresolved = |name: &NameForm| {
            Box::new(AbstractionRefusal::UnresolvedName {
                package: name
                    .name
                    .split("::")
                    .next()
                    .and_then(|alias| self.model_names.read(alias, None))
                    .map(|model| model.package.clone()),
                name: name.name.clone(),
                span: name.span,
            })
        };
        let export = |alias: &Identifier, name: &Identifier| {
            self.model_names
                .read(alias.as_str(), None)
                .and_then(|model| model.exports.get(name))
                .cloned()
        };
        let identifier = |name: &fsl_forms::DeclaredName| {
            Identifier::new(&name.name).map_err(|_| {
                Box::new(AbstractionRefusal::UnresolvedName {
                    package: None,
                    name: name.name.clone(),
                    span: name.span,
                })
            })
        };
        let invalid_rust_spelling =
            |key: AbstractionKey, spelling: &fsl_forms::RustSpelling, defect: super::PathDefect| {
                let start = spelling.span.start + 1 + defect.offset;
                Box::new(AbstractionRefusal::InvalidRustSpelling {
                    key,
                    segment: defect.segment.clone(),
                    span: Some(Span {
                        start,
                        end: start + defect.segment.len(),
                    }),
                })
            };
        match binding {
            AbstractionBindingForm::Object(form) => {
                let key = name_parts(&form.model_type, 2)
                    .and_then(|parts| export(&parts[0], &parts[1]))
                    .ok_or_else(|| unresolved(&form.model_type))?;
                let abstraction_key = AbstractionKey::Object(key.clone());
                if let Some(defect) = super::path_defect(&form.rust_type.text) {
                    return Err(invalid_rust_spelling(
                        abstraction_key,
                        &form.rust_type,
                        defect,
                    ));
                }
                let mut fields = BTreeMap::new();
                let mut written: BTreeMap<Identifier, (RustField, Span)> = BTreeMap::new();
                for field in &form.fields {
                    let name = identifier(&field.field)?;
                    if let Some(defect) = super::field_defect(&field.rust_field.text) {
                        return Err(invalid_rust_spelling(
                            abstraction_key.clone(),
                            &field.rust_field,
                            defect,
                        ));
                    }
                    let rust = RustField::new(&field.rust_field.text);
                    if let Some((first, first_span)) = written.get(&name) {
                        // FSpec FR-450 rule 4: a field bound twice, equal or
                        // not.
                        return Err(Box::new(AbstractionRefusal::ConflictingField {
                            key: AbstractionKey::Object(key),
                            field: name,
                            first: first.clone(),
                            first_span: *first_span,
                            second: rust,
                            second_span: field.span,
                        }));
                    }
                    written.insert(name.clone(), (rust.clone(), field.span));
                    fields.insert(name, rust);
                }
                Ok(AuthoredBinding::Object {
                    key,
                    value: ObjectBinding {
                        rust_type: RustPath::new(&form.rust_type.text),
                        fields,
                    },
                })
            }
            AbstractionBindingForm::Population(form) => {
                let key = name_parts(&form.population, 2)
                    .and_then(|parts| export(&parts[0], &parts[1]))
                    .ok_or_else(|| unresolved(&form.population))?;
                if let Some(defect) = super::path_defect(&form.collection.text) {
                    return Err(invalid_rust_spelling(
                        AbstractionKey::Population(key.clone()),
                        &form.collection,
                        defect,
                    ));
                }
                Ok(AuthoredBinding::Population {
                    key,
                    value: PopulationBinding {
                        collection: RustPath::new(&form.collection.text),
                    },
                })
            }
            AbstractionBindingForm::Frame(form) => {
                let parts =
                    name_parts(&form.operation, 3).ok_or_else(|| unresolved(&form.operation))?;
                let declaring =
                    export(&parts[0], &parts[1]).ok_or_else(|| unresolved(&form.operation))?;
                let key = OperationKey {
                    declaring,
                    operation: parts[2].clone(),
                };
                let abstraction_key = AbstractionKey::Frame(key.clone());
                if let Some(defect) = super::path_defect(&form.function.text) {
                    return Err(invalid_rust_spelling(
                        abstraction_key,
                        &form.function,
                        defect,
                    ));
                }
                let receiver_valid =
                    matches!(receiver_of(&form.receiver.text), RustReceiver::SelfValue)
                        || super::identifier_defect(&form.receiver.text).is_none();
                if !receiver_valid {
                    return Err(invalid_rust_spelling(
                        abstraction_key.clone(),
                        &form.receiver,
                        super::PathDefect {
                            segment: form.receiver.text.clone(),
                            offset: 0,
                        },
                    ));
                }
                let mut parameters = BTreeMap::new();
                for parameter in &form.parameters {
                    let name = identifier(&parameter.parameter)?;
                    if let Some(defect) = super::identifier_defect(&parameter.rust_parameter.text) {
                        return Err(invalid_rust_spelling(
                            abstraction_key.clone(),
                            &parameter.rust_parameter,
                            defect,
                        ));
                    }
                    let rust = RustParameter::new(&parameter.rust_parameter.text);
                    if parameters.insert(name.clone(), rust).is_some() {
                        return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: AbstractionKey::Frame(key),
                            entry: MalformedEntry::DuplicateEntry(name),
                        }));
                    }
                }
                Ok(AuthoredBinding::Frame {
                    key,
                    value: FrameBinding {
                        function: RustPath::new(&form.function.text),
                        receiver: receiver_of(&form.receiver.text),
                        parameters,
                    },
                })
            }
        }
    }

    /// FR-304, FR-305: checks `bindings`, in source order, against the
    /// admitted domain packages. Every refused binding is reported, in
    /// source order, and a refusal yields no relation.
    ///
    /// # Errors
    ///
    /// Every [`AbstractionRefusal`] of the bindings.
    pub fn check_abstraction(
        &self,
        bindings: &[AuthoredBinding],
    ) -> Result<CheckedAbstractionRelation, Vec<AbstractionRefusal>> {
        let items = bindings
            .iter()
            .map(|binding| ((), Ok(binding.clone())))
            .collect();
        self.check_resolved(items)
            .map_err(|found| found.into_iter().map(|(_, refusal)| refusal).collect())
    }

    /// As [`Self::check_abstraction`] over bindings whose names may have
    /// failed to resolve, each tagged with where it was written: refusals
    /// come in the order of `items`, each with its binding's tag.
    fn check_resolved<T: Copy>(
        &self,
        items: Vec<(T, Result<AuthoredBinding, Box<AbstractionRefusal>>)>,
    ) -> Result<CheckedAbstractionRelation, Vec<(T, AbstractionRefusal)>> {
        let mut accepted: BTreeMap<AbstractionKey, AuthoredBinding> = BTreeMap::new();
        let mut refusals = Vec::new();
        for (tag, item) in items {
            let binding = match item {
                Ok(binding) => binding,
                Err(refusal) => {
                    refusals.push((tag, *refusal));
                    continue;
                }
            };
            if let Err(refusal) = self.admit_binding(&binding) {
                refusals.push((tag, *refusal));
                continue;
            }
            match accepted.entry(binding.key()) {
                std::collections::btree_map::Entry::Vacant(slot) => {
                    slot.insert(binding);
                }
                std::collections::btree_map::Entry::Occupied(first) => {
                    refusals.push((
                        tag,
                        AbstractionRefusal::ConflictingBinding {
                            key: first.key().clone(),
                            first: Box::new(first.get().clone()),
                            second: Box::new(binding),
                        },
                    ));
                }
            }
        }
        if !refusals.is_empty() {
            return Err(refusals);
        }
        let bindings = accepted
            .into_iter()
            .map(|(key, binding)| {
                let checked = match binding {
                    AuthoredBinding::Object { value, .. } => CheckedBinding::Object(value),
                    AuthoredBinding::Population { value, .. } => CheckedBinding::Population(value),
                    AuthoredBinding::Frame { key, value } => {
                        CheckedBinding::Frame(CheckedFrameBinding {
                            frame_nodes: self.frame_nodes(&key),
                            binding: value,
                        })
                    }
                };
                (key, checked)
            })
            .collect();
        Ok(CheckedAbstractionRelation {
            bindings,
            sites: Vec::new(),
        })
    }

    /// Whether `binding` is admissible on its own: its Rust spellings are
    /// valid, its key resolves and its maps are well formed.
    #[implements("FR-304-AC-6")]
    fn admit_binding(&self, binding: &AuthoredBinding) -> Result<(), Box<AbstractionRefusal>> {
        validate_binding_rust_syntax(binding)?;
        let missing = |key: AbstractionKey| {
            Box::new(AbstractionRefusal::MissingDeclaration {
                package: key.package().to_owned(),
                key,
            })
        };
        // FSpec FR-450 rule 2: a key that names a declaration of another
        // kind is malformed, not missing.
        let unresolved = |key: &DeclarationKey, wrong: MalformedEntry| {
            if self.checked.declaration_keys().contains(key) {
                Box::new(AbstractionRefusal::MalformedDeclaration {
                    key: binding.key(),
                    entry: wrong,
                })
            } else {
                missing(binding.key())
            }
        };
        match binding {
            AuthoredBinding::Object { key, value } => {
                let context = self
                    .checked
                    .object_types()
                    .get(key)
                    .ok_or_else(|| unresolved(key, MalformedEntry::NotAnObjectType))?;
                if !self.is_object_type_node(key) {
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: binding.key(),
                        entry: MalformedEntry::NotAnObjectType,
                    }));
                }
                for field in value.fields.keys() {
                    if self
                        .scope
                        .types()
                        .attribute(context.clone(), field.as_str())
                        .is_none()
                    {
                        return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: binding.key(),
                            entry: MalformedEntry::UnknownField(field.clone()),
                        }));
                    }
                }
                Ok(())
            }
            AuthoredBinding::Population { key, .. } => {
                if self.checked.population_keys().contains_key(key) {
                    Ok(())
                } else {
                    Err(unresolved(key, MalformedEntry::NotAPopulation))
                }
            }
            AuthoredBinding::Frame { key, value } => {
                let context = self
                    .checked
                    .object_types()
                    .get(&key.declaring)
                    .ok_or_else(|| unresolved(&key.declaring, MalformedEntry::NotAnObjectType))?;
                if !self.is_object_type_node(&key.declaring) {
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: binding.key(),
                        entry: MalformedEntry::NotAnObjectType,
                    }));
                }
                let OperationLookup::Declared {
                    declaring,
                    operation,
                } = self.scope.operations().resolve(
                    self.scope.types(),
                    context.clone(),
                    key.operation.as_str(),
                )
                else {
                    return Err(missing(binding.key()));
                };
                if declaring != *context {
                    return Err(missing(binding.key()));
                }
                let malformed = |entry| {
                    Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: binding.key(),
                        entry,
                    })
                };
                let declared: BTreeSet<&str> = operation
                    .parameters()
                    .iter()
                    .map(|(name, _)| name.as_str())
                    .collect();
                if let Some(unknown) = value
                    .parameters
                    .keys()
                    .find(|name| !declared.contains(name.as_str()))
                {
                    return Err(malformed(MalformedEntry::UnknownParameter(unknown.clone())));
                }
                if let Some((omitted, _)) = operation
                    .parameters()
                    .iter()
                    .find(|(name, _)| !value.parameters.keys().any(|bound| bound.as_str() == name))
                {
                    return Err(malformed(MalformedEntry::OmittedParameter(
                        Identifier::new(omitted).map_err(|_| {
                            Box::new(AbstractionRefusal::Internal(InternalFault::new(
                                "check.abstraction",
                                "operation-parameter-is-an-identifier",
                            )))
                        })?,
                    )));
                }
                if let RustReceiver::Parameter(receiver) = &value.receiver {
                    if let Some((parameter, _)) =
                        value.parameters.iter().find(|(_, rust)| *rust == receiver)
                    {
                        return Err(malformed(MalformedEntry::ReceiverParameter {
                            parameter: parameter.clone(),
                            rust: receiver.clone(),
                        }));
                    }
                }
                let mut seen: BTreeMap<&RustParameter, &Identifier> = BTreeMap::new();
                for (parameter, rust) in &value.parameters {
                    if let Some(first) = seen.insert(rust, parameter) {
                        return Err(malformed(MalformedEntry::SharedRustParameter {
                            first: first.clone(),
                            second: parameter.clone(),
                            rust: rust.clone(),
                        }));
                    }
                }
                Ok(())
            }
        }
    }

    /// Whether the node of `declaration` is a `model`/`object_type` node, the
    /// only target kind FSpec FR-451 admits: a systems interface is an object
    /// type record whose node is another form.
    fn is_object_type_node(&self, declaration: &DeclarationKey) -> bool {
        let Some(node) = self.checked.object_nodes().get(declaration) else {
            return false;
        };
        object_type_node_key(declaration).is_ok_and(|plain| plain == *node)
    }

    /// FR-305: the nodes of the frame of the operation `key` names, when a
    /// clause or attempt of the unit names it.
    fn frame_nodes(&self, key: &OperationKey) -> Option<FrameNodes> {
        let context = self.checked.object_types().get(&key.declaring)?.clone();
        self.checked
            .operation_frames()
            .iter()
            .find(|frame| {
                frame.operation().declaring() == &context
                    && frame.operation().declaration().name() == key.operation.as_str()
            })
            .map(|frame| FrameNodes {
                frame: frame.frame().clone(),
                anchor: frame.anchor().clone(),
            })
    }

    /// ADR-017 AR-4 "Referenced elements": the keys of the model elements
    /// the requirement record at `item` references, or `None` when `item`
    /// names no record. For an operation record, this includes both the
    /// operation frame and its declaring object type.
    ///
    /// # Errors
    ///
    /// An internal fault when a reference names a declaration the package
    /// does not hold.
    #[implements("FR-307-AC-5", "FR-307-AC-7")]
    pub fn item_elements(
        &self,
        item: &OccurrenceKey,
    ) -> Option<Result<BTreeSet<AbstractionKey>, InternalFault>> {
        let references = self.requirements.get(item)?.references();
        let fault = |invariant| InternalFault::new("check.item-elements", invariant);
        let object = |id| {
            self.checked
                .object_types()
                .iter()
                .find_map(|(key, identity)| (*identity == id).then(|| key.clone()))
                .ok_or_else(|| fault("referenced-object-is-admitted"))
        };
        let mut elements = BTreeSet::new();
        let resolved = (|| -> Result<(), InternalFault> {
            for id in &references.objects {
                elements.insert(AbstractionKey::Object(object(id.clone())?));
            }
            for domain in &references.populations {
                let key = self
                    .checked
                    .population_keys()
                    .iter()
                    .find_map(|(key, population)| (population == domain).then(|| key.clone()))
                    .ok_or_else(|| fault("referenced-population-is-admitted"))?;
                elements.insert(AbstractionKey::Population(key));
            }
            if let Some((declaring, name)) = &references.operation {
                let declaring = object(declaring.clone())?;
                elements.insert(AbstractionKey::Object(declaring.clone()));
                elements.insert(AbstractionKey::Frame(OperationKey {
                    declaring,
                    operation: Identifier::new(name)
                        .map_err(|_| fault("referenced-operation-name-is-an-identifier"))?,
                }));
            }
            Ok(())
        })();
        Some(resolved.map(|()| elements))
    }

    /// FR-940: the model object-type nodes recorded by a requirement item, without
    /// re-walking its expression.
    ///
    /// # Errors
    ///
    /// An internal fault when a recorded object has no checked model node.
    pub fn item_object_nodes(
        &self,
        item: &OccurrenceKey,
    ) -> Option<Result<Vec<NodeKey>, InternalFault>> {
        let references = self.requirements.get(item)?.references();
        Some(
            references
                .objects
                .iter()
                .map(|identity| {
                    self.checked
                        .object_types()
                        .iter()
                        .find_map(|(declaration, known)| (known == identity).then_some(declaration))
                        .and_then(|declaration| self.checked.object_nodes().get(declaration))
                        .cloned()
                        .ok_or_else(|| {
                            InternalFault::new(
                                "check.item-elements",
                                "referenced-object-has-a-model-node",
                            )
                        })
                })
                .collect(),
        )
    }

    /// FR-307: the context object, declaring object and frame referenced by
    /// one bound operation of an invariant item. `context` and `declaring`
    /// are checked model nodes supplied by the operation census; this method
    /// resolves them through the retained checked graph rather than rebuilding
    /// declaration identities from names.
    #[implements("FR-307-AC-7")]
    pub fn operation_item_elements(
        &self,
        item: &OccurrenceKey,
        context: &NodeKey,
        declaring: &NodeKey,
        operation: &Identifier,
    ) -> Option<Result<BTreeSet<AbstractionKey>, InternalFault>> {
        let references = self.requirements.get(item)?.references();
        let fault = |invariant| InternalFault::new("check.operation-item-elements", invariant);
        let declaration = |node: &NodeKey| {
            self.checked
                .object_nodes()
                .iter()
                .find_map(|(declaration, known)| (known == node).then(|| declaration.clone()))
                .ok_or_else(|| fault("checked-operation-node-is-an-object-type"))
        };
        Some((|| {
            let context_declaration = declaration(context)?;
            let declaring_declaration = declaration(declaring)?;
            let item_names_context = references.objects.iter().any(|identity| {
                self.checked
                    .object_types()
                    .iter()
                    .find_map(|(key, known)| (known == identity).then_some(key))
                    .and_then(|key| self.checked.object_nodes().get(key))
                    == Some(context)
            });
            if !item_names_context {
                return Err(fault("invariant-item-names-operation-context"));
            }
            Ok(BTreeSet::from([
                AbstractionKey::Object(context_declaration),
                AbstractionKey::Object(declaring_declaration.clone()),
                AbstractionKey::Frame(OperationKey {
                    declaring: declaring_declaration,
                    operation: operation.clone(),
                }),
            ]))
        })())
    }

    /// The model nodes named by a checked operation-contract requirement.
    #[implements("FR-104-AC-5", "FSpec-FR-208-AC-9")]
    pub fn item_operation_contract_references(
        &self,
        item: &OccurrenceKey,
    ) -> Option<Result<CheckedOperationContractReferences, InternalFault>> {
        let record = self.requirements.get(item)?;
        Some((|| {
            let references = record.references();
            let fault = |invariant| {
                InternalFault::new("check.item-operation-contract-references", invariant)
            };

            let mut model_objects = references
                .objects
                .iter()
                .map(|identity| {
                    self.checked
                        .object_types()
                        .iter()
                        .chain(self.checked.owner_types().iter())
                        .find_map(|(declaration, known)| (known == identity).then_some(declaration))
                        .and_then(|declaration| self.checked.object_nodes().get(declaration))
                        .cloned()
                        .ok_or_else(|| fault("referenced-object-has-a-model-node"))
                })
                .collect::<Result<Vec<_>, _>>()?;
            model_objects.sort();

            let operation = references
                .operation
                .as_ref()
                .map(|(declaring, name)| {
                    self.checked
                        .operation_frames()
                        .iter()
                        .find(|frame| {
                            frame.operation().declaring() == declaring
                                && frame.operation().declaration().name() == name
                        })
                        .map(|frame| frame.anchor().clone())
                        .ok_or_else(|| fault("referenced-operation-has-an-operation-anchor"))
                })
                .transpose()?;

            let mut populations = references
                .populations
                .iter()
                .map(|population| {
                    let member_type = self
                        .operation_population_member(&population.object())
                        .cloned()
                        .ok_or_else(|| {
                            fault("referenced-population-member-type-has-a-model-node")
                        })?;
                    Ok(CheckedOperationPopulation {
                        member_type,
                        ordinal: population.ordinal(),
                        maximum: population.maximum(),
                    })
                })
                .collect::<Result<Vec<_>, InternalFault>>()?;
            populations.sort_by(|left, right| {
                (&left.member_type, left.ordinal).cmp(&(&right.member_type, right.ordinal))
            });

            Ok(CheckedOperationContractReferences {
                operation,
                model_objects,
                populations,
            })
        })())
    }

    #[implements("FR-104-AC-5", "FSpec-FR-208-AC-9")]
    fn operation_population_member(&self, identity: &EffectiveId) -> Option<&NodeKey> {
        let object = self
            .checked
            .object_types()
            .iter()
            .find_map(|(declaration, known)| (known == identity).then_some(declaration));
        let declaration = object.or_else(|| {
            self.checked.owner_types().iter().find_map(|(declaration, known)| {
                if known != identity {
                    return None;
                }
                self.selected_model_views().values().any(|view| {
                    view.domain_package().records.iter().any(|record| {
                        matches!(record, DomainPackageRecord::Process(process) if &process.key == declaration)
                    })
                }).then_some(declaration)
            })
        })?;
        self.checked.object_nodes().get(declaration)
    }
}

/// The nodes the emitter writes for a checked relation (FSpec FR-451,
/// FR-306): the one `correspondence`/`abstraction_relation` node, and the
/// `model`/`object_type` and `relation`/`population` nodes it names that the checked graph does not hold.
#[derive(Clone, Debug)]
pub struct AbstractionNodes {
    relation: SemanticNode,
    support: Vec<SemanticNode>,
    sites: Vec<Location>,
}

impl AbstractionNodes {
    /// The relation node.
    pub fn relation(&self) -> &SemanticNode {
        &self.relation
    }

    /// The nodes the relation names that the checked graph does not hold,
    /// ascending by key.
    pub fn support(&self) -> &[SemanticNode] {
        &self.support
    }

    /// The location of each of the relation node's `declaration`
    /// occurrences, in order: one per declaration the relation was read from,
    /// or the package root for a relation bound without source. Each
    /// supporting node has one `generated` occurrence at the first.
    pub fn sites(&self) -> &[Location] {
        &self.sites
    }
}

/// Why a checked relation has no nodes.
#[derive(Clone, Debug, Eq, Hash, PartialEq, thiserror::Error)]
pub enum AbstractionNodeRefusal {
    /// The key names no `model`/`object_type` node of an admitted domain
    /// package: the declaration is not an object type, or its node is a
    /// systems interface, which FSpec FR-451 does not admit as a target.
    #[error("{key:?} is no `model`/`object_type` node of an admitted domain package")]
    NotAnObjectTypeNode {
        /// The declaration.
        key: DeclarationKey,
    },
    /// A population binding's declaration has an empty package identity or
    /// node, so it names no `model`/`population` node.
    #[error("{key:?} names no `relation`/`population` node")]
    NotAPopulationNode {
        /// The declaration.
        key: DeclarationKey,
    },
    /// A Rust path has an empty segment, so it has no array of segments.
    #[error("the Rust path {spelling:?} has an empty segment")]
    EmptyRustSegment {
        /// The path as authored.
        spelling: String,
    },
    /// A node has no key.
    #[error(transparent)]
    Key(#[from] NodeKeyRefusal),
    /// The relation node's structural key cannot be formed.
    #[error("the abstraction relation node has no structural key")]
    UnkeyedRelation,
    /// A binding's kind disagrees with its key's: a broken check invariant.
    #[error("a check invariant is broken: {0:?}")]
    Internal(Box<InternalFault>),
}

/// Separates a broken check invariant from an authored, typed refusal.
pub(super) fn classify_node_refusal(
    reason: AbstractionNodeRefusal,
) -> Result<AbstractionNodeRefusal, InternalFault> {
    match reason {
        AbstractionNodeRefusal::Internal(fault) => Err(*fault),
        reason => Ok(reason),
    }
}

/// Validate public `AuthoredBinding` values that did not come through an
/// authored form, where the exact source span is unavailable.
#[implements("FR-304-AC-6")]
fn validate_binding_rust_syntax(binding: &AuthoredBinding) -> Result<(), Box<AbstractionRefusal>> {
    let key = binding.key();
    let invalid = |defect: super::PathDefect| {
        Box::new(AbstractionRefusal::InvalidRustSpelling {
            key: key.clone(),
            segment: defect.segment,
            span: None,
        })
    };
    let path = |spelling: &RustPath| super::path_defect(spelling.as_str());
    let identifier = |spelling: &str| super::identifier_defect(spelling);
    match binding {
        AuthoredBinding::Object { value, .. } => {
            if let Some(defect) = path(&value.rust_type) {
                return Err(invalid(defect));
            }
            for field in value.fields.values() {
                if let Some(defect) = super::field_defect(field.as_str()) {
                    return Err(invalid(defect));
                }
            }
        }
        AuthoredBinding::Population { value, .. } => {
            if let Some(defect) = path(&value.collection) {
                return Err(invalid(defect));
            }
        }
        AuthoredBinding::Frame { value, .. } => {
            if let Some(defect) = path(&value.function) {
                return Err(invalid(defect));
            }
            if let RustReceiver::Parameter(receiver) = &value.receiver {
                if let Some(defect) = identifier(receiver.as_str()) {
                    return Err(invalid(defect));
                }
            }
            for parameter in value.parameters.values() {
                if let Some(defect) = identifier(parameter.as_str()) {
                    return Err(invalid(defect));
                }
            }
        }
    }
    Ok(())
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod syntax_tests {
    use super::*;
    use filament_exact::Identifier;
    use std::collections::BTreeMap;

    #[ix_trace_rs::trace("FR-304-AC-6")]
    #[test]
    fn public_authored_bindings_reject_bad_spellings_without_invented_spans() {
        let model = DeclarationKey {
            package: "example/shop".to_owned(),
            node: "Order".to_owned(),
        };
        let field = Identifier::new("id").expect("field key is an identifier");
        let operation = OperationKey {
            declaring: model.clone(),
            operation: Identifier::new("pay").expect("operation key is an identifier"),
        };
        let bindings = [
            AuthoredBinding::Object {
                key: model.clone(),
                value: ObjectBinding {
                    rust_type: RustPath::new("9lives"),
                    fields: BTreeMap::new(),
                },
            },
            AuthoredBinding::Object {
                key: model.clone(),
                value: ObjectBinding {
                    rust_type: RustPath::new("Order"),
                    fields: BTreeMap::from([(field, RustField::new("01"))]),
                },
            },
            AuthoredBinding::Population {
                key: model.clone(),
                value: PopulationBinding {
                    collection: RustPath::new("module::type"),
                },
            },
            AuthoredBinding::Frame {
                key: operation,
                value: FrameBinding {
                    function: RustPath::new("module::pay"),
                    receiver: RustReceiver::Parameter(RustParameter::new("0")),
                    parameters: BTreeMap::new(),
                },
            },
        ];
        for binding in bindings {
            let refusal = validate_binding_rust_syntax(&binding)
                .expect_err("invalid public spelling is refused");
            assert!(matches!(
                refusal.as_ref(),
                AbstractionRefusal::InvalidRustSpelling { span: None, .. }
            ));
        }
    }
}

/// `path` as FSpec FR-451's `RustPath`: its `::`-separated segments.
fn rust_path(path: &RustPath) -> Result<Vec<String>, AbstractionNodeRefusal> {
    let segments: Vec<String> = path.as_str().split("::").map(str::to_owned).collect();
    if segments.iter().any(String::is_empty) {
        return Err(AbstractionNodeRefusal::EmptyRustSegment {
            spelling: path.as_str().to_owned(),
        });
    }
    Ok(segments)
}

/// `receiver` as FSpec FR-451's `RustReceiver`: `"self"` or the parameter.
fn receiver_spelling(receiver: &RustReceiver) -> String {
    match receiver {
        RustReceiver::SelfValue => "self".to_owned(),
        RustReceiver::Parameter(parameter) => parameter.as_str().to_owned(),
    }
}

/// The nodes a relation names that the checked graph does not hold, as they
/// are found.
#[derive(Default)]
struct Support {
    nodes: BTreeMap<NodeKey, SemanticNode>,
}

impl SourceCheckedGraph {
    /// FSpec FR-451, FR-306: the nodes the emitter writes for `relation`. The
    /// relation node's key is derived from the package and the nodes its
    /// bindings target, so a change of a bound Rust spelling changes the
    /// node's body and not its key. Its `dependencies` are the unique set of
    /// every target in ascending structural id order.
    ///
    /// # Errors
    ///
    /// An [`AbstractionNodeRefusal`] when a binding names no object type node
    /// or a Rust path has no segments.
    pub fn abstraction_nodes(
        &self,
        relation: &CheckedAbstractionRelation,
    ) -> Result<AbstractionNodes, AbstractionNodeRefusal> {
        let mut support = Support::default();
        let mut objects = Vec::new();
        let mut populations = Vec::new();
        let mut frames = Vec::new();
        for (key, binding) in relation.iter() {
            match (key, binding) {
                (AbstractionKey::Object(declaration), CheckedBinding::Object(value)) => {
                    objects.push(ObjectEntry::new(
                        self.object_target(declaration, &mut support)?,
                        rust_path(&value.rust_type)?,
                        value
                            .fields
                            .iter()
                            .map(|(field, rust)| {
                                (field.as_str().to_owned(), rust.as_str().to_owned())
                            })
                            .collect(),
                    ));
                }
                (AbstractionKey::Population(declaration), CheckedBinding::Population(value)) => {
                    populations.push(PopulationEntry::new(
                        self.population_target(declaration, &mut support)?,
                        rust_path(&value.collection)?,
                    ));
                }
                (AbstractionKey::Frame(operation), CheckedBinding::Frame(checked)) => {
                    let value = checked.binding();
                    frames.push(FrameEntry::new(
                        self.object_target(&operation.declaring, &mut support)?,
                        operation.operation.as_str().to_owned(),
                        rust_path(&value.function)?,
                        receiver_spelling(&value.receiver),
                        value
                            .parameters
                            .iter()
                            .map(|(parameter, rust)| {
                                (parameter.as_str().to_owned(), rust.as_str().to_owned())
                            })
                            .collect(),
                    ));
                }
                (
                    AbstractionKey::Object(_)
                    | AbstractionKey::Population(_)
                    | AbstractionKey::Frame(_),
                    CheckedBinding::Object(_)
                    | CheckedBinding::Population(_)
                    | CheckedBinding::Frame(_),
                ) => {
                    return Err(AbstractionNodeRefusal::Internal(Box::new(
                        InternalFault::new("check.abstraction", "binding-kind-matches-key-kind"),
                    )));
                }
            }
        }
        let term = AbstractionTerm::new(objects, populations, frames);
        let operands = term
            .targets()?
            .into_iter()
            .map(filament_exact::PathSegment::Node)
            .collect();
        // The package's abstraction-decls merge into this one node with
        // `declaration: None`, so FR-322 keys it by the derived path
        // `[node_tag, semantic_form, ...operands]` over the target nodes.
        // The FSpec FR-451 wording is tracked in QSL-3960.
        let key = super::derived_node_key(
            self.checked().package_name(),
            NodeTag::Correspondence,
            "abstraction_relation",
            operands,
            0,
        )
        .map_err(|_| AbstractionNodeRefusal::UnkeyedRelation)?;
        let node = SemanticNode::abstraction_relation(key, term);
        Ok(AbstractionNodes {
            relation: node,
            support: support.nodes.into_values().collect(),
            sites: match relation.sites() {
                [] => vec![generated_location()],
                declared => declared.to_vec(),
            },
        })
    }

    /// The key of the `model`/`object_type` node of `declaration`, adding the
    /// node to `support` when the checked graph does not hold it.
    fn object_target(
        &self,
        declaration: &DeclarationKey,
        support: &mut Support,
    ) -> Result<NodeKey, AbstractionNodeRefusal> {
        let refused = || AbstractionNodeRefusal::NotAnObjectTypeNode {
            key: declaration.clone(),
        };
        let key = self
            .checked
            .object_nodes()
            .get(declaration)
            .ok_or_else(refused)?
            .clone();
        if self.semantic_graph.node(key.clone()).is_some() || support.nodes.contains_key(&key) {
            return Ok(key);
        }
        // A domain record whose node is not an `object_type` (a systems
        // interface) keys to another node than this content does.
        if object_type_node_key(declaration).map_err(|_| refused())? != key {
            return Err(refused());
        }
        let owner = ModelOwner::new(declaration.package.clone(), declaration.node.clone())
            .map_err(|_| refused())?;
        let node = SemanticNode::declared(
            key.clone(),
            model_node_content(owner, NodeTag::Model, "object_type"),
        );
        support.nodes.insert(key.clone(), node);
        Ok(key)
    }

    /// The key of the `relation`/`population` node of `declaration`, adding
    /// it to `support`.
    fn population_target(
        &self,
        declaration: &DeclarationKey,
        support: &mut Support,
    ) -> Result<NodeKey, AbstractionNodeRefusal> {
        let refused = || AbstractionNodeRefusal::NotAPopulationNode {
            key: declaration.clone(),
        };
        let key = population_node_key(declaration).map_err(|_| refused())?;
        let owner = ModelOwner::new(declaration.package.clone(), declaration.node.clone())
            .map_err(|_| refused())?;
        let node = SemanticNode::declared(key.clone(), population_node_content(owner));
        support.nodes.insert(key.clone(), node);
        Ok(key)
    }
}
