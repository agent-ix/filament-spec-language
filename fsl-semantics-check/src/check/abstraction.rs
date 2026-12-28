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

use super::exact_ops::Exact;
use super::PackageTable;
use filament_checked::model::operation::OperationKey;
use filament_semantic_value::declaration::CompositeShape;
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};
use ix_trace_rs::implements;
use std::collections::BTreeMap;
use std::collections::BTreeSet;

use filament_exact::{Bounds, EffectiveId, Identifier, NodeKey, Stop, StorageBudget, ValueType};
use filament_semantic_value::catalog::InternalFault;
use filament_semantic_value::location::{
    ExpressionLocation as Location, ExpressionOwner as Origin,
};
use filament_semantic_value::provenance::OccurrenceKey;
use fsl_forms::{
    AbstractionBindingForm, FieldSelectorForm, FrameBindingForm, NameForm,
    RelationshipSelectorKind, RustSpelling, ValueViewForm,
};
use fsl_foundation::{Code, Span};
use ix_trace_rs::string_edge;

use super::lowering::{
    generated_location, model_node_content, population_node_content, AdmittedModel,
    SelectedModelUnion, SelectedModelUnionPayload, SemanticNode,
};
use super::node_key::{
    AbstractionTerm, FrameEntry, NodeKeyRefusal, ObjectEntry, PopulationEntry, RelationshipEntry,
    ValueViewEntry,
};
use super::node_key::{ModelOwner, NodeTag};
use super::SourceCheckedGraph;
use crate::model::domain_package::DomainPackageRecord;
use crate::model::key::{object_type_node_key, population_node_key, record_node_key};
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

/// A Rust identifier used by record, enum, and union members.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RustIdentifier(String);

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
lexical_key!(RustPath, RustField, RustParameter, RustIdentifier);

/// The selected Rust field or getter in an authored object mapping.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum RustFieldSelector {
    /// Direct field.
    Field(RustField),
    /// Getter method path.
    Getter(RustPath),
}

impl RustFieldSelector {
    /// The selector's Rust spelling.
    pub fn as_str(&self) -> &str {
        match self {
            Self::Field(field) => field.as_str(),
            Self::Getter(path) => path.as_str(),
        }
    }
}

/// A Rust target for a member of a value view: ordinary variants and named
/// fields are identifiers; tuple positions are Rust field indices.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum RustMemberName {
    /// A named record field, enum case, or union variant.
    Identifier(RustIdentifier),
    /// A positional tuple field.
    TupleField(RustField),
}

impl RustMemberName {
    /// The spelling used in the Rust value type.
    pub fn as_str(&self) -> &str {
        match self {
            Self::Identifier(name) => name.as_str(),
            Self::TupleField(name) => name.as_str(),
        }
    }
}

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
    /// The direct Rust field carrying stable model identity, when authored.
    pub identity: Option<RustField>,
    /// Each bound field's Rust field.
    pub fields: BTreeMap<Identifier, RustField>,
    /// Constructor, getter and conversion selections authored for this object.
    pub adapters: ObjectBindingAdapters,
}

/// Extra Rust entry points for building and observing an object.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct ObjectBindingAdapters {
    /// The constructor and its model arguments in call order.
    pub constructor: Option<(RustPath, Vec<Identifier>)>,
    /// Each model field observed through a getter.
    pub getters: BTreeMap<Identifier, RustPath>,
    /// The forward and inverse conversion for each selected field.
    pub conversions: BTreeMap<Identifier, [RustPath; 2]>,
}

/// A population's binding (ADR-017 AR-2).
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct PopulationBinding {
    /// The path from the implementation state root to the collection.
    pub collection: RustPath,
}

/// A relationship extent's direct fields and collection path.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct RelationshipBinding {
    /// The path from the implementation state root to the extent collection.
    pub collection: RustPath,
    /// Field holding the source endpoint reference.
    pub source: RustField,
    /// Field holding the target endpoint reference.
    pub target: RustField,
    /// Source-end position when the model end is ordered.
    pub source_position: Option<RustField>,
    /// Target-end position when the model end is ordered.
    pub target_position: Option<RustField>,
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
    /// Authored result, type, effect and executor selections.
    pub adapters: FrameBindingAdapters,
}

/// Extra operation binding selections retained from the checked declaration.
#[derive(Clone, Debug, Default, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub struct FrameBindingAdapters {
    /// Rust constructor paths and their model result union tags.
    pub outcomes: Option<BTreeMap<Vec<String>, Identifier>>,
    /// Rust type arguments in receiver and method declaration order.
    pub type_arguments: Option<Vec<RustPath>>,
    /// Allowed model writes in canonical order. An empty set allows no writes.
    pub effects: Option<BTreeSet<Identifier>>,
    /// The controlled executor selected for asynchronous execution.
    pub executor: Option<RustPath>,
}

/// One recursive value meaning carried by a binding (FSpec FR-451).
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueView {
    /// The selected FSL value type's node in the checked package.
    pub type_node: NodeKey,
    /// The complete FSL-member-to-Rust-member map, in FSL member order.
    pub members: BTreeMap<String, ValueViewMember>,
}

/// One member and its recursively typed Rust correspondence.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ValueViewMember {
    /// Rust member name.
    pub rust_name: RustMemberName,
    /// The nested member's meaning.
    pub view: Box<ValueView>,
}

/// Value views attached to one abstraction binding.
#[derive(Clone, Debug, Default, Eq, PartialEq)]
pub struct BindingValueViews {
    /// Views of an object's model fields.
    pub fields: BTreeMap<Identifier, ValueView>,
    /// Views of an operation's model parameters.
    pub parameters: BTreeMap<Identifier, ValueView>,
    /// The operation's result view; absent for a unit result.
    pub result: Option<ValueView>,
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
    /// A relationship extent.
    Relationship(DeclarationKey),
    /// An operation frame.
    Frame(OperationKey),
}

impl AbstractionKey {
    /// The identity of the domain package that owns the element.
    pub fn package(&self) -> &str {
        match self {
            Self::Object(key) | Self::Population(key) | Self::Relationship(key) => &key.package,
            Self::Frame(key) => &key.declaring.package,
        }
    }
}

/// One authored binding: a key and the value of the kind it keys.
#[derive(Clone, Debug, Eq, PartialEq)]
pub enum AuthoredBinding {
    /// An object type and its binding.
    Object {
        /// The object type's declaration key.
        key: DeclarationKey,
        /// The binding.
        value: ObjectBinding,
    },
    /// An object binding with explicit recursive value meanings.
    ObjectWithViews {
        /// The object type's declaration key.
        key: DeclarationKey,
        /// The Rust type and field spellings.
        value: ObjectBinding,
        /// FSL value views for the bound fields.
        views: BTreeMap<Identifier, ValueView>,
    },
    /// A population and its binding.
    Population {
        /// The population's declaration key.
        key: DeclarationKey,
        /// The binding.
        value: PopulationBinding,
    },
    /// A relationship extent and its Rust fields.
    Relationship {
        /// The relationship declaration key.
        key: DeclarationKey,
        /// The binding.
        value: RelationshipBinding,
    },
    /// An operation frame and its binding.
    Frame {
        /// The operation key.
        key: OperationKey,
        /// The binding.
        value: FrameBinding,
    },
    /// A frame binding with explicit parameter and result value meanings.
    FrameWithViews {
        /// The operation key.
        key: OperationKey,
        /// The Rust function and parameter spellings.
        value: FrameBinding,
        /// FSL value views for parameters and the result.
        views: BindingValueViews,
    },
}

impl AuthoredBinding {
    /// The binding's key.
    pub fn key(&self) -> AbstractionKey {
        match self {
            Self::Object { key, .. } => AbstractionKey::Object(key.clone()),
            Self::ObjectWithViews { key, .. } => AbstractionKey::Object(key.clone()),
            Self::Population { key, .. } => AbstractionKey::Population(key.clone()),
            Self::Relationship { key, .. } => AbstractionKey::Relationship(key.clone()),
            Self::Frame { key, .. } => AbstractionKey::Frame(key.clone()),
            Self::FrameWithViews { key, .. } => AbstractionKey::Frame(key.clone()),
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
    /// A relationship extent binding.
    Relationship(RelationshipBinding),
    /// An operation frame's binding.
    Frame(CheckedFrameBinding),
}

impl DebugWith for CheckedBinding {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Object(binding) => f.debug_tuple("Object").field(binding).finish(),
            Self::Population(binding) => f.debug_tuple("Population").field(binding).finish(),
            Self::Relationship(binding) => f.debug_tuple("Relationship").field(binding).finish(),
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
    value_views: BTreeMap<AbstractionKey, BindingValueViews>,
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

    /// The recursive value meanings attached to `key`.
    pub fn value_views(&self, key: &AbstractionKey) -> Option<&BindingValueViews> {
        self.value_views.get(key)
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
    /// The key names a declaration that is not a relationship.
    NotARelationship,
    /// A relationship binding omits a required endpoint selector.
    MissingRelationshipSelector(&'static str),
    /// A relationship binding repeats a selector.
    DuplicateRelationshipSelector(&'static str),
    /// A relationship binding supplies a position selector for an unordered end.
    UnexpectedRelationshipPosition(&'static str),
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
    /// A recursive value view names a member the selected FSL type does not declare.
    UnknownValueMember(Identifier),
    /// A recursive value view maps one member more than once.
    DuplicateValueMember(Identifier),
    /// A tuple-position map repeats one positional name.
    DuplicateTuplePosition(String),
    /// A recursive value view names a tuple position the selected tuple does not declare.
    UnknownTuplePosition(String),
    /// A result view was written for an operation whose result is unit.
    ResultViewForUnit,
}

/// Why S3 refused an authored binding (ADR-017 AR-3).
#[derive(Clone, Debug, Eq, PartialEq)]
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
    /// A member whose meaning is not selected by its FSL type needs an
    /// explicit value view (FR-353).
    MissingRequiredValueView {
        /// The binding that owns the missing view.
        key: AbstractionKey,
        /// The model field or operation parameter.
        member: Identifier,
        /// The location of the binding that needs a `means` clause.
        span: Span,
        /// A source correction the author can apply.
        correction: String,
    },
    /// A constructor, outcome or effect selection does not preserve the model binding.
    InvalidAdapter {
        /// The binding that owns the selector.
        key: AbstractionKey,
        /// The binding component that caused the refusal.
        component: &'static str,
        /// The offending token or the end of an incomplete selection.
        span: Option<Span>,
    },
    /// An explicit `means` type differs from the checked model value type.
    ValueViewTypeMismatch {
        /// The binding that owns the incorrect view.
        key: AbstractionKey,
        /// The source span of the type written after `means`.
        span: Span,
        /// A source correction for the author.
        correction: String,
    },
    /// An object binding binds one field twice, equal or not (FSpec FR-450
    /// rule 4).
    ConflictingField {
        /// The object type's key.
        key: AbstractionKey,
        /// The field.
        field: Identifier,
        /// The first binding's Rust selector.
        first: RustFieldSelector,
        /// The span of the first field binding.
        first_span: Span,
        /// The second binding's Rust selector.
        second: RustFieldSelector,
        /// The span of the second field binding.
        second_span: Span,
    },
    /// Two members in one recursive view target the same Rust member.
    ConflictingValueMember {
        /// The binding that owns the value view.
        key: AbstractionKey,
        /// The first FSL member mapped to the Rust spelling.
        first: String,
        /// The later FSL member mapped to the Rust spelling.
        second: String,
        /// The shared Rust member spelling.
        rust_name: String,
        /// The first mapping's source span, or the enclosing view when synthesized.
        first_span: Span,
        /// The later mapping's source span, or the enclosing view when synthesized.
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
    /// A copy or derivation stopped at the caller's bounds: the observed
    /// cause, never a finding about the binding.
    Stopped(filament_exact::Stop),
}

impl From<Stop> for Box<AbstractionRefusal> {
    fn from(stop: Stop) -> Self {
        Box::new(AbstractionRefusal::Stopped(stop))
    }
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
            | Self::ConflictingValueMember { .. }
            | Self::MalformedDeclaration { .. }
            | Self::InvalidRustSpelling { .. }
            | Self::MissingRequiredValueView { .. }
            | Self::InvalidAdapter { .. }
            | Self::ValueViewTypeMismatch { .. }
            | Self::RelationNodes(_) => Code::InvalidModelBinding,
            Self::Internal(_) => Code::RuntimeInvariant,
            Self::Guarantee(refusal) => refusal.code(),
            Self::Composition(refusal) => refusal.code(),
            Self::Induction(refusal) => refusal.code(),
            Self::Stopped(stop) => super::refusal::stop_class(stop).0,
        }
    }

    /// The catalog cause.
    pub fn cause(&self) -> &'static str {
        match self {
            Self::MissingDeclaration { .. } | Self::UnresolvedName { .. } => "missing-name",
            Self::ConflictingBinding { .. }
            | Self::ConflictingField { .. }
            | Self::ConflictingValueMember { .. } => "conflicting-binding",
            Self::MalformedDeclaration { .. }
            | Self::InvalidRustSpelling { .. }
            | Self::ValueViewTypeMismatch { .. }
            | Self::RelationNodes(_) => "malformed-declaration",
            Self::MissingRequiredValueView { .. } | Self::InvalidAdapter { .. } => {
                "unpreserved-model-meaning"
            }
            Self::Internal(_) => "established-invariant-broken",
            Self::Guarantee(refusal) => refusal.cause(),
            Self::Composition(refusal) => refusal.cause(),
            Self::Induction(refusal) => refusal.cause(),
            Self::Stopped(stop) => super::refusal::stop_class(stop).1,
        }
    }
}

fn invalid_adapter(
    key: &AbstractionKey,
    component: &'static str,
    span: Option<Span>,
) -> Box<AbstractionRefusal> {
    Box::new(AbstractionRefusal::InvalidAdapter {
        key: key.clone(),
        component,
        span,
    })
}

fn checked_adapter_path(
    key: &AbstractionKey,
    spelling: &RustSpelling,
) -> Result<RustPath, Box<AbstractionRefusal>> {
    if let Some(defect) = super::path_defect(&spelling.text) {
        let start = spelling.span.start + 1 + defect.offset;
        return Err(Box::new(AbstractionRefusal::InvalidRustSpelling {
            key: key.clone(),
            span: Some(Span {
                start,
                end: start + defect.segment.len(),
            }),
            segment: defect.segment,
        }));
    }
    Ok(RustPath::new(&spelling.text))
}

impl SourceCheckedGraph {
    #[implements("FSpec-FR-450-AC-13", "FSpec-FR-450-AC-14")]
    fn authored_frame_adapters(
        &self,
        form: &FrameBindingForm,
        key: &AbstractionKey,
        result: Option<&ValueType>,
        has_effect_field: impl Fn(&str) -> bool,
        exact: Exact<'_>,
    ) -> Result<FrameBindingAdapters, Box<AbstractionRefusal>> {
        let outcomes = if let Some(outcomes) = &form.outcomes {
            let Some(ValueType::Composite(declaration)) = result else {
                return Err(invalid_adapter(key, "result union", Some(form.span)));
            };
            let composite =
                self.scope
                    .types()
                    .composite(declaration, exact.bounds(), exact.storage())?;
            let Some(CompositeShape::Union(members)) = composite.map(|composite| composite.shape())
            else {
                return Err(invalid_adapter(key, "result union", Some(form.span)));
            };
            let mut rows: BTreeMap<Vec<String>, Identifier> = BTreeMap::new();
            let mut tags = BTreeSet::new();
            for outcome in &outcomes.arms {
                let path = checked_adapter_path(key, &outcome.path)?;
                let segments = path
                    .as_str()
                    .split("::")
                    .map(str::to_owned)
                    .collect::<Vec<_>>();
                if rows.keys().any(|previous| {
                    previous.starts_with(&segments) || segments.starts_with(previous)
                }) {
                    return Err(invalid_adapter(
                        key,
                        "outcome path",
                        Some(outcome.path.span),
                    ));
                }
                let name = &outcome.tag.name;
                let Some(tag) = exact.identifier(name)? else {
                    return Err(invalid_adapter(key, "outcome tag", Some(outcome.tag.span)));
                };
                if !members.iter().any(|member| member.identifier() == name)
                    || !tags.insert(tag.clone())
                {
                    return Err(invalid_adapter(key, "outcome tag", Some(outcome.tag.span)));
                }
                rows.insert(segments, tag);
            }
            if rows.len() != members.len() {
                return Err(invalid_adapter(
                    key,
                    "outcome coverage",
                    Some(outcomes.closing_brace),
                ));
            }
            Some(rows)
        } else {
            None
        };
        let type_arguments = form
            .type_arguments
            .as_ref()
            .map(|arguments| {
                arguments
                    .iter()
                    .map(|path| checked_adapter_path(key, path))
                    .collect::<Result<Vec<_>, _>>()
            })
            .transpose()?;
        let effects = if let Some(effects) = &form.effects {
            let mut rows = BTreeSet::new();
            for effect in effects {
                let Some(name) = exact.identifier(&effect.name)? else {
                    return Err(invalid_adapter(key, "effect", Some(effect.span)));
                };
                if !has_effect_field(name.as_str()) || !rows.insert(name) {
                    return Err(invalid_adapter(key, "effect", Some(effect.span)));
                }
            }
            Some(rows)
        } else {
            None
        };
        let executor = form
            .executor
            .as_ref()
            .map(|path| checked_adapter_path(key, path))
            .transpose()?;
        Ok(FrameBindingAdapters {
            outcomes,
            type_arguments,
            effects,
            executor,
        })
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
pub(super) fn model_names(
    models: &[AdmittedModel],
    exact: super::exact_ops::Exact<'_>,
) -> Result<PackageTable<ModelNames>, filament_exact::Stop> {
    let (bounds, storage) = (exact.bounds(), exact.storage());
    let mut table = PackageTable::default();
    for model in models {
        let Some(alias) = model.alias() else {
            continue;
        };
        let mut exports = BTreeMap::new();
        for (artifact, key) in model.exported_records(exact)? {
            if filament_exact::is_identifier(artifact, bounds, storage)? {
                let name = Identifier::construct(artifact.to_owned(), bounds, storage)?;
                exports.insert(name, key.clone());
            }
        }
        let package = model.selection().identity.clone();
        table.insert(alias, &package.clone(), ModelNames { package, exports });
    }
    Ok(table)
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

/// Whether a member needs a `means` clause. A same-named `Boolean` or integer,
/// bounded or not, has its identity view (FSpec FR-450).
#[implements("FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1")]
fn value_view_required(value_type: &ValueType, renamed: bool) -> bool {
    if renamed {
        return true;
    }
    match value_type {
        ValueType::Decimal(_)
        | ValueType::Rational(_)
        | ValueType::Quantity(_)
        | ValueType::CarriedQuantity(_)
        | ValueType::BoundedQuantity(_)
        | ValueType::Text(_)
        | ValueType::String
        | ValueType::Collection(_)
        | ValueType::Map(_)
        | ValueType::Reference(_) => true,
        ValueType::Option(inner) => value_view_required(inner, false),
        _ => false,
    }
}

fn view_alias(spelling: &str) -> &str {
    spelling.split("::").next().unwrap_or(spelling)
}

fn canonical_tuple_position(name: &str) -> bool {
    name == "0"
        || (!name.is_empty()
            && !name.starts_with('0')
            && name.bytes().all(|byte| byte.is_ascii_digit()))
}

/// The parts of `name`, a `::`-separated model name, when it has `count`
/// and each part is an identifier.
pub(super) fn name_parts(
    name: &NameForm,
    count: usize,
    exact: Exact<'_>,
) -> Result<Option<Vec<Identifier>>, Stop> {
    let mut parts = Vec::new();
    for part in name.name.split("::") {
        let Some(part) = exact.identifier(part)? else {
            return Ok(None);
        };
        parts.push(part);
    }
    Ok((parts.len() == count).then_some(parts))
}

/// The value-view entry for `name`: a member when it is an identifier, a
/// tuple position otherwise.
fn value_member_entry(
    name: &str,
    exact: Exact<'_>,
    member: fn(Identifier) -> MalformedEntry,
    position: fn(String) -> MalformedEntry,
) -> Result<MalformedEntry, Stop> {
    Ok(match exact.identifier(name)? {
        Some(identifier) => member(identifier),
        None => position(name.to_owned()),
    })
}

impl SourceCheckedGraph {
    #[implements("FSpec-FR-353-AC-7", "FSpec-FR-450-AC-8")]
    fn exact_value_type_spelling(
        &self,
        alias: &str,
        value_type: &ValueType,
        exact: Exact<'_>,
    ) -> Result<String, Stop> {
        if matches!(value_type, ValueType::Rational(_)) {
            if let Some(model) = self.model_names.read(alias, None) {
                let scope = self.scope.in_source(None, exact);
                for name in model.exports.keys() {
                    let spelling = format!("{alias}::{}", name.as_str());
                    if matches!(scope.named_types(&spelling), [ty] if ty == value_type) {
                        return Ok(spelling);
                    }
                }
            }
        }
        if let ValueType::Reference(identity) = value_type {
            let original = identity.original();
            if let Some(name) =
                self.selected_model_views()
                    .iter()
                    .find_map(|(model_alias, view)| {
                        view.domain_package().records.iter().find_map(|record| {
                            let DomainPackageRecord::ObjectType(object) = record else {
                                return None;
                            };
                            (object.key.package == original.package()
                                && object.key.node == original.node())
                            .then(|| {
                                crate::model::intake::type_identity_segment(
                                    &object.key.package,
                                    &object.key.node,
                                )
                                .map(|member| format!("{model_alias}::{member}"))
                            })
                            .flatten()
                        })
                    })
            {
                return Ok(format!("Reference<{name}>"));
            }
        }
        let view = self
            .selected_model_views()
            .get(alias)
            .or_else(|| self.selected_model_views().values().next());
        view.map_or_else(
            || {
                crate::model::spelling::structural_spelling(
                    value_type,
                    exact.bounds(),
                    exact.storage(),
                )
            },
            |view| {
                crate::model::spelling::resolved_fsl_spelling(
                    value_type,
                    view.model_index().source_spellings(),
                    exact.bounds(),
                    exact.storage(),
                )
            },
        )
    }

    /// Build the complete checked member map for one value-view type. Every
    /// admitted record member defaults to its FSL spelling; explicit entries
    /// replace that identity and may carry a recursively authored view.
    #[implements("FSpec-FR-451-AC-1", "FR-307-AC-5")]
    fn value_view_entry(
        &self,
        type_node: &NodeKey,
        authored: Option<&ValueView>,
        seen: &mut BTreeSet<NodeKey>,
    ) -> ValueViewEntry {
        if !seen.insert(type_node.clone()) {
            return ValueViewEntry::new(type_node.clone(), Vec::new());
        }
        if let Some(view) =
            authored.filter(|view| !view.members.is_empty() && self.rational_view_type(type_node))
        {
            seen.remove(type_node);
            return ValueViewEntry::new(
                type_node.clone(),
                view.members
                    .iter()
                    .map(|(name, member)| {
                        (
                            name.clone(),
                            member.rust_name.as_str().to_owned(),
                            ValueViewEntry::new(member.view.type_node.clone(), Vec::new()),
                        )
                    })
                    .collect(),
            );
        }
        let model_members = self.value_view_member_types(type_node);
        let members = model_members
            .into_iter()
            .map(|(name, child_type)| {
                let authored_member = authored.and_then(|view| view.members.get(&name));
                let rust_name = authored_member
                    .map(|member| member.rust_name.as_str().to_owned())
                    .unwrap_or_else(|| name.to_owned());
                let nested = authored_member.map(|member| member.view.as_ref());
                let child_view = self.value_view_entry(&child_type, nested, seen);
                (name.to_owned(), rust_name, child_view)
            })
            .collect();
        seen.remove(type_node);
        ValueViewEntry::new(type_node.clone(), members)
    }

    #[implements("FSpec-FR-451-AC-10")]
    fn rational_view_type(&self, node: &NodeKey) -> bool {
        self.semantic_graph.node(node.clone()).is_some_and(|ty| {
            matches!(
                (ty.node_tag(), ty.semantic_form()),
                (NodeTag::BoundedDomain, "rational_range") | (NodeTag::ScalarType, "rational")
            )
        })
    }

    // Lowering every Rational range also lowers its four bounds as Integer
    // literals. Reuse the same builtin type and its original structural key.
    #[implements("FSpec-FR-451-AC-10")]
    fn rational_member_types(&self) -> Result<Vec<(String, NodeKey)>, Box<AbstractionRefusal>> {
        let integer = self
            .semantic_graph
            .nodes()
            .find(|node| {
                node.node_tag() == NodeTag::ScalarType
                    && node.semantic_form() == "integer"
                    && node.key().package() == self.checked().package_name()
            })
            .ok_or_else(|| {
                Box::new(AbstractionRefusal::Internal(InternalFault::new(
                    "check.abstraction",
                    "rational-bounds-have-an-integer-type",
                )))
            })?;
        Ok(vec![
            ("denominator".to_owned(), integer.key()),
            ("numerator".to_owned(), integer.key()),
        ])
    }

    #[implements("FSpec-FR-451-AC-1")]
    fn value_view_member_types(&self, type_node: &NodeKey) -> BTreeMap<String, NodeKey> {
        if let Some(union) = self.selected_union(type_node) {
            return union
                .cases
                .iter()
                .filter_map(|case| {
                    let node = match &case.payload {
                        SelectedModelUnionPayload::None => type_node,
                        SelectedModelUnionPayload::Data { node, .. } => node,
                        SelectedModelUnionPayload::Clock => return None,
                    };
                    Some((case.name.to_string(), node.clone()))
                })
                .collect();
        }
        self.semantic_graph
            .node(type_node.clone())
            .and_then(SemanticNode::record_member_nodes)
            .map(|members| {
                members
                    .into_iter()
                    .map(|(name, node)| (name.to_owned(), node))
                    .collect()
            })
            .or_else(|| self.source_value_members(type_node))
            .or_else(|| {
                self.enum_members(type_node).map(|members| {
                    members
                        .into_iter()
                        .map(|(name, node)| (name.to_owned(), node))
                        .collect()
                })
            })
            .unwrap_or_default()
            .into_iter()
            .collect()
    }

    fn selected_union(&self, type_node: &NodeKey) -> Option<&SelectedModelUnion> {
        self.semantic_graph
            .selected_model_unions()
            .find_map(|(node, union)| (node == type_node).then_some(union))
    }

    #[implements("FSpec-FR-451-AC-1")]
    fn validate_value_view(
        &self,
        key: &AbstractionKey,
        expected_type: &NodeKey,
        view: &ValueView,
        exact: Exact<'_>,
    ) -> Result<(), Box<AbstractionRefusal>> {
        if expected_type != &view.type_node {
            return Err(Box::new(AbstractionRefusal::ValueViewTypeMismatch {
                key: key.clone(),
                span: Span { start: 0, end: 0 },
                correction: "use the checked FSL type of the bound field, parameter, or result"
                    .to_owned(),
            }));
        }
        let declared = if self.rational_view_type(expected_type) && !view.members.is_empty() {
            let fields = self.rational_member_types()?;
            let valid = match (
                view.members.get("denominator"),
                view.members.get("numerator"),
            ) {
                (Some(d), Some(n)) => {
                    view.members.len() == 2
                        && d.rust_name.as_str() != n.rust_name.as_str()
                        && [d, n].iter().all(|part| {
                            super::field_defect(part.rust_name.as_str()).is_none()
                                && part.view.members.is_empty()
                        })
                }
                _ => false,
            };
            if !valid {
                return Err(Box::new(AbstractionRefusal::ValueViewTypeMismatch {
                    key: key.clone(),
                    span: Span { start: 0, end: 0 },
                    correction:
                        "map denominator and numerator to two distinct signed integer fields"
                            .to_owned(),
                }));
            }
            fields.into_iter().collect()
        } else {
            self.value_view_member_types(expected_type)
        };
        for (name, member) in &view.members {
            let Some(member_type) = declared.get(name) else {
                let entry = value_member_entry(
                    name,
                    exact,
                    MalformedEntry::UnknownValueMember,
                    MalformedEntry::UnknownTuplePosition,
                )?;
                return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                    key: key.clone(),
                    entry,
                }));
            };
            if !member.view.members.is_empty()
                && self.selected_union(expected_type).is_some_and(|union| {
                    union.cases.iter().any(|case| {
                        case.name.as_ref() == name
                            && matches!(case.payload, SelectedModelUnionPayload::None)
                    })
                })
            {
                return Err(invalid_adapter(key, "nullary outcome payload", None));
            }
            self.validate_value_view(key, member_type, &member.view, exact)?;
        }
        Ok(())
    }

    #[implements("FSpec-FR-451-AC-1")]
    fn validate_binding_value_views(
        &self,
        binding: &AuthoredBinding,
        exact: Exact<'_>,
    ) -> Result<(), Box<AbstractionRefusal>> {
        let type_node = |object: &NodeKey, member: &str| {
            self.source_value_member_node(object, member)
                .cloned()
                .or_else(|| {
                    self.semantic_graph
                        .node(object.clone())
                        .and_then(SemanticNode::source_object_member_nodes)
                        .and_then(|members| {
                            members
                                .into_iter()
                                .find(|(name, _, _)| *name == member)
                                .map(|(_, node, _)| node)
                        })
                })
        };
        let internal = |invariant| {
            Box::new(AbstractionRefusal::Internal(InternalFault::new(
                "check.abstraction",
                invariant,
            )))
        };
        match binding {
            AuthoredBinding::ObjectWithViews { key, views, .. } => {
                let object = self
                    .checked
                    .object_nodes()
                    .get(key)
                    .ok_or_else(|| internal("value-view-object-has-checked-model-node"))?;
                for (field, view) in views {
                    let expected = type_node(object, field.as_str()).ok_or_else(|| {
                        Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: binding.key(),
                            entry: MalformedEntry::UnknownField(field.clone()),
                        })
                    })?;
                    self.validate_value_view(&binding.key(), &expected, view, exact)?;
                }
                Ok(())
            }
            AuthoredBinding::FrameWithViews { key, views, .. } => {
                let object = self
                    .checked
                    .object_nodes()
                    .get(&key.declaring)
                    .ok_or_else(|| internal("value-view-frame-has-checked-model-node"))?;
                for (parameter, view) in &views.parameters {
                    let expected = self
                        .source_parameter_node(object, key.operation.as_str(), parameter.as_str())
                        .cloned()
                        .ok_or_else(|| {
                            Box::new(AbstractionRefusal::MalformedDeclaration {
                                key: binding.key(),
                                entry: MalformedEntry::UnknownParameter(parameter.clone()),
                            })
                        })?;
                    self.validate_value_view(&binding.key(), &expected, view, exact)?;
                }
                if let Some(view) = &views.result {
                    let expected = self
                        .source_result_node(object, key.operation.as_str())
                        .ok_or_else(|| {
                            Box::new(AbstractionRefusal::MalformedDeclaration {
                                key: binding.key(),
                                entry: MalformedEntry::ResultViewForUnit,
                            })
                        })?;
                    self.validate_value_view(&binding.key(), expected, view, exact)?;
                }
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn enum_members<'a>(&'a self, type_node: &NodeKey) -> Option<Vec<(&'a str, NodeKey)>> {
        self.scope
            .variant_types()
            .iter()
            .find(|variant| variant.node_ref() == type_node)
            .map(|variant| {
                variant
                    .members()
                    .iter()
                    .map(|member| (member.case(), type_node.clone()))
                    .collect()
            })
    }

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
    /// Every refused name and binding; a stop under `exact` ends the check
    /// as [`AbstractionRefusal::Stopped`].
    pub(super) fn check_declared_abstraction(
        &self,
        exact: Exact<'_>,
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
                    .map(move |binding| (index, self.authored_binding(binding, exact)))
            });
        let relation = self.check_resolved(items, exact)?;
        let sites = (0..self.abstractions.len())
            .map(|index| self.abstraction_location(index))
            .collect();
        Ok(Some(relation.with_sites(sites)))
    }

    #[implements("FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1", "FSpec-FR-353-AC-7")]
    fn authored_value_view(
        &self,
        type_node: &NodeKey,
        expected_type: &ValueType,
        form: Option<&ValueViewForm>,
        key: &AbstractionKey,
        seen: &mut BTreeSet<NodeKey>,
        exact: Exact<'_>,
    ) -> Result<ValueView, Box<AbstractionRefusal>> {
        if let Some(form) = form {
            if !self.value_view_type_matches(expected_type, &form.value_type, exact)? {
                return Err(Box::new(AbstractionRefusal::ValueViewTypeMismatch {
                    key: key.clone(),
                    span: form.value_type.span,
                    correction:
                        "use `means` with the field, parameter, or result's declared FSL type"
                            .to_owned(),
                }));
            }
        }
        if !seen.insert(type_node.clone()) {
            return Ok(ValueView {
                type_node: type_node.clone(),
                members: BTreeMap::new(),
            });
        }
        let declared: BTreeMap<_, _> =
            if matches!(expected_type, ValueType::Rational(_)) && form.is_some() {
                self.rational_member_types()?.into_iter().collect()
            } else {
                self.value_view_member_types(type_node)
            };
        let tuple_members = match expected_type {
            ValueType::Composite(key) => self
                .scope
                .types()
                .composite(key, exact.bounds(), exact.storage())?
                .is_some_and(|declaration| matches!(declaration.shape(), CompositeShape::Tuple(_))),
            _ => false,
        };
        let mut members = BTreeMap::new();
        let mut consumed = BTreeSet::new();
        let mut authored_names = BTreeSet::new();
        let mut rust_targets: BTreeMap<String, (String, Span)> = BTreeMap::new();
        if let Some(form) = form {
            for member in &form.members {
                let name = &member.member.name;
                if (tuple_members && !canonical_tuple_position(name))
                    || (!tuple_members && exact.identifier(name)?.is_none())
                {
                    return Err(Box::new(AbstractionRefusal::UnresolvedName {
                        package: None,
                        name: name.clone(),
                        span: member.member.span,
                    }));
                }
                if !authored_names.insert(name.clone()) {
                    let entry = value_member_entry(
                        name,
                        exact,
                        MalformedEntry::DuplicateValueMember,
                        MalformedEntry::DuplicateTuplePosition,
                    )?;
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: key.clone(),
                        entry,
                    }));
                }
                let defect = if tuple_members {
                    super::field_defect(&member.rust_name.text)
                } else {
                    super::identifier_defect(&member.rust_name.text)
                };
                if let Some(defect) = defect {
                    let start = member.rust_name.span.start + 1 + defect.offset;
                    return Err(Box::new(AbstractionRefusal::InvalidRustSpelling {
                        key: key.clone(),
                        segment: defect.segment.clone(),
                        span: Some(Span {
                            start,
                            end: start + defect.segment.len(),
                        }),
                    }));
                }
            }
        }
        for (name, child_type) in declared {
            if (tuple_members && !canonical_tuple_position(&name))
                || (!tuple_members && exact.identifier(&name)?.is_none())
            {
                return Err(Box::new(AbstractionRefusal::Internal(InternalFault::new(
                    "check.abstraction",
                    "value-view-member-name-matches-its-composite-kind",
                ))));
            }
            consumed.insert(name.clone());
            let explicit = form.and_then(|form| {
                form.members
                    .iter()
                    .find(|member| member.member.name == name)
            });
            let rust_spelling = explicit
                .map(|member| member.rust_name.text.as_str())
                .unwrap_or(name.as_str());
            let rust_name = if tuple_members {
                RustMemberName::TupleField(RustField::new(rust_spelling))
            } else {
                RustMemberName::Identifier(RustIdentifier::new(rust_spelling))
            };
            let source_span = explicit
                .map(|member| member.span)
                .or_else(|| form.map(|form| form.span))
                .unwrap_or(Span { start: 0, end: 0 });
            if let Some((first, first_span)) =
                rust_targets.insert(rust_name.as_str().to_owned(), (name.clone(), source_span))
            {
                return Err(Box::new(AbstractionRefusal::ConflictingValueMember {
                    key: key.clone(),
                    first,
                    second: name,
                    rust_name: rust_name.as_str().to_owned(),
                    first_span,
                    second_span: source_span,
                }));
            }
            let nested_form = explicit.and_then(|member| member.view.as_ref());
            let union_case = self
                .selected_union(type_node)
                .and_then(|union| union.cases.iter().find(|case| case.name.as_ref() == name));
            let resolved_type = match union_case.map(|case| &case.payload) {
                Some(SelectedModelUnionPayload::None) => {
                    if nested_form.is_some_and(|view| !view.members.is_empty()) {
                        return Err(invalid_adapter(
                            key,
                            "nullary outcome payload",
                            Some(source_span),
                        ));
                    }
                    Some(expected_type.checked_copy(exact.bounds(), exact.storage())?)
                }
                Some(SelectedModelUnionPayload::Data { original_type, .. }) => {
                    Some(original_type.checked_copy(exact.bounds(), exact.storage())?)
                }
                Some(SelectedModelUnionPayload::Clock) => None,
                None => self.composite_member_type(expected_type, &name, exact)?,
            };
            let child_value_type = resolved_type.ok_or_else(|| {
                Box::new(AbstractionRefusal::Internal(InternalFault::new(
                    "check.abstraction",
                    "recursive-value-member-has-checked-type",
                )))
            })?;
            let nested = self.authored_value_view(
                &child_type,
                &child_value_type,
                nested_form,
                key,
                seen,
                exact,
            )?;
            members.insert(
                name,
                ValueViewMember {
                    rust_name,
                    view: Box::new(nested),
                },
            );
        }
        if let Some(form) = form {
            for member in &form.members {
                let name = &member.member.name;
                if !consumed.contains(name) {
                    let entry = value_member_entry(
                        name,
                        exact,
                        MalformedEntry::UnknownValueMember,
                        MalformedEntry::UnknownTuplePosition,
                    )?;
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: key.clone(),
                        entry,
                    }));
                }
            }
        }
        seen.remove(type_node);
        Ok(ValueView {
            type_node: type_node.clone(),
            members,
        })
    }

    /// The checked type of `member` of `value_type`, copied under `exact`.
    fn composite_member_type(
        &self,
        value_type: &ValueType,
        member: &str,
        exact: Exact<'_>,
    ) -> Result<Option<ValueType>, Stop> {
        let copy =
            |value_type: &ValueType| value_type.checked_copy(exact.bounds(), exact.storage());
        let member_type = match value_type {
            ValueType::Option(inner) => return self.composite_member_type(inner, member, exact),
            ValueType::Enum(_) => Some(value_type),
            ValueType::Rational(_) if matches!(member, "numerator" | "denominator") => {
                return Ok(Some(ValueType::Integer));
            }
            ValueType::Composite(declaration) => {
                let Some(composite) =
                    self.scope
                        .types()
                        .composite(declaration, exact.bounds(), exact.storage())?
                else {
                    return Ok(None);
                };
                match composite.shape() {
                    CompositeShape::Record(fields) => fields
                        .iter()
                        .find(|field| field.name() == member)
                        .map(|field| field.value_type()),
                    CompositeShape::Tuple(positions) => member
                        .parse::<usize>()
                        .ok()
                        .and_then(|position| positions.get(position)),
                    CompositeShape::Union(_) => None,
                }
            }
            _ => None,
        };
        member_type.map(copy).transpose()
    }

    /// Whether `form` resolves to `expected`; a stop resolving it is the
    /// stop, never a mismatch.
    #[implements("FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1")]
    fn value_view_type_matches(
        &self,
        expected: &ValueType,
        form: &fsl_forms::TypeForm,
        exact: Exact<'_>,
    ) -> Result<bool, Stop> {
        Ok(
            super::type_form::resolve_type_or_stop(&self.scope.in_source(None, exact), form)?
                .is_some_and(|resolved| &resolved == expected),
        )
    }

    /// One written binding as an [`AuthoredBinding`], its names resolved.
    /// A name resolves to a declaration of any kind; whether that kind is the
    /// binding's is the check's (FSpec FR-450 rule 2).
    #[implements("FR-304-AC-6", "FSpec-FR-450-AC-8", "FSpec-FR-451-AC-1")]
    fn authored_binding(
        &self,
        binding: &AbstractionBindingForm,
        exact: Exact<'_>,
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
        let identifier =
            |name: &fsl_forms::DeclaredName| -> Result<Identifier, Box<AbstractionRefusal>> {
                exact.identifier(&name.name)?.ok_or_else(|| {
                    Box::new(AbstractionRefusal::UnresolvedName {
                        package: None,
                        name: name.name.clone(),
                        span: name.span,
                    })
                })
            };
        let model_key = |name: &NameForm| -> Result<DeclarationKey, Box<AbstractionRefusal>> {
            name_parts(name, 2, exact)?
                .and_then(|parts| export(&parts[0], &parts[1]))
                .ok_or_else(|| unresolved(name))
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
                let key = model_key(&form.model_type)?;
                let abstraction_key = AbstractionKey::Object(key.clone());
                if let Some(defect) = super::path_defect(&form.rust_type.text) {
                    return Err(invalid_rust_spelling(
                        abstraction_key,
                        &form.rust_type,
                        defect,
                    ));
                }
                let mut fields = BTreeMap::new();
                let mut adapters = ObjectBindingAdapters::default();
                let mut written: BTreeMap<Identifier, (RustFieldSelector, Span)> = BTreeMap::new();
                for field in &form.fields {
                    let name = identifier(&field.field)?;
                    let selector = match &field.selector {
                        FieldSelectorForm::Field(spelling) => {
                            if let Some(defect) = super::field_defect(&spelling.text) {
                                return Err(invalid_rust_spelling(
                                    abstraction_key.clone(),
                                    spelling,
                                    defect,
                                ));
                            }
                            RustFieldSelector::Field(RustField::new(&spelling.text))
                        }
                        FieldSelectorForm::Getter(spelling) => RustFieldSelector::Getter(
                            checked_adapter_path(&abstraction_key, spelling)?,
                        ),
                    };
                    if let Some((first, first_span)) = written.get(&name) {
                        // FSpec FR-450 rule 4: a field bound twice, equal or
                        // not.
                        return Err(Box::new(AbstractionRefusal::ConflictingField {
                            key: AbstractionKey::Object(key),
                            field: name,
                            first: first.clone(),
                            first_span: *first_span,
                            second: selector,
                            second_span: field.span,
                        }));
                    }
                    written.insert(name.clone(), (selector.clone(), field.span));
                    if let Some([forward, inverse]) = &field.conversion {
                        adapters.conversions.insert(
                            name.clone(),
                            [
                                checked_adapter_path(&abstraction_key, forward)?,
                                checked_adapter_path(&abstraction_key, inverse)?,
                            ],
                        );
                    }
                    match selector {
                        RustFieldSelector::Field(field) => {
                            fields.insert(name, field);
                        }
                        RustFieldSelector::Getter(path) => {
                            adapters.getters.insert(name, path);
                        }
                    }
                }
                let identity = form
                    .identity
                    .as_ref()
                    .map(|identity| {
                        if let Some(defect) = super::field_defect(&identity.text) {
                            return Err(invalid_rust_spelling(
                                abstraction_key.clone(),
                                identity,
                                defect,
                            ));
                        }
                        Ok(RustField::new(&identity.text))
                    })
                    .transpose()?;
                // A name of another kind has no object node and no member to
                // view; the check refuses its kind (FSpec FR-450 rule 2).
                let Some(object_node) = self.checked.object_nodes().get(&key).cloned() else {
                    return Ok(AuthoredBinding::Object {
                        key,
                        value: ObjectBinding {
                            rust_type: RustPath::new(&form.rust_type.text),
                            identity,
                            fields,
                            adapters,
                        },
                    });
                };
                let member_types = self
                    .source_value_members(&object_node)
                    .or_else(|| {
                        self.semantic_graph
                            .node(object_node.clone())
                            .and_then(SemanticNode::source_object_member_nodes)
                            .map(|members| {
                                members
                                    .into_iter()
                                    .map(|(field, type_node, _)| (field.to_owned(), type_node))
                                    .collect()
                            })
                    })
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::Internal(InternalFault::new(
                            "check.abstraction",
                            "object-binding-source-member-types-available",
                        )))
                    })?
                    .into_iter()
                    .collect::<BTreeMap<_, _>>();
                if let Some(constructor) = &form.constructor {
                    let mut arguments = Vec::new();
                    let mut seen = BTreeSet::new();
                    for argument in &constructor.arguments {
                        let name = identifier(argument)?;
                        if !member_types.contains_key(name.as_str()) || !seen.insert(name.clone()) {
                            return Err(invalid_adapter(
                                &abstraction_key,
                                "constructor argument",
                                Some(argument.span),
                            ));
                        }
                        arguments.push(name);
                    }
                    if arguments.len() != member_types.len() || arguments.len() != form.fields.len()
                    {
                        return Err(invalid_adapter(
                            &abstraction_key,
                            "constructor argument coverage",
                            Some(Span {
                                start: constructor.span.end.saturating_sub(1),
                                end: constructor.span.end,
                            }),
                        ));
                    }
                    adapters.constructor = Some((
                        checked_adapter_path(&abstraction_key, &constructor.path)?,
                        arguments,
                    ));
                }
                let object_context = self.checked.object_types().get(&key).ok_or_else(|| {
                    Box::new(AbstractionRefusal::Internal(InternalFault::new(
                        "check.abstraction",
                        "object-binding-has-scope-context",
                    )))
                })?;
                for field in &form.fields {
                    let name = identifier(&field.field)?;
                    let value_type = self
                        .scope
                        .types()
                        .attribute(object_context.clone(), name.as_str())
                        .map(|attribute| attribute.field().value_type())
                        .ok_or_else(|| {
                            Box::new(AbstractionRefusal::MalformedDeclaration {
                                key: abstraction_key.clone(),
                                entry: MalformedEntry::UnknownField(name.clone()),
                            })
                        })?;
                    let renamed = match &field.selector {
                        FieldSelectorForm::Field(rust) => name.as_str() != rust.text,
                        FieldSelectorForm::Getter(getter) => {
                            getter.text.rsplit("::").next() != Some(name.as_str())
                        }
                    };
                    if value_view_required(value_type, renamed) && field.view.is_none() {
                        let spelling = self.exact_value_type_spelling(
                            view_alias(&form.model_type.name),
                            value_type,
                            exact,
                        )?;
                        return Err(Box::new(AbstractionRefusal::MissingRequiredValueView {
                            key: abstraction_key.clone(),
                            member: name,
                            span: field.field.span,
                            correction: format!("insert `means {spelling}` at this field"),
                        }));
                    }
                }
                let views = form
                    .fields
                    .iter()
                    .map(|field| {
                        let name = identifier(&field.field)?;
                        let expected_type = self
                            .scope
                            .types()
                            .attribute(object_context.clone(), name.as_str())
                            .map(|attribute| attribute.field().value_type())
                            .ok_or_else(|| {
                                Box::new(AbstractionRefusal::MalformedDeclaration {
                                    key: abstraction_key.clone(),
                                    entry: MalformedEntry::UnknownField(name.clone()),
                                })
                            })?;
                        let type_node = member_types.get(name.as_str()).ok_or_else(|| {
                            Box::new(AbstractionRefusal::MalformedDeclaration {
                                key: abstraction_key.clone(),
                                entry: MalformedEntry::UnknownField(name.clone()),
                            })
                        })?;
                        Ok((
                            name,
                            self.authored_value_view(
                                type_node,
                                expected_type,
                                field.view.as_ref(),
                                &abstraction_key,
                                &mut BTreeSet::new(),
                                exact,
                            )?,
                        ))
                    })
                    .collect::<Result<BTreeMap<_, _>, Box<AbstractionRefusal>>>()?;
                Ok(AuthoredBinding::ObjectWithViews {
                    key,
                    value: ObjectBinding {
                        rust_type: RustPath::new(&form.rust_type.text),
                        identity,
                        fields,
                        adapters,
                    },
                    views,
                })
            }
            AbstractionBindingForm::Population(form) => {
                let key = model_key(&form.population)?;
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
            AbstractionBindingForm::Relationship(form) => {
                let key = model_key(&form.relationship)?;
                let abstraction_key = AbstractionKey::Relationship(key.clone());
                let record = self
                    .selected_model_views()
                    .values()
                    .flat_map(|view| view.domain_package().records.iter())
                    .find(|record| record.key() == &key)
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::MissingDeclaration {
                            key: abstraction_key.clone(),
                            package: key.package.clone(),
                        })
                    })?;
                let DomainPackageRecord::Relationship(record) = record else {
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: abstraction_key,
                        entry: MalformedEntry::NotARelationship,
                    }));
                };
                if let Some(defect) = super::path_defect(&form.collection.text) {
                    return Err(invalid_rust_spelling(
                        AbstractionKey::Relationship(key.clone()),
                        &form.collection,
                        defect,
                    ));
                }
                let mut selectors = BTreeMap::new();
                for selector in &form.selectors {
                    let label = match selector.kind {
                        RelationshipSelectorKind::Source => "source",
                        RelationshipSelectorKind::Target => "target",
                        RelationshipSelectorKind::SourcePosition => "source_position",
                        RelationshipSelectorKind::TargetPosition => "target_position",
                    };
                    if let Some(defect) = super::field_defect(&selector.field.text) {
                        return Err(invalid_rust_spelling(
                            abstraction_key.clone(),
                            &selector.field,
                            defect,
                        ));
                    }
                    if selectors
                        .insert(selector.kind, RustField::new(&selector.field.text))
                        .is_some()
                    {
                        return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: abstraction_key,
                            entry: MalformedEntry::DuplicateRelationshipSelector(label),
                        }));
                    }
                }
                let source = selectors
                    .remove(&RelationshipSelectorKind::Source)
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: abstraction_key.clone(),
                            entry: MalformedEntry::MissingRelationshipSelector("source"),
                        })
                    })?;
                let target = selectors
                    .remove(&RelationshipSelectorKind::Target)
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: abstraction_key.clone(),
                            entry: MalformedEntry::MissingRelationshipSelector("target"),
                        })
                    })?;
                let ordered = |end: &crate::model::domain_package::RelationshipEnd| {
                    end.multiplicity
                        .as_ref()
                        .is_some_and(|multiplicity| multiplicity.ordered)
                };
                let source_position = selectors.remove(&RelationshipSelectorKind::SourcePosition);
                let target_position = selectors.remove(&RelationshipSelectorKind::TargetPosition);
                if ordered(&record.source) != source_position.is_some() {
                    let entry = if ordered(&record.source) {
                        MalformedEntry::MissingRelationshipSelector("source_position")
                    } else {
                        MalformedEntry::UnexpectedRelationshipPosition("source_position")
                    };
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: abstraction_key,
                        entry,
                    }));
                }
                if ordered(&record.target) != target_position.is_some() {
                    let entry = if ordered(&record.target) {
                        MalformedEntry::MissingRelationshipSelector("target_position")
                    } else {
                        MalformedEntry::UnexpectedRelationshipPosition("target_position")
                    };
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: abstraction_key,
                        entry,
                    }));
                }
                if !selectors.is_empty() {
                    return Err(Box::new(AbstractionRefusal::Internal(InternalFault::new(
                        "check.abstraction",
                        "relationship-selector-set-is-closed",
                    ))));
                }
                Ok(AuthoredBinding::Relationship {
                    key,
                    value: RelationshipBinding {
                        collection: RustPath::new(&form.collection.text),
                        source,
                        target,
                        source_position,
                        target_position,
                    },
                })
            }
            AbstractionBindingForm::Frame(form) => {
                let parts = name_parts(&form.operation, 3, exact)?
                    .ok_or_else(|| unresolved(&form.operation))?;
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
                let context_id = self
                    .checked
                    .object_types()
                    .get(&key.declaring)
                    .cloned()
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::MissingDeclaration {
                            key: abstraction_key.clone(),
                            package: key.declaring.package.clone(),
                        })
                    })?;
                let context_node = self
                    .checked
                    .object_nodes()
                    .get(&key.declaring)
                    .cloned()
                    .ok_or_else(|| {
                        Box::new(AbstractionRefusal::MissingDeclaration {
                            key: abstraction_key.clone(),
                            package: key.declaring.package.clone(),
                        })
                    })?;
                let OperationLookup::Declared {
                    operation: operation_decl,
                    ..
                } = self.scope.operations().resolve(
                    self.scope.types(),
                    context_id.clone(),
                    key.operation.as_str(),
                    exact.bounds(),
                    exact.storage(),
                )?
                else {
                    return Err(Box::new(AbstractionRefusal::MissingDeclaration {
                        key: abstraction_key.clone(),
                        package: key.declaring.package.clone(),
                    }));
                };
                let views = form
                    .parameters
                    .iter()
                    .map(|parameter| {
                        let name = identifier(&parameter.parameter)?;
                        let value_type = operation_decl
                            .parameters()
                            .iter()
                            .find(|(parameter, _)| parameter == name.as_str())
                            .map(|(_, value_type)| value_type)
                            .ok_or_else(|| {
                                Box::new(AbstractionRefusal::MalformedDeclaration {
                                    key: abstraction_key.clone(),
                                    entry: MalformedEntry::UnknownParameter(name.clone()),
                                })
                            })?;
                        if value_view_required(
                            value_type,
                            name.as_str() != parameter.rust_parameter.text,
                        ) && parameter.view.is_none()
                        {
                            let spelling = self.exact_value_type_spelling(
                                view_alias(&form.operation.name),
                                value_type,
                                exact,
                            )?;
                            return Err(Box::new(AbstractionRefusal::MissingRequiredValueView {
                                key: abstraction_key.clone(),
                                member: name.clone(),
                                span: parameter.parameter.span,
                                correction: format!("insert `means {spelling}` at this parameter"),
                            }));
                        }
                        let type_node = self
                            .source_parameter_node(
                                &context_node,
                                key.operation.as_str(),
                                name.as_str(),
                            )
                            .ok_or_else(|| {
                                Box::new(AbstractionRefusal::Internal(InternalFault::new(
                                    "check.abstraction",
                                    "operation-parameter-value-type-available",
                                )))
                            })?;
                        Ok((
                            name,
                            self.authored_value_view(
                                type_node,
                                value_type,
                                parameter.view.as_ref(),
                                &abstraction_key,
                                &mut BTreeSet::new(),
                                exact,
                            )?,
                        ))
                    })
                    .collect::<Result<BTreeMap<_, _>, Box<AbstractionRefusal>>>()?;
                let result = match operation_decl.result() {
                    Some(value_type) => {
                        if value_view_required(value_type, false) && form.result_view.is_none() {
                            let spelling = self.exact_value_type_spelling(
                                view_alias(&form.operation.name),
                                value_type,
                                exact,
                            )?;
                            return Err(Box::new(AbstractionRefusal::MissingRequiredValueView {
                                key: abstraction_key.clone(),
                                member: exact.identifier("result")?.ok_or_else(|| {
                                    Box::new(AbstractionRefusal::Internal(InternalFault::new(
                                        "check.abstraction",
                                        "result-name-is-an-identifier",
                                    )))
                                })?,
                                span: form.span,
                                correction: format!(
                                    "insert `result means {spelling}` in this operation"
                                ),
                            }));
                        }
                        let type_node = self
                            .source_result_node(&context_node, key.operation.as_str())
                            .ok_or_else(|| {
                                Box::new(AbstractionRefusal::Internal(InternalFault::new(
                                    "check.abstraction",
                                    "operation-result-value-type-available",
                                )))
                            })?;
                        Some(self.authored_value_view(
                            type_node,
                            value_type,
                            form.result_view.as_ref(),
                            &abstraction_key,
                            &mut BTreeSet::new(),
                            exact,
                        )?)
                    }
                    None if form.result_view.is_some() => {
                        return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                            key: abstraction_key.clone(),
                            entry: MalformedEntry::ResultViewForUnit,
                        }));
                    }
                    None => None,
                };
                let adapters = self.authored_frame_adapters(
                    form,
                    &abstraction_key,
                    operation_decl.result(),
                    |name| {
                        self.scope
                            .types()
                            .attribute(context_id.clone(), name)
                            .is_some()
                    },
                    exact,
                )?;
                Ok(AuthoredBinding::FrameWithViews {
                    key,
                    value: FrameBinding {
                        function: RustPath::new(&form.function.text),
                        receiver: receiver_of(&form.receiver.text),
                        parameters,
                        adapters,
                    },
                    views: BindingValueViews {
                        parameters: views,
                        result,
                        ..BindingValueViews::default()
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
    /// Every [`AbstractionRefusal`] of the bindings, or the one
    /// [`AbstractionRefusal::Stopped`] that ended the check under `bounds`
    /// and `storage`.
    #[implements("FSpec-FR-451-AC-1")]
    pub fn check_abstraction(
        &self,
        bindings: &[AuthoredBinding],
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<CheckedAbstractionRelation, Vec<AbstractionRefusal>> {
        let items = bindings.iter().map(|binding| ((), Ok(binding.clone())));
        self.check_resolved(items, Exact::new(bounds, storage))
            .map_err(|found| found.into_iter().map(|(_, refusal)| refusal).collect())
    }

    /// As [`Self::check_abstraction`] over bindings whose names may have
    /// failed to resolve, each tagged with where it was written: refusals
    /// come in the order of `items`, each with its binding's tag. A stop
    /// ends the check as the one refusal.
    #[implements("FSpec-FR-451-AC-1")]
    fn check_resolved<T: Copy>(
        &self,
        items: impl IntoIterator<Item = (T, Result<AuthoredBinding, Box<AbstractionRefusal>>)>,
        exact: Exact<'_>,
    ) -> Result<CheckedAbstractionRelation, Vec<(T, AbstractionRefusal)>> {
        let mut accepted: BTreeMap<AbstractionKey, AuthoredBinding> = BTreeMap::new();
        let mut refusals = Vec::new();
        for (tag, item) in items {
            let admitted = item.and_then(|binding| {
                self.admit_binding(&binding, exact)?;
                self.validate_binding_value_views(&binding, exact)?;
                Ok(binding)
            });
            let binding = match admitted {
                Ok(binding) => binding,
                Err(refusal) if matches!(*refusal, AbstractionRefusal::Stopped(_)) => {
                    return Err(vec![(tag, *refusal)]);
                }
                Err(refusal) => {
                    refusals.push((tag, *refusal));
                    continue;
                }
            };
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
        let mut value_views = BTreeMap::new();
        let bindings = accepted
            .into_iter()
            .map(|(key, binding)| {
                let views = match &binding {
                    AuthoredBinding::ObjectWithViews { views, .. } => BindingValueViews {
                        fields: views.clone(),
                        ..BindingValueViews::default()
                    },
                    AuthoredBinding::FrameWithViews { views, .. } => views.clone(),
                    _ => BindingValueViews::default(),
                };
                value_views.insert(key.clone(), views);
                let checked = match binding {
                    AuthoredBinding::Object { value, .. }
                    | AuthoredBinding::ObjectWithViews { value, .. } => {
                        CheckedBinding::Object(value)
                    }
                    AuthoredBinding::Population { value, .. } => CheckedBinding::Population(value),
                    AuthoredBinding::Relationship { value, .. } => {
                        CheckedBinding::Relationship(value)
                    }
                    AuthoredBinding::Frame { key, value }
                    | AuthoredBinding::FrameWithViews { key, value, .. } => {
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
            value_views,
            sites: Vec::new(),
        })
    }

    /// Whether `binding` is admissible on its own: its Rust spellings are
    /// valid, its key resolves and its maps are well formed.
    #[implements("FR-304-AC-6")]
    fn admit_binding(
        &self,
        binding: &AuthoredBinding,
        exact: Exact<'_>,
    ) -> Result<(), Box<AbstractionRefusal>> {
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
            AuthoredBinding::Object { key, value }
            | AuthoredBinding::ObjectWithViews { key, value, .. } => {
                let context = self
                    .checked
                    .object_types()
                    .get(key)
                    .ok_or_else(|| unresolved(key, MalformedEntry::NotAnObjectType))?;
                if !self.is_object_type_node(key, exact)? {
                    return Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: binding.key(),
                        entry: MalformedEntry::NotAnObjectType,
                    }));
                }
                for field in value.fields.keys().chain(value.adapters.getters.keys()) {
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
                let adapter_key = binding.key();
                for field in value.adapters.getters.keys() {
                    if value.fields.contains_key(field) {
                        return Err(invalid_adapter(&adapter_key, "getter", None));
                    }
                }
                for field in value.adapters.conversions.keys() {
                    if !value.fields.contains_key(field)
                        && !value.adapters.getters.contains_key(field)
                    {
                        return Err(invalid_adapter(&adapter_key, "field conversion", None));
                    }
                }
                if let Some((_, args)) = &value.adapters.constructor {
                    let Some(target) = self.checked.object_nodes().get(key) else {
                        return Err(invalid_adapter(&adapter_key, "constructor context", None));
                    };
                    let members = self
                        .source_value_members(target)
                        .or_else(|| {
                            self.semantic_graph
                                .node(target.clone())?
                                .source_object_member_nodes()
                                .map(|members| {
                                    members
                                        .into_iter()
                                        .map(|(name, node, _)| (name.to_owned(), node))
                                        .collect()
                                })
                        })
                        .unwrap_or_default();
                    let fields = value
                        .fields
                        .keys()
                        .chain(value.adapters.getters.keys())
                        .map(|field| field.as_str())
                        .collect::<BTreeSet<_>>();
                    let ordered_arguments = args
                        .iter()
                        .map(|field| field.as_str())
                        .collect::<BTreeSet<_>>();
                    if args.is_empty()
                        || args.len() != ordered_arguments.len()
                        || fields != ordered_arguments
                        || fields.len() != members.len()
                        || !members
                            .iter()
                            .all(|(member, _)| fields.contains(member.as_str()))
                    {
                        return Err(invalid_adapter(
                            &adapter_key,
                            "constructor argument coverage",
                            None,
                        ));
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
            AuthoredBinding::Relationship { key, .. } => {
                let record = self
                    .selected_model_views()
                    .values()
                    .flat_map(|view| view.domain_package().records.iter())
                    .find(|record| record.key() == key);
                if matches!(record, Some(DomainPackageRecord::Relationship(_))) {
                    Ok(())
                } else if record.is_some() {
                    Err(Box::new(AbstractionRefusal::MalformedDeclaration {
                        key: binding.key(),
                        entry: MalformedEntry::NotARelationship,
                    }))
                } else {
                    Err(missing(binding.key()))
                }
            }
            AuthoredBinding::Frame { key, value }
            | AuthoredBinding::FrameWithViews { key, value, .. } => {
                let context = self
                    .checked
                    .object_types()
                    .get(&key.declaring)
                    .ok_or_else(|| unresolved(&key.declaring, MalformedEntry::NotAnObjectType))?;
                if !self.is_object_type_node(&key.declaring, exact)? {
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
                    exact.bounds(),
                    exact.storage(),
                )?
                else {
                    return Err(missing(binding.key()));
                };
                if declaring != *context {
                    return Err(missing(binding.key()));
                }
                if let Some(effects) = &value.adapters.effects {
                    if effects.iter().any(|effect| {
                        self.scope
                            .types()
                            .attribute(context.clone(), effect.as_str())
                            .is_none()
                    }) {
                        return Err(invalid_adapter(&binding.key(), "effect", None));
                    }
                }
                if let Some(outcomes) = &value.adapters.outcomes {
                    let union = self
                        .checked
                        .object_nodes()
                        .get(&key.declaring)
                        .and_then(|owner| self.source_result_node(owner, key.operation.as_str()))
                        .and_then(|node| self.selected_union(node))
                        .ok_or_else(|| invalid_adapter(&binding.key(), "result union", None))?;
                    let tags: BTreeSet<_> = outcomes.values().map(|tag| tag.as_str()).collect();
                    if tags.len() != outcomes.len()
                        || tags.len() != union.cases.len()
                        || !union
                            .cases
                            .iter()
                            .all(|case| tags.contains(case.name.as_ref()))
                    {
                        return Err(invalid_adapter(&binding.key(), "outcome coverage", None));
                    }
                    let mut previous: Option<&[String]> = None;
                    for path in outcomes.keys() {
                        if previous.is_some_and(|prefix| path.starts_with(prefix)) {
                            return Err(invalid_adapter(&binding.key(), "outcome path", None));
                        }
                        previous = Some(path);
                    }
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
                        exact.identifier(omitted)?.ok_or_else(|| {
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
    /// A key the kernel refuses for its content names no such node; any
    /// other stop is the stop.
    fn is_object_type_node(
        &self,
        declaration: &DeclarationKey,
        exact: Exact<'_>,
    ) -> Result<bool, Stop> {
        let Some(node) = self.checked.object_nodes().get(declaration) else {
            return Ok(false);
        };
        match object_type_node_key(declaration, exact.bounds(), exact.storage()) {
            Ok(plain) => Ok(plain == *node),
            Err(Stop::Semantic(_)) => Ok(false),
            Err(stop) => Err(stop),
        }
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
    /// The [`Stop`] of reading the operation name under `bounds` and
    /// `storage`; inside it, an internal fault when a reference names a
    /// declaration the package does not hold.
    #[implements("FR-307-AC-5", "FR-307-AC-7")]
    pub fn item_elements(
        &self,
        item: &OccurrenceKey,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Option<Result<BTreeSet<AbstractionKey>, InternalFault>>, Stop> {
        let Some(record) = self.requirements.get(item) else {
            return Ok(None);
        };
        let references = record.references();
        let operation = match &references.operation {
            Some((declaring, name)) => {
                Some((declaring, Exact::new(bounds, storage).identifier(name)?))
            }
            None => None,
        };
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
            if let Some((declaring, name)) = operation {
                let declaring = object(declaring.clone())?;
                elements.insert(AbstractionKey::Object(declaring.clone()));
                elements.insert(AbstractionKey::Frame(OperationKey {
                    declaring,
                    operation: name
                        .ok_or_else(|| fault("referenced-operation-name-is-an-identifier"))?,
                }));
            }
            Ok(())
        })();
        Ok(Some(resolved.map(|()| elements)))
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
#[derive(Debug)]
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
    /// A relationship binding's declaration has no relationship model node.
    #[error("{key:?} names no `relation`/`relationship` node")]
    NotARelationshipNode {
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

/// Why [`SourceCheckedGraph::abstraction_nodes`] produced no nodes: the
/// relation's refusal, or the kernel stop that ended keying a node.
enum NodesFailure {
    Refused(AbstractionNodeRefusal),
    Stopped(Stop),
}

impl NodesFailure {
    /// A key the kernel refused for its content is `refused`; any other stop
    /// ends the work as the stop it is.
    fn keyed(stop: Stop, refused: AbstractionNodeRefusal) -> Self {
        match stop {
            Stop::Semantic(_) => Self::Refused(refused),
            stop => Self::Stopped(stop),
        }
    }
}

impl From<AbstractionNodeRefusal> for NodesFailure {
    fn from(refusal: AbstractionNodeRefusal) -> Self {
        Self::Refused(refusal)
    }
}

impl From<NodeKeyRefusal> for NodesFailure {
    fn from(refusal: NodeKeyRefusal) -> Self {
        Self::Refused(refusal.into())
    }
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
        AuthoredBinding::Object { value, .. } | AuthoredBinding::ObjectWithViews { value, .. } => {
            if let Some(defect) = path(&value.rust_type) {
                return Err(invalid(defect));
            }
            for field in value.fields.values() {
                if let Some(defect) = super::field_defect(field.as_str()) {
                    return Err(invalid(defect));
                }
            }
            if let Some(identity) = &value.identity {
                if let Some(defect) = super::field_defect(identity.as_str()) {
                    return Err(invalid(defect));
                }
            }
            for selector in value
                .adapters
                .getters
                .values()
                .chain(value.adapters.conversions.values().flatten())
                .chain(value.adapters.constructor.iter().map(|(path, _)| path))
            {
                if let Some(defect) = path(selector) {
                    return Err(invalid(defect));
                }
            }
        }
        AuthoredBinding::Population { value, .. } => {
            if let Some(defect) = path(&value.collection) {
                return Err(invalid(defect));
            }
        }
        AuthoredBinding::Relationship { value, .. } => {
            if let Some(defect) = path(&value.collection) {
                return Err(invalid(defect));
            }
            for field in std::iter::once(&value.source)
                .chain(std::iter::once(&value.target))
                .chain(value.source_position.iter())
                .chain(value.target_position.iter())
            {
                if let Some(defect) = super::field_defect(field.as_str()) {
                    return Err(invalid(defect));
                }
            }
        }
        AuthoredBinding::Frame { value, .. } | AuthoredBinding::FrameWithViews { value, .. } => {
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
            for selector in value
                .adapters
                .type_arguments
                .iter()
                .flatten()
                .chain(value.adapters.executor.iter())
            {
                if let Some(defect) = path(selector) {
                    return Err(invalid(defect));
                }
            }
            if value
                .adapters
                .type_arguments
                .as_ref()
                .is_some_and(Vec::is_empty)
            {
                return Err(invalid_adapter(&key, "type arguments", None));
            }
            if let Some(outcomes) = &value.adapters.outcomes {
                if outcomes.is_empty() {
                    return Err(invalid_adapter(&key, "outcome coverage", None));
                }
                for parts in outcomes.keys() {
                    if parts.is_empty() {
                        return Err(invalid_adapter(&key, "outcome path", None));
                    }
                    if let Some(defect) =
                        parts.iter().find_map(|part| super::identifier_defect(part))
                    {
                        return Err(invalid(defect));
                    }
                }
            }
        }
    }
    Ok(())
}

#[cfg(all(test, not(feature = "test-heavy")))]
mod syntax_tests {
    use super::*;
    use std::collections::BTreeMap;

    #[ix_trace_rs::trace("FR-304-AC-6")]
    #[test]
    fn public_authored_bindings_reject_bad_spellings_without_invented_spans() {
        let model = DeclarationKey {
            package: "example/shop".to_owned(),
            node: "Order".to_owned(),
        };
        let field = crate::check::test_exact::identifier("id");
        let operation = OperationKey {
            declaring: model.clone(),
            operation: crate::check::test_exact::identifier("pay"),
        };
        let bindings = [
            AuthoredBinding::Object {
                key: model.clone(),
                value: ObjectBinding {
                    adapters: Default::default(),
                    rust_type: RustPath::new("9lives"),
                    identity: None,
                    fields: BTreeMap::new(),
                },
            },
            AuthoredBinding::Object {
                key: model.clone(),
                value: ObjectBinding {
                    adapters: Default::default(),
                    rust_type: RustPath::new("Order"),
                    identity: None,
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
                    adapters: Default::default(),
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

    #[ix_trace_rs::trace("FSpec-FR-451-AC-13")]
    #[test]
    fn abstraction_outcome_paths_validate_each_wire_segment() {
        let binding = |path| AuthoredBinding::Frame {
            key: OperationKey {
                declaring: DeclarationKey {
                    package: "example/shop".to_owned(),
                    node: "Order".to_owned(),
                },
                operation: crate::check::test_exact::identifier("pay"),
            },
            value: FrameBinding {
                function: RustPath::new("Order::pay"),
                receiver: RustReceiver::SelfValue,
                parameters: BTreeMap::new(),
                adapters: FrameBindingAdapters {
                    outcomes: Some(BTreeMap::from([(
                        path,
                        crate::check::test_exact::identifier("short"),
                    )])),
                    ..FrameBindingAdapters::default()
                },
            },
        };
        validate_binding_rust_syntax(&binding(vec!["Err".to_owned(), "Short".to_owned()])).unwrap();
        let invalid = validate_binding_rust_syntax(&binding(vec!["Err::Short".to_owned()]))
            .expect_err("a retained segment must be one Rust identifier");
        assert!(matches!(
            *invalid,
            AbstractionRefusal::InvalidRustSpelling { segment, span: None, .. }
                if segment == "Err::Short"
        ));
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
    /// The kernel [`Stop`] of keying a node under `bounds` and `storage`;
    /// inside it, an [`AbstractionNodeRefusal`] when a binding names no
    /// object type node or a Rust path has no segments.
    #[implements("FSpec-FR-451-AC-1", "FR-307-AC-5")]
    pub fn abstraction_nodes(
        &self,
        relation: &CheckedAbstractionRelation,
        bounds: &Bounds,
        storage: &StorageBudget,
    ) -> Result<Result<AbstractionNodes, AbstractionNodeRefusal>, Stop> {
        match self.relation_nodes(relation, Exact::new(bounds, storage)) {
            Ok(nodes) => Ok(Ok(nodes)),
            Err(NodesFailure::Refused(refusal)) => Ok(Err(refusal)),
            Err(NodesFailure::Stopped(stop)) => Err(stop),
        }
    }

    fn relation_nodes(
        &self,
        relation: &CheckedAbstractionRelation,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<AbstractionNodes, NodesFailure> {
        let mut support = Support::default();
        let mut objects = Vec::new();
        let mut populations = Vec::new();
        let mut relationships = Vec::new();
        let mut frames = Vec::new();
        for (key, binding) in relation.iter() {
            match (key, binding) {
                (AbstractionKey::Object(declaration), CheckedBinding::Object(value)) => {
                    let target = self.object_target(declaration, &mut support, exact)?;
                    let value_types = self
                        .source_value_members(&target)
                        .or_else(|| {
                            self.semantic_graph
                                .node(target.clone())
                                .and_then(SemanticNode::source_object_member_nodes)
                                .map(|members| {
                                    members
                                        .into_iter()
                                        .map(|(name, type_node, _)| (name.to_owned(), type_node))
                                        .collect()
                                })
                        })
                        .ok_or_else(|| {
                            AbstractionNodeRefusal::Internal(Box::new(InternalFault::new(
                                "check.abstraction",
                                "object-binding-target-has-source-member-types",
                            )))
                        })?
                        .into_iter()
                        .collect::<BTreeMap<_, _>>();
                    let authored_views = relation
                        .value_views(&AbstractionKey::Object(declaration.clone()))
                        .map(|views| &views.fields);
                    objects.push(ObjectEntry::new(
                        target,
                        rust_path(&value.rust_type)?,
                        value
                            .identity
                            .as_ref()
                            .map(|field| field.as_str().to_owned()),
                        value.adapters.clone(),
                        value
                            .fields
                            .keys()
                            .chain(value.adapters.getters.keys())
                            .map(|field| {
                                let type_node =
                                    value_types.get(field.as_str()).cloned().ok_or_else(|| {
                                        AbstractionNodeRefusal::Internal(Box::new(
                                            InternalFault::new(
                                                "check.abstraction",
                                                "bound-field-has-model-value-type",
                                            ),
                                        ))
                                    })?;
                                let authored = authored_views.and_then(|views| views.get(field));
                                let view = self.value_view_entry(
                                    &type_node,
                                    authored,
                                    &mut BTreeSet::new(),
                                );
                                let rust =
                                    value.fields.get(field).map(|rust| rust.as_str().to_owned());
                                Ok((field.as_str().to_owned(), rust, view))
                            })
                            .collect::<Result<_, AbstractionNodeRefusal>>()?,
                    ));
                }
                (AbstractionKey::Population(declaration), CheckedBinding::Population(value)) => {
                    populations.push(PopulationEntry::new(
                        self.population_target(declaration, &mut support, exact)?,
                        rust_path(&value.collection)?,
                    ));
                }
                (
                    AbstractionKey::Relationship(declaration),
                    CheckedBinding::Relationship(value),
                ) => {
                    relationships.push(RelationshipEntry::new(
                        self.relationship_target(declaration, &mut support, exact)?,
                        rust_path(&value.collection)?,
                        value.source.as_str().to_owned(),
                        value.target.as_str().to_owned(),
                        value
                            .source_position
                            .as_ref()
                            .map(|field| field.as_str().to_owned()),
                        value
                            .target_position
                            .as_ref()
                            .map(|field| field.as_str().to_owned()),
                    ));
                }
                (AbstractionKey::Frame(operation), CheckedBinding::Frame(checked)) => {
                    let value = checked.binding();
                    let context = self.object_target(&operation.declaring, &mut support, exact)?;
                    let authored_views =
                        relation.value_views(&AbstractionKey::Frame(operation.clone()));
                    let result_type_node =
                        self.source_result_node(&context, operation.operation.as_str());
                    let result_authored = authored_views.and_then(|views| views.result.as_ref());
                    let result_view = match (result_type_node, result_authored) {
                        (Some(type_node), authored) => {
                            Some(self.value_view_entry(type_node, authored, &mut BTreeSet::new()))
                        }
                        (None, None) => None,
                        (None, Some(_)) => {
                            return Err(NodesFailure::Refused(AbstractionNodeRefusal::Internal(
                                Box::new(InternalFault::new(
                                    "check.abstraction",
                                    "unit-operation-has-no-result-view",
                                )),
                            )));
                        }
                    };
                    frames.push(FrameEntry::new(
                        context.clone(),
                        operation.operation.as_str().to_owned(),
                        rust_path(&value.function)?,
                        receiver_spelling(&value.receiver),
                        value
                            .parameters
                            .iter()
                            .map(|(parameter, rust)| {
                                let type_node = self
                                    .source_parameter_node(
                                        &context,
                                        operation.operation.as_str(),
                                        parameter.as_str(),
                                    )
                                    .cloned()
                                    .ok_or_else(|| {
                                        AbstractionNodeRefusal::Internal(Box::new(
                                            InternalFault::new(
                                                "check.abstraction",
                                                "bound-parameter-has-model-value-type",
                                            ),
                                        ))
                                    })?;
                                let authored = authored_views
                                    .and_then(|views| views.parameters.get(parameter));
                                let view = self.value_view_entry(
                                    &type_node,
                                    authored,
                                    &mut BTreeSet::new(),
                                );
                                Ok((
                                    parameter.as_str().to_owned(),
                                    rust.as_str().to_owned(),
                                    view,
                                ))
                            })
                            .collect::<Result<_, AbstractionNodeRefusal>>()?,
                        result_view,
                        value.adapters.clone(),
                    ));
                }
                (
                    AbstractionKey::Object(_)
                    | AbstractionKey::Population(_)
                    | AbstractionKey::Relationship(_)
                    | AbstractionKey::Frame(_),
                    CheckedBinding::Object(_)
                    | CheckedBinding::Population(_)
                    | CheckedBinding::Relationship(_)
                    | CheckedBinding::Frame(_),
                ) => {
                    return Err(NodesFailure::Refused(AbstractionNodeRefusal::Internal(
                        Box::new(InternalFault::new(
                            "check.abstraction",
                            "binding-kind-matches-key-kind",
                        )),
                    )));
                }
            }
        }
        let term = AbstractionTerm::new(objects, populations, relationships, frames);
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
            exact.bounds(),
            exact.storage(),
        )
        .map_err(|stop| NodesFailure::keyed(stop, AbstractionNodeRefusal::UnkeyedRelation))?;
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
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<NodeKey, NodesFailure> {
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
        if object_type_node_key(declaration, exact.bounds(), exact.storage())
            .map_err(|stop| NodesFailure::keyed(stop, refused()))?
            != key
        {
            return Err(refused().into());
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
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<NodeKey, NodesFailure> {
        let refused = || AbstractionNodeRefusal::NotAPopulationNode {
            key: declaration.clone(),
        };
        let key = population_node_key(declaration, exact.bounds(), exact.storage())
            .map_err(|stop| NodesFailure::keyed(stop, refused()))?;
        let owner = ModelOwner::new(declaration.package.clone(), declaration.node.clone())
            .map_err(|_| refused())?;
        let node = SemanticNode::declared(key.clone(), population_node_content(owner));
        support.nodes.insert(key.clone(), node);
        Ok(key)
    }

    /// The selected relationship declaration node, adding its model node to
    /// support when this checked graph does not already retain it.
    fn relationship_target(
        &self,
        declaration: &DeclarationKey,
        support: &mut Support,
        exact: super::exact_ops::Exact<'_>,
    ) -> Result<NodeKey, NodesFailure> {
        let record = self
            .selected_model_views()
            .values()
            .flat_map(|view| view.domain_package().records.iter())
            .find(|record| record.key() == declaration)
            .filter(|record| matches!(record, DomainPackageRecord::Relationship(_)))
            .ok_or_else(|| AbstractionNodeRefusal::NotARelationshipNode {
                key: declaration.clone(),
            })?;
        let key = record_node_key(record, exact.bounds(), exact.storage())
            .map_err(|stop| {
                NodesFailure::keyed(
                    stop,
                    AbstractionNodeRefusal::NotARelationshipNode {
                        key: declaration.clone(),
                    },
                )
            })?
            .ok_or_else(|| AbstractionNodeRefusal::NotARelationshipNode {
                key: declaration.clone(),
            })?;
        if self.semantic_graph.node(key.clone()).is_some() || support.nodes.contains_key(&key) {
            return Ok(key);
        }
        let owner = ModelOwner::new(declaration.package.clone(), declaration.node.clone())
            .map_err(|_| AbstractionNodeRefusal::NotARelationshipNode {
                key: declaration.clone(),
            })?;
        let node = SemanticNode::declared(
            key.clone(),
            model_node_content(owner, NodeTag::Relation, "relationship"),
        );
        support.nodes.insert(key.clone(), node);
        Ok(key)
    }
}
