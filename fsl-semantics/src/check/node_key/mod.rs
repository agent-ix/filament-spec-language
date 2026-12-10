// SPDX-License-Identifier: AGPL-3.0-or-later
//! Structural references used by the checked semantic graph.
//!
//! FSpec FR-322 defines a node identity as `{package, path, ordinal}`.
//! Lowering carries source or producer-assigned identities and resolves local
//! placeholders before admission. Body terms retain typed semantic content;
//! they no longer derive identities from canonical preimages or digests.

use filament_canonical::FixedShape;
use filament_semantic_value::node_table::{standalone, DebugTable, DebugWith, NodeKeyDebug, With};
use filament_walk::drop_owned;
use fsl_foundation::walk::{fold, Entered, Fold, Kids};
use ix_trace_rs::implements;
use serde::Serialize;

use crate::value::semantic_node::{NodeOwner, OwnerSubject};
use filament_semantic_value::semantic_node::IdentityRefusal;

use filament_exact::{
    Decimal, Identifier, Integer, Rational, RoundingMode, TextProfile, Timestamp, Uuid,
};
use filament_semantic_value::absence::AbsenceMode;

use crate::value::definition::DefinitionReference;
use crate::value::member::{AcceptedPoint, Member};
use filament_exact::NodeKey;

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
    pub(crate) fn node_owner(&self, package_name: &str) -> NodeOwner {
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

    /// Require a resolved structural identity at an admission boundary.
    fn require_admitted(&self) -> Result<&NodeKey, NodeKeyRefusal> {
        self.admitted().ok_or(NodeKeyRefusal::UnresolvedPlaceholder)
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

/// The Leaf stratum of FSpec FR-322's v2 body grammar (ADR-030 D-2): a
/// term that holds no other term. Its depth is fixed by the grammar.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum LeafTerm {
    /// A typed literal: its kind and JSON value come from [`LiteralValue`].
    Literal {
        /// The literal's type node.
        ty: NodeRef,
        /// The literal's value.
        value: LiteralValue,
    },
    /// A reference to another node.
    Reference {
        /// The referenced node.
        target: NodeRef,
    },
    /// A reference to an imported node, retaining that node's own package
    /// name inside its structural identity.
    DependencyReference {
        /// The node's structural identity in its owning package.
        node: NodeRef,
    },
}

/// `{term: "binding", name, value}`: a named `value` of a lower stratum.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct Binding<V> {
    /// The bound name (schema `Nonempty`; an empty name is refused).
    pub name: String,
    /// The bound term.
    pub value: V,
    /// A `let` binding's binder: the `value`/`parameter` node the name
    /// binds (FSpec FR-322 "The binder link"). Absent on every other binding.
    pub binder: Option<NodeRef>,
}

/// A member of a [`GroupTerm`]: a Leaf, or a binding whose value is a Leaf.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum GroupMember {
    /// A Leaf.
    Leaf(LeafTerm),
    /// A binding of a Leaf.
    Binding(Binding<LeafTerm>),
}

/// The Group stratum: an `aggregate` whose members are each a Leaf or a
/// binding of a Leaf.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct GroupTerm {
    /// The members, in order.
    pub members: Vec<GroupMember>,
}

/// A member of a [`TupleTerm`]: a Leaf or a Group.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum TupleMember {
    /// A Leaf.
    Leaf(LeafTerm),
    /// A Group.
    Group(GroupTerm),
}

/// The Tuple stratum: an `aggregate` whose members are each a Leaf or a
/// Group.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct TupleTerm {
    /// The members, in order.
    pub members: Vec<TupleMember>,
}

/// The value of a [`MemberTerm`] binding: a Leaf, a Group, a Tuple, or a
/// closed nested aggregate where an FSpec body production requires one (for
/// example FR-477's execution-entry bindings). Other bindings retain the
/// FR-322 grammar's existing strata.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum BindingValue {
    /// A Leaf.
    Leaf(LeafTerm),
    /// A Group.
    Group(GroupTerm),
    /// A Tuple.
    Tuple(TupleTerm),
    /// An aggregate with member-level bindings. This is needed by nested
    /// closed body productions such as FR-477's execution entries.
    Aggregate(AggregateTerm),
    /// The accepted `ClauseBinding.execution_point` of an `operation_anchor`
    /// body's `execution_point` binding (FSpec FR-342): the IR's closed
    /// four-variant shape, which is not a term and holds no node reference.
    ExecutionPoint(AcceptedPoint),
}

/// The Member stratum: an application argument or a body aggregate's
/// member.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum MemberTerm {
    /// A Leaf.
    Leaf(LeafTerm),
    /// A Group.
    Group(GroupTerm),
    /// A binding of a Leaf, a Group or a Tuple.
    Binding(Binding<BindingValue>),
}

/// An operation application: a Body production whose arguments are each a
/// Member.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct ApplicationTerm {
    /// The operator class.
    pub operator: Operator,
    /// The catalogued operation and its laws.
    pub operation: Operation,
    /// The application's result type node.
    pub result_type: NodeRef,
    /// The operands, in order.
    pub arguments: Vec<MemberTerm>,
}

/// An ordered aggregate: a Body production whose members are each a Member.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct AggregateTerm {
    /// The members, in order.
    pub members: Vec<MemberTerm>,
    /// The temporal profile a finite-domain hyperproperty body names (FSpec
    /// FR-322 "Hyper clause rows"); absent on every other aggregate.
    pub temporal_profile: Option<filament_checked::model::temporal::TemporalProfile>,
}

/// A `state`/`frame` node's own body shape (FSpec FR-340), valid only as a
/// node's body.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct FrameTerm {
    /// Every field or relationship the operation may write, ascending by
    /// (declaring node identity, field name), a relationship's name being
    /// empty (FR-340).
    pub modifies: Vec<FrameModifies>,
    /// Every object type or process the operation may create, ascending by
    /// structural node identity.
    pub creates: Vec<NodeRef>,
    /// Every object type or process the operation may delete, ascending by
    /// structural node identity.
    pub deletes: Vec<NodeRef>,
    /// The scoped deletes: `receiver` first, then each reference parameter
    /// by name as UTF-8 bytes (FSpec FR-340). Always present.
    pub deletes_scoped: Vec<FrameDeletesScoped>,
}

/// A node's body: the Body stratum of FSpec FR-322's v2 body grammar
/// (ADR-030 D-2, FR-258). No stratum names itself or a higher one, so every
/// body nests a depth the grammar fixes, and
/// every composite subterm is its own node, reached by `reference`.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum BodyTerm {
    /// A Leaf.
    Leaf(LeafTerm),
    /// An operation application.
    Application(ApplicationTerm),
    /// An ordered aggregate of Members.
    Aggregate(AggregateTerm),
    /// A `state`/`frame` node's body.
    Frame(FrameTerm),
    /// A `correspondence`/`abstraction_relation` node's body (FSpec FR-451).
    Abstraction(AbstractionTerm),
    /// A `correspondence`/`implementation_guarantee` node's body (FSpec
    /// FR-490).
    ImplementationGuarantee(ImplementationGuaranteeTerm),
    /// A `correspondence`/`component_composition` node's body (FSpec
    /// FR-491).
    Composition(CompositionTerm),
    /// An `extension`/`extension_form` node's body (FSpec FR-469).
    Extension(ExtensionTerm),
    /// A `protocol`/`step_read` or `protocol`/`step_identity_type` node's body
    /// (FSpec FR-322 "Protocol step identity reads", FR-828).
    StepRead(StepReadTerm),
}

/// A protocol step identity read's body (FSpec FR-322, FR-828): the carrier
/// of one read of `field` at `target`, or, with no target, the identity type
/// node of that field's kind.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct StepReadTerm {
    field: filament_checked::node::StepIdentityField,
    target: Option<NodeRef>,
}

impl StepReadTerm {
    /// The carrier of a read of `field` at the protocol node `target`.
    pub(crate) fn read(field: filament_checked::node::StepIdentityField, target: NodeRef) -> Self {
        Self {
            field,
            target: Some(target),
        }
    }

    /// The identity type node of `field`'s kind.
    pub(crate) fn identity_type(field: filament_checked::node::StepIdentityField) -> Self {
        Self {
            field,
            target: None,
        }
    }

    /// The field read, or the field whose kind the identity type node is.
    pub fn field(&self) -> filament_checked::node::StepIdentityField {
        self.field
    }

    /// The protocol node read, or `None` for an identity type node.
    pub fn target(&self) -> Option<&NodeRef> {
        self.target.as_ref()
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        Self {
            field: self.field,
            target: self.target.as_ref().map(map),
        }
    }
}

impl DebugWith for StepReadTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("StepReadTerm")
            .field("field", &self.field)
            .field(
                "target",
                &self.target.as_ref().map(|target| With(target, table)),
            )
            .finish()
    }
}

/// One `modifies` entry of a `state`/`frame` node's body (FSpec FR-340's
/// `FrameModifiesEntry`): a field or a navigation relationship the
/// operation may write.
#[derive(Clone, Eq, Hash, PartialEq)]
pub enum FrameModifies {
    /// `{kind: "field", declaration, name, scope}`.
    Field(FrameField),
    /// `{kind: "relationship", declaration}`: the node key of the declared
    /// `relation`/`relationship` node, standing for every link of it.
    Relationship(NodeRef),
}

/// The term types below write their node references into the enclosing
/// debug table, so a body of deeply nested nodes stays linear.
impl DebugWith for LeafTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Literal { ty, value } => f
                .debug_struct("Literal")
                .field("ty", &With(ty, table))
                .field("value", value)
                .finish(),
            Self::Reference { target } => f
                .debug_struct("Reference")
                .field("target", &With(target, table))
                .finish(),
            Self::DependencyReference { node } => f
                .debug_struct("DependencyReference")
                .field("node", &With(node, table))
                .finish(),
        }
    }
}

impl<V: DebugWith> DebugWith for Binding<V> {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("Binding")
            .field("name", &self.name)
            .field("value", &With(&self.value, table))
            .field(
                "binder",
                &self.binder.as_ref().map(|binder| With(binder, table)),
            )
            .finish()
    }
}

impl DebugWith for GroupMember {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Leaf(term) => f.debug_tuple("Leaf").field(&With(term, table)).finish(),
            Self::Binding(binding) => f
                .debug_tuple("Binding")
                .field(&With(binding, table))
                .finish(),
        }
    }
}

impl DebugWith for GroupTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("GroupTerm")
            .field("members", &With(&self.members, table))
            .finish()
    }
}

impl DebugWith for TupleMember {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Leaf(term) => f.debug_tuple("Leaf").field(&With(term, table)).finish(),
            Self::Group(term) => f.debug_tuple("Group").field(&With(term, table)).finish(),
        }
    }
}

impl DebugWith for TupleTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("TupleTerm")
            .field("members", &With(&self.members, table))
            .finish()
    }
}

impl DebugWith for BindingValue {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Leaf(term) => f.debug_tuple("Leaf").field(&With(term, table)).finish(),
            Self::Group(term) => f.debug_tuple("Group").field(&With(term, table)).finish(),
            Self::Tuple(term) => f.debug_tuple("Tuple").field(&With(term, table)).finish(),
            Self::Aggregate(term) => f
                .debug_tuple("Aggregate")
                .field(&With(term, table))
                .finish(),
            Self::ExecutionPoint(point) => f.debug_tuple("ExecutionPoint").field(point).finish(),
        }
    }
}

impl DebugWith for MemberTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Leaf(term) => f.debug_tuple("Leaf").field(&With(term, table)).finish(),
            Self::Group(term) => f.debug_tuple("Group").field(&With(term, table)).finish(),
            Self::Binding(binding) => f
                .debug_tuple("Binding")
                .field(&With(binding, table))
                .finish(),
        }
    }
}

impl DebugWith for ApplicationTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("ApplicationTerm")
            .field("operator", &self.operator)
            .field("operation", &self.operation)
            .field("result_type", &With(&self.result_type, table))
            .field("arguments", &With(&self.arguments, table))
            .finish()
    }
}

impl DebugWith for AggregateTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("AggregateTerm")
            .field("members", &With(&self.members, table))
            .field("temporal_profile", &self.temporal_profile)
            .finish()
    }
}

impl DebugWith for FrameTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("FrameTerm")
            .field("modifies", &With(&self.modifies, table))
            .field("creates", &With(&self.creates, table))
            .field("deletes", &With(&self.deletes, table))
            .field("deletes_scoped", &self.deletes_scoped)
            .finish()
    }
}

impl DebugWith for BodyTerm {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Leaf(term) => f.debug_tuple("Leaf").field(&With(term, table)).finish(),
            Self::Application(term) => f
                .debug_tuple("Application")
                .field(&With(term, table))
                .finish(),
            Self::Aggregate(term) => f
                .debug_tuple("Aggregate")
                .field(&With(term, table))
                .finish(),
            Self::Frame(term) => f.debug_tuple("Frame").field(&With(term, table)).finish(),
            Self::Abstraction(term) => f
                .debug_tuple("Abstraction")
                .field(&With(term, table))
                .finish(),
            Self::ImplementationGuarantee(term) => f
                .debug_tuple("ImplementationGuarantee")
                .field(&With(term, table))
                .finish(),
            Self::Composition(term) => f
                .debug_tuple("Composition")
                .field(&With(term, table))
                .finish(),
            Self::Extension(term) => f
                .debug_tuple("Extension")
                .field(&With(term, table))
                .finish(),
            Self::StepRead(term) => f.debug_tuple("StepRead").field(&With(term, table)).finish(),
        }
    }
}

impl DebugWith for FrameModifies {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        match self {
            Self::Field(field) => f.debug_tuple("Field").field(&With(field, table)).finish(),
            Self::Relationship(declaration) => f
                .debug_tuple("Relationship")
                .field(&With(declaration, table))
                .finish(),
        }
    }
}

impl DebugWith for FrameField {
    fn fmt_with(&self, f: &mut std::fmt::Formatter<'_>, table: &DebugTable) -> std::fmt::Result {
        f.debug_struct("FrameField")
            .field("declaration", &With(&self.declaration, table))
            .field("name", &self.name)
            .field("scope", &self.scope)
            .finish()
    }
}

impl std::fmt::Debug for LeafTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl<V: DebugWith> std::fmt::Debug for Binding<V> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for GroupMember {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for GroupTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for TupleMember {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for TupleTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for BindingValue {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for MemberTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for ApplicationTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for AggregateTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for FrameTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for BodyTerm {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for FrameModifies {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl std::fmt::Debug for FrameField {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        standalone(f, self)
    }
}

impl FrameModifies {
    /// The node this entry names: a field's declaring node, or the
    /// relationship's own node.
    pub fn declaration(&self) -> NodeRef {
        match self {
            Self::Field(field) => field.declaration.clone(),
            Self::Relationship(declaration) => declaration.clone(),
        }
    }

    /// The field's own name; `None` for a relationship.
    pub fn field_name(&self) -> Option<&str> {
        match self {
            Self::Field(field) => Some(field.name()),
            Self::Relationship(_) => None,
        }
    }
}

/// The scope of a frame field entry (FSpec FR-340): `every-object` sorts
/// before `receiver`.
#[derive(Clone, Copy, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FrameScope {
    /// `modifies f`: every object whose effective type has the field.
    EveryObject,
    /// `modifies self.f`: the operation's receiver only.
    Receiver,
}

/// One `deletes_scoped` entry of a `state`/`frame` node's body (FSpec
/// FR-340): `deletes self` or `deletes p`.
#[derive(Clone, Debug, Eq, Hash, Ord, PartialEq, PartialOrd)]
pub enum FrameDeletesScoped {
    /// `{kind: "receiver"}`.
    Receiver,
    /// `{kind: "parameter", name}`.
    Parameter(String),
}

/// A `modifies` entry naming a field: the field's declaring node, its own
/// name and its scope.
#[derive(Clone, Eq, Hash, PartialEq)]
pub struct FrameField {
    declaration: NodeRef,
    name: String,
    scope: FrameScope,
}

impl FrameField {
    /// `{kind: "field", declaration, name, scope}`.
    pub(crate) fn new(declaration: NodeKey, name: impl Into<String>, scope: FrameScope) -> Self {
        Self {
            declaration: NodeRef::Admitted(declaration),
            name: name.into(),
            scope,
        }
    }

    /// The entry's scope.
    pub fn scope(&self) -> FrameScope {
        self.scope
    }

    /// The field's declaring node.
    pub fn declaration(&self) -> NodeRef {
        self.declaration.clone()
    }

    /// The field's own name.
    pub fn name(&self) -> &str {
        &self.name
    }
}

impl LeafTerm {
    /// `{term: "reference", target}`.
    pub(crate) fn reference(target: NodeKey) -> Self {
        Self::reference_node(target.into())
    }

    /// A reference to an admitted identity or lowering-local placeholder.
    pub(crate) fn reference_node(target: NodeRef) -> Self {
        Self::Reference { target }
    }

    /// `{term: "literal", type, value_kind, value}`.
    pub(crate) fn literal(ty: NodeKey, value: LiteralValue) -> Self {
        Self::literal_node(ty.into(), value)
    }

    /// A literal typed by an admitted identity or lowering-local placeholder.
    pub(crate) fn literal_node(ty: NodeRef, value: LiteralValue) -> Self {
        Self::Literal { ty, value }
    }

    /// The target of a `reference` leaf, `None` for any other leaf.
    pub(crate) fn reference_target(&self) -> Option<&NodeRef> {
        match self {
            Self::Reference { target } => Some(target),
            Self::Literal { .. } | Self::DependencyReference { .. } => None,
        }
    }

    /// The node key this leaf names in its own graph: a `reference`'s
    /// target or a literal's `type`. A dependency's node is no key of this
    /// graph.
    pub fn key(&self) -> Option<NodeKey> {
        match self {
            Self::Literal { ty, .. } => ty.admitted().cloned(),
            Self::Reference { target } => target.admitted().cloned(),
            Self::DependencyReference { .. } => None,
        }
    }

    /// This leaf with the node key it names replaced by `map`'s image.
    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        match self {
            Self::Literal { ty, value } => Self::Literal {
                ty: map(ty),
                value: value.clone(),
            },
            Self::Reference { target } => Self::Reference {
                target: map(target),
            },
            Self::DependencyReference { node } => Self::DependencyReference { node: map(node) },
        }
    }
}

impl<V> Binding<V> {
    /// `{term: "binding", name, value}`.
    pub(crate) fn new(name: impl Into<String>, value: V) -> Self {
        Self {
            name: name.into(),
            value,
            binder: None,
        }
    }
}

impl Binding<LeafTerm> {
    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        Self {
            binder: self.binder.as_ref().map(&mut *map),
            ..Self::new(self.name.clone(), self.value.map_refs(map))
        }
    }
}

impl GroupMember {
    /// The member's Leaf, bound or not.
    pub fn leaf(&self) -> &LeafTerm {
        match self {
            Self::Leaf(leaf) | Self::Binding(Binding { value: leaf, .. }) => leaf,
        }
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        match self {
            Self::Leaf(leaf) => Self::Leaf(leaf.map_refs(map)),
            Self::Binding(binding) => Self::Binding(binding.map_refs(map)),
        }
    }
}

impl GroupTerm {
    /// `{term: "aggregate", members}` over Group members.
    pub(crate) fn new(members: Vec<GroupMember>) -> Self {
        Self { members }
    }

    /// An aggregate of the references to `targets`, in order.
    pub(crate) fn references(targets: impl IntoIterator<Item = NodeKey>) -> Self {
        Self::references_nodes(targets.into_iter().map(NodeRef::from))
    }

    /// An aggregate of admitted references and pending local handles.
    pub(crate) fn references_nodes(targets: impl IntoIterator<Item = NodeRef>) -> Self {
        Self::new(
            targets
                .into_iter()
                .map(|target| GroupMember::Leaf(LeafTerm::reference_node(target)))
                .collect(),
        )
    }

    /// Every Leaf of this Group, in order.
    pub fn leaves(&self) -> impl Iterator<Item = &LeafTerm> {
        self.members.iter().map(GroupMember::leaf)
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        Self::new(
            self.members
                .iter()
                .map(|member| member.map_refs(map))
                .collect(),
        )
    }
}

impl TupleMember {
    /// Every Leaf of this member, in order.
    pub fn leaves(&self) -> Vec<&LeafTerm> {
        match self {
            Self::Leaf(leaf) => vec![leaf],
            Self::Group(group) => group.leaves().collect(),
        }
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        match self {
            Self::Leaf(leaf) => Self::Leaf(leaf.map_refs(map)),
            Self::Group(group) => Self::Group(group.map_refs(map)),
        }
    }
}

impl TupleTerm {
    /// `{term: "aggregate", members}` over Tuple members.
    pub(crate) fn new(members: Vec<TupleMember>) -> Self {
        Self { members }
    }

    /// Every Leaf of this Tuple, in order.
    pub fn leaves(&self) -> Vec<&LeafTerm> {
        self.members.iter().flat_map(TupleMember::leaves).collect()
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        Self::new(
            self.members
                .iter()
                .map(|member| member.map_refs(map))
                .collect(),
        )
    }
}

impl BindingValue {
    /// A Group of one named Leaf: `{name: leaf}`, the shape of an optional
    /// record field's and a fold step's value.
    pub(crate) fn named_leaf(name: impl Into<String>, leaf: LeafTerm) -> Self {
        Self::Group(GroupTerm::new(vec![GroupMember::Binding(Binding::new(
            name, leaf,
        ))]))
    }

    /// Every Leaf this value holds, in order.
    pub fn leaves(&self) -> Vec<&LeafTerm> {
        let mut leaves = Vec::new();
        visit_leaves(Nested::Value(self), &mut |leaf| leaves.push(leaf));
        leaves
    }
}

impl MemberTerm {
    /// `{term: "reference", target}` as a Member.
    pub(crate) fn reference(target: NodeKey) -> Self {
        Self::reference_node(target.into())
    }

    /// A Member reference to an admitted identity or pending local handle.
    pub(crate) fn reference_node(target: NodeRef) -> Self {
        Self::Leaf(LeafTerm::reference_node(target))
    }

    /// `{term: "binding", name, value}` as a Member.
    pub(crate) fn binding(name: impl Into<String>, value: BindingValue) -> Self {
        Self::Binding(Binding::new(name, value))
    }

    /// `{term: "binding", name, value}` of a Leaf, as a Member.
    pub(crate) fn bound(name: impl Into<String>, value: LeafTerm) -> Self {
        Self::binding(name, BindingValue::Leaf(value))
    }

    /// A `let`'s `{term: "binding", name, value, binder}`: the binding of a
    /// Leaf with the `value`/`parameter` node it binds (FSpec FR-322 "The
    /// binder link").
    pub(crate) fn let_binding(name: impl Into<String>, value: LeafTerm, binder: NodeRef) -> Self {
        Self::Binding(Binding {
            binder: Some(binder),
            ..Binding::new(name, BindingValue::Leaf(value))
        })
    }

    /// Call `visit` with every Leaf this Member holds, in order.
    pub(crate) fn for_each_leaf(&self, visit: &mut impl FnMut(&LeafTerm)) {
        visit_leaves(Nested::Member(self), &mut |leaf| visit(leaf));
    }

    /// Every Leaf this Member holds, in order.
    pub fn leaves(&self) -> Vec<&LeafTerm> {
        let mut leaves = Vec::new();
        visit_leaves(Nested::Member(self), &mut |leaf| leaves.push(leaf));
        leaves
    }

    fn map_refs(&self, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Self {
        match rebuild(Nested::Member(self), map) {
            Rebuilt::Member(member) => member,
            Rebuilt::Value(_) => unreachable!("a member rebuilds as a member"),
        }
    }
}

/// A term of the aggregate nesting `BindingValue::Aggregate` ->
/// `MemberTerm::Binding` -> `BindingValue`, the only cycle among the terms:
/// the node of the walks below, which run on the heap stack of [`fold`] so a
/// term nested any deep costs no native stack.
#[derive(Clone, Copy)]
enum Nested<'a> {
    Value(&'a BindingValue),
    Member(&'a MemberTerm),
}

/// Call `visit` with every Leaf of `root`, in order.
fn visit_leaves<'a>(root: Nested<'a>, visit: &mut impl FnMut(&'a LeafTerm)) {
    let Ok(()) = fold(
        &mut LeafVisit {
            visit,
            marker: std::marker::PhantomData,
        },
        root,
    );
}

struct LeafVisit<'v, 'a, V> {
    marker: std::marker::PhantomData<&'a ()>,
    visit: &'v mut V,
}

impl<'a, V: FnMut(&'a LeafTerm)> Fold for LeafVisit<'_, 'a, V> {
    type Node = Nested<'a>;
    type Frame = ();
    type Out = ();
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Nested<'a>,
        kids: &mut Kids<'_, '_, Nested<'a>>,
    ) -> Result<Entered<(), ()>, Self::Err> {
        match node {
            Nested::Value(BindingValue::Leaf(leaf)) | Nested::Member(MemberTerm::Leaf(leaf)) => {
                (self.visit)(leaf);
            }
            Nested::Value(BindingValue::Group(group))
            | Nested::Member(MemberTerm::Group(group)) => {
                group.leaves().for_each(&mut *self.visit);
            }
            Nested::Value(BindingValue::Tuple(tuple)) => {
                tuple.leaves().into_iter().for_each(&mut *self.visit);
            }
            Nested::Value(BindingValue::Aggregate(aggregate)) => {
                kids.extend(aggregate.members.iter().map(Nested::Member));
                return Ok(Entered::Open(()));
            }
            Nested::Value(BindingValue::ExecutionPoint(_)) => {}
            Nested::Member(MemberTerm::Binding(binding)) => {
                kids.push(Nested::Value(&binding.value));
                return Ok(Entered::Open(()));
            }
        }
        Ok(Entered::Done(()))
    }

    fn exit(&mut self, (): (), _: &mut [()]) -> Result<(), Self::Err> {
        Ok(())
    }
}

/// A rebuilt [`Nested`] term.
enum Rebuilt {
    Value(BindingValue),
    Member(MemberTerm),
}

impl Default for Rebuilt {
    fn default() -> Self {
        Self::Value(BindingValue::Group(GroupTerm::new(Vec::new())))
    }
}

/// `root` with every node reference it names replaced by `map`'s image,
/// calling `map` in the order the recursive rebuild did: a binding's binder,
/// then its value.
fn rebuild(root: Nested<'_>, map: &mut impl FnMut(&NodeRef) -> NodeRef) -> Rebuilt {
    let Ok(rebuilt) = fold(
        &mut Rebuild {
            map,
            marker: std::marker::PhantomData,
        },
        root,
    );
    rebuilt
}

struct Rebuild<'m, 'a, M> {
    marker: std::marker::PhantomData<&'a ()>,
    map: &'m mut M,
}

/// What an open term keeps for `exit`: an aggregate's temporal profile, or a
/// binding's name and mapped binder.
enum Held {
    Aggregate(Option<filament_checked::model::temporal::TemporalProfile>),
    Binding(String, Option<NodeRef>),
}

impl<'a, M: FnMut(&NodeRef) -> NodeRef> Fold for Rebuild<'_, 'a, M> {
    type Node = Nested<'a>;
    type Frame = Held;
    type Out = Rebuilt;
    type Err = std::convert::Infallible;

    fn enter(
        &mut self,
        node: Nested<'a>,
        kids: &mut Kids<'_, '_, Nested<'a>>,
    ) -> Result<Entered<Held, Rebuilt>, Self::Err> {
        let map = &mut *self.map;
        Ok(match node {
            Nested::Value(BindingValue::Leaf(leaf)) => {
                Entered::Done(Rebuilt::Value(BindingValue::Leaf(leaf.map_refs(map))))
            }
            Nested::Value(BindingValue::Group(group)) => {
                Entered::Done(Rebuilt::Value(BindingValue::Group(group.map_refs(map))))
            }
            Nested::Value(BindingValue::Tuple(tuple)) => {
                Entered::Done(Rebuilt::Value(BindingValue::Tuple(tuple.map_refs(map))))
            }
            Nested::Value(BindingValue::ExecutionPoint(point)) => {
                Entered::Done(Rebuilt::Value(BindingValue::ExecutionPoint(point.clone())))
            }
            Nested::Value(BindingValue::Aggregate(aggregate)) => {
                kids.extend(aggregate.members.iter().map(Nested::Member));
                Entered::Open(Held::Aggregate(aggregate.temporal_profile))
            }
            Nested::Member(MemberTerm::Leaf(leaf)) => {
                Entered::Done(Rebuilt::Member(MemberTerm::Leaf(leaf.map_refs(map))))
            }
            Nested::Member(MemberTerm::Group(group)) => {
                Entered::Done(Rebuilt::Member(MemberTerm::Group(group.map_refs(map))))
            }
            Nested::Member(MemberTerm::Binding(binding)) => {
                let binder = binding.binder.as_ref().map(&mut *map);
                kids.push(Nested::Value(&binding.value));
                Entered::Open(Held::Binding(binding.name.clone(), binder))
            }
        })
    }

    fn exit(&mut self, held: Held, kids: &mut [Rebuilt]) -> Result<Rebuilt, Self::Err> {
        Ok(match held {
            Held::Aggregate(temporal_profile) => {
                Rebuilt::Value(BindingValue::Aggregate(AggregateTerm {
                    members: kids
                        .iter_mut()
                        .map(|kid| match std::mem::take(kid) {
                            Rebuilt::Member(member) => member,
                            Rebuilt::Value(_) => unreachable!("an aggregate holds members"),
                        })
                        .collect(),
                    temporal_profile,
                }))
            }
            Held::Binding(name, binder) => {
                let Some(Rebuilt::Value(value)) = kids.first_mut().map(std::mem::take) else {
                    unreachable!("a binding holds a value");
                };
                Rebuilt::Member(MemberTerm::Binding(Binding {
                    name,
                    value,
                    binder,
                }))
            }
        })
    }
}

impl Drop for AggregateTerm {
    #[implements("FR-356-AC-8")]
    fn drop(&mut self) {
        // `MemberTerm::Binding` -> `BindingValue::Aggregate` is the one cycle
        // among the terms: take nested members apart from a heap stack, not
        // one native frame per level.
        drop_owned(std::mem::take(&mut self.members), |member, pending| {
            if let MemberTerm::Binding(Binding {
                value: BindingValue::Aggregate(mut aggregate),
                ..
            }) = member
            {
                pending.append(&mut std::mem::take(&mut aggregate.members));
            }
        });
    }
}

impl AggregateTerm {
    /// An aggregate whose members may bind leaves, groups, tuples or further
    /// aggregates, as required by closed nested body productions.
    pub(crate) fn new(members: Vec<MemberTerm>) -> Self {
        Self {
            members,
            temporal_profile: None,
        }
    }
}

impl BodyTerm {
    /// `{term: "literal", type, value_kind, value}` as a body.
    pub(crate) fn literal(ty: NodeKey, value: LiteralValue) -> Self {
        Self::literal_node(ty.into(), value)
    }

    /// A literal body typed by an admitted identity or pending handle.
    pub(crate) fn literal_node(ty: NodeRef, value: LiteralValue) -> Self {
        Self::Leaf(LeafTerm::literal_node(ty, value))
    }

    /// `{term: "aggregate", members}` as a body.
    pub(crate) fn aggregate(members: Vec<MemberTerm>) -> Self {
        Self::Aggregate(AggregateTerm::new(members))
    }

    /// A hyperproperty body aggregate that names its temporal `profile`.
    pub(crate) fn aggregate_with_profile(
        members: Vec<MemberTerm>,
        profile: filament_checked::model::temporal::TemporalProfile,
    ) -> Self {
        Self::Aggregate(AggregateTerm {
            members,
            temporal_profile: Some(profile),
        })
    }

    /// `{term: "application", operator, operation, result_type,
    /// arguments}` as a body.
    pub(crate) fn application(
        operator: Operator,
        operation: Operation,
        result_type: NodeKey,
        arguments: Vec<MemberTerm>,
    ) -> Self {
        Self::Application(ApplicationTerm {
            operator,
            operation,
            result_type: NodeRef::Admitted(result_type),
            arguments,
        })
    }

    /// An application typed by an admitted identity or pending handle.
    pub(crate) fn application_node(
        operator: Operator,
        operation: Operation,
        result_type: NodeRef,
        arguments: Vec<MemberTerm>,
    ) -> Self {
        Self::Application(ApplicationTerm {
            operator,
            operation,
            result_type,
            arguments,
        })
    }

    /// `{term: "frame", modifies, creates, deletes, deletes_scoped}` (FSpec FR-340).
    /// `creates` and `deletes` are each ordered lists of object type or
    /// process node keys.
    pub(crate) fn frame(
        modifies: Vec<FrameModifies>,
        creates: Vec<NodeKey>,
        deletes: Vec<NodeKey>,
        deletes_scoped: Vec<FrameDeletesScoped>,
    ) -> Self {
        Self::Frame(FrameTerm {
            modifies,
            creates: creates.into_iter().map(NodeRef::Admitted).collect(),
            deletes: deletes.into_iter().map(NodeRef::Admitted).collect(),
            deletes_scoped,
        })
    }

    /// The application this body is, when it is one.
    pub fn application_term(&self) -> Option<&ApplicationTerm> {
        match self {
            Self::Application(application) => Some(application),
            Self::Leaf(_)
            | Self::Aggregate(_)
            | Self::Frame(_)
            | Self::Abstraction(_)
            | Self::ImplementationGuarantee(_)
            | Self::Composition(_)
            | Self::Extension(_)
            | Self::StepRead(_) => None,
        }
    }

    /// Call `visit` with every Leaf of this body, in order, without
    /// allocating.
    pub(crate) fn for_each_leaf(&self, visit: &mut impl FnMut(&LeafTerm)) {
        match self {
            Self::Leaf(leaf) => visit(leaf),
            Self::Application(ApplicationTerm { arguments, .. })
            | Self::Aggregate(AggregateTerm {
                members: arguments, ..
            }) => {
                for member in arguments {
                    member.for_each_leaf(visit);
                }
            }
            Self::Frame(_)
            | Self::Abstraction(_)
            | Self::Extension(_)
            | Self::ImplementationGuarantee(_)
            | Self::Composition(_)
            | Self::StepRead(_) => {}
        }
    }

    /// Every Leaf of this body, in order: the body itself, an
    /// application's arguments' or an aggregate's members' leaves. A frame
    /// body holds none. The body's depth is fixed, so this is a fixed-depth
    /// match, not a walk.
    pub fn leaves(&self) -> Vec<&LeafTerm> {
        match self {
            Self::Leaf(leaf) => vec![leaf],
            Self::Application(ApplicationTerm { arguments, .. })
            | Self::Aggregate(AggregateTerm {
                members: arguments, ..
            }) => arguments.iter().flat_map(MemberTerm::leaves).collect(),
            Self::Frame(_)
            | Self::Abstraction(_)
            | Self::Extension(_)
            | Self::ImplementationGuarantee(_)
            | Self::Composition(_)
            | Self::StepRead(_) => Vec::new(),
        }
    }

    /// Call `visit` with every node key this body names (FR-092 "names"):
    /// each `reference` target, literal `type`, application `result_type`
    /// and operation member `declaration`, and a frame's entries.
    pub(crate) fn for_each_key(
        &self,
        visit: &mut impl FnMut(NodeKey),
    ) -> Result<(), NodeKeyRefusal> {
        match self {
            Self::Application(ApplicationTerm {
                operation,
                result_type,
                ..
            }) => {
                if let Some(declaration) = operation.member.as_ref().and_then(Member::declaration) {
                    visit(declaration);
                }
                if let Some(population) = operation.member.as_ref().and_then(Member::population) {
                    visit(population);
                }
                visit(result_type.require_admitted()?.clone());
            }
            Self::Frame(FrameTerm {
                modifies,
                creates,
                deletes,
                deletes_scoped: _,
            }) => {
                for entry in modifies {
                    visit(entry.declaration().require_admitted()?.clone());
                }
                for reference in creates.iter().chain(deletes) {
                    visit(reference.require_admitted()?.clone());
                }
            }
            Self::Abstraction(term) => {
                for target in term.targets()? {
                    visit(target);
                }
            }
            Self::ImplementationGuarantee(term) => {
                for target in term.targets()? {
                    visit(target);
                }
            }
            Self::Composition(term) => {
                for target in term.targets()? {
                    visit(target);
                }
            }
            Self::Extension(term) => {
                for target in term.targets()? {
                    visit(target);
                }
            }
            Self::StepRead(term) => {
                if let Some(target) = term.target() {
                    visit(target.require_admitted()?.clone());
                }
            }
            Self::Leaf(_) | Self::Aggregate(_) => {}
        }
        for leaf in self.leaves() {
            match leaf {
                LeafTerm::Literal { ty, .. } => visit(ty.require_admitted()?.clone()),
                LeafTerm::Reference { target } => visit(target.require_admitted()?.clone()),
                // A dependency target is outside this graph, so it is not
                // visited, but a local pending handle cannot cross admission.
                LeafTerm::DependencyReference { node } => {
                    node.require_admitted()?;
                }
            }
        }
        Ok(())
    }

    /// Call `visit` with every node reference this body holds, admitted or
    /// pending (a reference, a literal or result type, a dependency
    /// reference, a frame entry, an abstraction target, an operation
    /// member's declaration or population), without copying the body.
    #[implements("FR-212-AC-3")]
    pub(crate) fn for_each_ref(&self, visit: &mut impl FnMut(&NodeRef)) {
        match self {
            Self::Application(ApplicationTerm {
                operation,
                result_type,
                ..
            }) => {
                if let Some(member) = operation.member.as_ref() {
                    for key in [
                        member.declaration(),
                        member.destination_type(),
                        member.population(),
                    ]
                    .into_iter()
                    .flatten()
                    {
                        visit(&NodeRef::Admitted(key));
                    }
                    if let Member::Fairness {
                        target: crate::value::member::FairnessTarget::ProtocolRoot { node },
                        ..
                    } = member
                    {
                        visit(node);
                    }
                }
                visit(result_type);
            }
            Self::Frame(FrameTerm {
                modifies,
                creates,
                deletes,
                deletes_scoped: _,
            }) => {
                for entry in modifies {
                    visit(&entry.declaration());
                }
                for reference in creates.iter().chain(deletes) {
                    visit(reference);
                }
            }
            Self::Abstraction(term) => term.for_each_ref(visit),
            Self::ImplementationGuarantee(term) => term.for_each_ref(visit),
            Self::Composition(term) => term.for_each_ref(visit),
            Self::Extension(term) => term.for_each_ref(visit),
            Self::StepRead(term) => {
                if let Some(target) = term.target() {
                    visit(target);
                }
            }
            Self::Leaf(_) | Self::Aggregate(_) => {}
        }
        self.for_each_leaf(&mut |leaf| match leaf {
            LeafTerm::Literal { ty, .. } => visit(ty),
            LeafTerm::Reference { target } => visit(target),
            LeafTerm::DependencyReference { node } => visit(node),
        });
        if let Self::Application(ApplicationTerm { arguments, .. }) = self {
            for argument in arguments {
                if let MemberTerm::Binding(Binding {
                    binder: Some(binder),
                    ..
                }) = argument
                {
                    visit(binder);
                }
            }
        }
    }

    /// This body with every node reference it holds replaced by `map`'s
    /// image. An operation member's declaration or population is a node
    /// key: it takes the image only when that is admitted.
    ///
    /// # Errors
    ///
    /// [`NodeKeyRefusal::UnresolvedPlaceholder`] when `map` returns a pending
    /// handle for an operation member's declaration or population, which are
    /// always admitted node keys.
    pub(crate) fn map_refs(
        &self,
        map: &mut impl FnMut(&NodeRef) -> NodeRef,
    ) -> Result<Self, NodeKeyRefusal> {
        let mut pending_member = false;
        let mapped = self.map_refs_in(map, &mut pending_member);
        if pending_member {
            Err(NodeKeyRefusal::UnresolvedPlaceholder)
        } else {
            Ok(mapped)
        }
    }

    fn map_refs_in(
        &self,
        map: &mut impl FnMut(&NodeRef) -> NodeRef,
        pending_member: &mut bool,
    ) -> Self {
        match self {
            Self::Leaf(leaf) => Self::Leaf(leaf.map_refs(map)),
            Self::Application(ApplicationTerm {
                operator,
                operation,
                result_type,
                arguments,
            }) => {
                let mut operation = operation.clone();
                operation.member = operation
                    .member
                    .map(|member| map_member(member, map, pending_member));
                Self::Application(ApplicationTerm {
                    operator: *operator,
                    operation,
                    result_type: map(result_type),
                    arguments: arguments
                        .iter()
                        .map(|argument| argument.map_refs(map))
                        .collect(),
                })
            }
            Self::Aggregate(AggregateTerm {
                members,
                temporal_profile,
            }) => Self::Aggregate(AggregateTerm {
                members: members.iter().map(|member| member.map_refs(map)).collect(),
                temporal_profile: *temporal_profile,
            }),
            Self::Frame(FrameTerm {
                modifies,
                creates,
                deletes,
                deletes_scoped,
            }) => Self::Frame(FrameTerm {
                modifies: modifies
                    .iter()
                    .map(|entry| match entry {
                        FrameModifies::Field(field) => FrameModifies::Field(FrameField {
                            declaration: map(&field.declaration),
                            name: field.name.clone(),
                            scope: field.scope,
                        }),
                        FrameModifies::Relationship(declaration) => {
                            FrameModifies::Relationship(map(declaration))
                        }
                    })
                    .collect(),
                creates: creates.iter().map(&mut *map).collect(),
                deletes: deletes.iter().map(&mut *map).collect(),
                deletes_scoped: deletes_scoped.clone(),
            }),
            Self::Abstraction(term) => Self::Abstraction(term.map_refs(map)),
            Self::ImplementationGuarantee(term) => {
                Self::ImplementationGuarantee(term.map_refs(map))
            }
            Self::Composition(term) => Self::Composition(term.map_refs(map)),
            Self::Extension(term) => Self::Extension(term.map_refs(map)),
            Self::StepRead(term) => Self::StepRead(term.map_refs(map)),
        }
    }
}

/// Remap only the admitted declaration references of an operation member.
fn map_key(
    map: &mut impl FnMut(&NodeRef) -> NodeRef,
    pending_member: &mut bool,
    key: NodeKey,
) -> NodeKey {
    match map(&NodeRef::Admitted(key.clone())) {
        NodeRef::Admitted(mapped) => mapped,
        NodeRef::Pending(_) => {
            *pending_member = true;
            key
        }
    }
}

#[implements("FR-212-AC-3")]
fn map_member(
    member: Member,
    map: &mut impl FnMut(&NodeRef) -> NodeRef,
    pending_member: &mut bool,
) -> Member {
    match member {
        Member::StepIdentityComponent { name } => Member::StepIdentityComponent { name },
        Member::Field {
            declaration,
            name,
            explicit_deref,
            population,
        } => Member::Field {
            declaration: map_key(map, pending_member, declaration),
            name,
            explicit_deref,
            population: population.map(|population| map_key(map, pending_member, population)),
        },
        Member::Position {
            declaration,
            position,
        } => Member::Position {
            declaration: map_key(map, pending_member, declaration),
            position,
        },
        Member::Element { declaration } => Member::Element {
            declaration: map_key(map, pending_member, declaration),
        },
        Member::RelationshipEnd {
            declaration,
            name,
            destination_type,
            population,
        } => Member::RelationshipEnd {
            declaration: map_key(map, pending_member, declaration),
            name,
            destination_type: map_key(map, pending_member, destination_type),
            population: population.map(|population| map_key(map, pending_member, population)),
        },
        Member::Operation { declaration, name } => Member::Operation {
            declaration: map_key(map, pending_member, declaration),
            name,
        },
        Member::History { declaration, name } => Member::History {
            declaration: map_key(map, pending_member, declaration),
            name,
        },
        Member::TypeArgument { declaration, alias } => Member::TypeArgument {
            declaration: map_key(map, pending_member, declaration),
            alias,
        },
        Member::ProfileOperator { operator } => Member::ProfileOperator { operator },
        Member::StateClause {
            clause,
            execution_point,
        } => Member::StateClause {
            clause,
            execution_point,
        },
        Member::TemporalInterval { interval } => Member::TemporalInterval { interval },
        timed @ Member::TimedInterval(_) => timed,
        Member::Fairness {
            kind,
            granularity,
            target,
        } => Member::Fairness {
            kind,
            granularity,
            target: match target {
                crate::value::member::FairnessTarget::Operation { declaration, name } => {
                    crate::value::member::FairnessTarget::Operation {
                        declaration: map_key(map, pending_member, declaration),
                        name,
                    }
                }
                crate::value::member::FairnessTarget::ProtocolRoot { node } => {
                    crate::value::member::FairnessTarget::ProtocolRoot { node: map(&node) }
                }
                crate::value::member::FairnessTarget::AttemptNode { node } => {
                    crate::value::member::FairnessTarget::AttemptNode {
                        node: map_key(map, pending_member, node),
                    }
                }
                crate::value::member::FairnessTarget::ParallelBranch { parallel, branch } => {
                    crate::value::member::FairnessTarget::ParallelBranch {
                        parallel: map_key(map, pending_member, parallel),
                        branch,
                    }
                }
                crate::value::member::FairnessTarget::CompensationTemplate { node } => {
                    crate::value::member::FairnessTarget::CompensationTemplate {
                        node: map_key(map, pending_member, node),
                    }
                }
                crate::value::member::FairnessTarget::HybridTransition { declaration, name } => {
                    crate::value::member::FairnessTarget::HybridTransition {
                        declaration: map_key(map, pending_member, declaration),
                        name,
                    }
                }
            },
        },
    }
}

/// A quantity literal's `n/d` spelling, the denominator written even when it
/// is 1: the form a [`LiteralValue::ClockBound`] and a claim's quantity
/// literals take.
#[must_use]
pub fn quantity_spelling(value: &Rational) -> String {
    format!("{}/{}", value.numerator(), value.denominator())
}

/// A literal's `value_kind` and `value`, typed together so the two cannot
/// disagree. FR-092 fixes each spelling.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum LiteralValue {
    /// `boolean`: a JSON boolean.
    Boolean(bool),
    /// `integer`: the canonical decimal string.
    Integer(Integer),
    /// `integer`: a JSON number, as FSpec FR-322 "Timed-model nodes" spells
    /// a `clock_place`'s path positions, collection bounds and row
    /// positions.
    Count(u64),
    /// `rational`: `"n/d"`, reduced, positive denominator.
    Rational(Rational),
    /// `decimal`: the coefficient and scale as written, spelled with exactly
    /// `scale` fractional digits (`"1.00"` for coefficient 100, scale 2).
    Decimal(String),
    /// `float32_bits`: the eight lowercase hexadecimal binary32 bits.
    Float32Bits(u32),
    /// `float64_bits`: the sixteen lowercase hexadecimal binary64 bits.
    Float64Bits(u64),
    /// `quantity`: the exact magnitude, spelled as the decimal integer when
    /// the denominator is 1 and otherwise `"n/d"` in lowest terms (FSpec
    /// FR-322 "Scalar literal values").
    Quantity(Rational),
    /// `quantity`: the bound of a `clock_constraint`, spelled `"n/d"` also
    /// for a whole value, as the timed-model writer spells the bound of a
    /// guard's constraint, so that equal constraints are one node.
    ClockBound(Rational),
    /// `text`: the text as a JSON string.
    Text(String),
    /// `string`: the exact scalar sequence as a JSON string, with no
    /// normalization.
    String(String),
    /// `reference`: a canonical lowercase hexadecimal object identity.
    Reference(String),
    /// `uuid`: the canonical lowercase `8-4-4-4-12` text.
    Uuid(Uuid),
    /// `timestamp`: the canonical decimal string of the signed 128-bit
    /// nanosecond count.
    Timestamp(Timestamp),
    /// `bytes`: canonical lowercase hexadecimal octets.
    Bytes(String),
    /// `json_object`: canonical RFC 8785 JSON text.
    JsonObject(String),
    /// `none`: `null`.
    None,
    /// `enum`: the member's case identifier, the body of an enum member's
    /// FSpec `value`/`enum_value` node.
    Enum(String),
}

impl LiteralValue {
    /// The `decimal` spelling of `value`: its coefficient with the decimal
    /// point placed `scale` digits from the right, so the retained scale
    /// is the count of fractional digits (`"1.25"`, `"0.05"`, `"10"`,
    /// `"-0.5"`).
    #[must_use]
    pub fn decimal(value: &Decimal) -> Self {
        let representation = value.representation();
        let coefficient = representation.coefficient().to_string();
        let (sign, digits) = coefficient
            .strip_prefix('-')
            .map_or(("", coefficient.as_str()), |digits| ("-", digits));
        let scale = usize::try_from(representation.scale()).unwrap_or(usize::MAX);
        if scale == 0 {
            return Self::Decimal(format!("{sign}{digits}"));
        }
        let mut text = String::from(sign);
        if digits.len() > scale {
            let (whole, fractional) = digits.split_at(digits.len() - scale);
            text.push_str(whole);
            text.push('.');
            text.push_str(fractional);
        } else {
            text.push_str("0.");
            text.push_str(&"0".repeat(scale - digits.len()));
            text.push_str(digits);
        }
        Self::Decimal(text)
    }
}

/// The schema's closed application `operator` vocabulary.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum Operator {
    /// `call`.
    Call,
    /// `unary`.
    Unary,
    /// `binary`.
    Binary,
    /// `conditional`.
    Conditional,
    /// `let`.
    Let,
    /// `quantify`.
    Quantify,
    /// `collection`.
    Collection,
    /// `query`.
    Query,
    /// `convert`.
    Convert,
    /// `pre`.
    Pre,
    /// `present`.
    Present,
    /// `value`.
    Value,
    /// `deref`.
    Deref,
    /// `place_ref`: a reference to a timed model's clock place.
    PlaceRef,
    /// `slots`: the domain of a clock collection's slots.
    Slots,
    /// `reaches`.
    Reaches,
    /// `temporal`: the body root of a `temporal`/`temporal_clause` node
    /// (FSpec FR-370).
    Temporal,
    /// `temporal_formula`: the body root of a `temporal`/`formula` node
    /// (FSpec FR-370).
    TemporalFormula,
    /// `temporal_fairness`: the body root of a `temporal`/`fairness` node
    /// (FSpec FR-370).
    TemporalFairness,
    /// `protocol_control`.
    ProtocolControl,
    /// `state_transition`.
    StateTransition,
    /// `state_clause`.
    StateClause,
    /// `claim`.
    Claim,
    /// `case`: the body root of an `expression`/`case` node (FSpec FR-440).
    Case,
}

impl Operator {
    /// The operator class's schema spelling (`application.operator`).
    pub(crate) fn wire_name(self) -> &'static str {
        match self {
            Self::Call => "call",
            Self::Unary => "unary",
            Self::Binary => "binary",
            Self::Conditional => "conditional",
            Self::Let => "let",
            Self::Quantify => "quantify",
            Self::Collection => "collection",
            Self::Query => "query",
            Self::Convert => "convert",
            Self::Pre => "pre",
            Self::Present => "present",
            Self::Value => "value",
            Self::Deref => "deref",
            Self::PlaceRef => "place_ref",
            Self::Slots => "slots",
            Self::Reaches => "reaches",
            Self::Temporal => "temporal",
            Self::TemporalFormula => "temporal_formula",
            Self::TemporalFairness => "temporal_fairness",
            Self::ProtocolControl => "protocol_control",
            Self::StateTransition => "state_transition",
            Self::StateClause => "state_clause",
            Self::Claim => "claim",
            Self::Case => "case",
        }
    }

    /// The `semantic_form` an application node rooted at this operator class
    /// carries (FR-093 "One node per checked expression").
    pub(crate) fn semantic_form(self) -> &'static str {
        match self {
            Self::Call => "call",
            Self::Unary => "unary",
            Self::Binary => "binary",
            Self::Conditional => "conditional",
            Self::Let => "let",
            Self::Quantify => "quantify",
            Self::Collection => "collection",
            Self::Query => "query",
            Self::Convert => "conversion",
            Self::Pre => "pre_read",
            Self::Present => "presence_read",
            Self::Value => "value_read",
            Self::Deref => "deref",
            Self::PlaceRef => "place_reference",
            Self::Slots => "presence_read",
            Self::Reaches => "reachability",
            Self::Temporal => "temporal_clause",
            Self::TemporalFormula => "formula",
            Self::TemporalFairness => "fairness",
            Self::ProtocolControl => "protocol_control",
            Self::StateTransition => "state_transition",
            // Never reached today: a `state_clause` node is inserted
            // directly with its own explicit `NodeTag::State`/
            // `"state_clause"` (`Lowering::state_clause`, `check/lowering/
            // state.rs`), not through the generic expression-application
            // pipeline this function serves. The arm exists because
            // `Operator` is one closed enum matched exhaustively here
            // (FR-088-AC-4's own pattern): a variant added to it fails to
            // compile until every match over it, including this one, names
            // its own case.
            Self::StateClause => "state_clause",
            Self::Claim => "claim",
            Self::Case => "case",
        }
    }
}

/// The schema's `Operation`: a catalogued operation with its laws, mode,
/// member and leaves.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct Operation {
    /// The `filament.checked-operation-catalog/v1` identity; catalog membership
    /// is the reader's check, not the key's.
    pub(crate) identity: String,
    /// The operation's profile laws.
    pub(crate) laws: Vec<OperationLaw>,
    /// The operation's mode, or `None` (JSON `null`).
    pub(crate) mode: Option<OperationMode>,
    /// The operation's member, or `None` (JSON `null`).
    pub(crate) member: Option<Member>,
    /// The operation's leaves.
    pub(crate) leaves: Vec<OperationLeaf>,
}

impl Operation {
    /// The catalogued operation identity.
    pub fn identity(&self) -> &str {
        &self.identity
    }

    /// The operation's profile laws, in order.
    pub fn laws(&self) -> &[OperationLaw] {
        &self.laws
    }

    /// The operation's mode, when it has one.
    pub fn mode(&self) -> Option<&OperationMode> {
        self.mode.as_ref()
    }

    /// The operation's member, when it names one.
    pub fn member(&self) -> Option<&Member> {
        self.member.as_ref()
    }

    /// The operation's leaves, in order.
    pub fn leaves(&self) -> &[OperationLeaf] {
        &self.leaves
    }

    /// The catalogued operation `identity` with no law, mode, member or leaf.
    pub(crate) fn plain(identity: &str) -> Self {
        Self {
            identity: identity.to_owned(),
            laws: Vec::new(),
            mode: None,
            member: None,
            leaves: Vec::new(),
        }
    }
}

/// The schema's `OperationLaw`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct OperationLaw {
    /// The law's role.
    pub role: LawRole,
    /// The selected definition, digest included.
    pub definition: DefinitionReference,
}

/// The schema's closed `OperationLaw.role` vocabulary.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum LawRole {
    /// `integer_division`.
    IntegerDivision,
    /// `ieee_profile`.
    IeeeProfile,
    /// `text_profile`.
    TextProfile,
    /// `temporal_profile`.
    TemporalProfile,
    /// `protocol_profile`.
    ProtocolProfile,
}

impl LawRole {
    /// The role's schema spelling.
    pub fn as_str(self) -> &'static str {
        match self {
            Self::IntegerDivision => "integer_division",
            Self::IeeeProfile => "ieee_profile",
            Self::TextProfile => "text_profile",
            Self::TemporalProfile => "temporal_profile",
            Self::ProtocolProfile => "protocol_profile",
        }
    }
}

/// The schema's non-null `OperationMode` (`{kind, value}`), carrying the
/// crate's own mode enums.
#[derive(Clone, Copy, Debug, Eq, Hash, PartialEq)]
pub enum OperationMode {
    /// `rounding`.
    Rounding(RoundingMode),
    /// `text_profile`.
    TextProfile(TextProfile),
    /// `absence`.
    Absence(AbsenceMode),
}

/// The schema's `OperationLeaf`.
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub struct OperationLeaf {
    /// The leaf's path from the compared type.
    pub path: Vec<LeafSegment>,
    /// The leaf's profile laws.
    pub laws: Vec<OperationLaw>,
    /// The leaf's mode, or `None` (JSON `null`).
    pub mode: Option<OperationMode>,
}

/// One schema `LeafSegment`: `field:<identifier>`, `member:<identifier>`,
/// `position:<n>` or `inner`, and FR-093's `recursion:<d>`, which ends a recursion leaf's path
/// (an FSL proposal, ADR-013 QC-24).
#[derive(Clone, Debug, Eq, Hash, PartialEq)]
pub enum LeafSegment {
    /// `field:<name>`.
    Field(Identifier),
    /// `position:<n>`.
    Position(u64),
    /// `inner`.
    Inner,
    /// `member:<name>`: a union member, FSpec FR-440's "Structural leaves".
    Member(Identifier),
    /// `recursion:<d>`: the path reenters the composite it entered after
    /// `d` segments.
    Recursion(usize),
}

/// Why no key exists for a node.
#[derive(Clone, Debug, Eq, Hash, PartialEq, thiserror::Error)]
pub enum NodeKeyRefusal {
    /// A lowering-local group handle reached an admission boundary unresolved.
    #[error("a lowering placeholder has no admitted structural node identity")]
    UnresolvedPlaceholder,
    /// The body contains no application term, so FR-322's application
    /// preimage does not key this node.
    #[error("the node body contains no application term")]
    NoApplication,
    /// A body with an application names no semantic type.
    #[error("an application node has no semantic type")]
    UntypedApplication,
    /// A body with an application belongs to a declared (owned) node; the
    /// application preimage has no owner member.
    #[error("an application node carries an owner")]
    OwnedApplication,
    /// An `owner_model` on a node that is not a protocol clause, or a protocol
    /// clause without one (FSpec FR-464 "owner_model").
    #[error("owner_model is present exactly on a protocol clause")]
    OwnerModelPresence,
    /// A structural node's `owner` and `declaration` are not both present
    /// or both absent.
    #[error("a declared node's owner and declaration disagree")]
    OwnerDeclarationMismatch,
    /// The body is an abstraction relation's, which FSpec FR-451 keys by its
    /// own preimage.
    #[error("an abstraction relation body is keyed by its own preimage")]
    AbstractionBody,
    /// The `semantic_form` is empty.
    #[error("the semantic form is empty")]
    EmptySemanticForm,
    /// The `declaration.qualified_name` has no segment.
    #[error("the declaration's qualified name is empty")]
    EmptyQualifiedName,
    /// A `declaration.qualified_name` segment is not an identifier
    /// (`^[A-Za-z_][A-Za-z0-9_]*$`).
    #[error("qualified name segment {segment:?} is not an identifier")]
    InvalidQualifiedNameSegment {
        /// The offending segment.
        segment: String,
    },
    /// A `binding` term's name is empty.
    #[error("a binding name is empty")]
    EmptyBindingName,
    /// A recursion group has no member, names one member twice, or a
    /// placeholder names no member: an internal fault of the caller.
    #[error("a recursion group is empty, names a member twice, or names no member")]
    InvalidGroup,
    /// The checking stage's work budget cannot pay for keying a group.
    #[error("keying the recursion group exceeds the work budget {limit}")]
    WorkBudget {
        /// The work budget.
        limit: u64,
        /// The cumulative spend the refused charge would have reached.
        actual: u128,
    },
    /// A literal's `type`, an application's `result_type` or an operation
    /// member's `declaration` names a member of the node's own recursion
    /// group. FR-092: those positions name type and model nodes, which are
    /// never in an expression's, value's or function's group, and a type
    /// node's literals are typed at builtin scalars.
    #[error("a type position names a member of the node's own recursion group")]
    GroupMemberAtTypePosition,
    /// `filament-canonical` found no RFC 8785 encoding of a preimage, a shape
    /// or a signature round. Unreachable for these types (every member name
    /// is a fixed string, every number is checked against RFC 8785's exact
    /// range first, and no `Serialize` impl here errors), but encoding is
    /// fallible and this module does not panic on an input path. A byte
    /// limit or a failed reservation is [`Self::Identity`].
    #[error("the preimage has no RFC 8785 encoding: {reason}")]
    Encode {
        /// The encoder's own message.
        reason: String,
    },
    /// The preimage's canonical bytes would exceed `identity.input_bytes`,
    /// or a heap reservation for them failed (FR-259 Behaviors 4 and 6):
    /// a stage limit or an allocation failure, never a malformed preimage.
    #[error(transparent)]
    Identity(IdentityRefusal),
}

mod abstraction;
mod composition;
mod extension;
mod guarantee;

pub use abstraction::{AbstractionTerm, FrameEntry, ObjectEntry, PopulationEntry};
pub use composition::{
    ClauseEntry, ComponentEntry, CompositionEntries, CompositionRule, CompositionTerm,
    PremiseEntry, SupplyEntry,
};
pub use extension::{ExtensionClauseTerm, ExtensionTerm};
pub use guarantee::{
    EnvironmentEntry, ImplementationGuaranteeTerm, MeasureEntry, ProgressEntry, SuppliesEntry,
};

#[cfg(all(test, not(feature = "test-heavy")))]
mod ref_tests;

#[cfg(test)]
mod stack_safe_tests {
    use super::*;
    use crate::small_stack::on_small_stack;
    use filament_exact::PathSegment;
    use ix_trace_rs::trace;

    fn key(index: usize) -> NodeKey {
        NodeKey::new(
            "fixture".to_owned(),
            vec![PathSegment::Text(format!("n{index}"))],
            0,
        )
        .expect("a fixture key is a valid structural identity")
    }

    fn leaf(index: usize) -> LeafTerm {
        LeafTerm::reference(key(index))
    }

    /// FR-212-AC-3: a protocol root carried as a pending fairness target is
    /// visited by the checked graph and replaced when its group settles.
    #[trace("FR-212-AC-3")]
    #[test]
    fn pending_protocol_root_fairness_reference_survives_body_settlement() {
        let pending = NodeRef::Pending(PlaceholderId(42));
        let body = BodyTerm::application(
            Operator::TemporalFairness,
            Operation {
                member: Some(Member::Fairness {
                    kind: filament_semantic_value::fairness::FairnessKind::Weak,
                    granularity: filament_semantic_value::fairness::FairnessGranularity::Whole,
                    target: crate::value::member::FairnessTarget::ProtocolRoot {
                        node: pending.clone(),
                    },
                }),
                ..Operation::plain("filament.op.temporal.fair")
            },
            key(0),
            Vec::new(),
        );

        let mut references = Vec::new();
        body.for_each_ref(&mut |reference| references.push(reference.clone()));
        assert!(
            references.contains(&pending),
            "the SCC graph sees the root edge"
        );

        let root = NodeRef::Admitted(key(1));
        let settled = body
            .map_refs(&mut |reference| {
                if reference == &pending {
                    root.clone()
                } else {
                    reference.clone()
                }
            })
            .expect("root fairness references can be substituted");
        let member = match &settled {
            BodyTerm::Application(application) => application.operation.member.as_ref(),
            _ => None,
        };
        let Some(Member::Fairness {
            target: crate::value::member::FairnessTarget::ProtocolRoot { node },
            ..
        }) = member
        else {
            panic!("settled temporal fairness member");
        };
        assert_eq!(node, &root);
    }

    /// The old recursive bodies of the three walks, on both terms of the
    /// cycle.
    fn value_for_each_leaf_recursive(value: &BindingValue, visit: &mut impl FnMut(&LeafTerm)) {
        match value {
            BindingValue::Leaf(leaf) => visit(leaf),
            BindingValue::Group(group) => group.leaves().for_each(visit),
            BindingValue::Tuple(tuple) => tuple.leaves().into_iter().for_each(visit),
            BindingValue::Aggregate(aggregate) => {
                for member in &aggregate.members {
                    member_for_each_leaf_recursive(member, visit);
                }
            }
            BindingValue::ExecutionPoint(_) => {}
        }
    }

    fn member_for_each_leaf_recursive(member: &MemberTerm, visit: &mut impl FnMut(&LeafTerm)) {
        match member {
            MemberTerm::Leaf(leaf) => visit(leaf),
            MemberTerm::Group(group) => group.leaves().for_each(visit),
            MemberTerm::Binding(binding) => value_for_each_leaf_recursive(&binding.value, visit),
        }
    }

    fn value_leaves_recursive(value: &BindingValue) -> Vec<&LeafTerm> {
        match value {
            BindingValue::Leaf(leaf) => vec![leaf],
            BindingValue::Group(group) => group.leaves().collect(),
            BindingValue::Tuple(tuple) => tuple.leaves(),
            BindingValue::Aggregate(aggregate) => aggregate
                .members
                .iter()
                .flat_map(member_leaves_recursive)
                .collect(),
            BindingValue::ExecutionPoint(_) => Vec::new(),
        }
    }

    fn member_leaves_recursive(member: &MemberTerm) -> Vec<&LeafTerm> {
        match member {
            MemberTerm::Leaf(leaf) => vec![leaf],
            MemberTerm::Group(group) => group.leaves().collect(),
            MemberTerm::Binding(binding) => value_leaves_recursive(&binding.value),
        }
    }

    fn value_map_refs_recursive(
        value: &BindingValue,
        map: &mut impl FnMut(&NodeRef) -> NodeRef,
    ) -> BindingValue {
        match value {
            BindingValue::Leaf(leaf) => BindingValue::Leaf(leaf.map_refs(map)),
            BindingValue::Group(group) => BindingValue::Group(group.map_refs(map)),
            BindingValue::Tuple(tuple) => BindingValue::Tuple(tuple.map_refs(map)),
            BindingValue::Aggregate(aggregate) => BindingValue::Aggregate(AggregateTerm {
                members: aggregate
                    .members
                    .iter()
                    .map(|member| member_map_refs_recursive(member, map))
                    .collect(),
                temporal_profile: aggregate.temporal_profile,
            }),
            BindingValue::ExecutionPoint(point) => BindingValue::ExecutionPoint(point.clone()),
        }
    }

    fn member_map_refs_recursive(
        member: &MemberTerm,
        map: &mut impl FnMut(&NodeRef) -> NodeRef,
    ) -> MemberTerm {
        match member {
            MemberTerm::Leaf(leaf) => MemberTerm::Leaf(leaf.map_refs(map)),
            MemberTerm::Group(group) => MemberTerm::Group(group.map_refs(map)),
            MemberTerm::Binding(binding) => MemberTerm::Binding(Binding {
                binder: binding.binder.as_ref().map(&mut *map),
                ..Binding::new(
                    binding.name.clone(),
                    value_map_refs_recursive(&binding.value, map),
                )
            }),
        }
    }

    /// Every value of nesting up to `depth`, and every member.
    fn shapes(depth: usize) -> (Vec<BindingValue>, Vec<MemberTerm>) {
        let group = GroupTerm::new(vec![
            GroupMember::Leaf(leaf(1)),
            GroupMember::Binding(Binding::new("g", leaf(2))),
        ]);
        let mut values = vec![
            BindingValue::Leaf(leaf(3)),
            BindingValue::Group(group.clone()),
            BindingValue::Tuple(TupleTerm::new(vec![
                TupleMember::Leaf(leaf(4)),
                TupleMember::Group(group.clone()),
            ])),
        ];
        let mut members = vec![MemberTerm::Leaf(leaf(5)), MemberTerm::Group(group)];
        if depth > 0 {
            let (inner_values, inner_members) = shapes(depth - 1);
            for value in &inner_values {
                members.push(MemberTerm::binding("b", value.clone()));
                members.push(MemberTerm::Binding(Binding {
                    binder: Some(NodeRef::Admitted(key(7))),
                    ..Binding::new("c", value.clone())
                }));
            }
            let mut lists: Vec<Vec<MemberTerm>> = vec![vec![]];
            for first in &inner_members {
                lists.push(vec![first.clone()]);
                for second in inner_members.iter().take(4) {
                    lists.push(vec![first.clone(), second.clone()]);
                }
            }
            for list in lists {
                values.push(BindingValue::Aggregate(AggregateTerm::new(list)));
            }
        }
        (values, members)
    }

    fn remapped(log: &mut Vec<NodeRef>) -> impl FnMut(&NodeRef) -> NodeRef + '_ {
        move |target| {
            log.push(target.clone());
            NodeRef::Admitted(key(900))
        }
    }

    fn corpus() -> (Vec<BindingValue>, Vec<MemberTerm>) {
        let (values, members) = shapes(2);
        assert!(
            values.len() > 10 && members.len() > 10,
            "{} {}",
            values.len(),
            members.len()
        );
        (values, members)
    }

    /// FR-356-AC-11: `for_each_leaf` of a value and a member visits the
    /// leaves the recursive body visited, in order.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_node_key_leaves_for_each_leaf_matches_recursive() {
        let (values, members) = corpus();
        for value in &values {
            let (mut walked, mut recursed) = (Vec::new(), Vec::new());
            let wrapped = MemberTerm::binding("w", value.clone());
            wrapped.for_each_leaf(&mut |leaf| walked.push(leaf.clone()));
            member_for_each_leaf_recursive(&wrapped, &mut |leaf| recursed.push(leaf.clone()));
            assert!(walked == recursed);
        }
        for member in &members {
            let (mut walked, mut recursed) = (Vec::new(), Vec::new());
            member.for_each_leaf(&mut |leaf| walked.push(leaf.clone()));
            member_for_each_leaf_recursive(member, &mut |leaf| recursed.push(leaf.clone()));
            assert!(walked == recursed);
        }
    }

    /// FR-356-AC-11: `leaves` returns what the recursive body returned.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_node_key_leaves_leaves_matches_recursive() {
        let (values, members) = corpus();
        for value in &values {
            assert!(value.leaves() == value_leaves_recursive(value));
        }
        for member in &members {
            assert!(member.leaves() == member_leaves_recursive(member));
        }
    }

    /// FR-356-AC-11: `map_refs` returns the term the recursive body built
    /// and calls the mapping on the same references in the same order (a
    /// binding's binder before its value).
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_node_key_leaves_map_refs_matches_recursive() {
        let (values, members) = corpus();
        for value in &values {
            let (mut walked_log, mut recursed_log) = (Vec::new(), Vec::new());
            let wrapped = MemberTerm::binding("w", value.clone());
            let walked = wrapped.map_refs(&mut remapped(&mut walked_log));
            let recursed = member_map_refs_recursive(&wrapped, &mut remapped(&mut recursed_log));
            assert!(walked == recursed && walked_log == recursed_log);
        }
        for member in &members {
            let (mut walked_log, mut recursed_log) = (Vec::new(), Vec::new());
            let walked = member.map_refs(&mut remapped(&mut walked_log));
            let recursed = member_map_refs_recursive(member, &mut remapped(&mut recursed_log));
            assert!(walked == recursed && walked_log == recursed_log);
        }
    }

    /// FR-356-AC-11: `for_each_leaf`, `leaves` and `map_refs` of an
    /// aggregate nested 100,000 levels (value, binding, value, ...) run on
    /// a 512 KiB stack and see every leaf.
    #[trace("FR-356-AC-11")]
    #[test]
    fn stack_safe_node_key_leaves_deep() {
        const DEPTH: usize = 100_000;
        on_small_stack(|| {
            let mut value = BindingValue::Leaf(leaf(0));
            for index in 0..DEPTH {
                value = BindingValue::Aggregate(AggregateTerm::new(vec![
                    MemberTerm::binding("x", value),
                    MemberTerm::Leaf(leaf(index)),
                ]));
            }
            let member = MemberTerm::binding("w", value);
            let mut visited = 0_usize;
            member.for_each_leaf(&mut |_| visited += 1);
            assert_eq!(visited, DEPTH + 1);
            assert_eq!(member.leaves().len(), DEPTH + 1);
            let mut mapped = 0_usize;
            let rebuilt = member.map_refs(&mut |target| {
                mapped += 1;
                target.clone()
            });
            assert_eq!(mapped, DEPTH + 1);
            assert_eq!(rebuilt.leaves().len(), DEPTH + 1);
            drop(member);
            drop(rebuilt);
        });
    }

    /// FR-356-AC-8: a member term nested 1,000,000 levels (binding, aggregate,
    /// binding, ...) drops on a 512 KiB stack.
    #[trace("FR-356-AC-8", "FR-356-AC-11", "TC-902")]
    #[test]
    fn stack_safe_drop_member_term() {
        const DEPTH: usize = 1_000_000;
        on_small_stack(|| {
            let mut value = BindingValue::Leaf(leaf(0));
            for index in 0..DEPTH {
                value = BindingValue::Aggregate(AggregateTerm::new(vec![
                    MemberTerm::binding("x", value),
                    MemberTerm::Leaf(leaf(index)),
                ]));
            }
            drop(MemberTerm::binding("w", value));
        });
    }
}
